import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2752834 : Store4 := (node (node (node (node (node (lf 57349) (lf 3288719401) (lf 995415378645057692) (lf 3539285)) (node (lf 1225005488064790536) (lf 4094074909) (lf 876643) (lf 3506557)) (node (lf 8117414157133615939724) (lf 4765294601) (lf 136904835801273) (lf 11275165736)) (node (lf 1333088032240467976) (lf 1744981) (lf 3227941) (lf 1333088032240467976))) (node (node (lf 2483200005) (lf 417811) (lf 23623090268) (lf 3440993)) (node (lf 12013723795) (lf 1564735) (lf 110016824868412175078228012) (lf 126453501706256)) (node (lf 10805813393) (lf 1925339) (lf 68726792364093) (lf 14362894422)) (node (lf 8560118005452542083208) (lf 990910679573102740) (lf 3326251) (lf 8560118005452542083208))) (node (node (lf 11208302727) (lf 103915996881045) (lf 1603340847750348836) (lf 3506535)) (node (lf 117110136283283) (lf 1614019) (lf 131407143362735) (lf 138548935098396)) (node (lf 55528894341157) (lf 1695823) (lf 1153060608667254972) (lf 126458199326806)) (node (lf 3288703013) (lf 136903762043093) (lf 3408193) (lf 3288703013))) (node (node (lf 335881) (lf 8254890043) (lf 131407143526599) (lf 3391859)) (node (lf 12550643867) (lf 954875284410613892) (lf 2056419) (lf 876579)) (node (lf 1368103) (lf 8781650092566125265038) (lf 3416479) (lf 15436071014)) (node (lf 7449485359) (lf 6241869853) (lf 3457353) (lf 7449485359)))) (node (node (node (lf 1204357) (lf 3288703017) (lf 8523604059) (lf 3473751)) (node (lf 97316510998665) (lf 8389107741) (lf 1925347) (lf 3408255)) (node (lf 12819062935) (lf 22012280840) (lf 136904768684216) (lf 11275321384)) (node (lf 92919941079177) (lf 1531270608053633044) (lf 3227943) (lf 92919941079177))) (node (node (lf 13221568645) (lf 837768498751226002) (lf 6913040483) (lf 3539297)) (node (lf 1946329107) (lf 1040447) (lf 1067481769849749676) (lf 10469269532)) (node (lf 319523) (lf 7315497029) (lf 1711436585126035516) (lf 16644595832)) (node (lf 368675) (lf 188022797295698) (lf 3473717) (lf 368675))) (node (node (lf 11208417415) (lf 846776247694688404) (lf 1062977070778040516) (lf 3211631)) (node (lf 117110136283269) (lf 1613893) (lf 202317522370608) (lf 12080021539)) (node (lf 88255274414894044026257412) (lf 7449862223) (lf 1720444884831944766) (lf 138552827412566)) (node (lf 7315365933) (lf 6376104027) (lf 3522881) (lf 7315365933))) (node (node (lf 9887652997286160605188) (lf 12819325107) (lf 1071984270166999206) (lf 3424633)) (node (lf 1286173) (lf 6912860231) (lf 1859763) (lf 16643981347)) (node (lf 3154436103) (lf 6107603027) (lf 3547567) (lf 16913358972)) (node (lf 11879702695) (lf 8389369933) (lf 3195211) (lf 11879702695)))) (node (node (node (lf 1335431) (lf 401425) (lf 69825364451415) (lf 3244381)) (node (lf 7674638247921714299016) (lf 139100906021045) (lf 7315693645) (lf 3539327)) (node (lf 12819030159) (lf 1695949) (lf 8389615675) (lf 125356405981236)) (node (lf 128104984289445) (lf 121510599237829) (lf 3457321) (lf 128104984289445))) (node (node (lf 13221666949) (lf 1387141674136125460) (lf 1876069) (lf 3424613)) (node (lf 3557007381) (lf 12819316910) (lf 7449927759) (lf 13087506460)) (node (lf 1368227) (lf 15906513101) (lf 139105067180221) (lf 125358553464916)) (node (lf 1532077) (lf 122610110881991) (lf 3408183) (lf 1532077))) (node (node (lf 1122313) (lf 20804157478) (lf 1062977070777794724) (lf 3375473)) (node (lf 14429642887) (lf 6778691653) (lf 24696946736) (lf 14227767331)) (node (lf 125906229469349) (lf 14966989007) (lf 3162371) (lf 15772450916)) (node (lf 12684992677) (lf 16846135515) (lf 3293509) (lf 12684992677))) (node (node (lf 112710479126669) (lf 16845856923) (lf 136904835916005) (lf 3539321)) (node (lf 86322065875085) (lf 56630687883271) (lf 3080313) (lf 1032227)) (node (lf 127005338443943) (lf 6107586579) (lf 3277077) (lf 16644030584)) (node (lf 11745419407) (lf 105181121517887267174711324) (lf 3342667) (lf 11745419407)))) (node (node (node (lf 873787397950718084) (lf 434227) (lf 14967038159) (lf 3293535)) (node (lf 10134659219) (lf 139100905971869) (lf 7315497005) (lf 13087408144)) (node (lf 999903581619568790) (lf 1695939) (lf 16980598971) (lf 136351522422836)) (node (lf 128105521225897) (lf 990910679573217476) (lf 3195179) (lf 128105521225897))) (node (node (lf 2617319431) (lf 101716973740181) (lf 1603340847750594596) (lf 3359079)) (node (lf 5704687637) (lf 21475344444) (lf 69826438291535) (lf 126454307012636)) (node (lf 29140078370853) (lf 13758931085) (lf 1153060609606910172) (lf 136353669906516)) (node (lf 1925295) (lf 999917878962176150) (lf 3522871) (lf 1925295))) (node (node (lf 2751537157) (lf 12416614568) (lf 1612349146651181094) (lf 3482023)) (node (lf 18790645768) (lf 11953940565911115702276) (lf 811091) (lf 15301640227)) (node (lf 6641602578041397330052) (lf 16040714439) (lf 3260675) (lf 15435915366)) (node (lf 8707709976289488437388) (lf 9224371956933029675162) (lf 3342663) (lf 8707709976289488437388))) (node (node (lf 113809185431687) (lf 4094124061) (lf 136355080077480) (lf 3391869)) (node (lf 121506572181645) (lf 127007486173319) (lf 3080313) (lf 116559507521576)) (node (lf 1035923583015338118) (lf 14295916691) (lf 3473689) (lf 1035923583015338118)) (node (lf 16040452239) (lf 139103053717709) (lf 3391829) (lf 16040452239))))) (node (node (node (node (lf 155655) (lf 3288719377) (lf 1135028616763637916) (lf 3359063)) (node (lf 88520417992841) (lf 8389107765) (lf 1007723) (lf 3539325)) (node (lf 8117414155484147122316) (lf 22012280900) (lf 140754200363224) (lf 15771959336)) (node (lf 1333091880732508168) (lf 51132995510293) (lf 3309861) (lf 1333091880732508168))) (node (node (lf 4630683653) (lf 12550840499) (lf 2883678) (lf 3473761)) (node (lf 12013756563) (lf 516155) (lf 139104127590605) (lf 15771762704)) (node (lf 10805805200) (lf 1053962173398220994) (lf 1711436586065690716) (lf 15302418532)) (node (lf 8560118009301034123400) (lf 1761367) (lf 3375413) (lf 8560118009301034123400))) (node (node (lf 13355786375) (lf 846777897163571364) (lf 130307766132933) (lf 3539303)) (node (lf 99516339626117) (lf 1630403) (lf 131407344681134) (lf 10470015004)) (node (lf 55528894275589) (lf 6375989319) (lf 69826438225983) (lf 14362173526)) (node (lf 4094042157) (lf 14564376788) (lf 3440961) (lf 4094042157))) (node (node (lf 92918464454791) (lf 12819341499) (lf 131407143526567) (lf 3252619)) (node (lf 14698127515) (lf 1026932878448541828) (lf 2056403) (lf 1925155)) (node (lf 3154452519) (lf 14027440332) (lf 3449251) (lf 16643981419)) (node (lf 4228243495) (lf 6241820749) (lf 3490121) (lf 4228243495)))) (node (node (node (lf 1335429) (lf 401453) (lf 6376054863) (lf 3490135)) (node (lf 114908697043081) (lf 68723570810909) (lf 2056427) (lf 3441023)) (node (lf 14966546583) (lf 22012264456) (lf 2056315) (lf 13087703092)) (node (lf 101716705222823) (lf 1531274456545656852) (lf 3309863) (lf 101716705222823))) (node (node (lf 11074117765) (lf 1482805) (lf 13060772241828668530722) (lf 3309923)) (node (lf 3556941843) (lf 8523341871) (lf 1135037413930401964) (lf 10940022812)) (node (lf 417827) (lf 7315628109) (lf 141304224768237) (lf 16913031292)) (node (lf 483373) (lf 188022327492678) (lf 3506485) (lf 483373))) (node (node (lf 13355901063) (lf 846777897163456660) (lf 1062977070778040484) (lf 3285391)) (node (lf 810733704834072708) (lf 5704884293) (lf 202317522370608) (lf 12080930868)) (node (lf 99517413531813) (lf 7449731087) (lf 1720444884026638398) (lf 14362329174)) (node (lf 11879686309) (lf 8255152219) (lf 3547567) (lf 11879686309))) (node (node (lf 86321394720901) (lf 12819325083) (lf 1044962122311188646) (lf 3449251)) (node (lf 51131384569877) (lf 6912925767) (lf 1728691) (lf 16644333688)) (node (lf 6912598055) (lf 5704933395) (lf 3383707) (lf 1032299)) (node (lf 12819243183) (lf 6241755165) (lf 3244363) (lf 12819243183)))) (node (node (node (lf 1597575) (lf 97318524493969) (lf 69825364418639) (lf 3277149)) (node (lf 7674638256168252850316) (lf 139100906021021) (lf 7315693613) (lf 10939924496)) (node (lf 14966513807) (lf 1679555) (lf 8523833435) (lf 126455917625396)) (node (lf 101716168319113) (lf 121510599237781) (lf 3506473) (lf 101716168319113))) (node (node (lf 13221798021) (lf 1387137825643986964) (lf 55531981545509) (lf 3457381)) (node (lf 5704491029) (lf 4228358193) (lf 7449927727) (lf 116558702215196)) (node (lf 1466531) (lf 14027432077) (lf 141304224653533) (lf 126458065109076)) (node (lf 1925293) (lf 119311441649815) (lf 3424567) (lf 1925293))) (node (node (lf 2751537159) (lf 20804255782) (lf 1892455) (lf 3408241)) (node (lf 117657878806662) (lf 5704818693) (lf 1007715) (lf 14228414548)) (node (lf 125905424130181) (lf 16040730831) (lf 3187075) (lf 136354743648356)) (node (lf 15906218149) (lf 16846151899) (lf 3211591) (lf 15906218149))) (node (node (lf 112711552868493) (lf 9224227824150620029082) (lf 128108608659625) (lf 3187075)) (node (lf 103914386186381) (lf 12027736550504854511622) (lf 3080313) (lf 1335422)) (node (lf 127004935774343) (lf 12470404365078758055954) (lf 3375385) (lf 16912466044)) (node (lf 16040452263) (lf 139103053766869) (lf 3457357) (lf 16040452263)))) (node (node (node (lf 1409359877) (lf 3959857203) (lf 122610177982670) (lf 3318163)) (node (lf 10403094675) (lf 139100905906333) (lf 68726792429645) (lf 116557896908816)) (node (lf 999903581619568782) (lf 1794255) (lf 16846119099) (lf 138550545711156)) (node (lf 6789194545579406164104) (lf 990910679573217428) (lf 3244331) (lf 6789194545579406164104))) (node (node (lf 4764803079) (lf 103916265447589) (lf 13134568224772871192612) (lf 3408231)) (node (lf 83418980840616371454885892) (lf 175926021685296) (lf 69826438291503) (lf 10469859356)) (node (lf 55528357437477) (lf 15906611405) (lf 1153060609606910140) (lf 138552693194836)) (node (lf 1925307) (lf 972895731106496662) (lf 3277117) (lf 1925307))) (node (node (lf 73733) (lf 16644513960) (lf 1612345298024710182) (lf 3506545)) (node (lf 2293768) (lf 125908377247941) (lf 811059) (lf 15302156388)) (node (lf 8412526040113757855906) (lf 13893165199) (lf 3293443) (lf 15772467302)) (node (lf 1433647) (lf 1810525) (lf 3375433) (lf 1433647))) (node (node (lf 11745239183) (lf 8389107771) (lf 1925227) (lf 3416479)) (node (lf 121508719730829) (lf 127008023044231) (lf 141303956185305) (lf 117659019165736)) (node (lf 1384489) (lf 14698602707) (lf 3490073) (lf 1384489)) (node (lf 8781505959783715618958) (lf 121510330736797) (lf 3424597) (lf 8781505959783715618958))))) (node (node (node (node (lf 1161947396767268868) (lf 401455) (lf 1826911) (lf 3408215)) (node (lf 97317584773263) (lf 4094009373) (lf 1941739) (lf 3359103)) (node (lf 8117414157133615890572) (lf 180324605132808) (lf 140754200363192) (lf 136350717116456)) (node (lf 1333091880732491784) (lf 1531274456545771588) (lf 3326245) (lf 1333091880732491784))) (node (node (lf 10000343173) (lf 12148170899) (lf 2883676) (lf 3490145)) (node (lf 7748434236364146507923) (lf 8523341883) (lf 139104127590573) (lf 136349106503696)) (node (lf 1335331) (lf 1679437) (lf 1711436586065690684) (lf 15436636262)) (node (lf 8560118009301034107016) (lf 52232641470535) (lf 3391797) (lf 8560118009301034107016))) (node (node (lf 11208351879) (lf 846777897163571348) (lf 128108474179749) (lf 3309933)) (node (lf 117108525670533) (lf 1728707) (lf 7449976881) (lf 11274616867)) (node (lf 88253503491431971867082756) (lf 7449731143) (lf 1720444884832075870) (lf 15772336214)) (node (lf 7315267629) (lf 16644776150) (lf 3473729) (lf 7315267629))) (node (node (lf 92918464454789) (lf 12685107379) (lf 127008828350631) (lf 3375481)) (node (lf 120407060603027) (lf 1630279) (lf 2056371) (lf 1335403)) (node (lf 2751782919) (lf 1728595) (lf 3482023) (lf 16644923512)) (node (lf 7449468967) (lf 8389369941) (lf 3539273) (lf 7449468967)))) (node (node (node (lf 1597573) (lf 401449) (lf 8523604055) (lf 3539287)) (node (lf 6493974569610265067656) (lf 95509714816837451367415836) (lf 1941613) (lf 3473791)) (node (lf 12819062927) (lf 745551) (lf 8523849851) (lf 116560312827956)) (node (lf 101716168335497) (lf 121510330785989) (lf 3375401) (lf 101716168335497))) (node (node (lf 13221601413) (lf 33538661720085) (lf 15504023779) (lf 3375461)) (node (lf 5704425491) (lf 8523341883) (lf 1957999) (lf 92369446043676)) (node (lf 811043) (lf 12249124504285601103884) (lf 141304224768221) (lf 1597566)) (node (lf 10994736881380318609442) (lf 188022797295686) (lf 3522869) (lf 10994736881380318609442))) (node (node (lf 13356032135) (lf 170428463464486) (lf 1044961022799544484) (lf 3309935)) (node (lf 954862087519248530) (lf 6778626117) (lf 202317522370608) (lf 1597475)) (node (lf 125905692598437) (lf 12322920488879339913230) (lf 2105596) (lf 126459138850916)) (node (lf 12685025453) (lf 6376087635) (lf 3178821) (lf 12685025453))) (node (node (lf 112709673787525) (lf 16845889723) (lf 1071984270166769830) (lf 3473785)) (node (lf 51131384569869) (lf 5839052807) (lf 137454121795762) (lf 16912449571)) (node (lf 6912532487) (lf 6107619411) (lf 3293453) (lf 1925246)) (node (lf 16040468655) (lf 8389369885) (lf 3260747) (lf 16040468655)))) (node (node (node (lf 1335443) (lf 97318390276241) (lf 12913288357382577635406) (lf 3342685)) (node (lf 7674638256168252850312) (lf 103915996946589) (lf 8389501005) (lf 92368640737296)) (node (lf 855771900466610318) (lf 1794253) (lf 8523833403) (lf 12080472116)) (node (lf 128105521160357) (lf 119311307415701) (lf 3522857) (lf 128105521160357))) (node (node (lf 7231862348606289805445) (lf 1387141674136010772) (lf 59930162274341) (lf 3506533)) (node (lf 3556941829) (lf 175926021685296) (lf 8523735119) (lf 117658213859356)) (node (lf 1859747) (lf 14832738501) (lf 141304224653501) (lf 14227955796)) (node (lf 1433763) (lf 118211661586583) (lf 3473719) (lf 1433763))) (node (node (lf 73735) (lf 170428463464486) (lf 61029808136231) (lf 3441009)) (node (lf 18790645768) (lf 6778560517) (lf 1007699) (lf 14362001443)) (node (lf 125906229502117) (lf 14027448463) (lf 3227907) (lf 138553766936676)) (node (lf 15906349229) (lf 14967070875) (lf 3227975) (lf 15906349229))) (node (node (lf 918828891648401540) (lf 1548349) (lf 136904835915945) (lf 3219847)) (node (lf 121506572230797) (lf 127008023109831) (lf 3080313) (lf 98967321215016)) (node (lf 127005338427527) (lf 14430150867) (lf 3408153) (lf 127005338427527)) (node (lf 12819226767) (lf 121510733455517) (lf 3359055) (lf 12819226767)))) (node (node (node (lf 2483101701) (lf 3557187603) (lf 23623090268) (lf 3375457)) (node (lf 12013707411) (lf 851282596235411612) (lf 68726792429613) (lf 117657408552976)) (node (lf 999903581619536014) (lf 1925327) (lf 1135045110511911098) (lf 12080627764)) (node (lf 8560118009301034123428) (lf 972894631594852500) (lf 3260715) (lf 8560118009301034123428))) (node (node (lf 4765048839) (lf 103916265447573) (lf 1603336999258325028) (lf 3424615)) (node (lf 99516339626131) (lf 21475344432) (lf 69826438094895) (lf 15771861020)) (node (lf 55528894308389) (lf 15906480269) (lf 1153060609606779068) (lf 14228111444)) (node (lf 1053944579064430754) (lf 999917878962077846) (lf 3350935) (lf 1053944579064430754))) (node (node (lf 2751537157) (lf 4228358203) (lf 13208364209366475784230) (lf 3539313)) (node (lf 18790645768) (lf 125907840311429) (lf 679987) (lf 15435874339)) (node (lf 8412490009117514285188) (lf 16040845519) (lf 3326211) (lf 136354877866086)) (node (lf 3288719399) (lf 6241869909) (lf 3408201) (lf 3288719399))) (node (node (lf 13892722831) (lf 68723570860085) (lf 893035) (lf 3441021)) (node (lf 6936696433977169445004) (lf 963883583311200390) (lf 141303956185273) (lf 125355600674856)) (node (lf 26940786663461) (lf 14430134419) (lf 3522841) (lf 26940786663461)) (node (lf 1450033) (lf 139103053717661) (lf 3473749) (lf 1450033))))) (node (node (node (node (lf 1106053) (lf 3288703017) (lf 6376087639) (lf 3424599)) (node (lf 114910844559503) (lf 8389107757) (lf 1958123) (lf 3383707)) (node (lf 14966595727) (lf 180324605132808) (lf 140754200232120) (lf 138549740404776)) (node (lf 101716168335525) (lf 1531274456545771540) (lf 3211559) (lf 101716168335525))) (node (node (lf 11074084997) (lf 12550824083) (lf 1859683) (lf 3514795)) (node (lf 1220629) (lf 516143) (lf 139104127393965) (lf 9664708624)) (node (lf 303139) (lf 6241755205) (lf 1711436586065559612) (lf 1597547)) (node (lf 385069) (lf 1540282755446358086) (lf 3424565) (lf 385069))) (node (node (lf 13355835527) (lf 828761849185206420) (lf 130307497435301) (lf 3342701)) (node (lf 117110136348821) (lf 1859779) (lf 24696963180) (lf 11275624488)) (node (lf 88255274378863047984037892) (lf 5302181903) (lf 1720444884832075838) (lf 136353804124246)) (node (lf 7315234853) (lf 16644776148) (lf 3506497) (lf 7315234853))) (node (node (lf 92368171745412) (lf 16845873339) (lf 1071984270166999238) (lf 3408249)) (node (lf 12550627475) (lf 5839118407) (lf 1859795) (lf 1925283)) (node (lf 6912548903) (lf 5839167571) (lf 3514795) (lf 16912449643)) (node (lf 7449600047) (lf 6241820701) (lf 3162443) (lf 7449600047)))) (node (node (node (lf 1204359) (lf 3288670225) (lf 8523604047) (lf 3178845)) (node (lf 7674566190327676371080) (lf 103916399665309) (lf 8389501029) (lf 3506559)) (node (lf 14966841499) (lf 1486246157188972620) (lf 8389615707) (lf 117659824472116)) (node (lf 101716705222821) (lf 117112149942421) (lf 3424553) (lf 101716705222821))) (node (node (lf 11074183301) (lf 1387141674136125476) (lf 8634112179769926238370) (lf 3391845)) (node (lf 1946329093) (lf 8523341871) (lf 8523735143) (lf 98966515908636)) (node (lf 1351843) (lf 14027432133) (lf 141304224768189) (lf 117661971955796)) (node (lf 1433773) (lf 119311441748167) (lf 3359031) (lf 1433773))) (node (node (lf 7305658333200028598407) (lf 20804255794) (lf 1062975421309026468) (lf 3342703)) (node (lf 14429642899) (lf 5167947781) (lf 24696963120) (lf 1597603)) (node (lf 99517145063557) (lf 14027448519) (lf 2105592) (lf 15301697636)) (node (lf 15906250925) (lf 14967087323) (lf 3227973) (lf 15906250925))) (node (node (lf 95118293082253) (lf 12550824091) (lf 1071983720075411622) (lf 3506553)) (node (lf 88521223397525) (lf 56630687948871) (lf 2039929) (lf 16912769148)) (node (lf 88859811084653856798556166) (lf 5839151123) (lf 3457297) (lf 138555109113976)) (node (lf 12819226791) (lf 68725718556749) (lf 3293515) (lf 12819226791)))) (node (node (node (lf 1597587) (lf 1466419) (lf 14967070935) (lf 3211615)) (node (lf 7674638256168252833928) (lf 139100905971885) (lf 8389500973) (lf 98965710602256)) (node (lf 999887088542466190) (lf 1925325) (lf 16980599003) (lf 15772057652)) (node (lf 128104447385737) (lf 121510330671253) (lf 3162411) (lf 128104447385737))) (node (node (lf 1105927) (lf 101716973740197) (lf 1603340847750594628) (lf 3539301)) (node (lf 5704425477) (lf 175926021685296) (lf 8523735087) (lf 125354795368476)) (node (lf 1351717) (lf 15906480325) (lf 141304224522429) (lf 15772319828)) (node (lf 1532079) (lf 999917878962176198) (lf 3506487) (lf 1532079))) (node (node (lf 2751537159) (lf 136901614280873) (lf 1612349146651181126) (lf 3457393)) (node (lf 2293780) (lf 55531042086981) (lf 1007667) (lf 14362632278)) (node (lf 125906229436549) (lf 14966972615) (lf 3252619) (lf 15301853284)) (node (lf 15906218125) (lf 16846119067) (lf 3293511) (lf 15906218125))) (node (node (lf 9731956871) (lf 4094124085) (lf 136904835899561) (lf 3375485)) (node (lf 103914386137229) (lf 118211393151111) (lf 3080313) (lf 13087604776)) (node (lf 783718705347707014) (lf 14698586323) (lf 3424537) (lf 783718705347707014)) (node (lf 16040583343) (lf 139103053766813) (lf 3277139) (lf 16040583343)))) (node (node (node (lf 4630585349) (lf 483379) (lf 23623090268) (lf 3408225)) (node (lf 10403111059) (lf 1135011022429847708) (lf 68726792233005) (lf 125353990062096)) (node (lf 999903581216882830) (lf 1794243) (lf 2072701) (lf 14228676692)) (node (lf 8560081976655523119240) (lf 990909030104334484) (lf 3309867) (lf 8560081976655523119240))) (node (node (lf 10134560903) (lf 101716973625493) (lf 13134568224772871192612) (lf 3457383)) (node (lf 117108525670547) (lf 21475328048) (lf 110621361574202983892762670) (lf 136349911810076)) (node (lf 55528088969221) (lf 8707854109071898083468) (lf 1139548160517701820) (lf 125358687682646)) (node (lf 1417261) (lf 999917328870719638) (lf 3375425) (lf 1417261))) (node (node (lf 139273) (lf 4094124083) (lf 128108608413863) (lf 3359091)) (node (lf 10537361555) (lf 125908377182341) (lf 1666398938913718322) (lf 15436374118)) (node (lf 8412526040113556504708) (lf 16040714383) (lf 3350935) (lf 138553901154406)) (node (lf 4228259887) (lf 8389369947) (lf 3424585) (lf 4228259887))) (node (node (lf 927837190414786694) (lf 4094074925) (lf 909419) (lf 3473789)) (node (lf 8117414157133615939732) (lf 1035941177349128326) (lf 141303956054201) (lf 126455112319016)) (node (lf 1333091880732508196) (lf 14698569875) (lf 3178789) (lf 1333091880732508196)) (node (lf 3288719401) (lf 139103053652125) (lf 3490133) (lf 3288719401))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe9a3bac2eb074d 0x18823bbc2ef0816 0x92a3bcc5770cd6 0xea23bdc0c3029e) (w 0x13541c2477d86ce 0x13542a4477f8a46 0x1e0e33d862e8f03 0x134422087858ca6)) (q (w 0x15ac30183ac8f0f 0x8c23c4c0db0ae6 0x180a3c5c2190172 0x1a1c2d7478d8d0e) (w 0x93c3c8c5730f1f 0x2e43c9c21901ae 0x1e5e33d86788f2b 0x108429187998c3e))) (q (q (w 0x14c02c80048f37 0x1e7e27484688f3b 0x15ca3d0c4af0a8d 0x135c12747a38f1a) (w 0x1a2c2db87a58a92 0x181c30585630ace 0x1ea626e83a88f4f 0xe6c01880bf0031)) (q (w 0x138c1cd47ab8732 0x86412747ad8a72 0x1ec634386848f5f 0x1e9c1d446778cee) (w 0x148c3cb86528f67 0x2c411847b5898e 0x1ee626e82810f6f 0x17023ddc42908ad)))) (q (q (q (w 0x19d42f447bd8cf6 0x1f06343861c8f7f 0x1f1621187c38d0a 0x197e2b5865f09bd) (w 0x18223e3c66b0b4d 0x168a3e4c63f0cb2 0x136421e47cb8f1e 0x1f3e33d85f88f9b)) (q (w 0x1f0430147d18c3e 0x1f4e31386248f83 0x1f5e21187d58b8e 0xad43ecc7bd0b49) (w 0x15842d28232856b 0x17ee33585fa8fb7 0xe9c3eec4d50a89 0x1f8633d861e8fbf))) (q (q (w 0x13a3f1c2a90a91 0x1a1c2df47e582e6 0x1fa63c785be8fcf 0x6f23f5c2bd049a) (w 0xcf429f47ed8296 0x1fc62d7824c8fdf 0x14fa3f9c2190465 0x19423fac3db091a)) (q (w 0x1fe631c87f78d0e 0x1fee1f083eb061d 0x19ba3fec4e50a75 0x1ffe31284f50ace) (w 0x17ba400c61d0845 0x6b4187859f0c36 0x201611282449007 0x30400c48078182))))) (q (q (q (q (w 0xd1c1a587de9013 0x6b42af85a0868f 0x199a2d0c5f10697 0x13d43efc5a50cf6) (w 0xe9a406c7f31017 0xa6429e480f8f02 0x204e28c81bc9023 0xc8a40ac3fd0735)) (q (w 0x169240bc3f507f6 0x1ca400c48198cf6 0x189c2d547298dd6 0x18cc32c85fc9037) (w 0x207e21e8389103b 0x1a12410c7d10849 0x20841c547e78fce 0x209631385fe9047))) (q (q (w 0x1502413c2570a09 0x19ac3344829891a 0x13cc416c5c31057 0x18e2418c2bd105f) (w 0x144c2a446398d0e 0x20d61fb83229067 0x6b241bc4dd0711 0x1fdc342459f8b3e)) (q (w 0x20e62a584cf0fef 0x68a41dc7f70a8d 0x3941ec483d82e6 0x1f9c3d040e586fe) (w 0x21063c083a8907f 0xae2421c5610b61 0x16bc12847e98fd2 0x1f1c33e48458ad6)))) (q (q (q (w 0x205c3d547c78462 0x205e335867c8f57 0x14a2404c0c91011 0x1f641184847891e) (w 0x212e10682be9093 0x94a426c1fd057d 0xaf42df856b0b5e 0x932428c2a9109f)) (q (w 0x1fa412648538552 0x1ef433c48558552 0x170a42bc2b90f7b 0x12aa42cc58f0cd6) (w 0xf5420d485b866e 0x47408a835707ab 0x13b4296839a90bb 0x218626e823090bf))) (q (q (w 0xb0c17e83750f55 0x203a431c04d0262 0x158c2b3868b0c16 0x103412685b30b6e) (w 0x19ac303480f8552 0x219e1d3868b10cb 0x203c26b84dd0fc6 0x19ac2ef480f881a)) (q (w 0x16ca435c62110d3 0x198c2aa45b38cd6 0x21be002859b10db 0x112422681d30955) (w 0x14d41ca824a90e3 0x21ce0a8844b089a 0xe7a14bc2970379 0x91c12584eb0a6e)))))) (q (q (q (q (q (w 0x163e335858e90eb 0xf6c1cf48778caa 0xa5e148829690f3 0xc3c002886d0bd5) (w 0x21ee3cc852690db 0x1fb4123487d884a 0x21fe10c822e8fdb 0x22061378269023d)) (q (w 0x1fc62ed856b0fe1 0xf623f5c2a90fd5 0x6f2441c0e307ee 0xaa415e48858446) (w 0x2226251844a910f 0x89c445c51909d9 0x53400c81bd111b 0x128c224844b05ba))) (q (q (w 0x224626d824c911f 0x472449c2190499 0xa6c0de48958242 0xffc41a48978526) (w 0x129c018833e906b 0x26c19181bd0032 0x41408080e301c2 0x39219fc835112e)) (q (w 0x1ac19180190a2e 0xcfe41a833f00e2 0xbc0ec48998242 0x146404d81bd0032) (w 0x21c29f81050202 0xcfc1b183310666 0x4c40f8807f112e 0x1f0c2a44087906a)))) (q (q (q (w 0x45c13582b08137 0x157c2ae426b823a 0x11340e7885a867f 0x95c0a8844b034a) (w 0xe1416484488abb 0x226e30f84208abf 0x16dc44ec6270c15 0x228611b8258913f)) (q (w 0x201204fc09f01a5 0x1dec00c80d3817a 0x228e30e8420900b 0xe9e1d386030ad6) (w 0x13b2452c2a91125 0x129c0de48a78a2e 0x14f428b85190646 0x22a641a88970a82))) (q (q (w 0x10923f0c7e10b49 0x22b629188ab8f32 0x8c23eac7d50571 0x1f8411848af8506) (w 0x215e42b85268fc3 0x8c43ecc7d90571 0x2e410c82831163 0x1234247844b0e22)) (q (w 0x22ce1f288ab0a46 0x140a43dc87b0841 0x48404a48b58782 0x7a40c58176916f) (w 0x22ee3de85249173 0x22f610c828310a9 0x4c40bb82570e1e 0x8340c148bf82c2))))) (q (q (q (q (w 0xc242f185670b26 0x1bec460c0610b27 0x1d2c45f81711187 0x22fe026816105ca) (w 0xeb4462c89f04a1 0x15a42f248c78432 0x232e20688c69193 0x584466c2e5101d)) (q (w 0x234624b8524919f 0x178a469c8cf117d 0x230438448d58c4e 0x58417288d311af) (w 0x1a9c45b86c291a7 0x36c06b805f0162 0xd3c2d7856b0ae6 0x86417e825106b6))) (q (q (w 0x63446cc80f0e3a 0x22fc46982570316 0x1340b082e50586 0x95c45e870c917f) (w 0x48408c48d382c2 0x15f62b4857c91b7 0x1840b082e50b25 0x234c46ec6f90b27)) (q (w 0x117c45f88b50e7a 0x234e0308308917f 0x22fe22f88bf0a09 0x1aba46fc2d10709) (w 0xaa445948e18166 0x1c742868505030e 0x19f2459c46508be 0x13541c345fb8bf6)))) (q (q (q (w 0x159c33e85ff0a4e 0x1e2c2d385ab0ac6 0x169e05c83e50506 0x17fe22f88271166) (w 0x22ce2ab85550009 0x1cfa471c57501b9 0x2396246848f0892 0x292473c48f0a45)) (q (w 0x13b400c851d07ae 0x6dc11b823f02ae 0x4c40bb82590372 0x1bf21ebc5050a3e) (w 0x18406e48e99182 0x238e03088e291d7 0x22b2476c16111d1 0x1c24456c50d091e))) (q (q (w 0x1364247843691df 0x15842fc862f070a 0x18418385dd11e3 0xf9447682d111de) (w 0x112c42d844c91db 0x5dc1eb81af0372 0x147c02681310586 0x140c1e183af0766)) (q (w 0x17fc476838108ca 0xf5e172845f117e 0x11342ffc2d10e21 0x177c181485b8592) (w 0x109431088bf8ac6 0x16562b4859491db 0x1fc2477c5690b71 0x89400c47f18552))))))) (q (q (q (q (q (q (w 0x23d6122877b11e7 0x153247bc1710379 0x23ee1eb88f98a3e 0x16b247ec0b90fe5) (w 0x21bc0d645ad8ad2 0x23fe435842490df 0x6b2480c4dd04a1 0x134c21b49038b36)) (q (w 0x17ae2f5830e920b 0xa3e14a828f0379 0x23d612b829591ea 0x92c122814f11e5) (w 0x1ef63de852891e7 0x122c27282670fd9 0x195e32c86568fdb 0x109426889078c46))) (q (q (w 0x242e16888ec9213 0xb44181490d8dfa 0xb944858756921f 0x244e07183d89223) (w 0x18438d82570e0d 0x15e406b80db0172 0x1c6a48ac5e10aca 0x35c05380b9052a)) (q (w 0x1b0448a870702e2 0x13409882c30ed2 0x243c2f085650af2 0xa5617281611182) (w 0x2e438e825711e5 0x225c06b8915814e 0x1db4361870902e2 0x15942bc88c1052a)))) (q (q (q (w 0xb94161890f0bc2 0x1d5c02681610262 0x223214ac91107ce 0x53400c81bd06fa) (w 0xf9c411488d82a6 0x9bc08186c31223 0xdec018802d09da 0x24540de832305c2)) (q (w 0x14ac25284a30592 0x112c22685350a66 0x23043848171111a 0x4c417282c30eda) (w 0x119422f804d02c2 0xe0414a877305ea 0x2e416489108207 0x22a438e844d0d86))) (q (q (w 0x4c40b88827030e 0x230248ac76d0a0a 0x19ec2ba491785ca 0x164c38449198b4a) (w 0xa543b98103122a 0xbd4232845f0586 0x8ec0e881588207 0xcc17083350a82)) (q (w 0x61c45042958892 0x24563c185dc9143 0x128c14a491b8882 0x1a541088786852b) (w 0x9c16880911182 0x57447481f103d2 0x129c19e8331037a 0x4dc0b08131091a))))) (q (q (q (q (w 0x23a2253c5190916 0x1e1e17283db1216 0x8ee11d81d102b5 0xa5425387870a82) (w 0x13b428b848b0646 0x4c417282c31142 0x14140c3838102c2 0x119422f8503075e)) (q (w 0x20dc119429585ea 0x25a253c5a50bf2 0x19c048491d8242 0x19e019832f0672) (w 0x2341f381210d59 0x23a4013802b1216 0x1a54033844902ba 0x7a448b88510422))) (q (q (w 0xc8c0bb81af03e2 0xb0c276848b0a2e 0x119422f804d0262 0x228447d810305ea) (w 0xae1728161030e 0x112411d87870a7d 0x138c1be80190066 0x13409882c30056)) (q (w 0x5840c3846508be 0xb4448d890e8057 0x15a432e423b91d2 0x8ea2b4c5c909a2) (w 0x13b41bd83230946 0xac242848d0a56 0xb9416181871142 0x4dc17a846502c2)))) (q (q (q (w 0x37c091402b852a 0x19e01980670032 0x5740ad802f0489 0x47408f80670892) (w 0x14ac29785170646 0x1ab2033c70309da 0x8441f38695112a 0x16fc30e82bd084a)) (q (w 0x85c12685af0ad6 0x7bc0f482a900ce 0x4c40bb81af03e2 0x58417288c102c2) (w 0x14241d983af0762 0x23ec08182950056 0x13422f846505ea 0x74412240678586))) (q (q (w 0x89444581bc8247 0x210c253415b8296 0x214a11dc0b91126 0x16bc317843d09b6) (w 0x176c2ee856b0ac2 0xaa411d4295921e 0x214a11dc2950e22 0x17fc10c88fd0f96)) (q (w 0x112211dc1610476 0x223418b848505c2 0x56c24584ec852b 0x6414a823b044a) (w 0x13409882e50586 0x4dc1c0846508be 0x54c11d429582e2 0xebc0338295029e)))))) (q (q (q (q (q (w 0xb9409b802b0a12 0xae47d810308be 0x13b2033c0b90465 0xa56121823b8a5e) (w 0x584253c27510a9 0x1e1e0b087ea8c5f 0x23cc0fe80250349 0x4c4161862f0f0e)) (q (w 0x85c1128019009a 0x13409882c3052a 0x21e043826a804b 0x15e4317c6590bc1) (w 0x21e09080868f0f 0x20e04280830349 0xf9c164844d0d6d 0x18844878425060a))) (q (q (w 0x15942f085770ac6 0x2e447040858af2 0x159404280dc8acb 0x9bc1348118810b) (w 0x8540de851909da 0x20c0428051034a 0xb0c026807f010e 0x13b203fc2e50262)) (q (w 0x8a2041c5191102 0x8643f840858146 0x28e34f8697121e 0x28c10a807303b1) (w 0x14bc28b844b0646 0x47c04284ed0a56 0x1fc04182b1037a 0x4c401282c302c2)))) (q (q (q (w 0x9bc0de407385ca 0x14ac25283d909da 0x223c22583230a66 0x11940b8807280ff) (w 0x236c35e407388be 0x86442a8281010a 0x1c5c35182b109da 0x58403981bb0916)) (q (w 0x117c2328171004a 0x8643f540738262 0x177c48740838e2e 0x8642e187110ac6) (w 0x28e15487eb057a 0x28a08cc78701b9 0x1cc108808300fe 0xec41d983af004a))) (q (q (w 0x4c417282c30a12 0xbd4232804d02c2 0x243a012c45f02e2 0x94c38885b91192) (w 0x1fa039c2a90f2a 0xb0c039844b090a 0xaa43ca407385ca 0xd404380cc80ff)) (q (w 0x13409880190702 0x1aba01ac7170586 0x1c44090890b07ce 0xd419782dd012e) (w 0x4c400c82e500da 0x28a01ac2c3009a 0xd434b82111112 0xb9403f87170646))))) (q (q (q (q (w 0xdec1da82c302c2 0x584098807306fa 0xbd4232845f009a 0x135c3f1403582e2) (w 0x15ac2d7868510a6 0x1ce211861d00db 0x95c01a840502c2 0xac012818b031a)) (q (w 0x1aba012c8fb0206 0x159403f885b1222 0x14ec10c84a6806b 0x22a4242848b0e2e) (w 0x5c40128827006a 0x117c0b081310586 0x23ec08182f508ca 0x85c3f540258056))) (q (q (w 0x3bc34a82490422 0xd608e811f0242 0x1a54090806b0209 0x214400c82110186) (w 0x1bd414c8035019e 0xb9416188c100fe 0xe2a01ac2c3106a 0x187c16485610bf2)) (q (w 0x2cc4868425089a 0x20e46086ad07ce 0x9ca051c5c30579 0x101401a40cd81c2) (w 0x5dc0f881ef00e6 0xb9446080830e06 0x117c02681610262 0x23ec08182f508ca)))) (q (q (q (w 0x1a52012c0250056 0xc22015c06100be 0x109201ac0610232 0x3be06e80838ef2) (w 0x7c62ab85550f39 0x1522139c4a50895 0x1e4406d42dd89ae 0x1f3c2ba43b584a6)) (q (w 0x15261f18384894f 0x15462a985510009 0x1c6a2dcc2571009 0x141438382570f2a) (w 0xb942a688c10552 0x94081845f02c2 0x15cc06d402591f6 0x40e1d586030ad6))) (q (q (w 0x1c1a2f0c5c1057d 0xa3c0b882bf041a 0x2cc12286c104ea 0x1da409880d7014e) (w 0x95c03087068d47 0x16dc12882170d46 0x15ac2b385730b7e 0xb941d586030c16)) (q (w 0x1422305c36702c2 0x182c08146a38786 0x943a4836705ca 0x182e32c85908207) (w 0x1e8c1d547918af2 0x20161b380d70fe3 0x1c6c41ac0b905ca 0x40e01287490206)))))))) (q (q (q (q (q (q (q (w 0x864421c8c50755 0x216e2d6806690a3 0x22062b5861d0849 0xf941d586038c06) (w 0x35a445c2e506ce 0x223e1c3888d894e 0x2256093812b00cd 0x2392450c2570d45)) (q (w 0x19e41c585230592 0x35c2ba85610bf2 0x14343a548c587ca 0x222c232845f118a) (w 0x5da462c0250206 0x157a464c13111ea 0x149c39f848d09aa 0x19e42fc88470a52))) (q (q (w 0x1e7404180da8abf 0x6b42cd85570aaa 0xf942af828704f6 0x36a2afc7430daa) (w 0x166c2ab85550f3a 0x212c143827b035a 0x157c2b085750b82 0x23240ed81710df6)) (q (w 0x29c05680b30d6a 0x1d142d3870f118a 0xb0c44586d50e86 0x94232845f009a) (w 0x27c07f41038206 0x15563358576813f 0x157e06b85578b86 0x1fc3a54577857a)))) (q (q (q (w 0x203c38e459b906a 0x17e60b082e50e1e 0x1b0a3cec0a701ad 0x14406d4835901e) (w 0x16e446688d6908f 0xb9416188350532 0x17e402681610262 0x20d601281030b36)) (q (w 0xb9441a80b31009 0x2cc1f3888e906b 0x222c26e88529117 0x9441a874b02c2) (w 0x22061f388810b5e 0x1ad414c85b91185 0x166c2fc88351102 0x58409882e50586))) (q (q (w 0x960128103009a 0xbf2081c1311171 0xbd4461459b8586 0x230437c45f985ca) (w 0x17e42cd88b5106b 0x94026816105ca 0x233c46b45f988be 0x17e62fc816105ca)) (q (w 0x2464119488182e2 0x16c06e488b81ba 0xb0c46c48b9816a 0x62c0c683a305ca) (w 0x1340b085f904ae 0x1aca2fcc45f0a0a 0x22a439e88550502 0xf0c38682f50432))))) (q (q (q (q (w 0x58409882c30e6e 0x95c01285031102 0x1ad2440c45f0a0a 0x844140869d116e) (w 0x8643a587eb10aa 0x166c387835b069e 0x1340b088810782 0x62c12b85030bf2)) (q (w 0x220622f8505031a 0x220446e83c11185 0x940b082e50bf2 0x9422fcc45f0a06) (w 0xc941b148818432 0x102430783f11132 0x1cc2128553080a 0x6b434d861d0b2e))) (q (q (w 0x844102856b0d66 0x16bc13f828104ee 0x93442a87eb05ea 0xaa410c81710e5e) (w 0xb941618259101e 0x147c02681610262 0x1cf439b87350da2 0x20d22a9c0250e1a)) (q (w 0x584172855304ae 0x9e42d04553804a 0x9d42dc86b30ff6 0xae4212820b040a) (w 0x1b442df861d057a 0x53c00c45a18e6a 0x214c10b829502b6 0x103c2d0856b0b5e)))) (q (q (q (w 0x230437c807302e2 0x203c154872f075e 0x58409882e50586 0x1cf439b8465009a) (w 0x154c28480250bf2 0x5c4043415b88be 0x84435986f90d36 0xec41d98281041a)) (q (w 0x1cbc42a87eb05ea 0x56c386880f0432 0x1cdc39e85530a12 0x1340b082e50586) (w 0x252043c02508be 0x1a742b98121108e 0x7f4108856b0d6a 0x21543f585af0502))) (q (q (w 0xd3c15482191126 0xb0c17e870f06b6 0x56e206804d02c2 0xa5611481bb0645) (w 0xe6c19a80a107e6 0x13b22a9c39d10be 0x14b41fc83f3052a 0x26400c80310732)) (q (w 0xf041ba83b90aa6 0x13409882c305ea 0x10140ad829588ca 0x154e407874482b7) (w 0x21c0b0815b00e5 0x1f84211415b8bf2 0x168605882810432 0xbd41e088630d86)))))) (q (q (q (q (q (w 0x58417288c70e96 0x27c135460f8eda 0x1a9c0b88121112e 0x230402f835b0e12) (w 0x29c36183fd05fa 0x168c06b80db0f72 0x9442d7856b0ae6 0x101414a874b10a2)) (q (w 0xb9416182190c1e 0x21c02681610262 0x17e40ad876d0e3a 0x95c14b88f2813f) (w 0x235c0adc13102e2 0x20240b082e50eda 0xa561618131009a 0xe6c19a83f30645))) (q (q (w 0xbf41e08375073a 0x1034039456b8586 0x1c0c2b582f51186 0x134404816105ca) (w 0x154a039c2c30262 0x95c0ad85090782 0x202414a859300e6 0xb941618087013e)) (q (w 0x117c02681610262 0xe7c014801880e7 0x91c0d284eb044a 0x2024479814b039a) (w 0x53c1bc8018810f 0x2214404824709da 0xc744648403010e 0xf0417e83110636)))) (q (q (q (w 0x95c47985090fda 0x2024232845f02e2 0x21e1618131009a 0x1f8a04fc13102ed) (w 0xeb430385630d16 0xb94384850d081a 0x14241e086fb0e0e 0x56e039808708be)) (q (w 0x1c220bbc9010755 0xa5617286fb101e 0x13b410b88550e11 0xcd4144832307a2) (w 0x1eac1cd839d0d5a 0x4c416182f506ea 0x1c0c232804d02c2 0xf5c0ad84ff052a))) (q (q (w 0x13440481610e0e 0x1cc04382c30262 0x56e16f844c810f 0x21a14ac06101b5) (w 0x155c06d40878b26 0x100e030831b857e 0x119628682a910ad 0x154e2b386250849)) (q (w 0x119439e45638b8e 0x21c39d83ed0512 0x16e2232c073004a 0x20d40988171051e) (w 0xb9416184650d66 0x21c39b804d02c2 0xa0c2924087804a 0x159e05a80dc88cb))))) (q (q (q (q (w 0x1cf22b5c13d0301 0x58439d870d117a 0x960438073004a 0x3fa2c9c8cb0e91) (w 0x1cc2a645af81be 0x17e6108831a8b73 0x19e411884d70a4d 0x8c22b0c5610b4a)) (q (w 0x181e06b857b1036 0x108a307c2810162 0x36a33cc3ad0f82 0xf6c21247878f0e) (w 0x1f8609086a68f57 0x1c223f6c57501ad 0x1dca3fdc6fb081a 0xf5c38d81610b26))) (q (q (w 0x1cc17282f50b72 0x22d417e4073810e 0x9403985b90586 0xd8a012c04d08be) (w 0x1ce04a808d0666 0x8ba043c0e301fd 0x9bc27642fd8fb2 0x1efc30b427184e2)) (q (w 0xafa199c415061e 0x109431286270b8e 0x95444f83aa87af 0x117e28687e284ab) (w 0x1f1c2924593881a 0x19642bc80dc8b73 0x112a2c8c1830b22 0x157c15f4617866e)))) (q (q (q (w 0x169433d87ec8c4b 0x1efe343862c8b4b 0x16423ecc3c10a11 0xbd41e1459180c2) (w 0x202603081828fdb 0x252407c83b0991 0x12bc2a2481b80f6 0x1a163df8684906b)) (q (w 0x11aa3dfc66b0d15 0xe2241dc471085a 0x1902423c2d10f9a 0x130a2f1c5e30c4e) (w 0x19ac32a485186b2 0x217e3c284c890af 0x10da318c66b0c61 0x1efc31e481d903a))) (q (q (w 0x18fe32c863e8f7f 0x11ba431c48f0a49 0x1964319488585ca 0x226623885088c67) (w 0x13442efc8570bbd 0x205c33448578616 0x1992334c4f10a4e 0xd9c27883a90f1a)) (q (w 0x22a6164843c902f 0x11aa45bc4af0e65 0x13a412148bd8086 0x230e164830a9183) (w 0x12462c4e9048d 0x83c353433f867e 0xa7e0db829e841f 0x91a463c42908b1))))))) (q (q (q (q (q (q (w 0x172c2e441238246 0x152a15dc2bb0b93 0x19ac31e45cb8f7e 0x19ae41682bc8c7b) (w 0x8a2464c4e1089d 0x122c28e42298266 0xbfe16182fe8a3b 0xb82217c2c7085d)) (q (w 0xb0417142e18582 0x5e6098817885c7 0x12a2261c4870985 0x121425544a9890a) (w 0x576097815c8957 0x57a0acc12f02b1 0x9bc042415f825e 0x9be2438850810b))) (q (q (w 0x5ba250c47d0941 0x49c0a2416f8252 0x12fe23f84be828b 0x51a215c4810855) (w 0x49c0a44147824e 0xd1e20983468293 0x122adc55b0009 0x165c0d640058ab2)) (q (w 0x165e2cc81ac8ab3 0xc3a0d6c59d0359 0x17a418745998bce 0x179e2f6830e8b3b) (w 0xc3a2f4c5ef061d 0x17cc196430f8be2 0xd362fa834c865b 0x10aa1b9c5f706e5)))) (q (q (q (w 0x198426f442b8c56 0xd36343834c89bf 0x15ba26fc67b09bd 0x1964196456f8cb2) (w 0x15ee313857a865b 0x16622acc6730ab1 0x19d42cb45998ce6 0x167633a859c8b2f)) (q (w 0x16222c0c6630b01 0x198c2e745898cc6 0x175633185d48b9f 0x6b2002c64b0009) (w 0x192c2f341ad8c96 0x15b630d856c8bcf 0x175a2e8c61b0ba1 0x186c30c45d78c36))) (q (q (w 0x156e30d855a8bdb 0x16122f4c61b0bd1 0xc6400c45858b7a 0xb1616280188633) (w 0x62160c2c10031 0x1c9c00c45bd8d9a 0xb0e16180188bdf 0x62163c2c70031)) (q (w 0xc7c00c43138626 0x17c637b8018863f 0x622f9c7230031 0x1cac00c45f58e3e) (w 0x186639680188bef 0x6230dc7210031 0x1c2c00c46278e4a 0x192e34c80188c57))))) (q (q (q (q (w 0xc8a00cc6b10031 0x1b3c1914017802e 0x3600683228cb3 0x1962009c0130645) (w 0x4d421743238dce 0x2160998084885f 0x17ba2dec1250b79 0x4d416345ef8dca)) (q (w 0x10ae096842a858f 0x17ca2f8c6c70be1 0x1b4c2fa45f38db6 0x17de37785f68beb) (w 0x186a30cc6f30c31 0x1b7c313461b8dae 0x18ae365862a8c4f 0x62325c6930c95))) (q (q (w 0x11dc2ae40198d56 0x196641782be8abb 0x87610e821b10dd 0x3400980170e51) (w 0x23bc12746618eca 0x75429e46638d22 0x1f7c11846738952 0xae233ac21909e6)) (q (w 0x134233dc4f5105a 0xbac3894687891e 0xdbc17688b28d27 0x1c4a34cc3a9075a) (w 0xb443ab46ab895e 0x19ce33985388d63 0x1f8a366c2c9073d 0xb9446946cf8a2a)))) (q (q (q (w 0x7ac0fa808c8da7 0x1b7e32b84d083eb 0x148a373c569057d 0x1e0c3cb843909a6) (w 0xdac1b4886c8ddf 0x1c2e059838a8def 0x208a38fc3e50849 0x14a2390c3e70166)) (q (w 0x23fc18547239156 0x1c9e24889088e4b 0x136412581370879 0x1cae1c58385014e) (w 0x1caa396c1d30951 0x8c2395c7cf0f06 0x1f8e40c87cf106e 0x150429e81cf1025))) (q (q (w 0x20b61e085069027 0x20be15e82a90e79 0x13e433885c9041a 0x102441948378e72) (w 0x2146272853e9067 0x1342436c491098d 0x108a437c4250fea 0x96a455c4cf0a86)) (q (w 0x11fc264425b82f6 0x49c0bf48cb88fa 0xdec44148cd8252 0x292441c517082e) (w 0x894467c37d019e 0x36a46bc0bd01be 0x197445548d98afa 0x191425048db8c52)))))) (q (q (q (q (q (w 0x2b406b46458bd2 0x164029833e91bb 0x239646e80db11c3 0x108c1f1840f061d) (w 0x23ce47288e9884a 0x102441987c30841 0x12d418748f587ba 0x195c26884cf0922)) (q (w 0x23ce47288f30c46 0x58c1a5821f049d 0x23ee0c281830276 0x23ea47fc221049d) (w 0xe12470c8ff11c2 0x102421048fb87ba 0x20a2485c3dd1203 0x20a621284d107b6))) (q (q (w 0x1f3c3d88781070d 0x1e06210861f0c3a 0x20a2486c4dd049d 0x19bc3e9866d0cae) (w 0x2362414c54f09f2 0x246e32e891780c2 0x23d42e1855511e5 0x1ba43b882a9057a)) (q (w 0x16ea479c7530ec6 0x1c9a0d6c28d035a 0x20a4479428d87c6 0x142b845bb906e) (w 0x1c9e1f089008ae3 0x92441bc03305c5 0x15041cf84e5066e 0xdd41fe80c70a7a)))) (q (q (q (w 0x240605480d691e7 0x7c646c81f11205 0xcdc41b491f854e 0x23bc2ca88e0906f) (w 0x1b4c23c846691c3 0xc3c27088e10bca 0x5ec393886f1156 0x134424887630dd2)) (q (w 0x1d7425a84ad0ea6 0x7c2369c4cf095e 0x238418741f1855a 0x1ec448081f11066) (w 0x1b4c314861d0afa 0x124c24884b7096a 0x1d8c37484d1099e 0x23ca0f8c91b0ea6))) (q (q (w 0x1dc40f886bf0a9e 0xff4063839a83e3 0x1b4e064839a855b 0x21be20c84170cc1) (w 0x7c43a348ab8772 0x156a0f8c5bb1052 0x12bc22b45bb8152 0x10d426848298852)) (q (w 0x18421ac30b030a 0x7c413a865891c3 0x195c470875291e7 0x170c2e2858f10d2) (w 0x7c413a88f3057e 0x23ce26b824c83e3 0x240603082d10615 0x1db400680130c31))))) (q (q (q (q (w 0x248624684c69237 0x248e03b806f0119 0x131a492c4390ead 0x1b62493c47d08fe) (w 0x24a6093812d0872 0x21e2495c349098d 0x37421282c9014e 0x15ca496c0610616)) (q (w 0x1ec43d2492f8f62 0x18a430e88ef0f4b 0x7c610681f09263 0x108a499c50d10c5) (w 0x232c18784cf0692 0x24d41ee8424926b 0x15f43aa828d11ca 0x1654466866f0fa6))) (q (q (w 0x13e433686570ce2 0xa1c46e891e851b 0xa3415f82bd04f6 0x1654466857d0b92) (w 0x19b432b88cb0ce2 0x1a1c398428d89f2 0x195c106828d0e76 0xa360f884f90cda)) (q (w 0xe7c19c802d05c5 0x148a343c0c7020a 0x235447048dd8906 0x195c33885950cde) (w 0x149a472c4f90cda 0xdd4496491f8a22 0x2354338857d051a 0xa3627c866f0fa6)))) (q (q (q (w 0x1cfc472c20d11c9 0x344394428d851a 0x123c484492d819e 0x7c4146876f0ea6) (w 0x18442b4935841a 0xdd4063839f0592 0xf941f687390d7e 0x123c106893507b6)) (q (w 0xa343a987470ede 0x7842a341f183e2 0x11fc2a3428d83be 0x29c06e48578906) (w 0x774479828c926b 0x120421c48f383be 0x77c0ee8252926f 0x237623e88dc9273))) (q (q (w 0x24ee09481270301 0x247a49ec1c30a51 0x18449d491f84f6 0x25064828522927f) (w 0x231a05dc5710175 0x3722b8c1e103ba 0x251602c8943816e 0x10e44a3c6330cd9)) (q (w 0x115a4a4c42909ee 0x19c24a5c3430692 0x13dc06d894d8afa 0x25462148436929f) (w 0x184c05680a907e1 0x254e2f585e71166 0x255612484e50a79 0x10da4abc3c90665))))))))) (q (q (q (q (q (q (q (q (w 0x253427c49598656 0x256e1ba839e929b 0x245e27c89170ce1 0xae249bc47d126d) (w 0x2414292495d854a 0x257e01982c0920b 0x17ca029c05301b5 0x258600680170026)) (q (w 0x61249ec1c51279 0x35a09fc13f00b2 0x1e440c249638af6 0x31c1cf496581ba) (w 0x4bc4af496786ea 0xb9420283bc92bf 0x11f4240843692d3 0x25b628a854692d7))) (q (q (w 0x17aa4b7c0d10be5 0x36a2eac2f30baa 0x9ec4ae49718ef2 0x7fc103859e92bb) (w 0x34009861a92e7 0xc2a4bac745002e 0x2572435c42310d6 0x21640c149778b92)) (q (w 0x23bc1294859857a 0x25ee2e482b892f3 0xb242be893512b5 0x24d6211886b0c52) (w 0xae24bec3690709 0x3724bfc5550b86 0x1ec42a545578aae 0xffc1fb86609303)))) (q (q (q (w 0x260e28c853e87ef 0x16fc3d2c78f0f49 0x18bc1854985857a 0xb5418349878af2) (w 0x1cae395861e9313 0xe6c1ce833505c5 0x263600480c11317 0xe124c7c2c9060d)) (q (w 0x3417147cd8f9a 0x26461cd839d066a 0xae24c9c8ef0c85 0x10242f448bb9176) (w 0x10242f54995881e 0x2cc3c04997881e 0xf2420a478187ce 0xda61b488fa882b))) (q (q (w 0x23ee3b680171235 0x246e1ba83c10735 0x36c2bc862f11a5 0xdd41e083b705ca) (w 0x1e463c880da9333 0x195c470499b8306 0x170c2e2858f10d2 0x834398882f11c3)) (q (w 0x24063c38900905f 0x37418583830849 0x171c2aa88690fa6 0xaa43ab499d8b86) (w 0x20bc480899d057a 0x1840f88999041a 0x20be4b8842283e3 0x7c603081f1080a))))) (q (q (q (q (w 0x1082480c34f06c5 0x4bc121499987da 0x1de4211499d8266 0x139c235499f81ba) (w 0xf9447849a1877e 0x16fc3c7824e91e3 0x269628785229347 0x125c3dec7bd057d)) (q (w 0x10641db49a7850e 0x26ae31484249353 0x27a3d2c2a90f49 0x26b6235846703e6) (w 0x108a051c5550145 0xedc20289319262 0x10be244842e935f 0x26124d8c5bf0579))) (q (q (w 0x1f441c349858552 0x1ec42a347d18842 0x143441f82bc9367 0x26d61be82c4907f) (w 0x26de21087c30a89 0x19724dcc0710209 0x238444348d991b2 0x7c439f874b041a)) (q (w 0x238603b808c83e3 0x130a4ddc167097d 0x176417949bd86a6 0x270602f830a937f) (w 0x270e18183430845 0x10924e2c05501b5 0x1ac31347ff8ffe 0x235c04a809700ee)))) (q (q (q (w 0x15c415e49c78242 0xb3424d84368ae3 0x272e17283b69393 0xbca4e6c33705c5) (w 0x108a4e7c30300aa 0x273c18549d19296 0xa9c0b5824c939f 0x156c0b6825093a7)) (q (w 0x33c2f949d58b3e 0x71e0e3814493af 0x11a24ecc4d50cd1 0x19ba4edc467004a) (w 0xaa415c49dd8fa6 0x12bc28687b493bf 0x123c286880e8f6b 0x110e2218672901f))) (q (q (w 0x2412339c2eb0dfd 0xb441834905891e 0x22f602088bc93c3 0x1f0621087c10751) (w 0x108a4f1c48d086d 0x21ea4eec4f113ba 0x12c42f449e589aa 0xee41ab82fe93cf)) (q (w 0x27ae1be83bb13d3 0x27b625882e908ad 0x10924f7c4af0a95 0x27ce26789f1920e) (w 0x48e123812302b9 0x27d6238842d0891 0xdd41dd49f7891a 0x20b429b891a93f3)))))) (q (q (q (q (q (w 0x32406085f093f7 0x1c2e168870a93fb 0x276a04dc09b0841 0x14124ffc471085a) (w 0x1a642f54a0188e2 0xb9c1a3834c9407 0xd1e3d8878d096a 0x116a1a6c7c908ad)) (q (w 0x1fdc26347c98f92 0x281e3df8546940b 0x10e2504c81d0711 0xdb43e04a0b8852) (w 0x283e1ef8407141b 0x28461f484950e45 0xa1c49ec93d057d 0x4a4095824c9427))) (q (q (w 0x285e3c78664942b 0x286e1278a1989ea 0x8c250ec42d09d9 0xc41cd4a1f8432) (w 0x8944af4a218732 0x257e1cf824b048a 0x288e05983e70715 0x289620682a90f4d)) (q (w 0x922513c4ad13fd 0x9fc15f4a2982a2 0x251c21e4a2b8416 0x111c1cf494789ee) (w 0x28be1fe853e945b 0xeea518c78d0755 0xee2519c3b906ae 0x1a1421b4a358782)))) (q (q (q (w 0xe6c19a839c8d0b 0x16a4319843c946f 0x268e4d182b89473 0x140a51dc2a90a8d) (w 0x172415e4a3d88e2 0x170c2c78808947f 0x12c1dc4a41857a 0xbdc1de404b876e)) (q (w 0xf040254a4381a2 0x3441df4a4586ea 0x292602483ba948f 0x1e1621b8785098d) (w 0x292e10c82a9049d 0x214a526c05f01b5 0x29463218a4f91de 0x286a529c2a90a95))) (q (q (w 0x138c29e4a1b89ae 0x295e271804a94ab 0xe6a52cc21909bd 0x75c2554a5b86f2) (w 0x297e216844c94bb 0x23423dbc28b0f6d 0x84426748d1850e 0x298e0ea84aa94c3)) (q (w 0x170a532c4750a11 0x8342674a6790d2 0x29ae141852894d3 0x8ba536c6570999) (w 0xc41254a6f8506 0x112c44482e10a6a 0x95c0a887d9089a 0x29ce3e2854a94e3))))) (q (q (q (q (w 0x108a253c4a701b1 0xbfc1db4a75880a 0x29e61ca844c94ef 0x35a53dc2830571) (w 0x1ea41284a7d8172 0xee417d89b494ff 0x1dc3f249b5877a 0x7b426147e585f6)) (q (w 0xcac1e4830e9503 0x2a1601981589507 0x260a543c3270605 0x93a4c1c1bd112e) (w 0x2a263c6878f0f52 0x2a2e04e82390451 0x210210ec21d0461 0x10f2420c2a9081a))) (q (q (w 0x4ac5374a8d85a2 0x253406b4a6f824e 0x2a3e2ca893e929b 0x24ea4bfc97f01ad) (w 0x116a49dc0610f22 0x2a46096812905d6 0x1162549c48f0871 0x2a3c3384a95895e)) (q (w 0x49c5464a9789e6 0x13e43744a8d825a 0x2a4631c8a909533 0xea2454c8a9073d) (w 0x286442947dd8fba 0x91a50cc12b0252 0x285c1284a9b89d6 0x4ac0948a1789ee)))) (q (q (q (w 0x4c00b85bc953b 0x4a412845bd801a 0x24ec3624a9f8256 0x2a7654e86e89277) (w 0xefa3f2c0630fc9 0x2222230c4ed08c2 0x24fc3624aa182ae 0x199427c86e904ae)) (q (w 0x214c2da878f0c16 0x2a8e378812b0252 0x214c2da863f1529 0x2a56096812b0252) (w 0x2a9615485b51429 0x2a3421283e30c89 0x1b1423a87d90da2 0x1b5426784c7041a))) (q (q (w 0x152c419840d081e 0x16dc47787d30d22 0x2a94319865710a6 0x1b840d4812b0252) (w 0x26c20d4c2a90a3e 0x4a442986e18f1e 0x24a426282a90256 0x6a60d484ad13fe)) (q (w 0x6a431b88ef1429 0x286437441a98552 0x2a8c54a86dd0352 0x7b43cf41a98de2) (w 0x172e2e584588f3f 0x8344668877099d 0x233612b893a90ef 0x141a494c33705c1))))))) (q (q (q (q (q (q (w 0x23360d488cd0a9a 0x23341e0871f0da1 0x16dc3e981a90dda 0x4a409586f110a6) (w 0x24ee1068808919b 0x123c21c8a8f0c6d 0x6a4376812d024e 0x23bc54f49b18db2)) (q (w 0x4b424784390c6e 0x28560d486ed024e 0x29c02888c50ab9 0x16dc2bd80d701b6) (w 0x95c0d486e3153e 0x6a650a86d902a2 0x21de0d488770d89 0x1b1449f8a910b19))) (q (q (w 0x163646686d50352 0x163436e89ff1361 0x6a43628877095a 0xd642cd41a9953a) (w 0x2064537458d88d2 0x2a7a43bc1a90d92 0x2a7a466c8770b62 0x202c44a47cb8f96)) (q (w 0x13d43ef8232927f 0xcf40eb84a88fbf 0x26c61f1842483af 0x1b24093812b0fbd) (w 0x225436447df8352 0x210437848958352 0x16dc477889d0d22 0x1f6c2d84a15953e)))) (q (q (q (w 0x49c095812910a6 0x8ba3edc1a90d92 0x84c40d480b9016 0x286620684209037) (w 0x1f6a46dc8db0579 0x1aa41fe891b014e 0x21dc37688550502 0x4ac09488a50b62)) (q (w 0x285436a81a90d92 0x1eac1cc41298de2 0x21de21e82c90fb7 0x1f2c09488950da1) (w 0x16f637185bc8253 0xb8244ac1291531 0x24fc3684a6f8066 0x1b2409486e907fa))) (q (q (w 0x9d4405493f8352 0x4a437481270256 0x119a546c1a90d92 0x6f42de82f50982) (w 0x2a342a084a50946 0x145c3788a950dba 0x1b8c09284e10a32 0x49649f8a150daa)) (q (w 0x24fc0928a8d0a79 0xe7c164843e824b 0x199c368878306ea 0x1f7c27a80a70172) (w 0x285436a812d024e 0x6a436481290dd2 0x1b645468541091a 0x1f7a092c93f024a))))) (q (q (q (q (w 0x1ba409286a90162 0x4960d486c90252 0x49c09587cb0465 0x1b62095c1a90d92) (w 0x1e0c362843d08e6 0xb2444a8667152e 0x1aa436883fd12b6 0x4ac05380b10172)) (q (w 0x285436a812d024e 0x6a436481290dd2 0x2a543784125824a 0x233437681250dba) (w 0x494094854e824b 0x49e19e8a5c824b 0x1f92094c3751469 0x11f4541412b81a2))) (q (q (w 0x6a600789ea825b 0x269a21fc47d0c89 0x104c1a345bd8416 0x104e23b8a70868f) (w 0xc3a322c3791319 0x16ea354c3dd07c6 0x28b22ddc125015e 0x14f42a0895509c6)) (q (w 0x1b16063829907fa 0x15042718837073d 0x31c14c881112aa 0x75c08246c987fa) (w 0x50c11946d18a82 0x1b6619b85408dab 0x1b763c7878d14fd 0x18417587f101b1)))) (q (q (q (w 0x1ba61b783aa8dc7 0x28e411946ed85d6 0x35c3d1877c8de3 0x1f2e23b819c8f47) (w 0x93612e825f0499 0xb8a3efc89108b1 0x1c8a222c033088a 0xbac22b47e5891e)) (q (w 0x258241bc4290fe3 0xbac1d548918ea2 0xb342488436912b 0x88412848cd89b2) (w 0x25860e08148927f 0x7ea4c6c2e3073d 0x71421f49a7895a 0x20d24f5c4c7099e))) (q (q (w 0xf341b94a158f8a 0xca4249880286e7 0xf36092843d0872 0x1a0a516ca1b0a8d) (w 0x4942a842bb8576 0x1609280048aa3 0xcfa37bc1250ded 0x494459433f824a)) (q (w 0x156e092855a9167 0xd2a2cfc1250b3d 0x494481434b824a 0x156609285589207) (w 0x1a622cbc1250b2d 0x4944014699824a 0x25ce09289729007 0x254a0d6c1250359)))))) (q (q (q (q (q (w 0x49405d4953824a 0x275609289d48177 0x872501c1251405 0x11dc3a64125824a) (w 0x162c0b7421d88ea 0x179c309458b8ab6 0x184e2ad859e8bcf 0x1a4251ac0b91161)) (q (w 0x156c2c1497b92f6 0xcfc1874a39828e 0xafc151897294bb 0xb9c1814a718572) (w 0xcd619a86d894ff 0x1b660d180270339 0x23da541c0b10d65 0x2a3623688f78262))) (q (q (w 0x8bc11880211471 0x5cc17d846a9473 0x102c20385ea951f 0x2a562c7868a9523) (w 0x14ea442c1611109 0x112a54bc4850916 0xc5c2248a6f94de 0x11ba54cc489090a)) (q (w 0x10c2cd4a9d82c2 0x11a40268466953f 0x291a551c489090e 0x14343d04a4785f6) (w 0x2a663ec8a98954b 0x29de522837514ed 0x1af2553c4971005 0xbac1814aa98162)))) (q (q (q (w 0x2ab6172846c9557 0x1af2461c0611185 0x1322557c769145e 0x2a142244ab1891e) (w 0x10344c24a858896 0x103451283ac930b 0x2ad6172890e9567 0x23bc486c90d0755)) (q (w 0x2ade332878d0ce2 0x9d41408283155d 0x200a557c4850916 0xaa43b64ab9854e) (w 0x2af625784ce9577 0x2afe13b827f0695 0x240a560c0c70741 0x28fc32e4ac38b02))) (q (q (w 0x1840c24a3f899e 0x2b1e3c68894958b 0x193a026c04d1491 0x12cc401464f8696) (w 0x8b611682be9493 0x2b2638b80b91045 0x2b2e24484850895 0x2a8e2348aa3013d)) (q (w 0xae2566c0b301ad 0x2a5c13a8acf8ac6 0x122c242853907b6 0x2b463b4876d0552) (w 0x12240dc84871545 0x1fa63f487ae8373 0x95c38b82831576 0x8345204aa395a2))))) (q (q (q (q (w 0x6e43ad8ad182ce 0x141455d8aa30e06 0x134c31c87f08373 0x12bc2118a150c3a) (w 0x198c2a54aa3881a 0x10341548a250f52 0x276c551875a95a7 0x2b563b68489090e)) (q (w 0x14fc1ed872b0849 0xb44242848b0532 0x2b5e10588028e57 0xafc4e182a50556) (w 0x17042ee861f0572 0x14fc1ee82750fc6 0x2e441183db07c6 0x1c8435e872b0e2e))) (q (q (w 0x1cdc54c875105a2 0x122c56a87450fb2 0x2a663b6848508f6 0x8dc3818acb03e1) (w 0x1d141ba84ed04ae 0x2a64244848b15aa 0x205455488b09597 0x85c0dd8a8b0552)) (q (w 0xdd4276876d155e 0x1d1456587170916 0x6e454c84ff15aa 0x2b443814a8b8912) (w 0x121c4ed875b04ae 0x1db41548a990912 0x121c3ca8716890f 0x2a2c39b876d0552)))) (q (q (q (w 0x1a4447787ae890f 0x6e2545c2a9154a 0x28620dcc4870a9a 0xf6c41b86410fa6) (w 0xa645644487895e 0x20b439b840105a2 0xf6c3b684870e8a 0xc5c2458a970a72)) (q (w 0x11d43ad84850642 0xc5e0dc84770ea2 0x218c26482b30f41 0x18fc3cb86510d1a) (w 0x12bc247863b0c72 0x2e43f143218a1a 0x2a9416886848803 0x1d1441682a90e6e))) (q (q (w 0x1db42578321106e 0x10a418b8769091e 0x11d43ad84770ea2 0x1fe43f843178372) (w 0x10dc48a8302890f 0x18743d88a528c77 0x17044ef46418846 0xf6c29f82750fc6)) (q (w 0x1cac38b80b91046 0x121424587210d7a 0x101453b873705a2 0x11dc3a8831d0c82) (w 0x13ec5518745095e 0x11d43ad83170eda 0x2a9218bc1b90e06 0x1da424782a9140a)))))))) (q (q (q (q (q (q (q (w 0x1d443b684af062e 0x1c0c23a84770eb6 0x8344c243178372 0x19062e288da863b) (w 0x7c2342c60b0b2a 0x10c409e8717063a 0x8340308685030a 0xc2c2ef84ce8d7b)) (q (w 0x113c3ad82c9095e 0x4dc35e875108e2 0x1843b68685030a 0x8340dc8489090a) (w 0x12444014317862e 0x155c15f444f8926 0x1e9c3d486628913 0x237a2abc2a908be))) (q (q (w 0x20d22efc5230bf6 0xc8441445fb90ce 0x136431e87f08643 0x12bc41a85fb0d16) (w 0x28d439b45fb85d6 0xa74154821907fa 0x6ec0d982570e2e 0x122c24285390eda)) (q (w 0xc5c27e8a9704ea 0x9d41eb41b38372 0x121429c83db152e 0x6e418b84fd0916) (w 0x6ce0d98703041a 0x95c3ad8a8b0e2d 0x1db418b81b908ea 0x218a0ddc1b30ed2)))) (q (q (q (w 0x4fc459429d8576 0x5943c7858f11fe 0xaf442c85bf0b86 0xa7413d82871206) (w 0x184154880f096e 0x6e423d84710ea2 0x1db40d987690a1a 0x4fe0dd8703041a)) (q (w 0x59c5528a951011 0x4fc3ad820d0552 0x6cc3b481bb0e06 0x11c17f413f8eda) (w 0x6ce1688388808f 0xeb20dcc0ab13a9 0x71c21b41bb881a 0x12e42a241c7887a))) (q (q (w 0xb443f1429d881e 0x81c0c242bb8172 0xc9c212413b8276 0x256421243178616) (w 0xf6c29c44b9859a 0xa944b64663884a 0x1af6030830a8d0b 0x1492381c20d09a1)) (q (w 0x200a13ec51104fa 0xb3431d471787d2 0xa1c10582b68e57 0x4fc4ee87648e6f) (w 0x1d460e284c68e8b 0xf8c401475b899e 0x1f8e16683028f4f 0x200a407c2a90cf5))))) (q (q (q (q (w 0x1eac29f4859840a 0x19bc3e984850916 0x172455d82b904ea 0x4fc3b284f90ce2) (w 0x122e1a48332890b 0x5da242c4850ed1 0x161a0bbc03b0072 0x218e0b787698b2e)) (q (w 0x2344212895d0e2d 0x1e5c33885c908f6 0x13e433787d30cce 0x1214286813f0eca) (w 0x12dc3a2840f0812 0x1ec42868abb0a8e 0x1d9424284f90cca 0x167a09fc76d027e))) (q (q (w 0x94a23dc2ab054a 0x704117448582c2 0x1d1626984588e2f 0x11623b2c3e90849) (w 0x13423b6c1e303ce 0xc041c248678392 0x236e1a484ce91a3 0x23aa48ac5110a49)) (q (w 0x25840c149598afa 0xc0406c41818302 0x19c42be895d8756 0xd9c1c486650f1a) (w 0x258627b86670f9e 0x25761b3895d0711 0xec19f86a90ffd 0x19c42be870101b6)))) (q (q (q (w 0xd0c4b080ad016e 0x1e343be83670756 0x258648b84f70cca 0x119623e848308c9) (w 0x256627b89590ce1 0x277e13f81410469 0x29720a4c14902fd 0x131a0bfc2d305ce)) (q (w 0x8344654a538942 0x986130865e952b 0x2a5e00d80210309 0x2a6624184810cbd) (w 0x8d21a2c345098d 0x13a09cc13904fe 0x17a42154aa980ee 0x5fa215c2e705d6))) (q (q (w 0x13420bfc2cb05da 0xe12194c30f0652 0x12940ac4aaf8596 0x2b2607582b89577) (w 0x15720dec13f0379 0x4fc44b455d827e 0xa3e09f828e912f 0xa5a438c13f10e1)) (q (w 0x4fc0064297827e 0x204e09f8812801b 0x5a009c13f0025 0x4fc4c84017827e) (w 0x260e09f89829323 0x23da546c13f1519 0x87c32f413f827e 0x98610f82608cbf)))))) (q (q (q (q (q (w 0x131c25f820109a1 0x1446288865e91ef 0x167a32fc00d0c55 0x5ec4b04acb854e) (w 0x2b461a1830292c3 0x197e00b80130cbd 0x2b56099812f048d 0x2b6600680170be1)) (q (w 0x36c19f803b0755 0x8ba56dc367015a 0x1f3c4684add89ae 0x15f406d83670756) (w 0x199c332878d0ce2 0x11cc52f48d189e2 0x9dc13f859e94bf 0x2b8614486ac95bf))) (q (q (w 0xeaa293cadd0a4d 0x10a421e4add85da 0x1bc03884a895c7 0x2b6a572c1050a7e) (w 0x1e34338857d016e 0x102c35484f10cca 0x19ea468c94d11a2 0x54452f4adb84f6)) (q (w 0x2ba603d808c95cf 0x1bc575c0e10379 0x2bb644b810501fe 0x2b92577c57f028d) (w 0x91412584e502a2 0x4c00c4ae58532 0x8ba578c00d002e 0x205a117c27f0282)))) (q (q (q (w 0x4c56c481791a2 0x2b661f386c291a3 0xa9c579c2051061 0x2bde0f1816e95eb) (w 0x1fba49fc93f11fe 0x2b940a5807509ca 0x1dec1258105048a 0x2b405b833e80eb)) (q (w 0x2b9625b85468fdf 0x28ea57cc4b70991 0x2b9c3a74afb8f62 0x11fc3f8875905a2) (w 0x258440b87010902 0x28a43a747f18592 0x25ae053838312d6 0x25ac3f8c7f10711))) (q (q (w 0x11f4292852304ea 0x1f3c4b087010e2a 0x199431c87970f06 0x13dc33384df042e) (w 0x205c24083670906 0x54449b874e92d7 0xa6435d4a29826e 0x1fc405380b30492)) (q (w 0x18e43e7896b0ece 0x120c26f82170cca 0x1e0c514848106ce 0x1c0438a84f70cce) (w 0x199a3f8c81712c2 0x120c1b384f114b2 0x1fc63f888170902 0x163623a858d08d5))))) (q (q (q (q (w 0x205e235826f08d1 0x14224b0c0b30d7d 0x241c267496b88ee 0x28a605986c2920f) (w 0x296600d80230615 0x1c4a57ec4750a09 0x151641a8545144e 0x1a920a6c14d04e5)) (q (w 0x129c1c4427380be 0xd9c4468388894f 0x1f263e483aa906b 0x1df2446c82111bd) (w 0x2bfe2068a27944a 0x2c0e3f88b018ee2 0x1f3c2bd889d12b9 0x248a582c5b10b6e))) (q (q (w 0xaa44bf492380c6 0x18cc3408940960f 0x237c24785fd104a 0xc0c56385da9613) (w 0xd9c585c2eb158f 0x2c3e494844a961b 0x11a2588c5c90cb9 0x672589c547095a)) (q (w 0x268a58ac1710426 0x15f406b4b178552 0xd9c1f2888c9633 0x2234586875e911b) (w 0x180c44a488d85a2 0x17f431989048c07 0xb441c488250d02 0x142423a888c8bfb)))) (q (q (q (w 0xe041d183c31606 0x1424301821c8d03 0xf0c340875507ca 0x2c0c1b383a30702) (w 0x2dc1768952843b 0xe241818a7f07c6 0x1f3c31788df06d2 0x10343be86050c12)) (q (w 0x2c2c16883670ec2 0xe0416883c314ca 0x147c58183670746 0x2a8c3a6421d843a) (w 0xf0c53287570c07 0x2c0c1d18381043a 0x112c0188928843b 0x11dc3514031889a))) (q (q (w 0x2c0c1d18381043a 0x93c26b8546843b 0x88c0a581bc8c0b 0xa3c0a5c2450496) (w 0x1a0610a89228c13 0x19e2351c17701b5 0x11623bec40b05de 0x2a9a22cc4b302d6)) (q (w 0x20741c244b3892a 0x27d42568920903b 0x2bfc38e488d93fe 0x248e1688b08920b) (w 0x5fe41a817f1009 0x844051c0a301b5 0x23fc0bf483580be 0x81415e417f960a))))))) (q (q (q (q (q (q (w 0x20e04180d69253 0x29fe10e82571605 0x21c24c3c98701b5 0x29fc4824aa785c2) (w 0x2076168881c920b 0x36253fc20515f1 0x12b42364af980aa 0x2c163d482309607)) (q (w 0x1e342bd882512b9 0x2e43c585a30b56 0x25762ee890e8f17 0x2822463ca07118d) (w 0xa8c55c4a0785a2 0x2c2625a88029413 0x27da1c4c4330711 0xd32219c4c70592))) (q (q (w 0x17ec175877509a6 0x12221a6c4af081a 0x1e9a2fdc05f0422 0x101c13f8277054e) (w 0x1e2c3ca888f0686 0xd9c05c88050f46 0x2a423c5c9050eeb 0xbbc52e47a78b12)) (q (w 0x1efc4f7480585e2 0x2c0e1728b0293ef 0xada585c2110579 0x84c0de45698ad2) (w 0x1f5c5854b0d842a 0x2b2e1518aca9637 0x1e8a58ec8ef1495 0x123436f47a3881a)))) (q (q (q (w 0x2c8632b84ce963f 0x1d3a591c5ad0469 0x2aec2264a07940e 0x1242354abb8892) (w 0x23e03e808e964b 0xb72591cb230ce1 0x1c0ac42dd8fce 0x2c0e0b08b02964f)) (q (w 0x23a42fc85f1415 0x26f40de84c300de 0x156c56f408f8242 0x2c2625b8b089653) (w 0x2cae25183ff0a71 0x172c34884db149d 0x12b44ff87108b97 0x2cb6030899e949f))) (q (q (w 0x2aea597c48d0e05 0x2cc60038abb85c2 0x122610680610911 0x121c3ac4b338502) (w 0x121e23f84811196 0xbac0b0883b0ec1 0x83401a859105ca 0x2c4658882b6966b)) (q (w 0x129a59bc20515bd 0x12c452444a780c2 0x1f5e3eb82be9493 0x8c216ec2dd1161) (w 0xad610c82a9056a 0x182253bc3c114ed 0x26740a5460995aa 0x12ce23e84b28297))))) (q (q (q (q (w 0x2922227c47d089d 0xa6403a4a4988fe 0xe001893e80eb 0x34a1e6c9370799) (w 0x1c4e640d38532 0x13ac1cf844712be 0xff412284e50a7e 0x24de14c80c70496)) (q (w 0x1a02362c6c50d91 0x120421546818242 0xca646583288857 0x129e1b386b1094d) (w 0xb9441d81611275 0x15e43c6860b0756 0xd9c25388eb0ae6 0x1b8c38444a78e12))) (q (q (w 0x129e25383670ec2 0x172e25785cb13dd 0x1dd2253c7a3094d 0x1b261b382191532) (w 0x1b24371c7151209 0x1e2a364c0d70ae6 0x120450347758ed6 0x129a240c78b08fa)) (q (w 0x17c06e46c98d92 0xd9c23b84808f17 0xd361a687588903 0x12041c083a31141) (w 0xcb2240c4a70d92 0x289c3b8406980d2 0x10440bf432d8902 0x1dc41548763065a)))) (q (q (q (w 0x264c22d417f8902 0x12064228572865b 0xae2253c64f097d 0x136c42142dd85ba) (w 0xe0c4d5464f8f92 0x18406d89870afa 0xe0e0bf8aff0e12 0x2c2a364ca6d0b89)) (q (w 0x2cc35647a38ac6 0x22863a287a08f93 0x1e3c3c685550d45 0x24162df85c31197) (w 0x5fc05c86e30705 0x8741a6877482ff 0xe041d183c314ca 0xe0c0bf825706ce))) (q (q (w 0x82c102834a82ff 0xd3614b814a843b 0x5fe3f8817f1601 0x14f21c1c5530cdd) (w 0x9dc51c455389c2 0x174456541ab8356 0x18409e888a8dc7 0x222e2d282328eeb)) (q (w 0x834030813d12c9 0xb944c7493f8eae 0xfcc1fc88d092bf 0x241e4838422931f) (w 0x264e05f83791029 0xe823bcc77901ad 0x2cdc15e49ab805e 0x289e23d8a078572)))))) (q (q (q (q (q (w 0x1f408e83510129 0x29b6105847a9473 0x56a56ac40d13b9 0x167a580c42d02a6) (w 0xafa59bc279050a 0x17aa536c2b914da 0xea434c836d119a 0x2ce63c6840d068e)) (q (w 0x2b7a59dc01f0879 0x289e5138a6d034e 0x29b627a8b1d0ce1 0x13d42568aad156d) (w 0x1e3c24287b1145a 0x28b61b7858a890b 0x6ec36e8b030fb9 0x16be05f85ae955b))) (q (q (w 0x35c2b9878f1495 0xea41578a2c9607 0x28b63c68a890dba 0x109417683270609) (w 0x240c401858902de 0xafa58ec4070816 0x2cf613f82350382 0x40bb8b1d0d31)) (q (w 0x6481858902de 0x9442298b3d0ed6 0x1ebc15382a30432 0x18bc2e3862902df) (w 0x15f440c878f0f1a 0x15d42b985790af6 0x1a66581817b01ae 0x10343c687b11559)))) (q (q (q (w 0x7ec575811a955b 0x1c72575c35306a2 0x11d406b8573155a 0x1a664a686990e32) (w 0xd0c20383290615 0x8340308035165a 0x1ebc15182a70696 0x1e3c31786570272)) (q (w 0x15d42b985791032 0x4e63b1870501ae 0x20640b78b35127d 0x15e4317878d0aea) (w 0x15f4314857b0b8e 0x35c2b9878f1496 0x4e64a686990272 0x1bd410689850e39))) (q (q (w 0xad209cc6990272 0xa0b7c27f0416 0xad6481855b0b12 0xca6270850b1625) (w 0xb02116c22d0309 0xb6c1918013002e 0x484368432385be 0x15417687888d33)) (q (w 0x1ac06f85f48da3 0x244a49fc0ff020a 0x2c0e1fe851706ee 0x23bc44e86911081) (w 0x2c4e525889d8b6e 0x113c01180210875 0x136c10f858b0e22 0x23fc572841108e6))))) (q (q (q (q (w 0xd1c176824f04a6 0x1e0c3d887a5090a 0x199c3328ab711de 0x286c22984f10ce2) (w 0x19aa208c17b0552 0x104437a84f5041a 0x4e458987190552 0x28b401e81ba8823)) (q (w 0x228a21dc78d0dba 0x1e440c24485881a 0x182c2e3822c830b 0x18406d85790af6) (w 0x1034400466b841a 0xdbc52c80ba9147 0x1e3433c83a905da 0x108c31088690c3a))) (q (q (w 0x293c3ee42ed881a 0x1e3420687151672 0x5fc1764a2d8f62 0x18743c18a2c85db) (w 0x2bc20684230c3e 0xa944b942ed85da 0x1042516c2bf0572 0xbb6589813905da)) (q (w 0x261a208c0550b15 0x16541164a4f80be 0x19ac384422d8b92 0xa84575836294b3) (w 0x2b7c04687e900e2 0x76c109881b02e2 0x484576807b035e 0x15402f855b0d4e)))) (q (q (q (w 0x206e3b586f300a2 0xa8c1538a2b0001 0x171c31487af04a2 0x15f43c7878d0c5e) (w 0x36c2b985790af6 0x8643b584531036 0x2d452c83fd02f6 0x2c436180a70156)) (q (w 0x5fc39e82ed0272 0xf6c3ff400185da 0x206e1fc865e8273 0xbb600082ed0e39) (w 0xea240dc3f31035 0xdbc1d44a2b86da 0x2bb60908aec94b3 0x1f5a58ec3eb1005))) (q (q (w 0xd4c00947d7841a 0x246450f4b35865e 0x59c50b4a1f81ae 0x1e345824a178432) (w 0x35c2ba85731032 0xd9426c88a8960b 0x4541ea811c9153 0xc221eac07b1472)) (q (w 0x86430747878f0e 0x94426c832c8c1f 0xcb632784dd1086 0x2ac05a81770ab5) (w 0x36c15382a30b3e 0x8643d7822f129a 0x19c42d6857d11de 0x193e27b86650f1a)))))))))) (q (q (q (q (w 0xcb2421c21f0c25 0x11ba59cc16705d6 0x2cfe260817505f2 0x1bb44f6836d14b9) (w 0x2640654b41912a 0x2d161f584249687 0x7fe15581ff0579 0x1c225a3c0af12a5)) (q (w 0x19c42e482bf041a 0x2b5656a827509f2 0x2d261d187fb13b9 0x1f4c3d58b2f0a81) (w 0x13e433686570cde 0x1b2a3d5cad51692 0x82c565499d933a 0x153a56ac2bf0572))) (q (q (w 0xfc23d5c7ab09de 0xb5418545e78bce 0x1642b34b4980ba 0x12c417787ba80b3) (w 0xa1410382be85df 0xc0c02e82d88f77 0x69c21f4b4b8612 0x2d2c17588f7097e)) (q (w 0x16642ce85cd0c92 0x173221fc9eb08fe 0x2cdc56a45998aa2 0x192615389288b9b) (w 0x17a447bcad5166e 0x2d3601c88b29697 0xc24181801f05b1 0x17a456f8ad485b3)))) (q (q (q (w 0x2d465a28b4a969f 0x2d4e263832b0bcd 0x2d5605a80ab067d 0x2d145abca910845) (w 0x2d6600d80a91166 0x19bc3e98b530849 0x19625a9c66d0cae 0x162c4ea8adf0e2e)) (q (w 0x9440d582a70ab6 0x86432787af0156 0x1c742a786c48357 0x6c5ac86c30356) (w 0x210406d876b02ee 0x1e343d887d301ae 0x19bc477857d0b5a 0x13bc27c86710cca))) (q (q (w 0x2cea0d5c7ab02f6 0x2c8a0a1c5670286 0x1c7405884f50502 0x1c5e2dd8b368c9f) (w 0x17323d5c05b1311 0x1a8c4c4c0d70b76 0x14fc39682488d47 0x2c8e0538b188e5b)) (w 0x1d82223c4470491 0x19ac01a4b379626 0xb3b85d6 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1139537711398051893),(1,1396277519539568659),(2,220453289377796),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(18,136904701436071),(21,11275468809),(24,8560320698774942154901),(26,4697956372),(35,126457663250575),(37,999917878962176135),(38,972895731106242695),(41,18790817799),(44,153935184994309),(51,1387155418031472676),(52,70620673229270291016286500107034165252),(54,227057674731558),(57,7600851279873414643848),(58,626464157587698287280706003092),(63,8523522101),(65,753684),(66,12081062043),(67,8117553784115428565140),(71,72240180694484919283490952),(77,572024229194334270),(79,95668787273862),(81,4161142792),(93,25389360799403214108672004),(102,9224227824150620029085),(105,1139511872942481555),(114,9224371956933029240979),(119,6174179336),(129,101716705206406),(140,22078980104),(145,68915560935102388437680260),(146,6247244619348885847475056300572676),(147,16913375373),(148,1121518367436087446),(149,1040449722765156487),(150,1837528577726980174),(156,1810553),(157,1333121018059104264),(159,1040433780048076967),(161,13135342843908778795013),(162,10773132750418941878276),(163,10773348923201055662084),(164,6004316229888901275515296751599620),(165,6936804533563708219540),(166,9335097462319832473769),(172,810742502202318980),(173,8560320698775009263749),(174,1026915284316102788),(175,1026919682631049348),(183,69822545502228),(187,1540401502701559815),(188,126455515504774),(191,712789),(192,732948758531360015135107252228),(194,26391030824968),(212,1035946675980648595),(213,139102516093015),(214,307041168527758110209454997532),(217,1531279404348096532),(220,51509735027116656624840287833053896708),(221,188025011888198),(222,102266259734690),(227,881501563282706316697627066372),(235,15906668685),(248,125356472975401),(250,7047444454062500708488),(255,175930383654953),(263,79173293318185),(270,224857241894961),(276,102266662445202),(278,15975119085003753037832),(279,1387164214124494893),(285,9482765988851342614706),(294,170428396429350),(298,3210102802481974493222),(301,16644513833),(304,1860040527677202491),(309,999894785526513806),(311,16040648878),(312,124258908332187),(313,136349106503689),(318,1711436585125765173),(326,1720444884831576111),(327,851279847053607069),(330,2293801),(331,1139514621721690274),(334,1720444884832018511),(335,1135011021691650204),(342,9335025395928627847325),(346,67298455096062616160516949722267697156),(349,1878056575655444533),(352,887298196832829572),(353,896305396087570564),(354,950348591616016516),(355,124804368744580),(364,12102523333613953056838),(366,4685896367176086364180),(368,116561924366468),(369,125358017388676),(374,139103724535895),(375,1612345298226176079),(382,279256165802983460),(383,126457663250566),(391,1837526928123871308),(393,923326993851793540),(395,193536058826760),(396,932334193106534532),(397,4026925064),(398,8523538473),(399,986377388634980484),(400,572025879065829446),(401,1031444175731146949),(404,115461677083684206663426110),(406,56630687875110),(409,38085074455495893823635532),(410,1153060606586691772),(415,224851335888900),(418,202317387915335),(419,227057674674255),(421,1842030525603495980),(422,76471347307691621823561876),(436,186923084324932),(441,14757823148216879308818),(449,3088476),(452,102762421355449467036540948),(467,423388948346847302),(474,4161060872),(486,881443836964103230413219414052),(490,529895767284616584394173456520),(491,6174507056),(507,9335169515514481582200),(512,1878047778421571637),(513,4026925097),(520,30829305680793252013350916),(521,636377653938286083874718392489),(522,12913288357382778961998),(533,3689794720588882346055),(535,15436906723),(537,13577925161566407082053),(538,111233277801779255799259144),(541,124826276807624029391618052),(543,500950145011339249185196022112912337895465),(545,633901773896644844117984641221),(546,128106796458149),(547,71637304308265030409142420),(551,4021845121114304888878),(556,196819494387759),(559,210015244755038),(560,619042261483807790925434208406),(562,208915598762037),(573,1819524075560099884),(576,18858000422),(578,226507918901335),(579,126451018555440),(580,4026867732),(581,38085258972478975867797580),(592,13429788191944442740780),(595,311994441502579288907440308268),(596,130307430383788),(597,138554371571884),(601,4612176960270029504558),(604,1603474988169183309),(607,13503584176538181550126),(609,16040706222),(623,1878068121400131634),(648,1860055372158091323),(654,138555311210682),(659,114859316620739711664037924),(674,945861454095721044208134111284),(676,1531270608053706820),(680,213856219611140),(681,1153060608063275196),(682,3449113),(683,69827377741911),(684,1751958533056086060),(685,222652312633348),(686,76171514145718916993065096),(687,2629652),(688,15385147558008749203476),(689,2629724),(690,98966516178965),(691,153935184723973),(692,59377789141040),(693,10920927384338228887560),(694,3318029),(695,3481873),(696,13209309965288424849455),(699,4161142804),(701,3514649),(702,3547417),(704,3252517),(706,3350821),(708,3252519),(709,30829305680793252013326340),(710,75264155684703894810968198),(711,3449129),(712,26391030841364),(713,210015244755031),(714,3547433),(715,1769972931565568044),(716,178671847522308),(717,117661570228358),(718,1769972933713313868),(719,1819512527466643500),(720,6308667421),(722,2531348),(723,8389304373),(726,3547445),(727,8117526762517664342163),(729,3449143),(732,37783433354932895502188564),(733,222653050953734),(734,8389361709),(740,3547457),(741,572013783833624614),(742,1819630178432040989),(743,3252549),(744,3318085),(746,262474119257702077044296835078),(747,3318087),(751,37783433354955438108090450),(752,27917778992),(753,2941257),(755,307041169708493863709275947036),(756,1824016129241759820),(757,1783483732595425356),(758,3318111),(759,80273342496875),(760,756685010740740136),(761,1026900988382969956),(762,954843394345042004),(763,1134987379439861884),(764,4026671112),(765,4026695697),(766,4612140928724499922964),(767,1026919676791791668),(769,1035953267144425559),(770,1720545490481561662),(771,32988906012692),(772,6789217066326523355284),(773,3481897),(775,434205),(777,32038674249289996760563716),(779,8560320698774472663204),(780,80273342496894),(781,963850593599782998),(786,4026925076),(787,1035908187637710950),(789,810728206269186100),(791,3481929),(792,3449189),(793,3481957),(796,3383655),(797,486444291670458436),(798,3449191),(799,3481959),(800,237522966798384),(802,1026939476591943827),(804,2621487),(805,657604719426961424),(807,810717210279706653),(811,3481969),(812,8120664112),(815,981897982156111924),(816,1117012568181407864),(817,1585407823303360748),(820,563017031751532604),(821,3557105685),(825,1035920279111000104),(826,66524480446484),(827,3137917),(828,6308945990),(829,8120680508),(832,779215654804922503),(834,210015244632123),(835,564567156693471044646867304605),(841,1035926876180766772),(844,633901773084911518937859129489),(849,846847712375011670240518324253),(852,1837526928325255246),(853,1035926878865449012),(856,125352781979717),(862,22012264489),(866,1153060607123431581),(868,176478999117872),(870,990909030103941189),(871,210015244501051),(872,6308945927),(873,8117540287063797440645),(874,11363649242107861958661),(876,8560118009301034123397),(878,227055460081702),(879,28522151984),(880,20871364656),(881,178677753569324),(883,7248248880),(884,188022327394323),(886,188023401275411),(887,15385147566807594008612),(888,30528992813381748808515604),(891,32039670540121858879045636),(897,24696946729),(901,1531279404817883165),(907,3910984488494408310790),(911,23623344213),(912,5704810525),(913,68726725247036),(914,6174572552),(915,193522570059805),(916,1116972980930379896),(917,486444291670515782),(918,5132068668660404511660089523191956),(923,175930249560109),(930,1612356293946564646),(936,202317521887277),(941,24696963117),(946,23623344205),(948,1328620168083259436),(950,1612345298024652847),(954,454892702778335252),(955,1540287703248683087),(956,2891796),(957,6936804533563372576901),(958,6912925775),(959,114860497212369227316109380),(960,572008835427319837),(961,3416421),(962,495455339417452612),(963,573448),(964,51682885550088),(965,18790645777),(966,3383639),(967,3383607),(968,2433032),(969,4161183764),(970,5704761397),(971,3416445),(972,3121505),(973,563017030879133788),(974,2293909),(975,8560329680133324923046),(976,1720444884832018494),(977,6174523409),(978,27717001310),(979,1328620170566623308),(980,188022797295667),(981,180326685523973),(982,77380587570808037050065044),(983,20804255797),(984,3383679),(985,572008835561701438),(986,572025879401390172),(987,1387177408264028189),(988,169330361147421),(989,175924880678941),(990,563009333223718960),(991,3137895),(992,51683221233746),(993,3137889),(994,3137630),(995,1715904446934171668),(996,756690505009790997),(997,75264081708555524902273188),(998,107606942186586264648056868),(999,3416405),(1000,423388948212629524),(1001,3514721),(1002,23689936956),(1003,6308724777),(1004,1121523864994226360),(1005,1585385830386122948),(1006,14094852773213029253207),(1007,13209264933140576059430),(1008,88521223159824),(1009,180326685581382),(1010,68726255484988),(1011,3137857),(1012,4161241141),(1013,69822344200230),(1014,1040450825162973383),(1015,224855832305670),(1016,8120885333),(1017,169328347742228),(1018,1139548157295566941),(1019,3137905),(1020,3023207),(1021,117659019239464),(1022,1153060608666992819),(1023,991324),(1024,3375198),(1025,32039854985043497118449708),(1026,262474421489161483201370275844),(1027,959370087072440467),(1028,162730942472230),(1029,544968543817842724),(1030,66524010545172),(1031,8523817020),(1032,9445872513898734067869),(1033,77380587498732848208527522),(1034,9335025395928627650708),(1035,1044962122310992038),(1036,3416373),(1037,9335047913926496256052),(1038,3984951637365872042066),(1039,30528992889958886600376340),(1040,2793564),(1041,50583239688212),(1042,3514709),(1043,1153058409375244457),(1044,1612358492500041798),(1045,3449209),(1046,1153058408234655928),(1047,770056),(1048,8120680496),(1049,210015244476478),(1050,507921),(1051,1612349146651205719),(1052,572017632124321840),(1053,1121523316177813670),(1054,70126220762169645747732615),(1055,572025879065509936),(1056,210029673177175),(1057,32038415994872964826841092),(1058,27716370470),(1059,13135613059885548470292),(1060,1445688469291941908),(1061,21475328041),(1062,21476286524),(1063,4161142822),(1064,1139540462862303411),(1065,170432825540646),(1066,69823015305254),(1067,210015244607550),(1068,32039854985043497118474284),(1069,1950105371452784676),(1070,7896102784337878106254),(1071,4058770141607484588068),(1072,1387154318989631508),(1073,262474118076930293647676858374),(1074,3449175),(1075,202314233544749),(1076,3449161),(1077,6308790280),(1078,202317522313293),(1079,1117015317564457080),(1080,9298203974172413624516),(1081,42706581388693543860147165085721600169),(1082,636377652609971868687901425812),(1083,881519701413269665114206519332),(1084,959382182505381981),(1085,563017029939593276),(1086,68727664771132),(1087,169328817643556),(1088,20804182054),(1089,139102919516317),(1090,1071983720074371111),(1091,21475876912),(1092,9335097462319832735908),(1093,29140413874196),(1094,1657461567574024388),(1095,50583239802900),(1096,1026940575633997924),(1097,170428463489062),(1098,188023401275474),(1099,1139514621251829917),(1100,1121523316177961144),(1101,27918057564),(1102,20871897175),(1103,2810167),(1104,115465624213971494951698470),(1105,27649892439),(1106,170432825565222),(1107,1139534965237235890),(1108,107602515472442520020607012),(1109,74961370777936233655091320),(1110,69827377799260),(1111,1387177408264028180),(1112,279256165802983444),(1113,218254266122244),(1114,1153058409375523029),(1115,1035944471051493460),(1116,18790916101),(1117,563017030878871612),(1118,1044962122310688903),(1119,28253405252),(1120,1022420481855627428),(1121,22013321257),(1122,1022418282630906004),(1123,38387896273771052065603622),(1124,1130533264211607716),(1125,231474914320391),(1126,195719848419405),(1127,968371786755506323),(1128,981897982156013608),(1129,22012280873),(1130,3514697),(1131,118209647976595),(1132,3022856),(1133,202316515500080),(1134,208915598762076),(1135,1531279404817883218),(1136,6493974569610130817159),(1137,27917623316),(1138,8120999977),(1139,1711436586065633372),(1140,15054128501041931173973),(1141,18790817812),(1142,6174588996),(1143,3547447),(1144,1878069770868924484),(1145,1720545490481061935),(1146,69825095966782),(1147,222122824515613),(1148,2105469),(1149,119860593524862),(1150,169330495365156),(1151,20804255763),(1152,14027423943),(1153,1783483730447679532),(1154,21542658055),(1155,7382745136),(1156,7248511024),(1157,193522570059861),(1158,1540401502702059582),(1159,180326685646918),(1160,46733807820820),(1161,9224371956933029675165),(1162,1711436585125773371),(1163,991273),(1164,2531609),(1165,1121517267924459668),(1166,7674638254518985392264),(1167,208915598639163),(1168,24698003566),(1169,563005484933226578),(1170,13135108670472722333732),(1171,3014763),(1172,21475344431),(1173,202317388046415),(1174,1117010915222388856),(1175,3137817),(1176,8523595838),(1177,1711437685778587708),(1178,990910129816453128),(1179,1139527816062607517),(1180,20804149295),(1181,19864559654),(1182,14020966716625669029933),(1183,4462655056205441681642625868808276),(1184,114861087508179586625798212),(1185,153937332207621),(1186,153937332477957),(1187,544991086826258468),(1188,544994935452770340),(1189,1612345298024915023),(1190,991252),(1191,991240),(1192,1603340847884836932),(1193,2515281262251981704483687591100420),(1194,77380587498732848476881044),(1195,38085074455497543091077196),(1196,8120508436),(1197,990910129817288852),(1198,228705197269062),(1199,180333263233032),(1200,1116978477548609557),(1201,3514388),(1202,216195324518236168),(1203,8117535783463230546077),(1204,972895727079120967),(1205,1121522215793655977),(1206,1720444884026376251),(1207,8412683654554367066212),(1208,2891784),(1209,1819512527466668073),(1210,981902380337037398),(1211,238052791263291),(1212,29058646054),(1213,25703202876),(1214,1531274456948449348),(1215,4161241108),(1216,1860056472475123774),(1217,76473265944715673285705885),(1218,8523538480),(1219,557064),(1220,11807177273346980290566),(1221,8412688192243149996164),(1222,68916889244808478203216004),(1223,9335047913926496157736),(1224,68916815471344631917691028),(1225,1139529467276009619),(1226,1824027675187732556),(1227,1783495278541398092),(1228,193522435866653),(1229,26391030841352),(1230,103366442377268),(1231,6308397064),(1232,70126220933327874010955926),(1233,4161241138),(1234,1711436585126035547),(1235,7010555477762455486575),(1236,972895731106570438),(1237,8117540287062857785477),(1238,8560329705973257404550),(1239,7969961829224420466750),(1240,23623016525),(1241,1860056473280561214),(1242,69823657410009289765077124),(1243,572024230268092508),(1244,66498484090639526938181777),(1245,110621361574187586971574311),(1246,16040730798),(1247,15053002578593220976646),(1248,22012264465),(1249,193536058843204),(1250,2293767),(1251,4665486585927598045061330173493350),(1252,1603350193599430733),(1253,999917878962176071),(1254,130307430326404),(1255,12102532341912853659716),(1256,1612482187558142031),(1257,170431214927919),(1258,6287809451552326234636451158573060),(1259,8412683654553561759844),(1260,563016480049487932),(1261,1121527164670107874),(1262,991326),(1263,1387164214124453908),(1264,1477236208819552264),(1265,1603411766250586180),(1266,563001636642512956),(1267,14942362657544404156492),(1268,69521204589670402033369222),(1269,111225750692527104674349132),(1270,196819494387791),(1271,1720444883556876350),(1272,3022940),(1273,7382728752),(1274,1121526065091354820),(1275,1616862092127354942),(1276,972895731307823254),(1277,76473745537565033214967956),(1278,7859128219301800099880),(1279,136905171460325),(1280,1153058409308528824),(1281,846783026873813153361980653572),(1282,25703596140),(1283,1819630178432172085),(1284,3911115110478942560300),(1285,1603340847884836900),(1286,51683221266519),(1287,8389353559),(1288,8389238844),(1289,1711543788650594349),(1290,69827176489054),(1291,66527366127657),(1292,193522570068055),(1293,8255381566),(1294,1126026915805282482),(1295,4026966036),(1296,990910679573217413),(1297,186922681532445),(1298,23019380823),(1299,1819630179841818677),(1300,85770363379733),(1301,188022797328471),(1302,14906410433264178659369),(1303,9335178530960543547549),(1304,227054990278726),(1305,972895731106570390),(1306,382840057213919282),(1307,972894631594926228),(1308,62568921720526574835605640),(1309,210015244730478),(1310,1153058409308528856),(1311,7382482992),(1312,34088082022438),(1313,999917878962151559),(1314,1121518367436087431),(1315,1040453574143393927),(1316,4095641104608263618604),(1317,20804788277),(1318,2293777),(1319,557073),(1320,197370860421158),(1321,111234605192738378271522860),(1322,1153060607593439420),(1323,1130525566757953671),(1324,188022797295635),(1325,990910679572709523),(1326,32039854985043494433767428),(1327,1040457421158686884),(1328,24696963089),(1329,138554371571901),(1330,1121523315305283753),(1331,2695489),(1332,24696963113),(1333,1711436585126035509),(1334,8523817013),(1335,71335183677961896250147013),(1336,1819630178432155689),(1337,69826371108926),(1338,2883807),(1339,9187514498681872752846),(1340,70126147164367078200475797),(1341,175930249560117),(1342,18791178293),(1343,202318663221295),(1344,16040706225),(1345,954848888547090453),(1346,71335183677961894102401192),(1347,180326148710470),(1348,227055460081726),(1349,69827377815605),(1350,71939646596761015184359593),(1351,8560329705974398263431),(1352,1783483732931043404),(1353,1603350193599430692),(1354,24696938537),(1355,1333091880732368901),(1356,227056332455986),(1357,950360688592978068),(1358,1071983720075411495),(1359,117661570228361),(1360,76473118411324069772697733),(1361,8523669591),(1362,1720444885033345086),(1363,76170886956420412948971652),(1364,7305658333200229924999),(1365,180326819881028),(1366,1860114204956024919),(1367,1531274456545771597),(1368,1657393389731881008),(1369,8523538502),(1370,180333262446677),(1371,207263780880446),(1372,32039854985043497454092332),(1373,5132024103121443089840328007811204),(1374,202318663180336),(1375,1842030525804879918),(1376,8117540287062857916573),(1377,1319612968828518444),(1378,162730942472228),(1379,463918595878469700),(1380,1441203012210237461),(1381,222108462866476),(1382,18791178269),(1383,6174523452),(1384,180326282944580),(1385,8523726935),(1386,222122824515644),(1387,32039854985043497118474286),(1388,85770363445333),(1389,68727597416507),(1390,188022327492615),(1391,1819512527668027438),(1392,756690507694317608),(1393,1603338098971279396),(1394,1720444884831682607),(1395,1040457421158785193),(1396,6494042131851214160008),(1397,34730280319139297086324912641604296846),(1398,76472675441733133644497041),(1399,14315123785353289572356),(1400,981897982155915292),(1401,8120680495),(1402,991279),(1403,10847144917140509089798),(1404,18790645767),(1405,227057674961006),(1406,1153058409308160169),(1407,8523538517),(1408,8560329707623531487365),(1409,1139532766214004893),(1410,423386197755600916),(1411,8523317268),(1412,38387490427379883442651180),(1413,21475344401),(1414,837766848812695697),(1415,70126147164364328347664516),(1416,202864056565808),(1417,8523538485),(1418,70126220762169095992148113),(1419,8523317298),(1420,3547156),(1421,6308741137),(1422,262471399174571904334505017373),(1423,28523208752),(1424,28522168368),(1425,3547285),(1426,8560329705973257265287),(1427,810742502202318983),(1428,32038784961280735921094660),(1429,9445872513899338244253),(1430,6308569108),(1431,24698003497),(1432,5132024103121443089840328007811207),(1433,29139809837076),(1434,1076480171736342663),(1435,126450683011125),(1436,6912925737),(1437,56630687735849),(1438,1441321209106374676),(1439,1040455772629491847),(1440,7261949421134503902348601597149188),(1441,810733704968315012),(1442,23622950941),(1443,2515281262251981704483688128094214),(1444,180326685286405),(1445,11806393638217872670749),(1446,1787950493750861828),(1447,96717976684280812918972462),(1448,12987949038052439605277),(1449,933444270380345908038619217948),(1450,224853684822022),(1451,1783618973599457356)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752834,get4 s2752834 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752834 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x200a5acc5c71695 0x8ac1764b5b854a 0x182c106843496bb 0x10fa21ac6570c5e) (w 0x10d42118343080e 0x195c314831711a6 0x36c2bc857d0c5e 0x1c24030817f0a3e)) (q (w 0x1e343d88840887f 0x10fc20684230c3a 0x18415480a2887f 0x15e406d40a3841a) (w 0x2d86154870896bf 0x13ac51783370e59 0x13fc15683a109c6 0xff406389370532))) (q (q (w 0x1cb62aa80da855b 0x200a5b1c20d0635 0xb444784b65859a 0x1bc426e881e91e3) (w 0x249a40fc13d05a2 0x37233fc67f0cae 0x1cd25b3c57d045a 0x21841c34b6987ce)) (q (w 0x2dae32b89ea90c3 0x231a5b6c3ed0fc9 0xafa463c2af02d6 0x7dc1584b6f8422) (w 0x1c340bf870e96e3 0x2dd602f869a96e7 0x25c24a8c2d112a1 0x12d42a5497180c2)))) (q (q (q (w 0x7c1c54b77881e 0x18a42be80b701ba 0x35a00fc61f0f9e 0xcb21c5c0db0036) (w 0xcfa178c16d05e2 0x1e3c2aa88ff0716 0x20025bcc5bf0b86 0x2d3406d4b7b9512)) (q (w 0x15f447f82530716 0xc3c3b2862911de 0x240c1a58b7b0816 0xaf4143827b0406) (w 0x2972101ca0f0572 0xe2c06d87650072 0x1f4c47f82530816 0x171c3c78a890aaa))) (q (q (w 0x283c10185bf0b86 0x284c48f89028407 0x2d362a785409427 0x54c2268029033d) (w 0x2df61ef830e96f7 0x36c01c803b08b5 0x87c01c861288b7 0x93c129838b01b6)) (q (w 0x23bc47f857d15e6 0xeda309c4f50ce2 0x625bfc2c3058a 0xf941f685f512ce) (w 0x191c2504b8187b6 0x11c422644a18696 0x2e1617586789707 0x20643c687b91129))))) (q (q (q (q (w 0x2c406b85750ae6 0x202e141880a8f73 0x1bd25c3c1f10df5 0x2e2638685ff0d7a) (w 0x2e2e40f84d90365 0x2e36098813508d5 0x2dce38781ab16e5 0x11ba5c7c4af0c4d)) (q (w 0x17c25c8c1350262 0x15c37b4b93841a 0x2e5617483028def 0x272a5cbc36b070d) (w 0x236453449cb880a 0x1f4c53a48d980c2 0x27b43df8b769733 0x6b445c89d48f7f))) (q (q (w 0x2a9410584d716a2 0x23fc3d0883312da 0x1a3431182bd0572 0x1b942e285b50af2) (w 0x11dc37548b98552 0x4b436d87ff0896 0x20cc4b6834b089e 0x1b9409a812f13de)) (q (w 0x26725cdc48d095e 0xf245a786cb04ae 0x108c13a86eb0656 0x1f4c15c84f1084a) (w 0x1a2c34785c91056 0x131c1058b9b0d22 0x1b9445c8657099e 0x12bc46c86c70552)))) (q (q (q (w 0x1efc2698a149173 0x81445c87bf881e 0x22e615484af147e 0x8344698a670579) (w 0x24ae495880291b3 0x1b9456d83e90a42 0x19b432b83c90cf6 0x172415e82050416)) (q (w 0x9224cec4f90ce2 0x17a456f86cb0f3a 0x9d4372812f0266 0x4ce20786f2825f) (w 0x12b45c88b8f0de5 0xf8c5438b5305ca 0x2674099812f07d6 0x15f446a82bd040a))) (q (q (w 0x19c433783c90b92 0x19ec27c89dd0ffe 0x1b94008800b002a 0x4ce5c98a3e825f) (w 0x2c31388b90de5 0x17c2372c011002a 0x11bc23a82e511b2 0x44005801508d2)) (q (w 0x4ca098c1350262 0x44005801508ea 0x2c1378b8c8017 0x6d43728131095a) (w 0x1eba005c12f0dd6 0x5653d85bf0f1e 0x2e00582a90de5 0x184097c43516bd)))))) (q (q (q (q (q (w 0xf94478889a8263 0x4d605c8b8a8267 0x6d616584950efd 0x2592234c3df1349) (w 0x1b8412746e5841a 0x19f431889508dc3 0x58423786268dd7 0x2b541438aca8eff)) (q (w 0x22e627a87289137 0x17c246cc40513b9 0x2244106887108ee 0x187c2e488f1057a) (w 0xf042fa84250c52 0xc7c1898319058e 0x17dc00582c11702 0x27bc256877e90e3))) (q (q (w 0xb0c163883900da 0xaf42df87b10016 0x28c30c406d8552 0x36c1c584108147) (w 0x15543d08ae504a6 0x135c110878f0f62 0xaf437085bf0b86 0x15442144118552)) (q (w 0x36c1c588ff049e 0x16da3bfc5550b66 0x93c053884392c6 0xf6c090821f00ea) (w 0x2d442128af1035a 0x1dfc2e186210572 0x147c208820b040a 0x192c315825710e2)))) (q (q (q (w 0x103c2fa88350f2a 0x10145bf83c10812 0xc4c18c831f0bde 0x17c430c82a90016) (w 0x11d423340758146 0x152c4f784ad0c4e 0x18ae00582c3058e 0x18ac325c77f0d15)) (q (w 0x1d4036820b040a 0x17bc15480a30be2 0x1d645c806d8c32 0x172415e820b0c25) (w 0x17bc15480750ce2 0x1b603687290c32 0x156a03ac3ef0369 0x130a051c0ad016e))) (q (q (w 0x6d6235846703e6 0x200a1f7c3c10739 0x17be1f483df0816 0xb0c16384750369) (w 0x1dfa315c00b0632 0x18e45a048718566 0x2a8c30c48b98f1a 0x1b44ba862b0c4e)) (q (w 0x2c18f83130632 0x11c409785f28c57 0x18416182c7135a 0x2546005862b0be2) (w 0x25d44a88b390c4d 0xc7c189831900da 0x189e31585f10016 0x1f6a315c8f112b9))))) (q (q (q (q (w 0x17d416282c1078a 0x13c433787d30fe2 0xc4c18c806d12ea 0x189c394800b063e) (w 0x17242be89888627 0x1354269881c8633 0xec2ea431f8a46 0xf74487830b068a)) (q (w 0x2ea01dc2d107c6 0x15c2291c8ff0f5e 0x1c722b8c4290eda 0xe722eac73d1582) (w 0x11161258a37088a 0x149e40c87970a4d 0x108c0ef82a30bdd 0x17be15f82b9084a))) (q (q (w 0x17d600187a714b1 0x140a313c3e50ee5 0x1eb427183370886 0x1e1a221c39b0742) (w 0x124439547a785d6 0x22cc20385eb0e57 0x1e9c02a877d170a 0x1d8421487ad85d6)) (q (w 0x1d2c0558001016a 0x1f6e38e876b0782 0x1c743ed80b90e79 0x139429782448fb7) (w 0x1f3c3c187cc8a5f 0xbac518862c8f9b 0xe841648ac6903b 0x10e424787730a6e)))) (q (q (q (w 0x9143a582eb103a 0x10a4275836506ea 0x1d843ab898b0a0e 0x22e221cc25714ca) (w 0x35c3c3857300b6 0x1014522874b05d6 0x1dac3bc8b450846 0x29943b080370852)) (q (w 0x31c06086c30c32 0x95c09b8439014e 0x10e60a88757029e 0x10f416682d51171) (w 0x10a43b589630c6a 0x35c17885730e96 0x20761e0874b0eae 0xbac214872b1171))) (q (q (w 0xb3454985e68e57 0x18b45a88303084a 0x1cac2df85db0c3a 0x6c5c2877d080e) (w 0x1dac40e82f10f4e 0x1d2c17587570852 0x15e200dc73d0782 0xe4c06b853f163e)) (q (w 0xd341488519014e 0x7f458682130a9a 0x18b612b86f30346 0x1b32395c34d0a99) (w 0x2bf42a689870a6e 0x20f2366c77104ae 0x139c366477d80c6 0x1df4316858d00a2))))))) (q (q (q (q (q (q (w 0x904395821302e2 0x2bf421c83c10de6 0x1a9c3b8847504ae 0x18c0b9862c8483) (w 0x1a9c12088070c32 0x95c57e8439029e 0x52a120c77108ea 0xc6a316c2450f3e)) (q (w 0x18a4040842501da 0x1b0c2bc857d0ade 0x18b405380c701aa 0x20612b847503fa) (w 0x108c203840b16a1 0x15ec2be85c70c52 0x29c06380d50d86 0x68a06ac05f0ed6))) (q (q (w 0x13a40b888bd0102 0x201c122814b0c32 0x17e2040c47504ae 0x17c06a808104ea) (w 0x1d2c00d87610482 0x5440a784390782 0x1dc438e873d026e 0x18410681848037)) (q (w 0x102c17387888103 0x1c2409b808081ab 0xfb42ea86c28103 0x101459640ed87b6) (w 0x6e00d80808297 0x1b92040c0a70dc9 0x1c2403081370cd6 0x90601989aa830b)))) (q (q (q (w 0x10e604b83550119 0x15be43f891901b5 0x28fa2eac28305f9 0x86444545f9841a) (w 0x1eb43a5462d826e 0x1d5c3b0882d0852 0x1dac23b8475032a 0x171424c86de832b)) (q (w 0x2e1456a820b1522 0x19ae20586788933 0x1540b6848101b5 0x18fc0f0845c8903) (w 0x9542da86e109b2 0x9560b589d3054e 0x2b7c3f484991595 0x12042ad88b304aa))) (q (q (w 0x117610c876b05d6 0x1542d1858b1089 0x17542b7887f054e 0x1d8417687730506) (w 0x65445a874b08ba 0x86431680ab016a 0x6560bd822b026e 0xbb406b81b90ec1)) (q (w 0x15ec2d1878f0456 0x11763b582190b56 0x20da1f7c37507dd 0xbb43b08a0b098a) (w 0xbc1f7874b0933 0x18e411581370066 0x15342d486330b46 0x1dc400d8185032a))))) (q (q (q (q (w 0x8ac24c44c58e7a 0x16a431985a30c72 0x18cc21488768933 0x18b62d587d30b52) (w 0x18640678a750251 0x1f4c31687610256 0x1d2c1ba83c10b56 0x2dbc35384c50932)) (q (w 0x20642e08137057e 0x6c0c281950a9a 0x1a9a262c73d0ee2 0x57c30c86810f16) (w 0x246c1208993014e 0x1172316c3fd0782 0xaf4214876d0286 0x1d2c17684990ec2))) (q (q (w 0x9dc13f86c30c5a 0x4dc2a684c50502 0x1dc40c281950456 0x18e400d87570e7a) (w 0x15ec2d486330b46 0x50e40c85c10b56 0x65606780d10c31 0x1dcc36187db1029)) (q (w 0x8cc1418281014e 0x4dc115821910fe 0x1dcc51786c288bb 0x138c43f82830502) (w 0x57c0e981d108ba 0x57e3ab822b026e 0x1b0c3ed83fd0741 0x8cc14182810ee6)))) (q (q (q (w 0xbc115821910fe 0x1d5c0a1815f0066 0x1cf43b8801b026e 0x5dc2ad8ad48287) (w 0x35c06d838b0156 0x1e3c3c6857b0b82 0x21fc2d185ab1032 0x1dac0ca874b02bf)) (q (w 0xf3c20c88fa83a3 0xdd448d8129146e 0x1dac0af42338782 0x32c4fa81a882bf) (w 0xc8c1cc83fb0676 0x8cc20c841711f6 0x1d2c1e083750252 0x8ac09b81d102be))) (q (q (w 0x6c0c2814302a6 0xc8a0afc7710e7a 0x4a444183990832 0xff41e08375032a) (w 0x2ac05a8b288353 0xbac240888b04aa 0x1d2c17687610432 0xa043b986c30352)) (q (w 0x50c0a9815f0506 0x8ac3b881370ed6 0x6e39e801b030a 0x256400d414389ea) (w 0x57e05381510e12 0x4dc053880d0e39 0xc8a0afc01b02be 0x26d41dd83cf06ae)))))) (q (q (q (q (q (w 0xd741db418586ea 0xcc0ca41a988ce 0x1cf40af8375073a 0xc0c4b4841c83a3) (w 0x50c33788d50fa6 0xe6c0e883db0592 0x1cf40af8375073a 0x8ce172830283a3)) (q (w 0x1cf41ba82c9077e 0x19bc46a801b11b2 0x4e44ad43578286 0x1cf400d815f06ae) (w 0xd5e48b870882bf 0x285c384445d88e6 0x6540ab81530e3a 0x50a24cc15f0036))) (q (q (w 0x584128878f0cca 0x11cc38e846b0432 0x7440af83b302a2 0x50e24c8761085a) (w 0x1174262cb251359 0x12643b08143085a 0x6c0e8815f0766 0x1843c8856a8287)) (q (w 0xfec1fa800c82bf 0x117604886a683a3 0x12663b08429128d 0x25a1abc3570035) (w 0x6d2083c091020e 0x62423541918322 0xefc0c88107032e 0x10a435387610466)))) (q (q (q (w 0x235421e89c1084e 0x13dc333866f0f06 0x6541648375026e 0xb8c1888339065e) (w 0x1d5a019c0330eae 0xcc1ab41078932 0xce39e801b0286 0x202c3b983fd073d)) (q (w 0x1fcc10c86c3014e 0x1a9a0c4c71d0c9e 0x3043c586190256 0x15f409c895b014e) (w 0x1962095c4f70ce2 0x1ffa0c8c1c9038a 0x8841b884df0796 0x13dc33385e90ab6))) (q (q (w 0x141b989dc832b 0x2b2c33d88ff04c2 0xb540c881950b3e 0x25244e8845b059a) (w 0x1d8408384290ae2 0x1dac0c4814f0256 0x17241ba83a3026e 0x19c42d6857d11de)) (q (w 0x19bc3e986650c72 0xd5c019875709ee 0x1639e801b0286 0x6a019c055129d) (w 0x123c3ab412b922e 0x148443f871d02a2 0x13d433885ad026e 0x50e38481ab0ee6))))) (q (q (q (q (w 0x1c7426981511249 0x62609b887f0a4a 0x11041d58301129d 0x54406387571152) (w 0xa0c144871d0d86 0x4dc1ed81430312 0x1e5c3c186710b5a 0x13d4332878d0cce)) (q (w 0x50e38481ab0ee6 0x29ac3ab81510e39 0x6263cb81370dde 0xf418080bb01b1) (w 0x23bc55b88ff04a6 0xa0c8c6710afa 0xcc2ad85870dda 0x6441538acb0b2e))) (q (q (w 0x1e3433888ef05aa 0x1da457b41918cca 0x93c1288add054e 0x10f422984db09b2) (w 0x41e3ab876b020e 0x28220c8c2890321 0xeac2878a1b05ce 0x41c0c889d90cd2)) (q (w 0x5443ab849d0936 0x23bc09b876b0456 0x19943c687830ce2 0x50c0c48797123e) (w 0x13d4333812b0e12 0x143a581ab0ee6 0x202a083c01b0e7a 0x41c38e412b8432)))) (q (q (q (w 0x1cf40d587730256 0x4dc00d80050e96 0x6e2168b82800b 0xe6a083c4170645) (w 0x7a4554412b87ea 0x50e03b885d07aa 0x6261bc80c10735 0x6460e181c10469)) (q (w 0x65610c80b11161 0x10920cbc9950b3d 0x25c421141c587da 0x10dc26c85de83d3) (w 0x1434473867d0c62 0x8d619087128467 0x18d2130c2ed0e25 0x2a8c13043018fa6))) (q (q (w 0x18a2130c71b0e3a 0x1abc10280550632 0xff42088787084a 0xb941618a2107b6) (w 0x12c09483b7019e 0x1c543658a73080a 0xdd41e0871d0e36 0x5ec190c2610e1e)) (q (w 0xaa4229871d0d56 0xaa438e43578e3a 0x167c325896c86e3 0x265451f820b040a) (w 0x1c542578a7307c6 0xd5c386871d06e2 0x1354557880286e7 0x1f3c3d887a112da)))))))) (q (q (q (q (q (q (q (w 0x82c102861f0c3a 0x103c47a89f3084a 0xdcc1cfc4af14e6 0xd5c386871d0e2a) (w 0x293c34b435786e2 0x187425689b286e3 0x1384285842513b6 0xdce2a0853b07b6)) (q (w 0x1ec43e983290cc5 0xae409f85bf0b8e 0xdcc13a829b0526 0x2ad4388437388ea) (w 0xf2e38689ff08da 0x12b44b68ad70999 0x1f4c5bb89b10796 0x171c3d888690cae))) (q (q (w 0x76c2df85c30b8a 0x225c14982b9027e 0x1c54365827503aa 0xdcc246870d11ea) (w 0x1c3c23a88b50552 0x1c741ab871304c2 0x281419443d58e36 0x130432f83ff0a7a)) (q (w 0x154a21ec48d095a 0x27fc4ed84a907fe 0x20ec18884a887ff 0x1c6c21e826f0986) (w 0x24434b443d8e3a 0x297c3d182e1005a 0xd7c29e84a907b6 0x6d44de85190622)))) (q (q (q (w 0x6340c58187027e 0x10f4231802502e2 0xdcc282888307fe 0x1c3c23a88b50552) (w 0x1c741ab871304c2 0xdc21eac3d50e36 0x6c40d786cb011e 0x10dc4bc8636811f)) (q (w 0x63404789db084e 0x1c442ff848d02c2 0x1c341b983d5094a 0x11d445a82a90a0a) (w 0xd5c389871b0e3a 0x261a047c2610e1e 0xdc60cf81b180a2 0x12940e785ff011e))) (q (q (w 0x1c341b983d503a6 0x11d445a871b0552 0x98438783570e26 0xf9c041408f8e3a) (w 0x23c3578565039f 0x1c4c23a88b50e1a 0x23e130870f06ae 0x288c164888d0bfd)) (q (w 0x187c31187cf0cae 0xd5c38983e7084a 0xbd44d441d38d5e 0xf0438d83991036) (w 0x20cc5a8437386ea 0x18bc2e487b10c46 0xb9418185e50bb6 0x12d41b982c9135e))))) (q (q (q (q (w 0xf041ba82a90642 0x5ec38a81d30e1a 0x1c3c1ab87130e3a 0x68a0e9c6af04c2) (w 0x12b451f81fd0362 0x11d441d846d0bfe 0x254a0d8c3570e26 0x35c21289b116ee)) (q (w 0x16c2bd87d30d22 0xed42db88ef00aa 0xc8615488f504a6 0x93410582050359) (w 0x172447782bd0572 0xc8638a832086e7 0x7dc0fc8085023d 0xf2c194826f08c2))) (q (q (w 0x98438785e50d22 0xd5c38982a908ea 0x16c4a143298e3a 0x23fc4e282050b16) (w 0x1724477857d057a 0xec41d983af0652 0xaa419081610362 0x5ec1e084ff0e1a)) (q (w 0x98438783570e3a 0xe2c2c5408f811e 0xaf447f89c5040a 0x1724477857d06e6) (w 0x74c074817b0e2a 0x6c638e83570552 0x264c5228a2100d9 0x33c5bf432986ea)))) (q (q (q (w 0x268a1b9c9b501a2 0x25b42a384d7035a 0x12b41e543b58552 0x82c10283b502c2) (w 0xca438683210822 0x108c212840507b6 0x6c42f286290d22 0x1c540e980e9011e)) (q (w 0x1c6c38e847502f6 0x98438783570e26 0xedc1728786811f 0x7a20d8c3750782) (w 0x74e03081b1080a 0x984387808f0dea 0x32e00380ca8643 0x29a2190c3210e19))) (q (q (w 0x1bdc18543298d56 0x2d2438a85ff11be 0x1c4424883210e22 0x12d43e7886913fe) (w 0x242430f8621095a 0x1bd438e842513e6 0x23c37a820d011e 0x15f414a86f486af)) (q (w 0x1bd453483b58cba 0x15c17943cb811e 0xaf21eac90f0616 0x172431184230a86) (w 0xf521ffc5e50c5e 0xf8c2ff859d0ba6 0xc84388871507ba 0x12b425a89ff07fe)))))) (q (q (q (q (q (w 0x98438e83570796 0x23c37a820d08a6 0xc8632d892084c3 0xd5e477863d0fbd) (w 0x1c7437a83b50651 0x1c42047c08f04c2 0x1e5c3d888e70a8a 0x143450c861f0c3a)) (q (w 0x16c1854261811e 0x1514501871105aa 0x1e343d8834710d2 0x143438a861d0c42) (w 0x23c13083df07d2 0x6c438f870c84c3 0x7a42be84050c52 0x6c60478061052a))) (q (q (w 0x151c34883570d15 0x82610484d085ab 0x13b207ec0e101f9 0x26404e83b907a6) (w 0x61405084ec813b 0x2741cd839d07a2 0x22ca04ec42d06ea 0xeda0c2c05b00aa)) (q (w 0x200a194c3c106ea 0x135451d43478eee 0x108c1ee833286af 0xee61658548873b) (w 0xf2e2168473151d 0x1c421e8c2fb0775 0x1bd423b8475046a 0xb9445a808f0362)))) (q (q (q (w 0x143450a41b18652 0x10d43114235811e 0x1bd438880610846 0x8d43898475147a) (w 0x6c645a81b1080a 0x6c60d888f9011d 0x291409480990585 0x3441e842358652)) (q (w 0x233a1e8c3750587 0x4e438c40e781ce 0x143447341398362 0xdd409c839a87a7) (w 0x6c44a687188273 0x244a09cc139014e 0x3c06541b187ea 0x3840fa82b08197))) (q (q (w 0x7d60908117023a 0x184c40781c30579 0x19c42e483d58552 0x1c6438a83ff89f2) (w 0x108a09cc1390782 0x27144594411932e 0x24a057c0af0822 0x70c309409380ee)) (q (w 0x10f609c871c8823 0x246a22dc2051255 0xdd41e08a21046a 0xf7c19989dc88c3) (w 0x12660c285ea88c7 0x53224dc1f70985 0xb820a6c42d08e6 0x2032254c02d0672))))) (q (q (q (q (w 0x762b380b5003a 0x29a40c184ad1539 0x75412444df841a 0x229a0aac1550896) (w 0x1845b141d586f6 0x2f4061831286f7 0x14ee0bf86fa8a4b 0xc8c22445438df2)) (q (w 0xcf419c89f48a8b 0x19c44778176867b 0x106a2a4c6650f1a 0x6ca20dc311062a) (w 0x160c2a880a306d6 0x154602a805b0afe 0x1154389842d09bd 0xc245348b8905ca))) (q (q (w 0x834404806102f6 0x19b42ca88d50cae 0xe0427c86710cde 0x154e2398b0089bf) (w 0x6c2073c22701cd 0x11f425041b186ee 0x6a617a81a88943 0x1f322b5c2e70cd5)) (q (w 0x48449f457185a2 0xd561aa8aea8aff 0xc4a2c3c8dd1425 0x544587400d801a) (w 0xa7a2c5c42d15ce 0x61406d429f835e 0x1544a980d68b2f 0xf741f280db00b6)))) (q (q (q (w 0x1fbc06b45a387c6 0x93a2efc0db00aa 0x28ea12ec25f04ba 0x296a12fc2a912f6) (w 0x95c53245ff817e 0x5fc0d587328c27 0x18c64b884248c5b 0x1812319c13711f9)) (q (w 0x190c31f88ef0d1a 0x84444346058552 0x18f603089868c6f 0x207c30084db10b5) (w 0x4d605c813d026a 0x4f63e78783108d 0x26b2300c4550fb9 0x2a9a31fc4e708e2))) (q (q (w 0x6d44d68311000e 0x22cc5ab464b885a 0x197e3f789be8c9f 0x81c143849d0f79) (w 0x101c3b2830e840f 0x10d224ec4230816 0x239438c466380c2 0x137c38c4669811e)) (q (w 0x5ec1da84d089bf 0x19a61068669091e 0xed60bd83b50e05 0x19ae1f2843d0e19) (w 0x2d8a33cc2e70611 0x12b41da89f30a42 0x19a4106871113fe 0x155a1dac061011e))))))) (q (q (q (q (q (q (w 0xed4389467d881a 0x87c4d143b59672 0x2de424e421f84f6 0x171c0b486818fa6) (w 0x5a610282bd109e 0x1882340c6810b8d 0xd2c24e86978efe 0x23c0b4821f0e6e)) (q (w 0x232c34046ab8e2a 0x1c5435585bf0b86 0x114c34946ab811e 0x1e3c3c6890c8d27) (w 0x20ec4af801a8d5f 0x60c5628161026e 0x163e03088690b1e 0x156c2c3889b1251))) (q (q (w 0x36c0568055030a 0x17242be879701ae 0x161e21286290c3e 0x262a335c66b011d) (w 0xc7a365c375046a 0x7c2c3431f8dd6 0x19ac38a86cd884a 0x23c21e866b8e1a)) (q (w 0xf9416985868dbf 0x14a415989088b0f 0x1b86212861f0f2e 0x29c10582870c49) (w 0xf6c1f483a11006 0x12cc2c3870d0dc2 0x283c35582a3054e 0x1c3c04787150ad6)))) (q (q (q (w 0x1a22c3c2c90dbe 0x14a42b685e9050e 0x172418c87971136 0x1094314861f0c46) (w 0x293415382a30966 0x1a606d80550716 0xfb41f285f50175 0xe2c02a806907d2)) (q (w 0x15542d980d701b6 0x283c2b5871510ca 0xfa42f44069811e 0x170c310889b084a) (w 0x21a455580688633 0x1aac2b58a0f0632 0x1c3c0478715076a 0x2db2034c5870dbe))) (q (q (w 0xfb41eb43b58512 0x163c32a43d78512 0x8344ff84ad14d2 0x103413084228adb) (w 0x177c18742618e3a 0x101c1b683a68b0f 0x163e0c2878686db 0x98438783c10cd5)) (q (w 0x1342034c08f00d2 0x71a047c20b0926 0x6cc02d855109b2 0x1a426f41c781ba) (w 0x10f438742618e1a 0xeb41c5880489bf 0x15661538558875b 0x602130c2610de9))))) (q (q (q (q (w 0x1604459816500ae 0x60624b820880af 0x193416c82eb097d 0x101c54885e90b9e) (w 0x26ec12642098816 0x200c2f489150c9a 0x93417388d2849b 0x784104841d07be)) (q (w 0xe0438a84d1098e 0x199c3cb867111de 0x60433787d311aa 0x1c6427a866d0cae) (w 0x29642cc418180d2 0x102c16c854900ba 0x19943c682e70cf2 0x3620f0c66f11aa))) (q (q (w 0x15c02e830b0046 0x296420e83df0bd6 0x19c42ca857d0e2a 0x1f4c46a86650f1a) (w 0x1bd427a81e10cde 0x94a011c0690e32 0x8040b184cf03ce 0xe9421585110966)) (q (w 0x101c54885cf05b2 0x1c540c081e10046 0x19c447786650702 0x19b432b866f11aa) (w 0x1a437a871909ea 0x13d433787d30eca 0x19a426f80690e32 0x1c3a011c2610dea)))) (q (q (q (w 0x1ec401181390b26 0x1a438c84f50cca 0x10f45b9402384c2 0x1c6a02bc0690e32) (w 0x8e13080570046 0x15e03487ff0e31 0x1ba202ec9c30b45 0x152405d85f50d26)) (q (w 0xfb44a780d70716 0x1e3402b83e507d2 0x19c433288ef0afa 0x8c0bd871509ea) (w 0x1c641d18b730e36 0x22542fa402380d2 0x1c6202bc33f06de 0x137a06cc06913ba))) (q (q (w 0x1ffa011c70d0046 0x1a438c802307ca 0xb441058a528273 0x168c56888db0692) (w 0x177c4d88647084a 0x23543e986570272 0x19c4337866d0afa 0x36438a802309ea)) (q (w 0x5e2011c0690e32 0x15440a240698082 0x61412e890281b3 0x134c51d413991fe) (w 0xd6c023417988ae 0x230453c824a808f 0xddc13280a48303 0x1dc44881bd0be6)))))) (q (q (q (q (q (w 0x1b6c08a807d00f6 0x6c413381bc822b 0x1f4089807b1122 0x44e038806f0db6) (w 0x26320d8ca251081 0x78643283a906ca 0x3ec0f0868b0361 0x44c08d8757080a)) (q (w 0x1bc03580f7022a 0x44e03880f30242 0x1cfc0d8c0d113ad 0x48408a811303c3) (w 0x3dc035807100de 0x105c448411381e6 0x2cfc30141158832 0xddc1bc82c51122))) (q (q (w 0x45439f898d09ce 0x1ea44d142018db6 0x9d4104ca25081a 0x1ec100811703c2) (w 0xa8413182b10eae 0x3dc07980fb0226 0x3ce03580710242 0x13c045c08b06c1)) (q (w 0x47417b81ef03ee 0x17cc07180d10026 0x1ac09085af01fe 0x1c408a807b01e6) (w 0x3d40d8811681ef 0x1c4090811501ee 0x1d5a07ac07b00d6 0x3de1fe87550cfa)))) (q (q (q (w 0x261456981fd134d 0x17cc08480490eae 0x48403d80f70b5e 0x22a084c06b01e6) (w 0xd3c04a408b8086 0x7dc0f5808b009e 0x4c084811d03de 0x16bc07f85f301c6)) (q (w 0x1ac038812101ee 0x3d439f807b01e6 0x21e1fa808681ef 0x50c044804103f5) (w 0x10603d810f0216 0x2261fe867d0ea9 0x3d439f804101fe 0x21c448835d0eae))) (q (q (w 0x3dc038812101e6 0x17cc04485ae8083 0x3d439f87570082 0x106079806b0242) (w 0x19f439f80e712dd 0x1cfa044c0e1022e 0x1d5c04481150cfa 0x38407f83fd0eaa)) (q (w 0x1bc36d8041037a 0x21c448807d00d6 0x106038812101e6 0x1d5c043cb130e7d) (w 0x1c4090811b022a 0x1dc063802301e2 0x1ac02080bf0be6 0x1ebc44e873e8113))))) (q (q (q (q (w 0x3c4090811701a2 0x17cc03b80c70046 0xa840358041017e 0x21a044c0890eae) (w 0x8c3ab8089022a 0x1060388041018e 0x454043c17f0e7d 0x226020873100e2)) (q (w 0x39411380fb0199 0x22440de85f30a36 0x1b6c03e807b00ee 0x224035807100de) (w 0x17cc0688086819b 0x33408d811d01be 0x104398806b0242 0x2bfc39f40cd8112))) (q (q (w 0xd3c02780e581a2 0x7bc0f5808b012a 0x1b6c3ab81bd16e2 0x6dc072826a809f) (w 0x1cc2027c757009e 0x1cfc3ab804115fe 0x2244071811701a2 0x1cc40388121009e)) (q (w 0x1bc06680890082 0x45c0678086809f 0x48402785f301be 0x22403580410e62) (w 0x29407c83d88083 0x17cc1bf826d04d2 0x1dc0868891037a 0x104088807d00f6)))) (q (q (q (w 0x1c40358089019a 0xe1a020c6db00de 0x2fc189404f87ca 0x135404d407d818a) (w 0x2b32043c40d0f82 0x22627a86710afa 0x22e01185651505 0x75204dc62d0e81)) (q (w 0x6bc54240a58452 0x1b2415f40cd8986 0x12b4219830a81c7 0x396238842d13b6) (w 0x39e0ff8adf1459 0x1be2078c56d0df5 0x12ac54240f38ada 0x3de176854c81eb))) (q (q (w 0x1b207cc2830fc9 0x95c06982990ef6 0x3ee4ca8a2680db 0x2b7c23d84d515c9) (w 0x1f3c20089df0366 0x16fc2e087b11032 0x208c1f180fb132a 0xdac2ad40ff85a2)) (q (w 0x17243e78a270366 0x18a430f805500b6 0xb4407f842310d6 0x10141b283b681ff) (w 0x18ac099892305ca 0x101c3cd410987ca 0xb2443c410b8a1e 0x43e143834a821b))))))))) (q (q (q (q (q (q (q (q (w 0xa0c26e84d50b71 0x123c14180b90bfa 0x1acc0bf86b48223 0x456141837a8227) (w 0x2ac0c2856b0bd5 0xafc13e821c822f 0x1f4c2e08683093a 0xa0c2d588190b5a)) (q (w 0x4ce1fe891a823b 0x18411684350c81 0xed43564143841a 0x1184053814a8363) (w 0x272c3c3414b9236 0x3720f0c06103d2 0x10d401185790286 0x7ae030873d03e2))) (q (q (w 0x7820fbc1f10045 0x1e6449941fb86ea 0x8063fd87090846 0x4c435b820d07ad) (w 0x1c2409a8756849b 0x7460e88a20826b 0x1d2a130c8bd0c31 0x834558426382fe)) (q (w 0x99e10c88ae84cb 0xac60bd84310269 0x26b41728119060d 0xb2419b8aa7000e) (w 0x23f409b801b0896 0x5ec1c080b900c2 0x1d5c238842d0a3e 0x83c26542c58562)))) (q (q (q (w 0x6c0ac80270122 0xcf424683370662 0x7b40fc80f5150a 0x195c325826f035e) (w 0x27fc25682c50b52 0xac43ab842d08e2 0x5ec11583810a3e 0x23ec00480a4804f)) (q (w 0x130454284a31576 0x29621681af036e 0x130c4d683111661 0x29407ac42d04de) (w 0x98c1c0847113fe 0x5ec0138773026a 0x169c3b940278456 0x21a43e9805c814b))) (q (q (w 0x197432a865b0afa 0x2c542fd86a680bb 0x4dc13a889709fe 0x1384378853f0a72) (w 0x12b424689db084e 0x1b0c02e84cf09a2 0xb44411872107b6 0x11d410c876b0de6)) (q (w 0x7d435341358172 0x15ec182878b00a2 0xb941d983b10c5e 0x23f441d85a90b56) (w 0x12a409b817103f2 0x27d422589830592 0x2e423a83810de6 0x5344ff842d04c6))))) (q (q (q (q (w 0x19720acc0270e12 0x1b0a0fac4cd1632 0x208c39083db02b2 0x7d424689f50592) (w 0x4d43ab89ff095a 0x9c38480a50172 0x7e43c5845c826b 0x16ac197826f0af6)) (q (w 0x64c47e82e11076 0x4dc0a9818f030e 0x10b44fa844b0952 0x1c2405c84750702) (w 0x1742674159804e 0x12b40ac86b11046 0x4d453280b90ed6 0x178209ac0270e12))) (q (q (w 0xf6c29f82750576 0x1d5c35884e11046 0x11d409a89ff13b6 0x9c38480a50172) (w 0x208c02e84d0814b 0x7d425689ff0d62 0x1dac05c80a5091a 0x18d446a803a814b)) (q (w 0x109c411843700ba 0x27fc4ed87570d62 0x98c1d1876b08a6 0x2e4013870908ea) (w 0x208c02e84c68077 0x2dec170405d85a2 0x6d400d8889004a 0x2d3c47e8341026e)))) (q (q (q (w 0xf744b185c70b56 0x1c2423a838107c6 0x29410281fd004e 0x1d5c21685a70ee6) (w 0x2e401d84ad00ba 0x18cc00d41358ed6 0x208c31482c90b5a 0x1743ab8135084a)) (q (w 0x2e43b5803b095a 0xb244fa86b08077 0x130c0b88370826b 0x2d3c47e8341026e) (w 0x1dac4b185c70b56 0x2e441183dd07c6 0x2a342ee8ab482b3 0x9d4149829b0576))) (q (q (w 0x276c3ab84e10a7e 0xf6c361815913fe 0x123409a88230e42 0x2e42d387730076) (w 0x7f4013870908ea 0x7c2013c0a5040a 0x98c1d1803b8ada 0x208a052c0270046)) (q (w 0x12b4053805d0fea 0x1384274846d048a 0x2a3c17d87570d62 0x1b414c83cb02e6) (w 0x95c131876b0a9a 0x11d40138023104e 0x157202ec0a50e12 0x162c57384130052)))))) (q (q (q (q (q (w 0x1b6238842d104e 0xe04036856d0e11 0x9e013802304c6 0x1d5c036c8210e15) (w 0x17436183e7004e 0x8940608248804f 0x15e431786bc80bb 0x296053806101ba)) (q (w 0x184c0118283143d 0x10143bc8422826b 0x1d2c0c7c46102b3 0x8c09a87730002) (w 0xe5405287090c26 0x9c39e86f3014e 0x3dc28140a58592 0x29448d874b0c26))) (q (q (w 0x4d6013873d08ea 0x98207bc22b01ed 0x73409f41f58052 0x8940fa81a1034a) (w 0x2314123824b0446 0x1427f80f70046 0x45a09fc02708ea 0x7f418d86251422)) (q (w 0x73650782830ed6 0x283c2b585b30631 0x7d610c82831346 0x83e2e386290bdd) (w 0x15bc2bd857d0382 0x67c02880db0636 0x7340fa825102c2 0xbb410c87730506)))) (q (q (q (w 0x4d409f88270046 0x143b5870908ea 0x1cf4052891b0e96 0x5f412840a5804e) (w 0x15cc2b7831b0f1e 0x1843b980db0506 0x4d6011821905da 0x29209fc4071455)) (q (w 0x782052c2c90c7a 0x1cf40528391071a 0x1064194417d804e 0xfcc4c8822385ea) (w 0xe441c683970a9a 0x91e013873d014a 0xa0c24787c70a51 0x8c17682190ee6))) (q (q (w 0x2941c883db0c26 0x2502130c0270e7a 0xa4e24787830f2e 0x1c2421f877311c6) (w 0x1d5c123874b04c2 0x91e05283db0592 0x11c422585330a99 0x141238261885a)) (q (w 0x1af2123c0a5004e 0xf6c16482930bba 0x7843a54293814a 0xac61498773087e) (w 0x28f423a87570e12 0xe341c882470a06 0x91e013873d014a 0x1dcc1fe80b10d85))))) (q (q (q (q (w 0x9c39e80a511f2 0x10fc3b94247848e 0x1c240be82930e96 0xe4412380230c26) (w 0x1d5c013873d014a 0x294013800504c2 0x1d5c1c682b082fb 0x140c23a8709147a)) (q (w 0x1cf4052839102fa 0xf041cc40a5804e 0x58c520417d86ea 0x17a44018acb12e6) (w 0x81c507891f062e 0x1dcc3cb862f0c52 0x10fc2ba85790afa 0x1dac0bd8061052a))) (q (q (w 0x83a103c56b0eae 0x15bc2bd857d0282 0x5840cf805101b6 0x7d414181cd04a2) (w 0x8c17682190ee6 0x4c60988756839b 0xfa43d7822f1411 0x7d42b58a0f023a)) (q (w 0x8643b9848f01f2 0x11d4413802305da 0x1d5c3b581310e12 0x9c00280a50036) (w 0x1c240f88258823b 0x1d2c45a882d08ea 0x29400d873d023a 0xf4208ec027000a)))) (q (q (q (w 0x4c6013873d0782 0x1dcc31485ad0f6d 0x86447d83f90842 0x2fc0118a330d86) (w 0x4c430c86450132 0x1bcc3658405079e 0xf6c1ba80050036 0xf0405283ef02fa)) (q (w 0x1b0a04cc0270e7a 0x32401180c50c1e 0x1cf405283ef0132 0x184c0e64099804e) (w 0x6c3ab876b08ea 0x1d2c0138005014a 0x8ac07641318132 0x10fc09a82070ee6))) (q (q (w 0x29400d81310e12 0x2643a58027000a 0x10941f08b5081db 0x15ec2be85c70c52) (w 0x21d436180a701ae 0x15ac011854d055a 0x29400d876b01ee 0x3b408e84ff000a)) (q (w 0x2643a580270e7a 0xd2c1538168804f 0x171c49e4099893a 0xa1c2ba857b0f2e) (w 0x1f4c1518098814b 0x3b62e389050d02 0xae207bc2a3043d 0x36c07681690272))))))) (q (q (q (q (q (q (w 0x26431488ef0afa 0xad456540ed81ee 0xe2c0bb80ed054e 0x23bc2be878d01b6) (w 0x3dc04c86290c3a 0xfb41448ace81db 0x4c613a8ad4823b 0x4cc4c980c50625)) (q (w 0x4e613f8b08826b 0x131c2698afb0ca1 0x89c50e41698f0a 0xd5c1c241cd8a32) (w 0x16c447787cf0d22 0xaa401341f5914a 0x11c426080f4840f 0x4ae1bb812a81eb))) (q (q (w 0x1be2107c6170035 0x1abc2df421f85a2 0x91e57d8572844f 0x1c1a043c2a9010d) (w 0x1c0456a426195c2 0x2ab424242899096 0xddc59a84668527 0xac61cd83a109ce)) (q (w 0xb7c0138ab3170d 0x1b4c06483750742 0x62430982e50626 0x1bf41008706856b) (w 0x103451283a88403 0x9c10082bb83e2 0x26b413a84fd0886 0xdd431f82491536)))) (q (q (q (w 0x904275836509ce 0xad430986d30192 0x1eca0c4c1890626 0xaec37d8b610ff6) (w 0x11c4309836506ea 0x106c08f4201804e 0x11bc0268049008a 0x6dc138826d0986)) (q (w 0xc4418a83350a3a 0x8e411e82e309da 0x1c100898b0732 0x12628384710312) (w 0x13612681b10df9 0x35c3aa86630af1 0xed4383404d809a 0x18f20d8c6fd0d5a))) (q (q (w 0x13405383a10592 0x10fc5c3404d8362 0x11c4026c613009a 0x262c2758122847b) (w 0x48c063823c8247 0x184c02484fd07a2 0x1262388189000e 0x262c06382c30479)) (q (w 0x624003804909ce 0x2ae4101404988e2 0x1a5407b856b141e 0x24ea091c7010e0e) (w 0x18406d85790c16 0x72c0df80910246 0x114147824902ba 0x22f4192816102ea))))) (q (q (q (q (w 0x139c171833908d6 0x262c1d082b109d6 0x2e1c21f804d018e 0x62400380110c26) (w 0x1160c483d10092 0x2874225852b0a99 0x140c1cd8239047e 0x111a091c42d0a12)) (q (w 0x6a0aec4eb071e 0x14fa0e5c3a1047e 0x6f42a6829102ba 0x13ac0e5838f02aa) (w 0x20ec0ba812309c6 0x14242818045085a 0x460c480110092 0x11644c83230395))) (q (q (w 0x10fc024c54d0a05 0xbe41bb8045170e 0x184c008818905f6 0xbec02640458402) (w 0xe6c06381890022 0x11c40914011808a 0x11b2008c0450022 0x44011404585f6)) (q (w 0x36009800c8023 0x111406484190469 0xfe429b8b87001a 0x184c2a6843f07e6) (w 0x2c28388990c8a 0xdd45c340138a12 0x184c2a68013087e 0x8c28388990022)))) (q (q (q (w 0x13631881b08027 0xfe45c382230019 0x1914026843f07e6 0x2872026c61307b6) (w 0x27d4225838d046e 0x11c4216852d0a66 0x4c0268a3d0a9a 0x28f2009c0230022)) (q (w 0x1e641e9404d8a9a 0x88c0438b868247 0x134322800d004e 0x4c1fe83f507f6) (w 0x8c309801107b6 0x1bf408487068023 0x184c1d181f10df2 0x13f4297401388e2))) (q (q (w 0xdcc2a0853f0186 0x29cc0b48405091a 0x61418541098532 0x15e43c7862f11fe) (w 0x12d42d185eb0ae6 0xf8c1ee86ad0212 0x1bf45b082d107ce 0xf6c0f887010df2)) (q (w 0xe8c23886130016 0x23c06c40138026 0x1c943e785710cae 0x109430f8623003e) (w 0x8c0f886f9043e 0x7c437e401f8746 0x44009801e81b3 0x184c23883a301b2)))))) (q (q (q (q (q (w 0x1cc2009c0270046 0x426030817f025e 0x184c0098b870a86 0x4e23880110046) (w 0x8ca006c0170019 0xd14181412f891e 0x1b320aac6530bba 0x15b4084415d87ca)) (q (w 0x8c30980110a86 0x4242b68b868213 0x8c30980110a86 0x5d626283bc8213) (w 0x36c2bc862f0609 0x4c02441898056 0x6c625a8a728093 0x23fa0e5c9970bd6))) (q (q (w 0x261c0c280ad1086 0x87c1f183dd0396 0x7c438086f916c2 0x8c1d180d9003e) (w 0x8c08486130022 0x26c452e401f804e 0x62206cc94500a6 0xb2425480290122)) (q (w 0x6c4808a8103f2 0x2a8417282f504de 0x10141b9817502ae 0xaa44ff84ad14e6) (w 0x7c21681090016 0x440098049004e 0x83a008c0230c26 0x21ca009c471085a)))) (q (q (q (w 0xb44097401f885a 0x1024187404987ca 0x177c03a845f081e 0x15f43e787970f62) (w 0x1c7c314861f0c3a 0xea4206802680eb 0x434185410986ca 0x18bc3148109084a)) (q (w 0x15cc2bc857d0f1a 0xe8c00883c301b6 0x12741f480568213 0x15e3c6878f084a) (w 0x188c32b808f01d9 0x17a414440ed80c2 0x15c1f482870b7e 0x283c07684250132))) (q (q (w 0x1c0438386fd01ee 0x424030805b00aa 0x15e2298a010ad6 0xa54383867d004d) (w 0x2ab401340998ae6 0x15c280809901db 0xe8c1e186c5018e 0x3b202bc0230022)) (q (w 0x264008805709f6 0x8c02b84ff126e 0x15e00883a30786 0x26649b84ff0d89) (w 0x26423a854d104d 0x8c00883a30786 0x21a44e7405780ae 0x176418786210596))))) (q (q (q (q (w 0x23d42d185df084a 0x200a076c2a916ee 0x26c4102820b04ba 0x171c31488870572) (w 0x2ddc076857b0afa 0xaa447a878f0f62 0x18742ef88e881db 0x1be447a80ed0ae6)) (q (w 0x114c01d82a90e02 0x8c04c81098046 0xec01140998022 0xf0403a86f88077) (w 0xec37d87010e0e 0x9c02b80110132 0xb1c0b980448077 0x2602022c47513b6))) (q (q (w 0x3744d08573080a 0xbec0d18051007e 0x2a3c1e1403f82e6 0x153202bc0c70a4a) (w 0x34c18940758532 0x68c54f854d05f6 0x7b426086d908d6 0x15e02b860902e2)) (q (w 0x15da03ac0750489 0x9c154803f03fa 0x29c06385250786 0x12b402b84e900ea) (w 0x8c41382570022 0xf0a01fc03b08ea 0x31c06180bd008a 0x13a403a80110046)))) (q (q (q (w 0x209c12b803f13b6 0xee01d84750046 0xfe1d18109004d 0x9342038b4b0d81) (w 0x7a44938317087e 0x18bc03080d501ca 0x15ec2e385790cae 0xec14a857d0c52)) (q (w 0x171c3808b50808b 0x36c2be86290af6 0x114c3c78003030a 0xe2c4803b0d5a) (w 0x35c06d80a90309 0x1c042f580030ae6 0x2832001c03b0d5a 0x9a02bc40707c2))) (q (q (w 0x15c00183eb010e 0xec02286ad0ad6 0xc0788b868007 0xf0401f40038046) (w 0x228a001c0110006 0x2b2406b403f955a 0xa4c022c5bf0ae6 0x2d2a03ac2a9155a)) (q (w 0x2d142118727081e 0x1c92043c5bf0c3a 0xfac1668903030a 0x2d2c105820504f2) (w 0x1e3c47f88870572 0x21c3d8883316ee 0x165c2f540998552 0x171c2aa87d3168a)))))))) (q (q (q (q (q (q (w 0x2ddc41980990b86 0x21c3c787b111fe 0xaa403a873f0e86 0x1d401f86b480eb) (w 0x270c2d18424807f 0xb442b985db0c3a 0x1acc35d86b701da 0x21c5b4842480eb)) (q (w 0x61439640878c3a 0x1cc404c85eb0b86 0x10945a283e70e6a 0x20cc5bb878f11fe) (w 0x26615480870f62 0x82c10288570efd 0x18a431085c9110e 0xaa404387b10132))) (q (q (w 0xf041d1845300ea 0xc23a8027007e 0xf0a01dc0110076 0xec216801f0826) (w 0x209c12b80110a9a 0xe00184750046 0xa008c15d0e61 0xa040ca401f9496)) (q (w 0x7740f28a3e8077 0x1d619389ce807f 0x10945bb85d70bce 0xaa401d8833144e) (w 0x43a1851f08a6 0xf0c1c080030456 0x18bc3e985bf0d22 0x16d42db878f11de)))) (q (q (q (w 0x27d200fc027003e 0x21e238842d14de 0x20ec0c38b27013d 0xc11583590982) (w 0xddc28b8a1c8133 0x15142518974813f 0x73204fc229013e 0xec408f40a986f2)) (q (w 0x130c24d81b503f2 0x8ac04282290142 0x11c4216801f0006 0x1cd4431408593fe) (w 0x19c0e18277138a 0x16b444382b910a6 0x28ec34885c911de 0x142c12382190552))) (q (q (w 0x5ec0ed83af143a 0x4dc01384c3036a 0x342518013019a 0x8ac229808503aa) (w 0x27fc25683c10006 0x21600f8471085a 0x2140db84c313fd 0x14f427f81a4810b)) (q (w 0x21543f5827503fa 0x7cc0de85190432 0xc4404384a50016 0xc4c0a9801b0052) (w 0x20ec0b083cb06fa 0x1fb423380f5004e 0x7c1e08471085a 0x28604280030456))))) (q (q (q (q (w 0x7d43f582110d35 0x14cc50081030122 0x12a401480a107b6 0xc4c0a9801b0592) (w 0xc44043821906fa 0x12b441d8161004e 0x3d41e5835f06a6 0x11c421687ed08ce)) (q (w 0x214001822b0782 0x4845ba4029803e 0x35c06d80b90116 0x94408d85b70af6) (w 0xa41388a1d04d2 0xd741af81bd0a32 0x119c252816103e6 0xc443f680871076))) (q (q (w 0x10b4238800b010a 0xf0400182190456 0x176403a4029803e 0x109421180fb16ee) (w 0x1f4c2df86910696 0x9dc13f82050c5e 0x16d42db878f11de 0x86445288550fd6)) (q (w 0x9dc43140758552 0x8bc4e282b9010b 0x1e3c40c857b0b7e 0xfc52585b10b6e) (w 0x22e1548075010f 0x410c845302f6 0x1cc439a80030456 0x28600f83c10052)))) (q (q (q (w 0x405081eb0df1 0xa439880030456 0x1b5200fc01f0782 0xa602d85671232) (w 0x9c00f807f0005 0xa605a8028803f 0x4229808b004d 0xc10c87350456)) (q (w 0x2860b2815e8117 0xc341a183f1083d 0x15f417982cd0c52 0x18414a8787130e) (w 0x22cc19f86110bb2 0x22c3ba80ab0142 0x147c10c84530052 0x3a4001822b0002))) (q (q (w 0x288416182c08053 0x7c005837502fa 0x22c3a180748117 0x8ac0008453004e) (w 0xff400f89930006 0x22c401f80848117 0x1d0c0b782a90eea 0xe840be80a7007f)) (q (w 0x8ac000821908a6 0x2160138003003e 0xfa050c2771161 0x138c40a80a707a2) (w 0xdc04289cd145e 0x410c84530626 0x7c4c980030456 0x10c4045802707fa)))))) (w 0x6f 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1139537711398051893),(1,16711999540),(2,11073994836),(5,163),(6,14631420108),(8,1026937271662493796),(9,1121523316177871012),(10,8389115957),(11,119860593524883),(12,702641815212294172),(13,1121523316177797284),(14,153939748495365),(15,139104932913369),(17,1474612),(18,136904701436071),(19,16711999614),(20,76473745609622075348918356),(21,11275468809),(24,8560320698774942154901),(25,991239),(26,4697956372),(27,626472924034028561904155263077),(29,4161183773),(32,1026907036435193956),(34,226505636954141),(35,15436669071),(36,69827377799253),(37,999917878962176135),(38,1135044010799046872),(39,1531292598487629844),(41,18790817799),(43,6107619357),(44,153935184994309),(46,959370086870974611),(51,1387155418031472676),(52,126455515504777),(54,55531511914525),(57,7600851279873414643848),(58,4685950432363592196134),(62,117108525670534),(63,8523522101),(64,81916368027656),(65,753684),(67,2576128493783425566187830122971175),(68,8120868893),(69,9335174024612136853542),(71,24696889389),(73,7674638256168252833927),(76,616566381405268551173303271589),(77,1139537163924217958),(78,4685803661178187157829537433280644),(79,2821360088036730068000627583332313302966616150),(80,279255616047169556),(81,222656809050118),(82,154489773064237),(84,9335092958719332802707),(87,871594417150231155637328453650),(93,25389360799403214108672004),(101,98966516703367),(105,1139511872942481555),(106,5839118344),(108,871594416375395851898580181010),(113,60480387776560),(115,14906410433264178602025),(119,6174179336),(121,9187519006129589125204),(123,1024059),(124,68726255484981),(125,11806488222607281324085),(126,6936818032816577216652),(127,4685950431813769273364),(131,8449613206687674122437),(133,563009333223972951),(135,15089999660526044921902),(136,68726255427637),(137,117661972529180),(138,8389042217),(139,32039855025575893429035017),(140,22078980104),(142,8389115933),(145,1589840495839584348),(146,6247244619348885847475056300572676),(147,16913375373),(148,1121518367436087446),(149,986407079945412756),(150,1837528577726980174),(152,222122825195626),(153,9335174015816043831444),(154,76473745542069733964357766),(156,314470321581096005162399907893),(157,1333121018059104264),(158,1878056575655247892),(159,22951977047),(161,572012681570361365),(162,10773132750418941878276),(163,10773348923201055662084),(164,6004316229888901275515296751599620),(165,9187469458837173714985),(166,1139537714687090857),(170,228705666981956),(172,1826836),(173,8560320698775009263749),(174,8389476437),(180,572017633064165444),(183,69822545502228),(187,1540401502701559815),(188,14094924830807067254854),(190,1121517267924459716),(191,712789),(192,574473397238435683150463410340),(194,26642366473),(199,9187469458837173714964),(200,1387137825576951828),(203,38387305910391852656607276),(212,70126220951342823417462991),(213,139102516093015),(214,307041168527758110209454997532),(216,69825297244222),(217,1531279404348096532),(218,1044962122311254214),(220,51509735027116656624840287833053896708),(221,188025011888198),(222,102266259734690),(226,23623344157),(227,7221379702755242727682439632977940),(231,5704491028),(232,7969952822025702842501),(233,136903627808809),(235,15906668685),(240,118761685925929),(251,125350097354793),(253,118761685950505),(255,175930383654953),(259,16711999551),(260,69824827342908),(270,224857241894961),(271,954855486757838888),(273,1121523315238412495),(275,176477455302718),(278,15975119085003753037832),(282,75263823593770421912248452),(285,9482765988851342614706),(298,463918595072999471),(301,16644513833),(302,20804247611),(303,69827176546364),(304,1134999475543580712),(305,14362329173),(306,1657393389731881001),(307,169333179719700),(309,999894785526513806),(313,136349106503689),(318,1711436585125765173),(326,1720444884831576111),(330,2293801),(331,1139514621721690274),(334,1720444884832018511),(335,138551150108828),(342,77682819084262887344480413),(353,1040450275608510599),(362,4686022494356817559590),(364,12102523333613953056838),(366,4685896367176086364180),(375,1612345298226176079),(376,6912925703),(382,279256165802983460),(383,126457663250566),(384,2924897),(391,1837526928123871308),(393,9798992004),(395,193536058826760),(398,8523538473),(399,4612172463818771497045),(400,28724535406),(401,1031444175731146949),(404,1121518367436087494),(406,56630687875110),(409,38085074455495893823635532),(419,56826647010265992777535161801512435756),(421,1842030525603495980),(422,76471347307691621823561876),(426,4239536171769933726358021562695837),(436,186923084324932),(438,50583642497094),(441,8523395679932774629508),(449,3088476),(452,102762421355449467036540948),(453,2293765),(462,871547872731354200024461983820),(463,4685950432913750925374),(467,423388948346847302),(470,6937277362911205770398609581899794),(476,186922681647181),(485,1040457422433755271),(486,881443836964103230413219414052),(490,175930384261226),(491,8389001245),(503,1121514519011033236),(507,9335169515514481582200),(511,8523817066),(513,4026925097),(520,544993833189351473),(522,12913288357382778961998),(535,15436906723),(540,7637744768020833730696),(541,124826276807624029391618052),(545,77380587629354832205881492),(551,4021845121114304888878),(556,196819494387759),(557,7464194161232339864679396426522668),(560,9187478468785342161058),(561,311998673296368284967564329036),(562,208915598762037),(564,208915598770267),(573,1819524075560099884),(576,6912622599),(579,126451018555440),(580,4026867732),(581,38085258972478975867797580),(588,3911115110478942191625),(590,1837662170403127383),(592,37480722248663321169739820),(595,311994441502579288907440308268),(604,1603474988169183309),(609,16040706222),(657,93694850352376715713495044),(658,99516339626118),(659,15385147558008749203492),(669,117659019157544),(674,71335183677961896652873934),(680,1531384958538129417),(681,1040457422299537541),(682,3449113),(683,69827377741911),(684,1751958533391728684),(685,222652312633348),(687,2629652),(688,15385147558008749203476),(689,2629724),(692,59377789141040),(693,712783),(699,4161142804),(701,3514649),(702,3547417),(703,544757697290689814531754999892),(706,3350821),(707,10330654112321578319948),(710,75264155684703894810968198),(711,26642792466),(712,26391030841364),(714,3547433),(715,26644512786),(717,117661570228358),(718,1769972933713313868),(719,1819512527466643500),(720,6308667421),(722,2531348),(723,8389304373),(726,3547445),(733,222653050953734),(734,8389361709),(740,3547457),(741,572013783833624614),(742,1819630178432040989),(743,3252549),(744,3318085),(746,562984041838952484),(747,3318087),(751,27449819221),(753,2941257),(755,307041169708493863709275947036),(756,1824016129241759820),(757,1783483732595425356),(758,3318111),(760,756685010740740136),(763,1134987379439861884),(764,7382482985),(767,990910679572783251),(768,945889557857544497984099115047),(770,24093122670),(771,32988906012692),(773,3481897),(775,434205),(781,963850593599782998),(786,4026925076),(787,138546921578581),(791,3481929),(792,753705),(795,21475876881),(796,3383655),(797,486444291670458436),(804,2621487),(807,106389383227685944030183428),(811,3481969),(812,8120664112),(815,30830781623002576042762246),(816,1117012568181407864),(825,1035920279111000104),(826,66524480446484),(827,3137917),(829,8120680508),(830,8523849815),(831,3121259),(834,210015244632123),(835,564567156693471044646867304605),(843,1589828946739183660),(844,633901773084911518937859129489),(849,846847712375011670240518324253),(852,1837526928325255246),(855,227054990180414),(856,125352781979717),(862,22012264489),(866,1153060607123431581),(871,210015244501051),(872,6308945927),(878,227055460081702),(881,178677753569324),(883,7248248880),(886,188023401275411),(907,3910984488494408310790),(913,68726725247036),(916,1116972980930379896),(930,1612356293946564646),(936,202317521887277),(941,24696963117),(946,23623344205),(954,454892702778335252),(959,1896073721400377388),(960,572008835427319837),(961,3416421),(962,495455339417452612),(963,573448),(964,51682885550088),(966,3383639),(967,3383607),(969,4161183764),(970,5704761397),(971,3416445),(974,2293909),(976,1720444884832018494),(977,6174523409),(978,27717001310),(981,180326685523973),(984,3383679),(986,572025879401390172),(987,1387177408264028189),(988,56630687735837),(989,175924880678941),(991,69825901223998),(992,51683221233746),(993,3137889),(994,3137630),(996,756690505009790997),(997,75264081708555524902273188),(999,3416405),(1000,423388948212629524),(1001,3514721),(1002,23689936956),(1003,6308724777),(1004,1121523864994226360),(1008,88521223159824),(1009,180326685581382),(1010,68726255484988),(1011,3137857),(1013,69822344200230),(1015,224855832305670),(1016,8120885333),(1019,3137905),(1020,3023207),(1021,117659019239464),(1022,1153060608666992819),(1023,991324),(1024,3375198),(1025,32039854985043497118449708),(1026,262474421489161483201370275844),(1027,959370087072440467),(1032,9445872513898734067869),(1033,77380587498732848208527522),(1034,9335025395928627650708),(1035,1044962122310992038),(1036,3416373),(1041,50583239688212),(1042,3514709),(1044,1612358492500041798),(1045,3449209),(1046,1153058408234655928),(1047,770056),(1048,8120680496),(1049,210015244476478),(1050,507921),(1052,572017632124321840),(1053,1121523316177813670),(1055,572025879065509936),(1060,1445688469291941908),(1061,21475328041),(1062,21476286524),(1063,4161142822),(1064,1139540462862303411),(1068,32039854985043497118474284),(1071,4058770141607484588068),(1072,102770058275970783923052564),(1073,262474118076930293647676858374),(1075,202314233544749),(1076,3449161),(1078,202317522313293),(1079,1117015317564457080),(1080,15532635925162337091628),(1085,563017029939593276),(1086,68727664771132),(1087,169328817643556),(1088,20804182054),(1089,139102919516317),(1090,1071983720074371111),(1091,21475876912),(1093,29140413874196),(1095,50583239802900),(1097,170428463489062),(1099,1139514621251829917),(1100,1121523316177961144),(1103,2810167),(1104,115465624213971494951698470),(1109,74961370777936233655091320),(1110,69827377799260),(1112,279256165802983444),(1113,218254266122244),(1115,1035944471051493460),(1117,563017030878871612),(1119,28253405252),(1120,1022420481855627428),(1121,22013321257),(1122,1022418282630906004),(1123,4686022494356817879087),(1124,1130533264211607716),(1126,195719848419405),(1128,981897982156013608),(1130,3514697),(1131,118209647976595),(1133,202316515500080),(1136,6493974569610130817159),(1141,18790817812),(1142,6174588996),(1143,3547447),(1145,1720545490481061935),(1146,69825095966782),(1147,222122824515613),(1151,20804255763),(1153,1783483730447679532),(1154,21542658055),(1155,7382745136),(1156,7248511024),(1157,193522570059861),(1160,46733807820820),(1163,991273),(1165,1121517267924459668),(1166,7674638254518985392264),(1171,3014763),(1174,1117010915222388856),(1175,3137817),(1176,8523595838),(1177,1711437685778587708),(1178,990910129816453128),(1179,1139527816062607517),(1180,20804149295),(1189,1612345298024915023),(1191,991240),(1194,77380587498732848476881044),(1195,38085074455497543091077196),(1196,8120508436),(1197,990910129817288852),(1200,1116978477548609557),(1201,3514388),(1203,8117535783463230546077),(1205,1121522215793655977),(1206,1720444884026376251),(1211,238052791263291),(1214,1531274456948449348),(1215,4161241108),(1218,8523538480),(1220,11807177273346980290566),(1221,8412688192243149996164),(1223,9335047913926496157736),(1226,1824027675187732556),(1228,193522435866653),(1229,26391030841352),(1231,6308397064),(1233,4161241138),(1240,23623016525),(1243,572024230268092508),(1244,66498484090639526938181777),(1248,22012264465),(1249,193536058843204),(1250,2293767),(1251,4665486585927598045061330173493350),(1252,1603350193599430733),(1255,12102532341912853659716),(1256,1612482187558142031),(1257,170431214927919),(1258,6287809451552326234636451158573060),(1262,991326),(1264,1477236208819552264),(1265,1603411766250586180),(1266,563001636642512956),(1267,14942362657544404156492),(1268,69521204589670402033369222),(1269,111225750692527104674349132),(1270,196819494387791),(1272,3022940),(1273,7382728752),(1275,1616862092127354942),(1276,972895731307823254),(1277,76473745537565033214967956),(1278,7859128219301800099880),(1279,136905171460325),(1280,1153058409308528824),(1282,25703596140),(1283,1819630178432172085),(1287,8389353559),(1288,8389238844),(1290,69827176489054),(1294,1126026915805282482),(1295,4026966036),(1296,990910679573217413),(1297,186922681532445),(1299,1819630179841818677),(1300,85770363379733),(1303,9335178530960543547549),(1305,972895731106570390),(1306,382840057213919282),(1307,972894631594926228),(1308,62568921720526574835605640),(1309,210015244730478),(1311,7382482992),(1313,999917878962151559),(1314,1121518367436087431),(1315,1040453574143393927),(1316,4095641104608263618604),(1317,20804788277),(1318,2293777),(1320,197370860421158),(1322,1153060607593439420),(1323,1130525566757953671),(1324,188022797295635),(1328,24696963089),(1329,138554371571901),(1334,8523817013),(1336,1819630178432155689),(1337,69826371108926),(1339,9187514498681872752846),(1341,175930249560117),(1342,18791178293),(1343,202318663221295),(1344,16040706225),(1348,227055460081726),(1349,69827377815605),(1352,1783483732931043404),(1354,24696938537),(1355,1333091880732368901),(1356,227056332455986),(1361,8523669591),(1362,1720444885033345086),(1363,76170886956420412948971652),(1364,7305658333200229924999),(1366,1860114204956024919),(1374,202318663180336),(1375,1842030525804879918),(1377,1319612968828518444),(1381,222108462866476),(1382,18791178269),(1383,6174523452),(1384,180326282944580),(1386,222122824515644),(1387,32039854985043497118474286),(1388,85770363445333),(1391,1819512527668027438),(1393,1603338098971279396),(1394,1720444884831682607),(1396,6494042131851214160008),(1398,76472675441733133644497041),(1399,14315123785353289572356),(1400,981897982155915292),(1401,8120680495),(1402,991279),(1404,18790645767),(1407,8523538517),(1409,1139532766214004893),(1410,423386197755600916),(1411,8523317268),(1413,21475344401),(1416,202864056565808),(1417,8523538485),(1419,8523317298),(1421,6308741137),(1422,262471399174571904334505017373),(1424,28522168368),(1425,3547285),(1429,9445872513899338244253),(1430,6308569108),(1431,24698003497),(1433,29139809837076),(1435,126450683011125),(1436,6912925737),(1437,56630687735849),(1438,1441321209106374676),(1441,810733704968315012),(1442,23622950941),(1443,2515281262251981704483688128094214),(1445,11806393638217872670749),(1446,1139547061006074044),(1450,224853684822022),(1452,15790890358139135819805),(1453,314468809833471633321831546924),(1454,139103723774005),(1456,11274805288),(1458,262473817026211139640973705260),(1459,1950087778931122184),(1461,128452943622035570413912140),(1466,116557896908809),(1467,210015244378174),(1469,70126147164344535259332741),(1470,15053106172380773466188),(1474,6912983127),(1482,180326819815492),(1483,1531274456545263635),(1484,3514591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752834 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x163437d81430ee9 0x1c51084e706ea 0xc11580010432 0x2c5a003c027003e) (w 0x1c01b82750432 0x58401383fd0006 0x32003c0290116 0xea014c3f307f2)) (q (w 0xfe35a80378552 0x86403a81e1010d 0xaa401d86bb0552 0x9c01f837508a6) (w 0x8ac000801f000e 0x81c01d403f8006 0xc003803f0d66 0xfe04e8322800f))) (q (q (w 0xee154803b0005 0x1adc09980a70f25 0x8ac000873f0076 0xee01382a90006) (w 0x166c0db800f013d 0x3e21681b50986 0x6f40b980a90c35 0x400784c1102e)) (q (w 0x10b400580030456 0x3e2a9814d08e2 0xa4189803f02f9 0x3c1ba81a90796) (w 0x22644ff82590aa6 0x8ac01d842d08e2 0x3e00f800b0006 0x2dec539840506e5)))) (q (q (q (w 0x2c0da8a81004a 0x96421680010e5e 0xaa444c80030456 0x11c44ff84ad004e) (w 0x1c0078731003e 0x2445ba80da804b 0x16dc189802d0af6 0xdf400d818d0316)) (q (w 0xd7c04c883b1496 0x9417a81a906a6 0x9644ff814d0796 0x10b42388899004e) (w 0x1c007872f0e62 0x7c001822b0002 0xc03f80268003 0x1cba000c001000f))) (q (q (w 0x2c4c013400f8b4e 0x8642d287b68037 0x183c001401f8162 0xf0411181d0804b) (w 0xb0c2fb402d86ea 0xf04000898b017e 0xf04026802d06ea 0x1c39d403b8002)) (q (w 0x1e00086c10076 0xee00385a70005 0x2742ff83fb002d 0xcec0be40178626) (w 0x2741918af10a8a 0x6a400580170032 0x10b41e083750aa6 0xbf200bc3cb08e2))))) (q (q (q (q (w 0x662258137040e 0x1a6a01fc0010a99 0x1c8c10883db0afe 0x12342568a6301c6) (w 0x54c01880130896 0x10b400182830002 0x1a6a026c9ff08e2 0x7f41088193123a)) (q (w 0x49c07180130662 0x10b4000848d154e 0x644ff84ad08e2 0x1acc026803f1402) (w 0xec10c83cb002e 0x10b400380030506 0x1f64079401388e2 0x8ac238801304b2))) (q (q (w 0x4e012803b0006 0x108c13e846908b5 0xa0c2478a110ad2 0x171432b85c10f2e) (w 0x1cd453d85c70fa6 0xc10c85d50282 0x1ada00bc731040e 0xf6c0168529091e)) (q (w 0x29c3cb891b1316 0x81c53d88b10b82 0x4c00b83c106ea 0x1c10c803b0506) (w 0x2c5a003c003004a 0xc009c2190506 0x1c0008749004e 0x12dc5028ae48003)))) (q (q (q (w 0x6c0014007855e 0x95c01140018002 0x5e33b89328007 0x133a00cc2a30ab1) (w 0x5b44c4401b90b2 0x814105825d035a 0xaf415c8a4b04a6 0x962e488ef0afa)) (q (w 0x1814012869102f1 0x12bc172870116c2 0x9638480010dfe 0xb62013ca210be1) (w 0x224a016c48f092a 0x13544db403b91de 0x13641c48066807f 0x1f3c33885ad09b6))) (q (q (w 0xffa026c0b90cce 0x31c01140758e02 0x147c130828300ff 0x21e380815c810b) (w 0x21c383408b8df2 0x49204cc6f9010f 0x16b415f8191040a 0x18a402d80550b92)) (q (w 0x29dc2028423133e 0x29c18880010e02 0xf041ba8a37010a 0x158c5b082b8813b) (w 0x8c06386ad07da 0xdd451b8085013a 0x27638380990782 0x200c314840b1331)))))) (q (q (q (q (q (w 0x1e7402b857d014a 0xae415f81df0546 0x31c35683ed0abe 0x1bec38080a7010a) (w 0x29641d6409f8046 0x18a430e857d0f1a 0xc9450787010846 0x29637d80010dfe)) (q (w 0x2b52054c0010ce5 0x41205ec70104c2 0xac03881210262 0x2f41fd87010f0e) (w 0x283c380840b0bd2 0xc9404f80a50152 0xae04e86fb0e0e 0x36c2b586ed0931))) (q (q (w 0x170c3c68555141e 0x1c1c380802b0b7e 0x1bfc04e86fb064a 0x163c2f5402b8002) (w 0xbac19287010ad6 0x27e00086ff0dda 0x27c052c3df06d9 0x27e00086ff05d6)) (q (w 0x15f406b811701b5 0xbac052809f0c1a 0x437f83250e02 0x86c0ef8346813f) (w 0xf7c53d82bf09ba 0x1e342e38231167a 0x15cc2bd88190ac2 0xaa054c2830aea)))) (q (q (q (w 0x27437d8707013e 0x18342be85968057 0x2b44028a910756 0x223c50787c1016e) (w 0x437f83250e02 0x1be438383e506ce 0xae04e86fb0056 0x4a4519841711a1)) (q (w 0x4c011409d86ea 0x1c2404e80d113fa 0x1c1c04386f90056 0x15f431481c4810f) (w 0x2a41f48560813b 0x274356409f8aea 0x1c0404f8023018e 0x21437d80010dfe))) (q (q (w 0x35c053853b0df2 0xf040454085814e 0x2163838085010e 0xf3c043c41911a1) (w 0xca417288ec8117 0xfbc164802b0116 0x21404c891b07b6 0x21611280228057)) (q (w 0x1e22045c9e5074d 0x37204ccb05022e 0xfa404c409d8152 0x22e17580a50116) (w 0x26628783df10f5 0x2a60008aa30dfd 0x1bec38487fb0aad 0xae2056c7070056))))) (q (q (q (q (w 0x6ac39a40b7844e 0x90c01140bd8ece 0x31e1228022817f 0x8a066c2490045) (w 0x30c01140e38496 0x30606080228187 0x8a064c0c90045 0x54401140e5829e)) (q (w 0x3c614c802281db 0x8a079c8110045 0x230401140f5852e 0x42646280228207) (w 0x8a086c8d70045 0x1a1c011411792ce 0x47e4aa80228237 0x8a092c9c70045))) (q (q (w 0x24dc01141278d8a 0x34e0698022825f 0x2d0a098c34d0045 0xab401141418456) (w 0x53640380228287 0x32a0a7c5250045 0x60401140cb8456 0x8e02e802282a3)) (q (w 0x17639c80010e65 0x55e0c188850611 0x1faa08cc1190615 0x4620afc16b040a) (w 0x200c05a805b059e 0x1ec447f868513aa 0x102420782190f1e 0x4b208cc4af14e6)))) (q (q (q (w 0xae421284c7157e 0x4642df861d0ca2 0x28fc539820b081e 0x86415484af02be) (w 0x1740bf87408233 0x57e084844c825b 0x2622087c27b021d 0x15f406d80550c92)) (q (w 0x59621286290b92 0x21820b8c73507fd 0x97a0bac8190f9e 0x5e615489a309ae) (w 0x24e42078b451005 0x9e42b9878f0f4a 0x1d0c4bf80d7050a 0x1a444198629014e))) (q (q (w 0x15dc15486b51646 0x6b20bdc2a9014e 0x24e412e84dd009e 0x15cc3e7878f049e) (w 0x35c2bb81c30aea 0x29c03f872f12fe 0x108a027c0e90e86 0x83455e4181932a)) (q (w 0x10a416887848307 0x5c5524187895e 0x135c5288744802f 0xf9418f418985aa) (w 0x64577418b891e 0x636154839e8033 0x2d6a0c8c211147d 0x64e15c81ff0f76))))))) (q (q (q (q (q (q (w 0x10ea0cac3e11639 0x103436e81bb0c02 0x21a0d1c7b10f1a 0xfec4dc4087882e) (w 0x1d603a87088353 0x9a0dac2c915a1 0x106406880cf131e 0xf041ba83290776)) (q (w 0x242013c0750e0a 0x2984267869503fa 0x12bc41486390ca2 0xcbc37e80010dfe) (w 0xe6402183390646 0x21c384898f05fe 0xf041ba84170832 0x4013804705ca))) (q (q (w 0x1ab2013c0750e0a 0x11841ed83fd02ca 0x1c143638701004e 0x1d4382802b00ea) (w 0x1c1405486fa804f 0x9c015c70900ea 0x12bc5b0854a804f 0x13240e482b68087)) (q (w 0x1c043bf40478416 0x172c0b580470d16 0x12bc346865716c2 0x1c2402186910b92) (w 0x13c43d2866480eb 0x1bfc00087050e12 0x1ac0618104810f 0x1d603a80868123)))) (q (q (q (w 0x1724382870107a9 0x438284f90ce2 0x174c4e740a98e12 0xd2c354818c819f) (w 0x59601386f90e02 0x82c0e48b11099d 0xaf20b2c4af02ca 0x13541dc88030416)) (q (w 0x17243e787b11476 0x131c32e86530ca2 0x1be43808b6102ca 0x59637f84af004e) (w 0x5920c6c9b113d5 0x2a403a8409081e 0x6ee3d88684836f 0x72638284f50cca))) (q (q (w 0x1a3c32b87d30319 0x2b428f86850d1a 0x1be4204840f0392 0x63637f84af004e) (w 0x12bc1558205147d 0x6340db86ff0393 0x1d603a80a90862 0x2a614681dd0e89)) (q (w 0xeda0c6c75111b5 0x1d43844025804a 0x6de4f884c680eb 0x102434281c902c9) (w 0x437f8043095e 0x1ec441584f10e0a 0x10a0b2c61d0c42 0x18740b287b1081e))))) (q (q (q (q (w 0x6e207801a82cb 0x1340a280210365 0x1f3c21b844109b2 0x21a026c6670f06) (w 0x25f41e480438086 0x1ec433387cf043e 0x1d437e84f90cca 0x2bca043c0270df2)) (q (w 0x1320a2c44f0556 0x195c0a28a7f1586 0x27820a2c4f90cda 0x109c2a8846705ca) (w 0x1e0c3e78437009a 0x13633788d50cce 0x134248859d019d 0xa943d084ad0dfe))) (q (q (w 0x1c040a285150d0a 0x235433287b10746 0x9c37c84f90cde 0x23a026c0750dfa) (w 0x23e27c866d0cae 0x23c0268ad10085 0x13bc23c821f010e 0x19bc46a86650f62)) (q (w 0x9c03a86fd09f2 0x4dc57140438e12 0x1a2427f8783017e 0x13942858547004a) (w 0x150429f847b09c6 0x108c1ed8405132a 0x12442498165084a 0x1c242578785091a)))) (q (q (q (w 0x1c04056818b01e2 0x1bf437f8429043e 0x10c38280750002 0x3fa012c0270df2) (w 0x1be438087090172 0x9403a86fd004e 0x134c4f1853e804b 0x9401540438a16)) (q (w 0x9c3e486f8804b 0x1bf410f8911004a 0x1ab401386f900ea 0x2cc0e34025804a) (w 0xcc57a8988804f 0xe401e89e08057 0x3840eb81008073 0xf628c83fd145e))) (q (q (w 0x13602c855b01cd 0x9403280630e51 0x7f4106808d00b3 0x18e43d888a080eb) (w 0x98c39e4087895e 0x23e26e888e811b 0x23c12782a90e95 0x2cc06b85730f1e)) (q (w 0x1cbc078811307ce 0x21c2df8886811f 0xaa40008741041a 0x13e027817a815b) (w 0x241a01fc03f0fa1 0x15e2059c4af041a 0x164406e84551642 0x33e1068061006a)))))) (q (q (q (q (q (w 0x1d040b380ad0e95 0x1f2a056c0250002 0x113c0b0873f01da 0x25b405484c70e8a) (w 0x18e43d886570a8e 0x102430e862303fa 0xd04539842513e6 0x1d043a584af0052)) (q (w 0xf6c05680030002 0xc1e185068153 0xfac56b40dd815a 0x14545678a3f081e) (w 0x97c1548a730a26 0x1d0c13a80f503b6 0x1ad43a586d7095e 0x3740008741025e))) (q (q (w 0x151a073c0ad0006 0x142c24680ff940a 0x12bc054853d0a82 0x43a080dd0e96) (w 0x2a63a582a901ce 0x11c2a5896d032d 0x195c2df869110da 0x93c2da878f11de)) (q (w 0x76c07682170e7e 0x13c09880e3018e 0x1d0425786d70e86 0x1d2c15480030002) (w 0x21b44014047815a 0x217c3c1820b0ca6 0x25b45bb844f079a 0x13e21484af1066)))) (q (q (q (w 0x28fc0b4820b16c9 0x1f9c02740dd889e 0x3b439f82a90572 0x43a08743026e) (w 0x13e0ed82750e96 0x1cfa073c4770895 0x1ec45bb80e701ba 0xae428985150b7e)) (q (w 0x1d0c08482a904be 0xc0008741095e 0x1ec45bb80dc81cf 0xae428985150b7e) (w 0x37625782a904be 0x23c228839512d5 0x1d0c06e873f08ee 0x39c00180010e82))) (q (q (w 0x1b5c07a81db009e 0x2a402382750a6a 0x462023c0ad0e96 0x1d2c00087410e86) (w 0x2e43034047808e 0x23e0d28024809f 0x122a054c0ed0049 0x1e8c58d83dd07c6)) (q (w 0x139406340ad8322 0x39e4b5802481bb 0x21f2076c1a10049 0x43a0411387da) (w 0x516464853e8263 0x290a05ec17f0179 0x26c09641658832 0x4b60a181268137))))) (q (q (q (q (w 0x231a0a1c47f094d 0xaa410441698976 0x42e1ef810a82f7 0x920c5c2150049) (w 0x11cc012419788ee 0x69610980248343 0x920ccc1990049 0x18c012406580ca)) (q (w 0x396072802480c7 0x920b9c1730049 0xc012415382a6 0x6760ce80248007) (w 0x920cdc19b0049 0xa0c04f4025833e 0x67e054844c813f 0x71e1f4849f0e45))) (q (q (w 0x7260518b970ab5 0x72e3b180010eb1 0x2b520e6cb2f1699 0x12c426341d19092) (w 0x316062823483ab 0x56a0ebc9e913f1 0x54e0d0842d02a6 0xb9420289f71051)) (q (w 0x75a094c9f90252 0xd0c1d4415b86ea 0x18c47041d78756 0x7a6376818483cb) (w 0xc3a0f5cb390ebd 0x70c43341ed843a 0x7c601080188387 0xc4c10b80e50199)))) (q (q (q (w 0x434068824f029e 0x7d652b831283e7 0x25403880790019 0x82c0dc40798126) (w 0x19ec32c86750546 0x7457a821911de 0x7627986710afa 0x10e40ec833106c5)) (q (w 0x2aa2049c06f012e 0xbec0b9806301a2 0x25e04981bc812b 0x5ce18983c70095) (w 0x522018c1030061 0x2a5c0f381e304ca 0x35c1438585021e 0x83415e8659093a))) (q (q (w 0x19c42ca857d0b92 0x19b432b866f0fa6 0x28c06b410389f2 0x18c03283128147) (w 0x1961f6838280c7 0x25620a4c1b50665 0x1cf20dac061045a 0x11fc51d41d995b2)) (q (w 0x7bc13541e38906 0x28610d80a083cf 0x29ca0d8c40f0361 0x4e605082dd0272) (w 0x16b40518b3d1595 0x18a402a85c90afa 0x7be05c8423133e 0x28a0fcc0b9143d)))))))) (q (q (q (q (q (q (q (w 0x2b7c267865d0afa 0x1d8424081f90566 0xe8c0f783330692 0x1e4c15380010432) (w 0x281a0fcc76b0172 0x1542e4857d0146 0x2e4211899f0c52 0xbc03d809683ff)) (q (w 0x384189806300ea 0x41408081e501be 0x198451f807103fa 0x7fc19983410692) (w 0x2b435288830242 0x8641d188b104ea 0xf8c0fc87630172 0x1c600583db07ba))) (q (q (w 0x1d610c82b30c0d 0xafc57c80a315bd 0x133c32e85c90afa 0x7bc199834900ea) (w 0x7e43b18071054e 0xf8c1ee83a30172 0x200c25b8a3e80e3 0x1fdc0f1407583da)) (q (w 0x5bc03a407b924e 0x2e415481b10142 0xf8c1ee807100f6 0xf740f6857680e3) (w 0x1d605c80a107c6 0x133c32e857d14f9 0x13e10c804f0566 0x1ee2f48abf03a1)))) (q (q (q (w 0xf7403a840f0271 0x25e15480b907c6 0x20e434881dd0075 0xaa420784bd0a96) (w 0xf7403d86a88077 0x1f5203dc21907c6 0xec30a8423157e 0xaa42f383f1081e)) (q (w 0x28613989348077 0x2b63b181190eb9 0x54c35282750d31 0xefc49688351346) (w 0x291c006807d05ea 0xec192886f1106 0x147c1ed82190552 0x153c1ba876301d2))) (q (q (w 0x2b403887390ee2 0x25403e403b8ee2 0x175c4e782c912b6 0x1d742e48869144e) (w 0x28450a86290c42 0xc3420485130846 0x1d8c1ed83a30076 0xee3b880710e72)) (q (w 0x174056c7350231 0x22fa038c0710e7a 0x108c1dd862105ca 0x5f4164840501a2) (w 0x2c1e0837508c2 0xec03883c1026a 0x183c35f403b87b6 0x1aec04b40718076))))) (q (q (q (q (w 0x6a04bc1d907ce 0x1ec432b86850eb6 0x168407d85bf0b8a 0x1acc39a83e107d6) (w 0xec0ec8097116e 0x56a00dc0710002 0x246c51081410196 0x400d83750782)) (q (w 0x6e1ed803b00e2 0x1dc201dc1a10895 0x4e00d876f0026 0x2c48d80a7031d) (w 0x840dc407187b6 0x21fc13382a30416 0x16b453d82bf13a6 0x86414185c911de))) (q (q (w 0x1cc40cb84488043 0x109c21482c9091a 0xccc4a589c303aa 0x18a4321865d0846) (w 0xe8c01087350bca 0x1cd402e83df07d2 0x2a2c009807107ca 0x4c03883e500ba)) (q (w 0x29240278794812f 0x279c02740cb84ee 0x2e410c8a3503a2 0x13c13f80ca809f) (w 0xf74000875f0ece 0x1c404b873b07c6 0x454009c01b0026 0x13e20c81068037)))) (q (q (q (w 0x2cb2038c22d0c51 0x28409081a9014e 0x1afc43787d704ea 0x25e1ed8013080a) (w 0xb2435e8b670bc9 0x18403e820d12b6 0xf6c3ae8097148e 0x25e35f83750026)) (q (w 0x8b44ad85e51185 0xf6c10680cf014e 0x25e04b801300c2 0x4c04b80b11665) (w 0x212c13a81cc812f 0x15e42bd86570b8e 0x25c39c80b911d6 0xf6c009801b0ede))) (q (q (w 0x25e05c80ce8037 0x1ec03a81a71595 0x2e41f183dd0bd2 0x1ee005814a80eb) (w 0xd4596834300e9 0xf6c03d805d0172 0x6c00087590026 0x2ac4e2804c80eb)) (q (w 0x60c32e85c90afa 0x29c48d87350e7a 0x1d400d801307b6 0x25c03a8013019e) (w 0x24a009c0750026 0x37c0318313005e 0x484576810103ca 0x1bc0c5829b035e)))))) (q (q (q (q (q (w 0x1ac189401b8016 0x1360d28ae8805f 0x1cf2037c4af01fd 0x24bc34240758c4e) (w 0x24e3e2829c80f7 0x25e305862f02ad 0x1dc2050c0b10105 0x109431488ef1496)) (q (w 0x2c0de40cb8026 0x386005889681bf 0x204a07ac00b01e9 0x2c57640fb8016) (w 0x406005835481ff 0x312082c00b08c1 0x3f406f400b8016 0x25a026c04d01c2))) (q (q (w 0x10245b54097895a 0xb441658623081e 0x2b4399403f807e 0x2b606583c10002) (w 0x2b4062c0b90105 0x31439e40ad8026 0x32c1e08013015a 0x3f61458112815b)) (q (w 0xfe212803f1045 0x13742c1814700cd 0x195c1c381c90386 0x1542d687cf02ea) (w 0xb4c314861f0c46 0x208c21280ef05a2 0x41e009808280cf 0x1094067820d00e1)))) (q (q (q (w 0x3ba038c0610e66 0x403080710172 0x1d7c456874c80e3 0x2a089c0010ec2) (w 0xdd440a80a702b2 0x2e00080a10d72 0x44c050c1970a05 0x314399800b0a9a)) (q (w 0x464361400b8002 0x4cc08c873c818b 0xaa403740c5818a 0x11f4241876b0227) (w 0x29c05880c48267 0x2b40058133020e 0x19a058c0130196 0x19e00980b10172))) (q (q (w 0x1d5a058c1330231 0x284058877301f2 0x4c00580670a9a 0xae2005c0ad0196) (w 0x17242b0852703e2 0x16f421286290c3e 0x7ec03840678506 0x2b406580130016)) (q (w 0x4e24787b48017 0x1a60ce8069011d 0x1c639985a70ebd 0x179c19583270f09) (w 0x1d745518746811f 0x2c3a3876f16ba 0x10343b840a18ee2 0x1d1c2ab800b0e8e))))) (q (q (q (q (w 0x2863b880a10016 0x15ac1878b551609 0x10b401d40ad8da2 0x2d5404f80d68077) (w 0x15ac3c3830f00aa 0x27202ac2eb014a 0x2a44187818516aa 0x27617580a50816)) (q (w 0x1dca04fc5c915a9 0x1d243af80a59546 0x2a8c36140b18002 0x2a8c35340b98d72) (w 0x1d82062c69d0d42 0x11c05c80370f72 0xde05080010016 0x1d2428680fd0d69))) (q (q (w 0x7c05840cb8e96 0x2c01b80cb0172 0x19a00fc0a10002 0x11c3a440378fca) (w 0x2c60008b3680cf 0x40403940b99546 0x1e4c03c80770542 0x140422180a700fa)) (q (w 0xff400d81210332 0x69407080fa80f3 0x66c03c802480fb 0x6203cc3fd00fa) (w 0x222c312843104fe 0x37c053803d0f26 0x7f40d280ff01c2 0x66090821907fa)))) (q (q (q (w 0x640cd84fd0049 0x2c0c062801b00f2 0x14028805b00be 0x1e1c0b084050ed6) (w 0x5fc000832d170a 0x2c417580b907fa 0x28400f800b00ce 0x28403380b1014a)) (q (w 0x2cec05840198016 0x64050800b00ce 0x26c551808c8033 0x19c0bf873b0002) (w 0x6600c800b0142 0x28400087411516 0x1b8c00a401b8016 0x12c40ea818d005a))) (q (q (w 0x19741ef833305d2 0x1d0c01080370bca 0x1d0400d82831422 0x2c00c83810002) (w 0x8431440158142 0x1d0c3a080150846 0x2c00c80a10002 0x2b544828b54802b)) (q (w 0x17a41878283143e 0x28400087591422 0x102c20380190506 0x19fc232401b802a) (w 0xa0c5088055003f 0x6e00a801b0032 0x28400087590159 0x6c04c8a11002a))))))) (q (q (q (q (q (q (w 0x22a010c0190506 0x2e1401040258506 0x75200ac0150036 0x240a00dc2ef0ff2) (w 0x2ac459809d038e 0x120412a80f7016a 0x861418219143e 0x5600a81150031)) (q (w 0xbac16c809f0bc9 0x2a442e785e90506 0xa0c20584071422 0x1c42d3801f170a) (w 0x9200fc0010a3e 0x7c08887350042 0x284000807105d6 0x6400a800f0a3e))) (q (q (w 0x103c049400b8016 0x564318880801f 0xaa4151876b0066 0x21fc15c81c103be) (w 0x16b447785c90cb2 0x6600584f50ce2 0x5200fca6d0015 0x7c3b5803315ea)) (q (w 0x23bc00c827f04ee 0x5600584f50ce2 0x12042ad8adf0039 0x35c4e980b50156) (w 0x15f44778219124e 0x13d433686570ce2 0x6d200ac0150016 0x5427b8671041a)))) (q (q (q (w 0x6ac3b9400b8016 0x665238312802b 0x2df200ecb450301 0x4ac191401f87d2) (w 0xa1413c81948043 0x1dca012c6e71212 0x5ea016c76707fe 0xce4c282a90822)) (q (w 0x21401185311439 0x1ec40f183fe8047 0x8a01bc4f90cca 0x17442e640238016) (w 0x236c1a1820505b2 0x49c3618b451696 0x1ffc4ee854f0792 0x19c42e484ef0702))) (q (q (w 0x195c33787d311aa 0x2c3b584f90cda 0xb60168431006e 0xdd416f804f0031) (w 0xe54027804a8033 0x304064831306ea 0xe4c0b2403d8016 0x30406483130052)) (q (w 0xc073404b8016 0xf040fd804f8016 0x16e016876f00ab 0x5e202fc3c1009d) (w 0x12340db407184ea 0x33408f87fd07b6 0xc840a240798016 0x29c01e804b12c6))))) (q (q (q (q (w 0x1d74257807100f2 0x16c054805f0a9e 0x6201ec00b005a 0x68401d819f0046) (w 0x2a41ba803d085a 0xb43b8800b00b6 0x17240c9402380be 0x27cc32e83eb01d6)) (q (w 0x12bc0c1840f0812 0xee10680cf0166 0x221c2fc80970b89 0x1d74216803d8552) (w 0x153c09386bf0076 0x2c10680610ec6 0x1840b3899a8077 0x58c0ca404b841a))) (q (q (w 0x3bc13c82850686 0x83424480350b22 0x1dc201ac061105e 0x8c016805b0076) (w 0x2002011c02303a6 0x2a8c3ae81a1155a 0xb40118747081a 0x15ec1f58b588077)) (q (w 0x1dc202dc0d70106 0x1dc201dc02d0076 0xb40118747063a 0x144076402d8076) (w 0xee196878702c2 0x18742be838b0345 0x19c20684230c52 0x19c18e802d0046)))) (q (q (q (w 0xea028c02d0046 0x2ce40548003032e 0x8c033800b05d6 0x40288761005a) (w 0x43c00f4023805a 0xf7c0a48116805b 0x1ffc4ee876507b6 0x714361876b11aa)) (q (w 0x2c27a866f0fa6 0xccc1a080208077 0xf6c1ef83c50742 0x1ffc01d89dd0eca) (w 0x1dac0e286c300fe 0x13d433787d3006e 0x2b52010c00b0046 0x75c24e85e9021e))) (q (q (w 0x2ec110836f1532 0x1d944a7838b02ee 0x172403280d715ea 0x1f4c338857d11de) (w 0x19943c6813f0cde 0xe04028c00b09ea 0x7b2010c0210046 0x1254204869112ee)) (q (w 0x1bc41f8a15154a 0x6c428687630eba 0x68400c819e80bf 0x1afc086805f085a) (w 0x8401182a9023a 0x1d1c01087710016 0x19f43b840198042 0x6601080190046)))))) (q (q (q (q (q (w 0x240c291889f03d1 0xa1c06d838b01ae 0x3dc35780b70ae6 0x18401e405f85d6) (w 0x1d742168771041a 0x6601080190096 0xb6c531402180aa 0x13c00c403d8896)) (q (w 0x843a0804b009f 0xf202ac0190002 0x8c28f815f0212 0x7f4034403d8016) (w 0x1fc35a829f07ae 0xc0cb8151007a 0x4011851f0152 0x2c010801900aa))) (q (q (w 0x401087410096 0x171c42640218032 0x35c14f857b00d2 0x147c01e80a700fe) (w 0x54413a80010046 0xc0cb804f0152 0x2ce401ec00b0032 0x43c373404f8042)) (q (w 0x14840b18055803e 0x18c4201856b1336 0x13bc0e5802100c2 0x64027803d041a) (w 0x58404340198046 0x1cf439a80328043 0x10640b9402382fe 0x47c25180c3001a)))) (q (q (q (w 0x220c0788b4d14aa 0x360058019021a 0xce00c81710e79 0x641ed800d00e9) (w 0x22436187ff0a9e 0xcc05480370e96 0x70c565403d8016 0x28c538820d1062)) (q (w 0x195c01e8053152a 0x19c433685c90afa 0x64011803309ea 0xce48585868047) (w 0xf6c1f2800d0edd 0x1ce457f87470a9e 0x22aa006c7710032 0x153c1548b2b03e6))) (q (q (w 0x1ce40bf87470ee2 0x2c3b780f10032 0x29c06684e509d6 0x109431488ef0106) (w 0x1dbc1e380f1001a 0x2c01180a90032 0x1afc4b081ce801b 0x8c00c8739001a)) (q (w 0x31c09b8080801b 0x3c40f084eb017e 0x5fc3a3876f078e 0x96c03080190e72) (w 0xf60058023001a 0xf435f89610069 0x343b180190e72 0x1ce43b1815d0046))))) (q (q (q (q (w 0x38a006c0190046 0x26c401940238062 0x170c2e385550fa6 0x2c00c80228063) (w 0x2c0548003032e 0x23fc5bb80d88047 0x1e3c3d885550fa6 0x23d42df85c30b8e)) (q (w 0xce10682a9110e 0x7f42df80210339 0xaa445b8a3f0572 0x2a400c80010e7a) (w 0x8c13a81970006 0xc2010c00b001a 0x16fc3d881e316ee 0xd613a82a90572))) (q (q (w 0xc28280f10a99 0x2c0068023032e 0x7645148082807b 0x8c0108035007a) (w 0x860258019001a 0x1ccc01180350ec1 0x1d82011c0010032 0x72c39980230066)) (q (w 0x13bc00080190042 0x2c05f400d801a 0x8600580cc8033 0x302011c00b01c5) (w 0x2c06440338016 0xf600580f0806b 0x3d2025c00b01e5 0x2c086404f8016)))) (q (q (q (w 0x196005811a80a7 0x7da034c00b0359 0x2c092406f8016 0x1d6005812680e3) (w 0x4b203cc00b01a5 0x2c0a6407d8016 0x206005812e80ff 0x30a042c00b029d)) (q (w 0x2c04840878016 0xe00580028113 0x392045c00b01b9 0x2c013408d8016) (w 0x2e0058102804f 0x35a048c1310e8d 0x6042cf40938ae6 0x2d1405740978eca))) (q (q (w 0x19204cc7d312c6 0x196006803d07fa 0xce01980350625 0x1e3c2aa88ff0131) (w 0x2662df85c30b8e 0x82c10286970039 0xaa404c888711ee 0x7c0918096803b)) (q (w 0x1c087827b050e 0x1dbc286848f1176 0x6c400e86bf00ea 0xdc3b187530552) (w 0x1ce2003c00d0a9e 0x1e003873507fe 0x1b3a00fc3e30ffd 0x7d203ac4230f86))))))))) (q (q (q (q (q (q (w 0x12e01e804b0112 0xfdc0b2802f0871 0x48403a84050096 0x814352806900b2) (w 0xae458581fd0416 0x6c40188053057a 0xf1c024854f0ede 0x1d4c3b1838101d2)) (q (w 0x2b32017c00d0552 0x2442025c5c30aaa 0xaf4479880305ae 0x2c1c13c82850096) (w 0x103c049878f0f62 0xbc35f89610f02 0x1d4c154806f11ea 0x3400380370ec6))) (q (q (w 0x1c01b8746800f 0xbe0468022800f 0xd401740378626 0x21401b402f8626) (w 0xbe03f802e806b 0xee201bc65f0365 0xc043b2404b919a 0x12bc01b40599392)) (q (w 0x1e1431d882502aa 0x10c24686350f06 0x1354269850b0a7e 0x1ec2ef403785a2) (w 0x124451f830f03da 0x61c25788f50f7e 0x1d9c3aa875f0552 0x42021c00d0e76)))) (q (q (q (w 0xb2008c00d0e9e 0x4c00b8169001e 0x1434277805d0e6a 0x10c00880490552) (w 0x3e001882d0002 0x244247850d0225 0x3439f806709de 0x3e003854d001e)) (q (w 0x343a7801d0d6d 0xa40b2802e8023 0x34409440138a6e 0xaa41e0891b0066) (w 0xf04009882c802f 0x7435c40138006 0x400980170eb2 0xba009c0030102))) (q (q (w 0x20b452281050a6e 0x4c02340178006 0x3c0408011000e 0x2382008c0070006) (w 0x7f402080630242 0xaa40c88a3f0d3e 0x12bc03c803d006a 0x3400180010e9a)) (q (w 0x12841658a228027 0x1ec432b8685098e 0x187c30e86230f9e 0x27cc21282050416) (w 0x12bc00986b707ce 0x147c00087310e9a 0x4f43444013801a 0x1e840538029826e))))) (q (q (q (q (w 0x2144285808b0032 0x10a4047402d8a7e 0x1234016402f895e 0x147c1ed802f030e) (w 0x1a40dd861c805b 0x10240168acf084a 0x28fc0998a730416 0x12bc0c4816b0f7e)) (q (w 0xf4074851f0552 0xc00780110026 0x79c554402d800e 0x1cc1a783511472) (w 0x18c090807700e2 0x221c06886a103fa 0xaa40d880310c6e 0x401687590e66))) (q (q (w 0xc01e8079006a 0x44003800f008e 0x151c0148018805b 0xfc1ed803710a2) (w 0x1efc47a830f0fde 0x1aca014c4af0a3e 0x9d4014401d803a 0xc42f4816d15aa)) (q (w 0xaa43df88f50312 0xb443c28491091a 0x4cc00e8429095e 0x1b200ec0030026) (w 0x7435c873307ce 0x3c00880130002 0x34037802d000e 0x1c2068930800f)))) (q (q (q (w 0x1c5c06b40078552 0x2dc178857302d6 0x3e17586af065a 0x199c2be87cf004d) (w 0x2622008c2d10ce2 0x343ab401395f2 0x29343f0401d800e 0x1ffa013c00700ca)) (q (w 0x274425c89dd12ae 0x18e433387830852 0x13cc33787d30cca 0x193a014c0070ed6) (w 0xbac37687ab0fc6 0x1e3401480bd05e2 0x19bc3e988d50cca 0x161a014c01d09e6))) (q (q (w 0x7e3e7801f06d2 0x18a421284150845 0x11644f689890afa 0xb600388f70bda) (w 0x23bc2be89d30025 0x23dc2dd802d0c86 0x26c41ce40138902 0xc3a016c007084a)) (q (w 0x1e0c2ef804b06d2 0x18a430f857d0f9e 0x2e52016c2d1005a 0x10a401689ed0bc6) (w 0x1c0148770805b 0xbe003803a8053 0x27444e484630ffd 0x1e0c3b580290852)))))) (q (q (q (q (q (w 0x1f4c33286390cce 0x1c00e84f30cde 0x14200ec0070ee2 0x7600e80290fe2) (w 0xbc40bf800f00bd 0x3e175832d02d6 0x76003801d0ee1 0xdd4013802b0d85)) (q (w 0x17242be874b0e7a 0x1c3b584f50ce2 0x2544e086a6804f 0x4436180530626) (w 0x1d2c00e87610d62 0x19bc46a86670f06 0xa600680070eae 0x18c43181bf0099))) (q (q (w 0xa8c01c812100d6 0x93c12886a7054e 0x21c0108217149a 0x23400886c3007a) (w 0x7401380290012 0x199c3c1857d11de 0x13d4338866f11aa 0x3400387570ed6)) (q (w 0x1c017874a8013 0x1ac44e1801e8023 0x243b980110e7a 0x19bc2be88d50fa6) (w 0x1dac27a86710cce 0x1dca004c00d000e 0x1fc439e81ab00a2 0x1c3b880070012)))) (q (q (q (w 0x4654480448013 0x23bc2be878d0d45 0x76314861d0b92 0x108a00fc905168d) (w 0x4600882a7003a 0x102c5a5801f00b5 0x4602b83eb0022 0x21c200fc0070ee1)) (q (w 0x1f942de8909040a 0x862128621091e 0x76c008801d0849 0x8c4fd804f0e96) (w 0x1dcc04086c30ed6 0x2e642e3401d800e 0x1dac3a58013002e 0x20436187570852))) (q (q (w 0x2400180010ec2 0x20a009c00d000e 0x8ec00c40118022 0x4c1ba882d042e) (w 0x7405380110e96 0xc3b980810d86 0x1dac0048001085e 0x152008c00d000e)) (q (w 0x3dc01082a703da 0x1d2c00d800f0216 0xc2a68059105a 0x1d8428f84290ed6) (w 0x1d5c24780090002 0x14008800d000e 0xb2001c0070e7a 0x1dac3b087570d62))))) (q (q (q (w 0x24001817f0002 0x200a001c00d000e 0x18a409d83170c92 0x15f4305862f0b8e) (w 0x72c3a685790af6 0xa5406a80f7141e 0xc03780611672 0x1c39e4005801a)) (q (w 0x3e48b80028013 0x1bc3b5800b0029 0x2e0068003000e 0xa008c44f0049) (w 0x58c0a140139672 0xc1068a3f109e 0xa9c0084015800e 0xa142b58057002a))) (q (q (w 0xc009820d04f2 0x1c00587708023 0xc006806e800f 0x100c00886b88017) (w 0x8342438b390e9a 0x7ac03e800d0006 0xc00380010016 0x3c00f4003801a)) (q (w 0x13bc0008004800f 0x60048003000e 0x817f0015 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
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
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h11 h12 h16 h27 h28 h32 h33 h36 h40 h44 h48 h52 h56 h58 h59 h64 h79 h100 h112 h122 h123 h127
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752834 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u56 Z1189 56),(R Z2377 u112 112),Z3715⟩,⟨(R (R Z379 u16 16) u40 40),(R u32 Z1512 32),(R u37 (R u21 Z2719 21) 37),Z3878⟩,⟨Z721,(R u36 Z1822 36),Z3098,Z4028⟩,⟨(R (R Z1013 u28 28) u52 52),Z2117,Z3491,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z43 1),(R u57 (R u27 Z1251 27) 57),(R (R u48 (R (R Z2458 u16 16) u44 44) 48) u64 64),Z3760⟩,⟨(R u65 Z446 65),Z1553,Z2778,Z3911⟩,⟨(R u79 Z805 79),(R u101 Z1901 101),Z3178,Z4084⟩,⟨Z1039,(R Z2169 u122 122),Z3525,Z1039⟩⟩,⟨⟨(R u65 Z117 65),Z1331,(R (R Z2567 u52 52) u58 58),Z3791⟩,⟨Z495,(R u101 (R u65 Z1692 65) 101),Z2851,Z3959⟩,⟨Z901,Z1958,(R Z3210 u122 122),Z4126⟩,⟨(R u21 Z1077 21),Z2252,Z3615,(R u21 Z1077 21)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u21 Z1456 21),Z2632,Z3835⟩,⟨(R u79 Z647 79),(R Z1760 u100 100),(R u121 Z2939 121),Z4005⟩,⟨Z936,Z2009,Z3331,(R Z4153 u127 127)⟩,⟨(R u21 Z1133 21),(R u48 Z2333 48),Z3656,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u56 Z1195 56),(R u48 Z2385 48),Z3721⟩,⟨Z391,(R u32 Z1516 32),(R u101 (R u85 Z2745 85) 101),Z3882⟩,⟨(R u79 Z762 79),(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52),(R (R Z3102 u122 122) u123 123),(R Z4033 u127 127)⟩,⟨Z1018,(R (R Z2141 u44 44) u58 58),Z3501,Z1018⟩⟩,⟨⟨(R u65 Z65 65),(R Z1282 u91 91),(R u57 Z2490 57),Z3764⟩,⟨(R u12 Z460 12),(R u32 (R u27 Z1560 27) 32),(R Z2802 u120 120),Z3941⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1911 37),(R (R Z3184 u58 58) u64 64),Z4098⟩,⟨(R u21 Z1045 21),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3568,(R u21 Z1045 21)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1339 u122 122),(R Z2588 u122 122),Z3820⟩,⟨Z505,Z1712,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3983⟩,⟨Z908,(R u37 Z1972 37),(R (R Z3234 u59 59) u64 64),Z4131⟩,⟨(R u21 Z1085 21),(R u37 Z2278 37),Z3619,(R u21 Z1085 21)⟩⟩,⟨⟨(R Z268 u5 5),(R u85 Z1484 85),(R Z2642 u123 123),Z3860⟩,⟨Z671,(R u36 Z1771 36),(R u121 Z2943 121),Z4011⟩,⟨(R u27 Z953 27),(R u57 Z2070 57),Z3339,Z4159⟩,⟨(R u85 Z1156 85),(R u48 Z2343 48),Z3663,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u56 (R u32 Z1202 32) 56),Z2394,Z3745⟩,⟨Z402,Z1533,(R u56 Z2765 56),Z3886⟩,⟨(R u79 Z767 79),(R u101 Z1889 101),(R u57 Z3112 57),Z4042⟩,⟨Z1028,Z2154,Z3512,Z1028⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1311 u28 28) u58 58),Z2541,Z3778⟩,⟨(R u12 Z471 12),(R (R (R Z1601 u91 91) u96 96) u127 127),(R u56 Z2812 56),Z3948⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1934 101),Z3193,Z4116⟩,⟨(R u85 Z1062 85),Z2201,Z3574,(R u85 Z1062 85)⟩⟩,⟨⟨Z141,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),(R Z2593 u122 122),Z3826⟩,⟨(R u79 Z556 79),(R u36 Z1726 36),(R (R u56 (R (R Z2885 u40 40) u52 52) 56) u64 64),Z3995⟩,⟨Z924,(R u101 Z1986 101),Z3317,Z4143⟩,⟨(R u85 Z1107 85),(R u101 Z2310 101),Z3639,(R u85 Z1107 85)⟩⟩,⟨⟨Z288,(R u85 Z1493 85),Z2675,Z3864⟩,⟨Z702,Z1785,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z4015 u127 127)⟩,⟨Z969,(R u57 Z2083 57),Z3417,(R Z4166 u127 127)⟩,⟨(R u85 Z1167 85),Z2354,Z3670,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 (R u27 Z1239 27) 57),(R u79 Z2426 79),Z3755⟩,⟨(R u65 Z434 65),Z1545,(R u56 Z2769 56),Z3905⟩,⟨(R u79 Z773 79),(R u101 Z1894 101),(R u121 Z3138 121),Z4047⟩,⟨Z1033,(R Z2164 u122 122),Z3519,Z1033⟩⟩,⟨⟨(R u1 Z91 1),Z1317,(R (R Z2563 u52 52) u58 58),Z3784⟩,⟨(R u12 Z475 12),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2823,Z3954⟩,⟨Z894,(R u101 Z1938 101),(R Z3205 u122 122),Z4121⟩,⟨(R u85 Z1068 85),(R Z2219 u123 123),Z3579,(R u85 Z1068 85)⟩⟩,⟨⟨(R u12 Z155 12),(R (R (R Z1441 u76 76) u91 91) u96 96),(R (R Z2616 u52 52) u59 59),Z3830⟩,⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R Z1737 u33 33),(R u57 Z2926 57),Z4001⟩,⟨Z930,(R u101 Z1996 101),Z3323,Z4148⟩,⟨Z1128,Z2325,Z3651,Z1128⟩⟩,⟨⟨Z333,(R u32 Z1503 32),(R (R Z2699 u100 100) u120 120),Z3874⟩,⟨Z715,Z1810,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4023⟩,⟨(R Z988 u91 91),(R u121 Z2100 121),Z3436,(R Z988 u91 91)⟩,⟨(R u85 Z1171 85),Z2372,Z3708,(R u85 Z1171 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u32 Z1190 32),(R Z2379 u112 112),Z3716⟩,⟨Z384,(R u32 Z1513 32),(R u37 (R u21 Z2720 21) 37),Z3879⟩,⟨Z722,(R (R (R (R u36 Z1839 36) u40 40) u44 44) u52 52),(R (R Z3099 u122 122) u123 123),Z4029⟩,⟨(R (R Z1014 u28 28) u52 52),Z2135,Z3495,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z44 1),(R u121 Z1268 121),(R (R u48 (R (R (R Z2460 u16 16) u40 40) u44 44) 48) u64 64),Z3761⟩,⟨(R u65 Z449 65),(R u32 (R u27 Z1554 27) 32),Z2796,Z3913⟩,⟨(R (R (R Z829 u76 76) u96 96) u112 112),(R u101 (R Z1904 u69 69) 101),(R (R Z3179 u58 58) u64 64),Z4088⟩,⟨Z1040,Z2170,Z3563,Z1040⟩⟩,⟨⟨(R u65 Z118 65),(R Z1336 u122 122),Z2579,Z3792⟩,⟨Z502,(R u101 (R u65 Z1698 65) 101),(R (R Z2856 u120 120) u127 127),(R Z3960 u127 127)⟩,⟨Z903,(R u37 Z1969 37),Z3231,Z4127⟩,⟨(R u21 Z1078 21),(R (R (R Z2271 u76 76) u100 100) u112 112),Z3616,(R u21 Z1078 21)⟩⟩,⟨⟨Z173,(R u85 Z1475 85),Z2633,Z3854⟩,⟨(R u79 Z648 79),(R Z1761 u100 100),(R u121 Z2940 121),Z4006⟩,⟨(R u27 Z941 27),(R (R (R Z2058 u100 100) u112 112) u120 120),Z3333,Z4156⟩,⟨(R u21 Z1140 21),(R u48 Z2340 48),Z3658,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u56 (R u32 Z1197 32) 56),(R u48 Z2387 48),Z3722⟩,⟨Z392,Z1519,(R u101 (R u85 Z2746 85) 101),Z3883⟩,⟨(R u79 Z763 79),(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52),Z3105,Z4037⟩,⟨Z1020,(R (R Z2143 u44 44) u58 58),Z3505,Z1020⟩⟩,⟨⟨(R u65 Z67 65),Z1288,(R Z2511 u33 33),Z3773⟩,⟨(R u12 Z462 12),(R u32 Z1562 32),(R Z2803 u120 120),Z3942⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1913 37),Z3186,Z4100⟩,⟨(R u21 Z1046 21),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3569,(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1340 u122 122),(R Z2589 u122 122),Z3823⟩,⟨(R Z506 u76 76),(R u36 Z1723 36),(R u56 (R (R Z2882 u40 40) u52 52) 56),Z3984⟩,⟨Z920,(R u37 Z1974 37),(R (R Z3236 u59 59) u64 64),(R Z4132 u127 127)⟩,⟨(R u85 Z1103 85),(R u37 Z2284 37),Z3620,(R u85 Z1103 85)⟩⟩,⟨⟨Z284,(R u85 Z1487 85),(R Z2644 u123 123),Z3861⟩,⟨Z690,(R u36 Z1773 36),(R u121 Z2944 121),Z4012⟩,⟨(R u27 Z954 27),(R u57 Z2074 57),Z3341,(R Z4160 u127 127)⟩,⟨(R u85 Z1157 85),(R u48 Z2344 48),Z3665,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1214,Z2399,Z3746⟩,⟨Z403,Z1536,(R u56 Z2766 56),Z3899⟩,⟨(R u79 Z768 79),(R u101 Z1890 101),(R u57 Z3117 57),Z4043⟩,⟨Z1029,Z2156,Z3514,Z1029⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1312 u28 28) u58 58),Z2551,Z3780⟩,⟨(R u12 Z472 12),(R u32 Z1608 32),(R u56 Z2813 56),Z3950⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1935 101),Z3198,Z4117⟩,⟨(R u85 Z1064 85),Z2205,Z3575,(R u85 Z1064 85)⟩⟩,⟨⟨(R u12 Z149 12),(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2594,Z3827⟩,⟨(R (R Z562 u76 76) u91 91),(R u36 Z1727 36),(R u57 Z2923 57),Z3996⟩,⟨Z925,(R u101 Z1987 101),Z3318,Z4145⟩,⟨(R u85 Z1109 85),(R u101 Z2316 101),Z3644,(R u85 Z1109 85)⟩⟩,⟨⟨Z289,Z1496,Z2677,Z3866⟩,⟨Z705,(R Z1791 u33 33),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z4016 u127 127)⟩,⟨Z972,(R Z2086 u33 33),Z3432,(R Z4167 u127 127)⟩,⟨(R u85 Z1168 85),Z2361,Z3675,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z1242 57),(R (R Z2429 u112 112) u127 127),Z3756⟩,⟨(R u65 Z437 65),Z1546,Z2770,Z3907⟩,⟨(R u79 Z774 79),(R u101 Z1895 101),(R u121 Z3150 121),Z4048⟩,⟨Z1036,(R Z2166 u122 122),Z3521,Z1036⟩⟩,⟨⟨(R u1 Z92 1),Z1325,(R Z2564 u52 52),Z3786⟩,⟨Z484,(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2824,Z3955⟩,⟨Z896,(R u101 Z1939 101),(R Z3206 u122 122),Z4122⟩,⟨(R u85 Z1073 85),(R Z2220 u123 123),Z3602,(R u85 Z1073 85)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R (R (R Z1445 u76 76) u91 91) u96 96),(R (R Z2618 u52 52) u59 59),Z3831⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),Z1755,(R u57 Z2927 57),Z4002⟩,⟨Z931,(R u101 Z1997 101),Z3325,Z4149⟩,⟨Z1129,Z2329,Z3652,Z1129⟩⟩,⟨⟨(R u79 Z334 79),(R u32 Z1504 32),Z2700,Z3875⟩,⟨Z717,Z1811,Z3095,Z4024⟩,⟨Z989,(R u121 Z2102 121),Z3437,Z989⟩,⟨Z1180,Z2373,Z3710,Z1180⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u56 (R u32 Z1191 32) 56),Z2382,Z3718⟩,⟨Z387,(R u32 Z1514 32),(R u101 (R u85 Z2736 85) 101),Z3880⟩,⟨Z723,(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R Z3100 u122 122) u123 123),Z4031⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R Z2138 u44 44) u58 58),Z3496,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z63 65),(R u121 Z1271 121),(R (R u48 (R (R (R Z2461 u16 16) u40 40) u44 44) 48) u64 64),Z3762⟩,⟨Z455,(R u32 Z1557 32),Z2797,Z3915⟩,⟨Z830,Z1905,(R (R Z3180 u58 58) u64 64),Z4090⟩,⟨Z1041,Z2181,Z3564,Z1041⟩⟩,⟨⟨(R u65 Z126 65),(R Z1337 u122 122),Z2583,Z3816⟩,⟨Z503,(R u101 (R u65 Z1703 65) 101),(R u56 Z2863 56),Z3981⟩,⟨Z904,(R u37 Z1970 37),(R (R Z3232 u59 59) u64 64),Z4128⟩,⟨(R u21 Z1080 21),(R (R (R Z2274 u76 76) u100 100) u112 112),Z3617,(R u21 Z1080 21)⟩⟩,⟨⟨Z179,(R u85 Z1478 85),Z2636,Z3858⟩,⟨Z651,Z1765,(R u121 Z2941 121),Z4007⟩,⟨(R u27 Z944 27),Z2064,Z3335,Z4157⟩,⟨(R u21 Z1142 21),(R u48 Z2341 48),Z3660,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u56 (R u32 Z1200 32) 56),(R u48 Z2388 48),Z3724⟩,⟨Z400,Z1525,Z2753,Z3884⟩,⟨(R u79 Z764 79),(R u37 Z1879 37),(R u57 Z3106 57),Z4039⟩,⟨Z1023,Z2148,Z3508,Z1023⟩⟩,⟨⟨(R u65 Z68 65),Z1305,(R u121 Z2516 121),Z3775⟩,⟨(R u12 Z463 12),(R u27 Z1566 27),Z2806,Z3943⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1931 u40 40),Z3187,(R Z4102 u127 127)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3570,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z2591 u122 122),Z3824⟩,⟨(R Z508 u76 76),(R u36 Z1724 36),(R (R u56 (R Z2883 u40 40) 56) u64 64),Z3990⟩,⟨Z922,(R Z1983 u40 40),(R (R (R (R Z3314 u96 96) u112 112) u120 120) u127 127),Z4141⟩,⟨(R u85 Z1104 85),(R u37 Z2287 37),Z3632,(R u85 Z1104 85)⟩⟩,⟨⟨Z286,(R u85 Z1488 85),(R Z2645 u123 123),Z3862⟩,⟨Z691,(R u36 Z1774 36),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4013⟩,⟨(R u27 Z956 27),(R u57 Z2076 57),Z3378,(R Z4161 u127 127)⟩,⟨(R u85 Z1159 85),(R u48 Z2345 48),Z3666,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1220,(R Z2408 u15 15),Z3749⟩,⟨Z404,Z1543,(R u56 Z2767 56),Z3900⟩,⟨(R u79 Z771 79),(R u101 Z1891 101),(R u57 Z3118 57),Z4044⟩,⟨Z1030,Z2158,Z3515,Z1030⟩⟩,⟨⟨Z87,(R (R Z1314 u28 28) u58 58),Z2560,Z3782⟩,⟨(R u12 Z473 12),(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u56 Z2814 56),Z3951⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1936 101),Z3199,Z4118⟩,⟨(R u85 Z1065 85),Z2211,Z3577,(R u85 Z1065 85)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R (R u27 (R Z1367 u11 11) 27) u59 59),Z2613,Z3828⟩,⟨(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44),(R u36 Z1728 36),(R u57 Z2924 57),Z3997⟩,⟨Z927,(R u101 Z1988 101),Z3321,Z4146⟩,⟨(R u85 Z1111 85),(R u101 Z2317 101),Z3645,(R u85 Z1111 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1500,Z2682,Z3868⟩,⟨Z706,Z1808,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4017⟩,⟨Z981,(R u121 Z2093 121),Z3433,Z981⟩,⟨(R u85 Z1169 85),Z2362,Z3680,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z1245 57),(R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64),Z3758⟩,⟨(R u65 Z440 65),(R Z1547 u96 96),Z2771,Z3908⟩,⟨(R u79 Z775 79),(R u101 Z1896 101),(R Z3155 u127 127),(R Z4049 u127 127)⟩,⟨Z1037,(R Z2167 u122 122),Z3522,Z1037⟩⟩,⟨⟨(R u1 Z104 1),Z1326,(R (R Z2565 u52 52) u58 58),Z3787⟩,⟨Z491,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2826,Z3956⟩,⟨Z898,(R u101 Z1941 101),(R Z3207 u122 122),(R Z4123 u127 127)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2221 u123 123),Z3613,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u36 Z157 36),(R u21 Z1449 21),(R Z2620 u59 59),Z3832⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z1757,(R u57 Z2928 57),Z4003⟩,⟨Z932,(R u101 Z1998 101),Z3327,Z4151⟩,⟨(R u21 Z1130 21),(R u48 Z2330 48),Z3653,(R u21 Z1130 21)⟩⟩,⟨⟨(R u79 Z335 79),Z1507,(R u37 (R u21 Z2710 21) 37),Z3876⟩,⟨Z718,(R Z1813 u100 100),Z3096,Z4026⟩,⟨Z990,(R u121 Z2106 121),Z3439,Z990⟩,⟨Z1182,Z2374,Z3712,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u32 Z1193 32),(R u48 Z2383 48),Z3719⟩,⟨Z389,(R u32 Z1515 32),(R u101 (R u85 Z2742 85) 101),Z3881⟩,⟨(R u79 Z759 79),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R Z3101 u122 122) u123 123),Z4032⟩,⟨Z1017,(R (R Z2140 u44 44) u58 58),Z3500,Z1017⟩⟩,⟨⟨(R u65 Z64 65),(R u121 Z1280 121),Z2488,Z3763⟩,⟨Z459,(R u32 (R u27 Z1558 27) 32),Z2799,(R Z3917 u127 127)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1910 37),(R (R Z3181 u58 58) u64 64),Z4093⟩,⟨(R u21 Z1044 21),(R (R Z2191 u44 44) u59 59),Z3566,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1338 u122 122),Z2586,Z3817⟩,⟨Z504,(R u101 (R u65 Z1704 65) 101),(R (R u56 (R (R Z2880 u40 40) u52 52) 56) u64 64),Z3982⟩,⟨Z906,(R u37 Z1971 37),(R (R Z3233 u59 59) u64 64),Z4130⟩,⟨(R u21 Z1083 21),(R (R (R Z2275 u76 76) u100 100) u112 112),Z3618,(R u21 Z1083 21)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u85 Z1482 85),(R Z2641 u123 123),Z3859⟩,⟨(R u79 Z656 79),(R u36 Z1770 36),(R u121 Z2942 121),Z4008⟩,⟨(R u27 Z945 27),(R u57 Z2067 57),Z3337,Z4158⟩,⟨(R u21 Z1144 21),(R u48 Z2342 48),Z3661,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u56 Z1201 56),(R u48 Z2390 48),Z3742⟩,⟨Z401,Z1532,(R u56 Z2764 56),Z3885⟩,⟨(R u79 Z766 79),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u57 Z3111 57),Z4040⟩,⟨Z1026,Z2152,Z3510,Z1026⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1310 u28 28) u58 58),Z2537,Z3776⟩,⟨(R u12 Z470 12),(R u27 Z1571 27),(R u56 Z2811 56),Z3944⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1932 101),Z3188,Z4114⟩,⟨(R u85 Z1060 85),Z2198,Z3572,(R u85 Z1060 85)⟩⟩,⟨⟨Z139,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),(R Z2592 u122 122),Z3825⟩,⟨(R u79 Z551 79),(R u36 Z1725 36),(R (R u56 (R (R Z2884 u40 40) u52 52) 56) u64 64),Z3992⟩,⟨Z923,(R u101 Z1985 101),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u127 127),Z4142⟩,⟨(R u85 Z1106 85),(R u101 Z2304 101),Z3635,(R u85 Z1106 85)⟩⟩,⟨⟨Z287,(R u85 Z1490 85),(R Z2646 u123 123),Z3863⟩,⟨Z698,Z1782,Z3052,Z4014⟩,⟨Z959,(R u57 Z2080 57),Z3395,Z4165⟩,⟨(R u85 Z1166 85),Z2346,Z3668,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1235,(R u79 Z2421 79),Z3752⟩,⟨Z405,Z1544,(R u56 Z2768 56),Z3901⟩,⟨(R u79 Z772 79),(R u101 Z1892 101),(R u121 Z3137 121),Z4045⟩,⟨Z1031,Z2161,Z3517,Z1031⟩⟩,⟨⟨Z88,Z1316,(R (R Z2562 u52 52) u58 58),Z3783⟩,⟨(R u12 Z474 12),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u56 Z2815 56),Z3953⟩,⟨Z883,(R u101 Z1937 101),Z3200,Z4119⟩,⟨(R u85 Z1066 85),(R Z2217 u123 123),Z3578,(R u85 Z1066 85)⟩⟩,⟨⟨(R u36 Z151 36),Z1435,(R (R Z2615 u52 52) u59 59),Z3829⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),Z1729,(R u57 Z2925 57),Z3998⟩,⟨Z929,(R u101 Z1995 101),Z3322,(R Z4147 u127 127)⟩,⟨(R u85 Z1112 85),(R u101 Z2322 101),Z3649,(R u85 Z1112 85)⟩⟩,⟨⟨(R u79 Z331 79),(R u32 Z1501 32),Z2688,Z3873⟩,⟨Z714,Z1809,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4021⟩,⟨(R Z983 u91 91),(R u121 Z2096 121),Z3434,(R Z983 u91 91)⟩,⟨(R u85 Z1170 85),Z2365,Z3703,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 (R u27 Z1248 27) 57),(R u48 (R (R (R Z2457 u16 16) u40 40) u44 44) 48),Z3759⟩,⟨(R u65 Z443 65),(R Z1550 u96 96),Z2773,Z3910⟩,⟨(R u79 Z776 79),(R u101 Z1898 101),Z3158,Z4082⟩,⟨Z1038,(R Z2168 u122 122),Z3524,Z1038⟩⟩,⟨⟨(R u65 Z116 65),Z1328,(R Z2566 u58 58),Z3789⟩,⟨Z492,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2832,Z3958⟩,⟨Z899,Z1957,(R Z3209 u122 122),Z4125⟩,⟨Z1076,(R Z2222 u123 123),Z3614,Z1076⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u21 Z1452 21),Z2630,Z3833⟩,⟨(R u79 Z645 79),Z1758,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4004⟩,⟨Z934,(R u101 Z2000 101),Z3328,Z4152⟩,⟨(R u21 Z1131 21),(R u48 Z2332 48),Z3654,(R u21 Z1131 21)⟩⟩,⟨⟨(R Z349 u69 69),(R u32 Z1511 32),(R u37 (R u21 Z2716 21) 37),Z3877⟩,⟨Z720,(R Z1814 u100 100),Z3097,Z4027⟩,⟨(R (R Z1011 u28 28) u52 52),(R u121 Z2109 121),Z3488,(R (R Z1011 u28 28) u52 52)⟩,⟨(R u32 Z1187 32),Z2375,Z3713,(R u32 Z1187 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
