import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2509049 : Store4 := (node (node (node (node (node (lf 57349) (lf 4228358203) (lf 60480052543526) (lf 1015860)) (node (lf 5570207763) (lf 5436399685) (lf 1007715) (lf 5570207763)) (node (lf 55528894308389) (lf 62128917192721) (lf 3178789) (lf 55528894308389)) (node (lf 1433647) (lf 53332690034775) (lf 3244399) (lf 1433647))) (node (node (lf 10000343173) (lf 1432213954964701230) (lf 62129722662989) (lf 16107724912)) (node (lf 47832446984211) (lf 1794243) (lf 68727664902236) (lf 47832446984211)) (node (lf 56628540153895) (lf 1810649) (lf 3211569) (lf 56628540153895)) (node (lf 62125695688745) (lf 140202833862863) (lf 126453501706256) (lf 62125695688745))) (node (node (lf 11208417415) (lf 17248542897) (lf 69826572574767) (lf 15435874404)) (node (lf 155035032051730) (lf 5436465223) (lf 140203706269886) (lf 155035032051730)) (node (lf 1384489) (lf 122060287959190) (lf 3227973) (lf 1384489)) (node (lf 11879653521) (lf 436900847076114464) (lf 15033720928) (lf 11879653521))) (node (node (lf 11745239183) (lf 112163408068740) (lf 62129856946257) (lf 11745239183)) (node (lf 122056126677134) (lf 16040845519) (lf 3244301) (lf 122056126677134)) (node (lf 1342104577880981538) (lf 122060556427418) (lf 3244381) (lf 1342104577880981538)) (node (lf 34638307680295) (lf 6913040483) (lf 117659019165736) (lf 34638307680295)))) (node (node (node (lf 1106053) (lf 8254906427) (lf 130857454854310) (lf 123157516910646)) (node (lf 1220629) (lf 655430) (lf 811059) (lf 1220629)) (node (lf 88255274378863047984037892) (lf 132506252353741) (lf 3162407) (lf 88255274378863047984037892)) (node (lf 4228243495) (lf 69825498701903) (lf 3252619) (lf 4228243495))) (node (node (lf 11074183301) (lf 17114325179) (lf 62129722466349) (lf 14362116182)) (node (lf 14429642899) (lf 5436448837) (lf 2089087) (lf 14429642899)) (node (lf 88858040197222780681601030) (lf 1761367) (lf 3178813) (lf 88858040197222780681601030)) (node (lf 11216124826914795126800) (lf 17114587355) (lf 139647641436176) (lf 11216124826914795126800))) (node (node (lf 92918464454789) (lf 17181425848) (lf 13503521126143398363182) (lf 17046683748)) (node (lf 1794203) (lf 7449731143) (lf 17248952545) (lf 1794203)) (node (lf 3221561382) (lf 15034163414) (lf 3227975) (lf 3221561382)) (node (lf 3691421747) (lf 123710025212121) (lf 15436374118) (lf 3691421747))) (node (node (lf 1187857) (lf 6912925767) (lf 62129789829200) (lf 1187857)) (node (lf 6509830161) (lf 1712209) (lf 3326229) (lf 6509830161)) (node (lf 1925307) (lf 1567305453124927564) (lf 3244383) (lf 1925307)) (node (lf 34088551858214) (lf 55531981545509) (lf 15771959336) (lf 34088551858214)))) (node (node (node (lf 1597575) (lf 68723570810925) (lf 132506789404841) (lf 131953610063926)) (node (lf 1220755) (lf 745551) (lf 8389615707) (lf 1220755)) (node (lf 774711505958748292) (lf 1008921229322190992) (lf 3326247) (lf 774711505958748292)) (node (lf 7449600047) (lf 12913288357932669026382) (lf 10939924496) (lf 7449600047))) (node (node (lf 4764917767) (lf 1564847) (lf 13429788193594314162220) (lf 14362312790)) (node (lf 118209782145159) (lf 7315497029) (lf 69827176546366) (lf 118209782145159)) (node (lf 127005338443943) (lf 51682885648454) (lf 3211583) (lf 127005338443943)) (node (lf 11879702673) (lf 17114587343) (lf 1335348) (lf 11879702673))) (node (node (lf 11611021453) (lf 1614019) (lf 132507192058063) (lf 139653412798566)) (node (lf 120956615032972) (lf 4058707078566841466894) (lf 3195139) (lf 120956615032972)) (node (lf 101716168335497) (lf 8255152219) (lf 3260747) (lf 101716168335497)) (node (lf 3691405331) (lf 141302345474257) (lf 16107462768) (lf 3691405331))) (node (node (lf 792713258540826760) (lf 47834057990151) (lf 62129655382064) (lf 792713258540826760)) (node (lf 319523) (lf 6510223437) (lf 3293463) (lf 319523)) (node (lf 4094042157) (lf 15101305051) (lf 3228003) (lf 4094042157)) (node (lf 855785096552431766) (lf 55531914428452) (lf 12214255668) (lf 855785096552431766)))) (node (node (node (lf 1089541) (lf 69823216705591) (lf 1941739) (lf 15033983072)) (node (lf 5838659603) (lf 1925325) (lf 13946306041455445753914) (lf 5838659603)) (node (lf 30239724216359) (lf 6107619411) (lf 3260715) (lf 30239724216359)) (node (lf 16040452239) (lf 15101321435) (lf 13087408144) (lf 16040452239))) (node (node (lf 13355786375) (lf 17114325179) (lf 69826572574823) (lf 15772418144)) (node (lf 180244) (lf 15906513101) (lf 140754603065566) (lf 180244)) (node (lf 100617059360903) (lf 122610110881943) (lf 3326271) (lf 100617059360903)) (node (lf 97318390276241) (lf 53332690051105) (lf 1597603) (lf 97318390276241))) (node (node (lf 1216014781417381894) (lf 5167947781) (lf 131407143362735) (lf 16107143280)) (node (lf 10403111055) (lf 14027448463) (lf 3293443) (lf 10403111055)) (node (lf 8560118009301034123428) (lf 4501428942933745877018) (lf 3227987) (lf 8560118009301034123428)) (node (lf 32988906012692) (lf 1153045214564942040) (lf 17046986878) (lf 32988906012692))) (node (node (lf 936845489248239752) (lf 118211393151111) (lf 9445818464107210014896) (lf 936845489248239752)) (node (lf 1368227) (lf 53331750395921) (lf 3244321) (lf 1368227)) (node (lf 7315365933) (lf 1843421) (lf 3244397) (lf 7315365933)) (node (lf 104465886920854) (lf 61029808365607) (lf 819252) (lf 104465886920854))))) (node (node (node (node (lf 155653) (lf 4094124083) (lf 56631426072614) (lf 17046683700)) (node (lf 5570224147) (lf 5369282628) (lf 1007699) (lf 5570224147)) (node (lf 55528088969221) (lf 132506252353743) (lf 3195173) (lf 55528088969221)) (node (lf 3288719399) (lf 69825498701915) (lf 3285391) (lf 3288719399))) (node (node (lf 11074084997) (lf 1432213954964668462) (lf 62129722662957) (lf 1597564)) (node (lf 47832446984199) (lf 1925339) (lf 68727664902204) (lf 47832446984199)) (node (lf 56627600613383) (lf 14564237461) (lf 3244337) (lf 56627600613383)) (node (lf 62125695672361) (lf 15101321423) (lf 15771762704) (lf 62125695672361))) (node (node (lf 13355901063) (lf 17248493745) (lf 69826438291535) (lf 1925220)) (node (lf 155037179535378) (lf 6376005711) (lf 141304358904033) (lf 155037179535378)) (node (lf 26940786663461) (lf 118761685827734) (lf 3293509) (lf 26940786663461)) (node (lf 16174686377) (lf 53332622934048) (lf 819235) (lf 16174686377))) (node (node (lf 13892722831) (lf 1630279) (lf 62129856946225) (lf 13892722831)) (node (lf 122058542629014) (lf 14966972559) (lf 3244303) (lf 122058542629014)) (node (lf 1532077) (lf 1810525) (lf 3293533) (lf 1532077)) (node (lf 34638307680279) (lf 1594330349893869602) (lf 123156577386536) (lf 34638307680279)))) (node (node (node (lf 1335429) (lf 4501284810151336230938) (lf 1071984270166769830) (lf 12214632502)) (node (lf 3556941843) (lf 655428) (lf 679987) (lf 3556941843)) (node (lf 95119098552453) (lf 123709085556881) (lf 3211559) (lf 95119098552453)) (node (lf 3154436111) (lf 69825364451415) (lf 3187075) (lf 3154436111))) (node (node (lf 13221798021) (lf 12819292335) (lf 68726792429645) (lf 126458199326806)) (node (lf 12282159239) (lf 6241787981) (lf 69827243532351) (lf 12282159239)) (node (lf 88859811084653856798556166) (lf 52232641470535) (lf 3309885) (lf 88859811084653856798556166)) (node (lf 11216124826914660876304) (lf 140202699579599) (lf 11274616867) (lf 11216124826914660876304))) (node (node (lf 92368171745412) (lf 17181425840) (lf 13503584177088541343790) (lf 15772467302)) (node (lf 10403094669) (lf 5302181903) (lf 141304291786976) (lf 10403094669)) (node (lf 3221561380) (lf 1794139) (lf 3162443) (lf 3221561380)) (node (lf 3959857203) (lf 123710025179345) (lf 1925155) (lf 3959857203))) (node (node (lf 44533509529617) (lf 5839052807) (lf 62129789829168) (lf 44533509529617)) (node (lf 158336117121040) (lf 6510223439) (lf 3162391) (lf 158336117121040)) (node (lf 1053944579064430754) (lf 1567320846489067610) (lf 3293535) (lf 1053944579064430754)) (node (lf 34088551858198) (lf 59930162274341) (lf 131952670539816) (lf 34088551858198)))) (node (node (node (lf 1335443) (lf 1423171021246464044) (lf 15638249640) (lf 12214829110)) (node (lf 1220741) (lf 181425459019852) (lf 8389615675) (lf 1220741)) (node (lf 92370051022980) (lf 1080978823360118928) (lf 3162411) (lf 92370051022980)) (node (lf 4058562945784431820814) (lf 12913288357382577635406) (lf 92368640737296) (lf 4058562945784431820814))) (node (node (lf 4765048839) (lf 17114325167) (lf 13429788191944442740780) (lf 139652339056726)) (node (lf 963870385950048390) (lf 7315628109) (lf 69827176415294) (lf 963870385950048390)) (node (lf 100616656707719) (lf 51682885648406) (lf 3244351) (lf 100616656707719)) (node (lf 16174686383) (lf 9371954918371161194702) (lf 12214255651) (lf 16174686383))) (node (node (lf 13758505101) (lf 1630403) (lf 140203907735759) (lf 16108052592)) (node (lf 14765211796) (lf 14027448519) (lf 3227907) (lf 14765211796)) (node (lf 128105521160359) (lf 6241869851) (lf 3293515) (lf 128105521160359)) (node (lf 29140480991253) (lf 141302345441489) (lf 1015843) (lf 29140480991253))) (node (node (lf 936828446616682632) (lf 56630687883271) (lf 141303419363537) (lf 936828446616682632)) (node (lf 417827) (lf 7583965261) (lf 3244315) (lf 417827)) (node (lf 7315267629) (lf 15101305051) (lf 3309923) (lf 7315267629)) (node (lf 104465954168998) (lf 59380406452260) (lf 1597492) (lf 104465954168998)))) (node (node (node (lf 2483200005) (lf 69823216672815) (lf 1958123) (lf 1597540)) (node (lf 3691175943) (lf 1695939) (lf 68727732019293) (lf 3691175943)) (node (lf 25841275035655) (lf 5839151123) (lf 3309867) (lf 25841275035655)) (node (lf 8781505959783715618958) (lf 123710025162959) (lf 117657408552976) (lf 8781505959783715618958))) (node (node (lf 10134610055) (lf 12819292335) (lf 62129856897103) (lf 131956428636256)) (node (lf 262166) (lf 14027432077) (lf 140754603065534) (lf 262166)) (node (lf 127005875364007) (lf 119311441649815) (lf 3350935) (lf 127005875364007)) (node (lf 11879686289) (lf 53332689952801) (lf 14362001443) (lf 11879686289))) (node (node (lf 9731956871) (lf 6778560517) (lf 8855513644349823500462) (lf 139654083887216)) (node (lf 12819062927) (lf 14966972615) (lf 3318163) (lf 12819062927)) (node (lf 8560118009301034123400) (lf 14967087323) (lf 3277139) (lf 8560118009301034123400)) (node (lf 29140413874196) (lf 1153045214564942032) (lf 11274715176) (lf 29140413874196))) (node (node (lf 1204243) (lf 127008023044231) (lf 8892402629997261095088) (lf 1204243)) (node (lf 1351717) (lf 7584096337) (lf 3277089) (lf 1351717)) (node (lf 11879686309) (lf 15101305037) (lf 3309933) (lf 11879686309)) (node (lf 12416639145) (lf 56631493189671) (lf 15435874356) (lf 12416639145))))) (node (node (node (node (lf 286739) (lf 8254890043) (lf 60480052314150) (lf 13087719478)) (node (lf 10403111059) (lf 5369282628) (lf 1007667) (lf 10403111059)) (node (lf 55528894341157) (lf 123709085573265) (lf 3227941) (lf 55528894341157)) (node (lf 4228259887) (lf 53332690001999) (lf 3309935) (lf 4228259887))) (node (node (lf 11074117765) (lf 12819325111) (lf 68727060930637) (lf 17047249022)) (node (lf 10256777044238822162438) (lf 1053962173398220994) (lf 68727664771132) (lf 10256777044238822162438)) (node (lf 56628540203047) (lf 1810629) (lf 3309873) (lf 56628540203047)) (node (lf 62125695639569) (lf 17114603743) (lf 131951059927056) (lf 62125695639569))) (node (node (lf 7305658333200028598407) (lf 12752191664) (lf 69826438291503) (lf 16107044964)) (node (lf 1269907) (lf 7449747535) (lf 17249067249) (lf 1269907)) (node (lf 26391030841380) (lf 122060220711062) (lf 3342661) (lf 26391030841380)) (node (lf 132503030800529) (lf 53332622835744) (lf 1335396) (lf 132503030800529))) (node (node (lf 13892968591) (lf 5839118407) (lf 62129856716849) (lf 13892968591)) (node (lf 122058542629006) (lf 16040714383) (lf 3178773) (lf 122058542629006)) (node (lf 1925293) (lf 68725987057755) (lf 3342685) (lf 1925293)) (node (lf 30239992635415) (lf 59930162520133) (lf 11275108392) (lf 30239992635415)))) (node (node (node (lf 1597573) (lf 12752216218) (lf 127558852591782) (lf 126456051843126)) (node (lf 3556941829) (lf 647245) (lf 67076786634802) (lf 3556941829)) (node (lf 774711505958748292) (lf 132505178579089) (lf 3227943) (lf 774711505958748292)) (node (lf 7449468967) (lf 69825364418639) (lf 3219847) (lf 7449468967))) (node (node (lf 1105927) (lf 1564855) (lf 68726792429613) (lf 15772336214)) (node (lf 14429642887) (lf 7315529805) (lf 69826438225983) (lf 14429642887)) (node (lf 88859811120685952352403462) (lf 47834326425623) (lf 3326269) (lf 88859811120685952352403462)) (node (lf 11879702697) (lf 14967038159) (lf 11275624488) (lf 11879702697))) (node (node (lf 1207006484530044932) (lf 140750240546992) (lf 13503584176538181550126) (lf 131956831289446)) (node (lf 14832328845) (lf 7449862223) (lf 3162371) (lf 14832328845)) (node (lf 101716168335525) (lf 6376104027) (lf 3195211) (lf 101716168335525)) (node (lf 3557187603) (lf 123709890961617) (lf 1925283) (lf 3557187603))) (node (node (lf 216190375440793612) (lf 6912794631) (lf 508967238280806448) (lf 216190375440793612)) (node (lf 1335331) (lf 7583965263) (lf 3211543) (lf 1335331)) (node (lf 1417261) (lf 1567320846287716428) (lf 3318163) (lf 1417261)) (node (lf 30239925518358) (lf 59380406698052) (lf 11275305000) (lf 30239925518358)))) (node (node (node (lf 1597587) (lf 1423205656064114732) (lf 131957033582760) (lf 139650191573046)) (node (lf 1237015) (lf 1695949) (lf 8523833435) (lf 1237015)) (node (lf 94569074278532) (lf 1080987069898670224) (lf 3195179) (lf 94569074278532)) (node (lf 11745419407) (lf 123710025195735) (lf 9664102416) (lf 11745419407))) (node (node (lf 10134560903) (lf 2089151) (lf 132507057627309) (lf 15033204832)) (node (lf 2214780949) (lf 14027432133) (lf 69826371108926) (lf 2214780949)) (node (lf 127005875314855) (lf 47834259308566) (lf 3277119) (lf 127005875314855)) (node (lf 132503030849681) (lf 1843297) (lf 12215148598) (lf 132503030849681))) (node (node (lf 11610988677) (lf 1613893) (lf 140203773452495) (lf 1925244)) (node (lf 14765211788) (lf 14966989007) (lf 3252619) (lf 14765211788)) (node (lf 101716168319113) (lf 6376087635) (lf 3342667) (lf 101716168319113)) (node (lf 33538661720085) (lf 9445746397716005191888) (lf 1335420) (lf 33538661720085))) (node (node (lf 936845489248256140) (lf 12027736550504854511622) (lf 141303419314385) (lf 936845489248256140)) (node (lf 811043) (lf 5436448785) (lf 3178785) (lf 811043)) (node (lf 4094009381) (lf 1810651) (lf 3342691) (lf 4094009381)) (node (lf 104465954168982) (lf 1892455) (lf 14362001460) (lf 104465954168982)))) (node (node (node (lf 4630683653) (lf 1432179320012849198) (lf 1941613) (lf 15436636262)) (node (lf 5838659591) (lf 1794255) (lf 68727732019261) (lf 5838659591)) (node (lf 56628003282983) (lf 6107586579) (lf 3326251) (lf 56628003282983)) (node (lf 1450033) (lf 140202833862871) (lf 123154966773776) (lf 1450033))) (node (node (lf 11208351879) (lf 17114325175) (lf 62129856897071) (lf 15033401440)) (node (lf 262164) (lf 13758931085) (lf 140754602934462) (lf 262164)) (node (lf 127005875298439) (lf 122060287959238) (lf 3178821) (lf 127005875298439)) (node (lf 16174686381) (lf 53332555735073) (lf 14362632278) (lf 16174686381))) (node (node (lf 96216999387271) (lf 1459221259950268420) (lf 9372026984762365821102) (lf 17046683772)) (node (lf 14966841499) (lf 16040714439) (lf 3326211) (lf 14966841499)) (node (lf 483373) (lf 14832853147) (lf 3342675) (lf 483373)) (node (lf 32988905898004) (lf 1153045214564909264) (lf 100066832859176) (lf 32988905898004))) (node (node (lf 1543675923) (lf 963883583311200390) (lf 9445818464107209818288) (lf 1543675923)) (node (lf 29140078370853) (lf 6510223377) (lf 3293473) (lf 29140078370853)) (node (lf 11611185293) (lf 1810637) (lf 3342701) (lf 11611185293)) (node (lf 12416630952) (lf 61029808136231) (lf 1925172) (lf 12416630952))))) (node (node (node (node (lf 1161947396767268868) (lf 4228341811) (lf 130857454854342) (lf 117659958689846)) (node (lf 84672462880915) (lf 573508) (lf 811091) (lf 84672462880915)) (node (lf 55528894275589) (lf 132505178595473) (lf 3309861) (lf 55528894275589)) (node (lf 7449485359) (lf 69825498701911) (lf 3342703) (lf 7449485359))) (node (node (lf 13221601413) (lf 1564859) (lf 68727060930605) (lf 123159664394326)) (node (lf 12282159251) (lf 1679437) (lf 68726725247036) (lf 12282159251)) (node (lf 56628540137479) (lf 120960776175764) (lf 3326257) (lf 56628540137479)) (node (lf 11215841098488869093392) (lf 14967070935) (lf 9664692240) (lf 11215841098488869093392))) (node (node (lf 92918464454791) (lf 140750240546992) (lf 13503584177088541540430) (lf 1015908)) (node (lf 1532059) (lf 6375989319) (lf 17249067233) (lf 1532059)) (node (lf 2751774756) (lf 15101272279) (lf 3211591) (lf 2751774756)) (node (lf 16174686353) (lf 53332488618016) (lf 15435874339) (lf 16174686353))) (node (node (lf 927837190414786694) (lf 6912860231) (lf 62129722499121) (lf 927837190414786694)) (node (lf 122058542596238) (lf 8781650092566125265038) (lf 3227925) (lf 122058542596238)) (node (lf 1433763) (lf 68725987057741) (lf 3211615) (lf 1433763)) (node (lf 34638307581975) (lf 59930162520101) (lf 126455112319016) (lf 34638307581975)))) (node (node (node (lf 1335431) (lf 68723570860085) (lf 130857387475110) (lf 15772074038)) (node (lf 1243022085866012676) (lf 745549) (lf 8523849851) (lf 1243022085866012676)) (node (lf 94569275629730) (lf 1080987069898670284) (lf 3309863) (lf 94569275629730)) (node (lf 4228243471) (lf 12913153249393756520526) (lf 3342715) (lf 4228243471))) (node (node (lf 2617434119) (lf 17114325175) (lf 13429734148748914294828) (lf 131955757547606)) (node (lf 14429905047) (lf 6241755205) (lf 69827176546398) (lf 14429905047)) (node (lf 100617059377319) (lf 52232641372183) (lf 3162431) (lf 100617059377319)) (node (lf 97318524493969) (lf 17114587351) (lf 426019) (lf 97318524493969))) (node (node (lf 9731940485) (lf 17181376688) (lf 140203907735783) (lf 15436054630)) (node (lf 10335977612) (lf 7449731087) (lf 3187075) (lf 10335977612)) (node (lf 128104984289447) (lf 6241869907) (lf 3244363) (lf 128104984289447)) (node (lf 3959873587) (lf 141302345474265) (lf 16107044899) (lf 3959873587))) (node (node (lf 97316511015053) (lf 56630687948871) (lf 62129789599792) (lf 97316511015053)) (node (lf 303139) (lf 62128917192783) (lf 3277079) (lf 303139)) (node (lf 3288703013) (lf 1567320846489067596) (lf 3162467) (lf 3288703013)) (node (lf 34088551759894) (lf 59380406698020) (lf 139649252048936) (lf 34088551759894)))) (node (node (node (lf 873787397950718084) (lf 1564735) (lf 16108036264) (lf 14362894422)) (node (lf 3691175955) (lf 1679555) (lf 8523833403) (lf 3691175955)) (node (lf 1368103) (lf 1080987069898653840) (lf 3244331) (lf 1368103)) (node (lf 16040452263) (lf 140202833862875) (lf 100065222246416) (lf 16040452263))) (node (node (lf 11208302727) (lf 12819325111) (lf 1957999) (lf 126458870415456)) (node (lf 2147663892) (lf 14832771277) (lf 141304358887647) (lf 2147663892)) (node (lf 127004935774343) (lf 51682885550102) (lf 3309887) (lf 127004935774343)) (node (lf 11879686313) (lf 53332690051153) (lf 1597475) (lf 11879686313))) (node (node (lf 13758472325) (lf 6778626117) (lf 140203773452463) (lf 17047576702)) (node (lf 14765162636) (lf 16040730831) (lf 3260675) (lf 14765162636)) (node (lf 128105521160329) (lf 8255168603) (lf 3162451) (lf 128105521160329)) (node (lf 32988906012708) (lf 1013431976714764496) (lf 17046683683) (lf 32988906012708))) (node (node (lf 936845489248256136) (lf 127008023109831) (lf 9445818464107210014928) (lf 936845489248256136)) (node (lf 1351843) (lf 62128917192781) (lf 3211553) (lf 1351843)) (node (lf 7315234853) (lf 15101305037) (lf 3178861) (lf 7315234853)) (node (lf 101167352037526) (lf 61029808365639) (lf 15033172020) (lf 101167352037526)))) (node (node (node (lf 4630814725) (lf 1432213954964701238) (lf 68727060930661) (lf 1925315)) (node (lf 5838921751) (lf 1925327) (lf 68726792364093) (lf 5838921751)) (node (lf 30239321546759) (lf 1522266157846519826) (lf 3178801) (lf 30239321546759)) (node (lf 26941189333009) (lf 15101321431) (lf 9664495632) (lf 26941189333009))) (node (node (lf 13355835527) (lf 17248542905) (lf 69826572574799) (lf 139653010145376)) (node (lf 1269787) (lf 1695823) (lf 1153061708313116862) (lf 1269787)) (node (lf 6715398561535624495238) (lf 999917878962077846) (lf 3195205) (lf 6715398561535624495238)) (node (lf 132503030833297) (lf 53332622934096) (lf 15033172003) (lf 132503030833297))) (node (node (lf 113809185431687) (lf 13758931077) (lf 1974385) (lf 113809185431687)) (node (lf 104463940632718) (lf 13893165199) (lf 3350935) (lf 104463940632718)) (node (lf 483375) (lf 14967070875) (lf 3178845) (lf 483375)) (node (lf 1499191) (lf 1153045214430691536) (lf 13087604776) (lf 1499191))) (node (node (lf 3422724115) (lf 1035941177349128326) (lf 9445818464106941382832) (lf 3422724115)) (node (lf 29139809902597) (lf 7583965201) (lf 3326241) (lf 29139809902597)) (node (lf 1062946280693858444) (lf 1826911) (lf 3211631) (lf 1062946280693858444)) (node (lf 1531963) (lf 60480052543558) (lf 16107044916) (lf 1531963))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ca32fc2690661 0x5f40674661891e 0x8a4119816a8cc7 0x8ce24184b28453) (w 0xcf2332c4c707bd 0x12240f643ab8756 0x9a419b46678806 0x86c08c81e88cd3)) (q (w 0x140428b810902c2 0x133426984cf09aa 0x664033466b800e 0x19be04f80b68cdb) (w 0xa92338c48503d5 0xcca339c3a30732 0x7240f546758916 0x19e624784a48cef))) (q (q (w 0x8c6113823102d5 0x153233dc3e107fd 0x131c1ec467d8b1a 0x8d425e467f874a) (w 0x1a0e24784ae8d03 0xd02342c1c903b5 0x120c2574687873e 0x12c2345c3310d13)) (q (w 0x6dc0b5468d891e 0x63c0c581e88d1f 0x63e26d84f08317 0x154a26dc43908dd) (w 0x584149851b0ada 0x1a4609981f689e3 0xb2e16582cf0d15 0xb3e0b084df0a39)))) (q (q (q (w 0xf1228ec48907e1 0x314043468b86fe 0x4be09781f0810f 0x12ca349c3e107e1) (w 0x146c0b04695892a 0xf8421c83fe8a37 0xb6c1af83b28d2f 0x15fa34cc0e701be)) (q (w 0x1a6e22482930cfa 0x1c28b858909a5 0x1a7e0e481d68d3b 0xcc2350c48107dd) (w 0x7240f446a3870e 0x137626f84dc8d4b 0x12820a2c1010289 0x89412444df891e))) (q (q (w 0x1aa617d83c68d4f 0x1a355c09f066d 0x38a269c4d509a6 0xac425044d5818e) (w 0x1abe174847a8d5b 0x352358c2fb0511 0x70412246b3818e 0x1a7634e81608d6b)) (q (w 0x7a228bc51702c1 0x12041f646b78912 0x153e2a782928d73 0xea435dc0c906c1) (w 0x133c26680068d7b 0x133e06280e2899b 0x91235fc22d0489 0x8bc25d46c1833a))))) (q (q (q (q (w 0x1b1604a83368d87 0x2ea363c3a90981 0x32415246c98136 0x1b360e481ec8d97) (w 0x1302367c41f0941 0x23405e46d1847a 0x1b5608081468da7 0x1d236bc0c501a5)) (q (w 0x121425246d980a2 0x17841c385ee8db7 0x21e04880868dbb 0xc3a11cc2390981) (w 0x1b7e038807700a6 0x128a370c0c901a5 0x159a371c4270422 0xe4c33ec2930cfa))) (q (q (w 0x6560ca80668dcb 0x39c07182df0d95 0xc9a365c2530ce6 0x12241f746e784aa) (w 0x121c1ff46e983b6 0x6ec11446eb866a 0xa22376c249049e 0x10e425746ef85fe)) (q (w 0x115e22b816a8de3 0xcf2379c39b0679 0xe9425e46f5872a 0x1be61f084008def) (w 0x13c229fc58d0a7d 0x100a37dc443088a 0x1a9c0b546fd890e 0x1a9e12781bd0366)))) (q (q (q (w 0x19ca37fc48107fd 0x8c2339c5f30bfa 0x1c06124824f037a 0xf72381c39f07b9) (w 0x128a382c3030736 0xd8c1934707883e 0x1c2e17f828a8e13 0x92412781bb0461)) (q (w 0x1c3e13484028e1b 0x1bf419a471187c2 0x836063820c8e27 0xd0238ac22f03e5) (w 0x31c0694717868e 0x1bf637e83308e33 0x9a4317471b84d2 0x1c7e13483348e3b))) (q (q (w 0xa22390c0390819 0x1c96207872384c6 0x1a393c4390d05 0xbfc23844dd89ba) (w 0x1cae13484048e53 0x136a396c06101cd 0x10e423544db85fe 0x1cc61f084028e5f)) (q (w 0x7ac399c2170979 0x5f40884735890a 0xb943364111804a 0xf601e81948cdb) (w 0x116a088c0f70221 0x94c13f41958836 0x9f6129827c84ff 0x4fa128c25104c1)))))) (q (q (q (q (q (w 0x106c22e413f81f2 0x43607b810c84c3 0x452089c0f70225 0x3dc087411581ee) (w 0x43e078812881ef 0x4aa094c0f10259 0x3bc084412b81e2 0x4b61c682ca8213)) (q (w 0x19aa165c60f0461 0x1364003445b81de 0x1346268800688bb 0x582003c4d7000d) (w 0x14540b044d78a26 0x58628c816089b3 0xa4a289c54b0525 0x154414945158a9a))) (q (q (w 0x152e2a982928a33 0xc7a149c5550525 0x156c18f454d8ab2 0x154e2ae831e8aa3) (w 0xf8a18fc557063d 0x15d41f145558ae2 0x15662b983e28aaf 0x12621f1c56f07c5)) (q (w 0x162c29744998b1e 0x13ae2c584ea8a5f 0x135a284c58b0a11 0x162c28944d78b16) (w 0xc7e2c5831e8a27 0x140a1f1c58b07c5 0x163426845038b1a 0x13662c684d889a3)))) (q (q (q (w 0x139a28ac58d0a29 0x162428244e78b12 0x14362c4850c8a0b 0x15222a0c5890a81) (w 0x16242a645498b12 0x15562c485548a9b 0x582003c583000d 0x160c28c41618b06)) (q (w 0x13f62b684fc8a33 0x158a2a1c56d0a85 0x15b42b5455b8ada 0x11762b6845c8abb) (w 0x14e22a5c56d0a95 0x14ec28845398a76 0x13a629d84e88a23 0x13fa296c53b0a59))) (q (q (w 0x14ec29344ff8a76 0x14ee30f80168a4f 0x5a14dc29b002d 0x94c00b45638b6e) (w 0xa5e14b801684a7 0x5a150c2a1002d 0x186c00b456b8bbe 0x15be31180168adb)) (q (w 0x5a2b8c625002d 0x185c00b45738c42 0x160e30280168aeb 0x5a2c4c61d002d) (w 0x17cc00b458b8c32 0x5e2cc80168b1b 0xa9200ac0150549 0x34152458f8b72))))) (q (q (q (q (w 0x4600882a4801b 0x14ea152c5cd0b1d 0x3b42b1453b8b9a 0x155e07a855681db) (w 0xf8a2acc0f50ab1 0x3d42aa43e381ea 0x158e2d6856a8aab 0x15ba2b5c5c50ad9)) (q (w 0x17642b8456d8baa 0x15c62e885728adf 0x160a2b9c5bd0ae9 0x17242c445758b6a) (w 0x16262e0858a8b07 0x5a2c5c5b10b19 0x16d416540178b22 0x163608086e88597))) (q (q (w 0x75a2c7c10107e5 0x1a722c8c1010a3a 0x76407f81cd0396 0x4d4206459983ba) (w 0x16e60e481d88b6f 0x134a2efc2690bf5 0xccc19b831b04d6 0x17fc21c85fa8be7)) (q (w 0x185e0d2814a8c0b 0x121430cc10103ad 0x1204250461b8e0e 0xbec145461d87de) (w 0x129424281d88c3f 0x474091869c8c43 0x6ec0d8816a8c47 0x189604b84d28363)))) (q (q (q (w 0x1a52335c2170489 0xbdc14946958706 0x12541ac469d85de 0x1cde210846886b3) (w 0x13be00384ef0149 0x10ce2a5857b0865 0x25c39cc1d103d5 0x1cf61f2848c8e77)) (q (w 0x87e10f815f0445 0x88e11682350c29 0x130239fc48b03d5 0x16c0734741875e) (w 0x144c2af836c8e87 0x51a3a3c34d0e8b 0x7b23a4c0f101de 0x442b7474b823e))) (q (q (w 0x92a3a6c657001a 0x144038474f846a 0xfbc2e1475180b6 0x18923a9c0ef01ea) (w 0x10e423446258136 0x1d5e20f83ec8eab 0x1c1a3acc22d0499 0x14a4109475b891e)) (q (w 0x128410284d70ebb 0x8bc265475f894e 0x33a3b0c24f048a 0x1d723b1c07101b2) (w 0x58429a47658a26 0x11ba3b3c2010442 0x98c358476985f6 0x1db610b824a8ed7))))))) (q (q (q (q (q (q (w 0x9e15e802704a1 0x12923b7c1cf0919 0x61c25847718926 0x61c25a4773830a) (w 0x13143a74775830a 0x6a426b851e8eef 0x1334272808e8ef3 0x1dee12d828689cb)) (q (w 0x7ba3bec5270525 0x129a3bfc1850306 0x1ae4250478182e2 0x149235cc42b0552) (w 0xc420147838a86 0x1e1e1f083ee8f0b 0x1e2616382cd07fd 0x1e123c5c2750511))) (q (q (w 0x113c23f4785805e 0x1e3e1f083ec8f1b 0xa223c8c21d0961 0x125c25947938592) (w 0x1964262865c8f2b 0x1e6615983ec8f2f 0x1e123cdc44f097d 0xb14257479d87c2)) (q (w 0x128a3cfc389078a 0x12323d0c42d02e2 0xa221f3c49b07ce 0x1f427247a385d6) (w 0x1e9e17e828a8f4b 0x1a8621686a10f41 0x3400a80110ad5 0x1e060b987808f43)))) (q (q (q (w 0x52a3d4c1890291 0x45c0a447ab8206 0x1ebe17583c48f5b 0x11223d8c4c50979) (w 0x125c25847b38b02 0x18c18380748f6b 0x114413b82e68f6f 0x1ee61d68063060e)) (q (w 0x10ba3ddc4c50d01 0x11223dec54b0af6 0x442b947bf8b0e 0x1f063168015001a) (w 0x13140de82290975 0x1f160e3824a8f87 0xa1a3e3c04f00e9 0xe0c2a547c984aa))) (q (q (w 0xe0c2a747cb8712 0x543a647cd8712 0x107c238474d8cae 0x1f46169830e8f9f) (w 0x5aa17cc2f9078d 0xf120d9c1bd0366 0x98c1a241bd85fa 0x12823eac0950fa7)) (q (w 0x14c06b47d78922 0x6d403080748fb3 0x1f7602d80708fb7 0xf123efc2d704c1) (w 0x10ac1f647e1858e 0x1e241e247e384ae 0x1f9e2a1857a8fcb 0x18943f4c12703d9))))) (q (q (q (q (w 0x1fae28d851708ba 0x1fb616282c107fd 0x15fc22547e58fca 0x6f607481bc8fdf) (w 0x1f0a3f8c41f08d5 0xdc39047f3889e 0x1fd617d83c48e43 0x10ec3fbc26707fd)) (q (w 0x7c408b86fc8ff3 0x1bf63348217012a 0x158a3fdc2fb077d 0x12ba3fec0a70156) (w 0x27426e47ff887e 0x153c14985f30132 0x4b609682d09003 0x912168c43f04ca))) (q (q (w 0x2c41a148038362 0x3c407981e8900b 0x202604f8334900f 0x202e21b82170d19) (w 0x1dba406c44f0971 0xba41eb480f840a 0x114c1d084be9023 0x20561d284be9027)) (q (w 0x114e22983b1097d 0xd0240bc0950d0d 0xd1240cc33d0086 0x9e41a2481b815a) (w 0x207e21c868c903b 0x1e2410c3a507b5 0x7e2411c30d00a6 0xba41ed4825847a)))) (q (q (q (w 0x20a60c6844a904f 0x7b2415c39d0971 0x6b4347482d8cea 0xacc1a68292835b) (w 0x86410d84f08d1f 0x100c0c6810e905f 0x19d40f5483187fe 0x13743474833813e)) (q (w 0x12940ec84a30036 0x844252483583ae 0x9dc1718344906f 0xa041df406780ce) (w 0x20ee0bb84a69073 0x6560cc82e50329 0x666108883b03ad 0x20ee11784c70491))) (q (q (w 0x28c0f680330669 0x3d4078870e907b 0x20fe248848c8e1f 0x21062e1841f0ea5) (w 0x16aa058c0b10d21 0x107c30e48438e92 0x1a263448332908b 0x34008801501d9)) (q (w 0x211e04f81ec81db 0xa0a424c19d0495 0x14642a8484b8562 0x123c1c384ae909b) (w 0x214642085ce909f 0xb7620482dd04f9 0x3b2429c43708d1 0x3b62e5837d06ea)))))) (q (q (q (q (q (w 0x56c39082dd0b6d 0x4d442085cf0386 0x16de208885085bb 0x21042e784510811) (w 0x171c2db82dc8b97 0xca43a4870f0b56 0xb740fd884285bb 0xb7442385b285bb)) (q (w 0x1b9a16ec0f301e2 0x3cc0ed40ed81da 0x1b9a387c5af01de 0xb742e946e78112) (w 0x1c8610b884885bb 0x9e06b8027064d 0x85c0fd88070b65 0x16ac0e1824b049e))) (q (q (w 0x201e2e988510e92 0x224423c379004d 0xe0c2a687cc90ab 0x1aba002c2dd000a) (w 0x1425783bf086e 0x1d4c3f1841d093e 0x3bc0eb85b70b86 0x16ec1a381c30b7e)) (q (w 0x174c247848d05ba 0x1d242d580f501e6 0x20e22d5c5d70b5e 0x1e1c1f88005093e) (w 0x16de07a80ef0fc6 0x170a357c2b10515 0x1d262e384030b6e 0x174c247848d0b56)))) (q (q (q (w 0x3cc0eb80f501e2 0x16bc1a385bf01de 0x13142eb82dd0b76 0x7ec12245ab900e) (w 0x173c42085d28ea7 0x20e607486a88b9f 0xfc22d5c5ab0b9d 0x3d407785cb01da)) (q (w 0x1d2409a85c30b56 0x1c3c044848d03ae 0x3cc07884c90b7e 0x16bc40380f501de) (w 0x3b62e98851091e 0x12340eb85b70805 0x132c20885c70b86 0x3bc07980f1076a))) (q (q (w 0x12a440385af01ea 0x21422dbc5d3091e 0x16fc2e988070992 0x7b2076c0ed0b6e) (w 0x16ac07980f1102e 0x201c26582dd0b76 0x16cc40384c90952 0x3bc34242dd81da)) (q (w 0x3be2d780ed0b66 0xf0c1e382f10009 0x123c246802706c6 0x3c40f680b50ba6) (w 0x16cc2d580f501e6 0x22416e85bf01da 0x13142e7400581de 0x210c00285d7100e))))) (q (q (q (q (w 0x3b60e38776800b 0xb42077c16f0d41 0xa5418a40f1871a 0xaac35c40f3862e) (w 0x3c617680f081eb 0x1de2168c1010d09 0xb76002820f0422 0x76a18ac5570919)) (q (w 0x48c0a34317820e 0x16be09081ec8b57 0xcd22d9c2e90511 0x16de134831b0132) (w 0x16ee100820303d1 0x61c0c286b70801 0x170e13483fe8b7f 0x27c05c45c787c2))) (q (q (w 0x173e32187a08b97 0xe422e9c0990665 0xfb22ebc5150ace 0xfb624382570842) (w 0x74605081d103d9 0x20b2350c18d0899 0x106c22b46b7813e 0x5400b4457881e)) (q (w 0x1ae62d18011001a 0x1c3e184837b07b5 0x1d2611681fb03e1 0x1e861a78355077d) (w 0x201e0c1818d08dd 0x1bda3ffc4830ffd 0x4d438a46f7846a 0xd542a8484183f6)))) (q (q (q (w 0xe7c05483409087 0x11c407784f090a3 0x107c17d836506ce 0xe2c2574857800a) (w 0x19c42584859892a 0xe2c1c684f090b7 0xaac1e1485d800a 0x1437d485f878a)) (q (w 0x166600285988df7 0x1332311c0050c45 0x1400344cd800a 0x134600284d0800f) (w 0x134a26ec00509b9 0x1422e44d3800a 0x146e002851a88bb 0x145a167c005059d))) (q (q (w 0x1426b4517800a 0x136600284d889af 0x17ca0b0c00502c1 0x143af45f3800a) (w 0x13be00284ee8ebf 0x1de2278c00509e1 0x142724779800a 0x1e9600287a489cb)) (q (w 0x18923b3c0050ecd 0x143f54625800a 0x200600288008fd7 0x20d2417c005105d) (w 0x143c0954005800a 0x117428d483588ba 0x218e17e85a690c3 0x2196084845d0a0d)))))))) (q (q (q (q (q (q (q (w 0x43e28b850d021d 0x5400680110b11 0x137414948678c72 0x7b4244840090d3) (w 0x1a92436c12110d7 0x76a437c1250436 0x157c1b448718202 0xd4e1a988738a26)) (q (w 0x75c0ec801b10c9 0x12bc161846890cb 0x4140eb4875887e 0xe141c0854e90ef) (w 0x72404f81ea90f3 0x21f609a840e90f7 0x195a43fc20f09e1 0x107c3214881845e))) (q (q (w 0x1ae40ce87291107 0xa64151829f0382 0x1ae632a81c30ca6 0x22160a581010c85) (w 0x173c443c1010295 0xa640ce86b90bd2 0x2e2151c2a3053e 0xa8c2fe46b98112)) (q (w 0x206e13d881a8547 0x522444c12103d1 0x724444488b8242 0x223607483c69113) (w 0x1ada447c42709e1 0x6740a548918242 0x225625681ee9127 0x16e244bc09f0cd1)))) (q (q (q (w 0x106c3a04899841e 0x227604f80ba9137 0x17a244fc41b080d 0x102408b81350292) (w 0x98c36248a18836 0x98c20346c583f2 0x122c40448a38512 0x229e04f88a583da)) (q (w 0xcca454c31b0919 0xfc07348ab8142 0x22be1bc83da915b 0x1cfe04f873f1011) (w 0x130243ec41b10f9 0x5e41f748b1874a 0x106c41548b382ea 0x22de05781f0916b))) (q (q (w 0x22e60e581cd0c45 0x1c4e13980a30e25 0x161a45dc5050a2d 0x22fe22588bd859e) (w 0x1e1a460c43d09e1 0x128a461c41f0202 0x9a414448c5891e 0x143a464c2fb118f)) (q (w 0x1bea465c83108ba 0x8b445b48cd86ca 0x233e1c383be916f 0x124427848d185f6) (w 0x235601f827e91a7 0x106c26282350975 0x1b0e20d86c291af 0x103c08b86d50bf9))))) (q (q (q (q (w 0xba414482630c86 0x11e420885e908fa 0x194c20c841b0546 0x1a341fe828888f3) (w 0x22c3f548d98d4a 0x1db446c48db811a 0x195c17485fd0caa 0x106c23e864b11ae)) (q (w 0x237632982a30832 0x92a3acc1fb0eb1 0x237430788df845a 0x16ca23cc4790546) (w 0xe1c35548dd84c6 0x11ec46e889e8d57 0x227e20c841b0546 0xefa44bc387112d))) (q (q (w 0x1f342a788dd86ca 0x21de108887691c3 0x21dc27886fb0fed 0x1f8c3d088d90432) (w 0x21bc0e483e1091a 0x17f432187f7891e 0x106c151847b05d2 0x192c46b86570832)) (q (w 0x106c451489f913e 0x134c04581dc9147 0x1d4a46cc25b07d6 0x23623a9c22d0546) (w 0x52c08e88e105ba 0x40436a82570f0e 0xa24133826d0516 0x190c32988d70cae)))) (q (q (q (w 0x1d4c2f480690bfa 0x192c14c829f0622 0xa8c23d82e91146 0x227c30784190836) (w 0x194c26486390caa 0x8b415182448623 0x106630781fb0c1e 0xd9423dc4dd0aa5)) (q (w 0x154e2dc86790116 0x9143f582170e75 0xfc40838553041e 0x225c151826d0502) (w 0x123443b886f0fee 0x227e1f0848f0392 0x154e2dc808d0aa5 0x91427882170d29))) (q (q (w 0x1cc40938553041e 0x225c3f182a3113e 0x21dc3fb82eb10de 0xf8424781c9091a) (w 0x1fac04683168aa7 0x38c1bf86610432 0x14ec03d80a9018a 0x1e403b804f00b6)) (q (w 0x168c2a98157047e 0x21bc31682fd10ee 0x106444b87f70392 0x17f432586570546) (w 0x195423a84110c86 0x55e264863911ae 0x104a11fc08b10d1 0x104e329815707ea)))))) (q (q (q (q (q (w 0x1de420cc1cb03ad 0x152413a42dd85ba 0x95c1c387cd0062 0x6f4144879f0176) (w 0xb7417e80e90f4e 0x4040a5877301de 0x123c2fe84130c86 0x18e446b86570caa)) (q (w 0xc440ab85e90992 0x110c25741578ca6 0x55c23c42758712 0xb7600e87a482af) (w 0xc4626e854504b9 0x104e1cf834707ad 0x104a23ac0ef10c1 0xe2c198447986f2))) (q (q (w 0x15da2a4c2690632 0x21cc33c455389ae 0x21e05380868b47 0x194e09182730e61) (w 0xbc414582af078d 0x95c3cc83c68fef 0x22840fe479985e2 0x9140ab845f082e)) (q (w 0x19541518661042e 0x21dc1a6887290ef 0x128443a847101ea 0x55c32a848f083e) (w 0x225e27e80ea90ef 0x1984100889f8a36 0x69432a848f0e0e 0x17a443b81a30342)))) (q (q (q (w 0x13fc07548a182ae 0x163c2fe48a38526 0x69443a88a3055e 0x123c20f84a1069a) (w 0x21dc45081570caa 0x50c3c348778bd2 0x10e439788a18df2 0x107c43b864b11af)) (q (w 0x190c2f481570caa 0x2366163828890ef 0x1e92441c88302ad 0x52c017801b03aa) (w 0x128c0a480bb017a 0x17a432a848f1106 0xcac14447a590ee 0xe3c4638559091a))) (q (q (w 0x14542788567040e 0x68433c834d0a96 0x107c21284670346 0x1e9423184af0d1a) (w 0x55c2f48655091e 0x8740ef81fc90ef 0x914470c4d90a62 0x68415188770402)) (q (w 0x118c34682170346 0x17a40ab86550f4a 0x118c23384af11b2 0x1e940ab8655091e) (w 0x128c10088e088c7 0x85c1228655091e 0x68c0d082a30cc2 0x21de2f481570caa))))) (q (q (q (q (w 0x21cc15782ab0515 0x21d42508877069a 0x195424787a508c6 0x47c269446382ae) (w 0x1db434647a58a2e 0x2366391834490ef 0x132c151876d0cc1 0x55c22f83b50952)) (q (w 0x238e10785fc91c3 0x11c40d081a309e2 0xd941b388e1076e 0x220c25088750946) (w 0x55c2318655091e 0x8f445844638bd2 0x238626388b49163 0x183c41982170975))) (q (q (w 0x131c45a86c30c5a 0x18e423186570836 0x22d626384be8d87 0x2396248834d0941) (w 0x195c20d84c70971 0x18e4361837f08c6 0x1b0e3a0862c8973 0x22162f488850bf9)) (q (w 0x45c09084570c95 0x27c19b882d04c6 0x239e0b485cd02ca 0x23a604c809d09b9) (w 0x226a475c22f0e81 0x23b6316889b846a 0x1302477c2170981 0x23ce1bf88f1846a)))) (q (q (q (w 0x22c2698271066d 0x75c0ec80ff016a 0xd9414983c50bfa 0x128c252842508ce) (w 0x14e426c8209040e 0x1d9c10f85310a66 0x118c32b88e70caa 0x22140d181a10972)) (q (w 0x85c36181570bd2 0x87e23186570836 0x11a425182c910fd 0xccc19b84831106) (w 0xd9c1b281a30342 0x17a44428655077e 0x51a138c4b902ae 0x134c21d812901fe))) (q (q (w 0x136428b84f10a16 0x166424f820f08d2 0x9c404c809d016a 0x6841df836506ce) (w 0x221432a85fd0346 0x12e42f4821f1066 0x124c469421f82ae 0xbbc23383bd0942)) (q (w 0x68425c821f05ee 0x17a444286550346 0x238c251421f82ae 0xbbc23384f10926) (w 0xf0c1e2885f06ca 0x68c0d084b9043e 0x55c2f488850caa 0x124c10784a2843f))))))) (q (q (q (q (q (q (w 0x195c10f88ec84e3 0x118c32b88f308c6 0x7ec123421f8836 0xbbe2208516848f) (w 0x22c2231c17109e1 0x10c13e44678836 0xa7c09a887d03e2 0x1c9c23386568973)) (q (w 0x87c0fd84b90c96 0xca40ab86550c72 0x14541f6864288cf 0x1bc43ff812b0a16) (w 0x120c10f814102ae 0x115c334864a8a67 0x98c18c85330cae 0xccc08b81890066))) (q (q (w 0x115e04f882d066e 0x59410b84670c1e 0x2202299c1690b9a 0x14cc32a84670cc2) (w 0x119c419860e88cf 0x24c01344678a66 0x214440c853b06f2 0x18b431c839f068e)) (q (w 0x7242fe446788ce 0x14ce38b809503d6 0x21f229dc8e10cad 0x55c233821f0ed6) (w 0x1b0e08b87488bd3 0x1ffe237817308d1 0x1c1c250820110ad 0x110421f8643083e)))) (q (q (q (w 0x119c32a848f095e 0x2324325485182ae 0x7ec31684b910af 0x87c2338157042e) (w 0x214432b84c1075e 0x215a25cc41b042e 0x55c233862d0bd2 0x12e4330865711d6)) (q (w 0x20ca233c6550836 0x5a42e6816508ae 0x92a0b2c4670c1e 0x1d0432b41698996) (w 0x18b420d821710a2 0x226c32b445782ca 0x59431684570cc2 0x9ac26941658caa))) (q (q (w 0x119e04e80ba88af 0x142a25cc26b0511 0x1d4c10f45cd89b2 0x128415584688bd3) (w 0x1b8c4174741884a 0xe341c584ad0e82 0x55c32a8165091e 0x22d432b475390f6)) (q (w 0x183c43d82170ea6 0x5941bf841b0bd2 0x17a62fe862d0c72 0x4aa316c0af0e2d) (w 0x1c1c32145cd8b9a 0xc4a321c1570caa 0xdfc316475380d2 0x69a428c63902ca))))) (q (q (q (q (w 0x135c237851f0ea6 0xa7c14c821b095a 0x59410f814108be 0xf5c29982e902ae) (w 0x183c321820f06f2 0x123c1a386e310a2 0x55c32a816506fe 0x14ec2fe85e90c72)) (q (w 0x183a14cc6390bd2 0x1b8c3a0882f048e 0xe0c1c484ad0996 0x117c15184a9091e) (w 0x55c32a8165043e 0x195a123c217076a 0x106c10b82470982 0x17f414c816506fe))) (q (q (w 0x1a9408b8724848f 0x192c17d87590c1e 0x106c254881f0996 0xed410f845f0546) (w 0x55c32a85fd048e 0x23c432b41578532 0x5941bf841b02ae 0x59617f880682af)) (q (w 0x198210fc379064d 0x8cc32f42478cd6 0xa7e24084008533 0xa8e26b85290429) (w 0x106e1b382f1078d 0x11ba17cc36705f1 0xe0414945338322 0x17a609387128a77)))) (q (q (q (w 0x10060c481910801 0x2e22fec17908e1 0xb0c237460f813a 0x9cc19a4639859a) (w 0x1232321c8e909ba 0xb24341435186a2 0x52c0c181288c97 0xcc0a34655828e)) (q (w 0x128a32bc09d066a 0x144432a466b8926 0x1d4e0b884708e27 0x1372428c0c701bd) (w 0xa8a42bc29304d6 0x994149487d82e2 0x8040c8821c90ff 0x21fa440c6830cc2))) (q (q (w 0x7c0a3487f91d2 0x2216102848c9107 0x89411580f902d5 0x8ae0ab81f503ee) (w 0x195244dc01b0295 0xb2423448b18a16 0x125414948b58582 0x23860b9814a91a7)) (q (w 0x116a3cac2190f29 0x116e08081c901fa 0x12ca022c05b0089 0x11b2471c4970402) (w 0x11b60d08149031a 0x239e0d181a10a2d 0x4a220cc20f0831 0x99413482930a22)))))) (q (q (q (q (q (w 0x7940c985168a23 0x1232475c1cf03c6 0x2082104c1e90412 0xac42384821898e) (w 0x10ca476c69d0526 0x12ac18a48f58562 0xc560f681eb0242 0x12f225dc44f0975)) (q (w 0x9ac14348f7845e 0x1ce6050873891f3 0x5aa114c1570451 0x55c118416b82ae) (w 0x1b2e0ab86ca8463 0x1c32380c1570e01 0x55c006470d82ae 0x1bb60ab86ec801b))) (q (q (w 0x420d8c1570361 0x55c00a401182ae 0x1f0e0ab87c2802b 0x1fca0d9c1570365) (w 0x55c35347f382ae 0x200e0ab88028d4f 0xa0a0abc1570359 0x73c10441ad8556)) (q (w 0x7860f0848c8413 0xaae051826b0669 0x162a3b7c4930edd 0x2ac0f848fb801a) (w 0x6340c4868c91fb 0x1d7626b875c91ff 0x175a39ec73d09bd 0x12142514901905e)))) (q (q (q (w 0x3400a85749207 0x1d660e18758920b 0x1dda41ec1c91079 0x4447d49078386) (w 0x912484c01511f7 0x158a485c23102ae 0x55a486c00d002a 0x243e1278249044a)) (q (w 0x2192488c48503ad 0x2444252491387d6 0x4c0058574922b 0x5ac02a8574922f) (w 0x35c06980c7018a 0x10dc25f4055922e 0x245e114824c81a7 0x5aa030c06100e1))) (q (q (w 0x8dc0b54919818e 0xf84418423b8476 0x243e0fd890e9063 0x2432418c50b1061) (w 0x44482490d8022 0x10f621e846e920b 0x242a48dc1890255 0x6dc118490b818e)) (q (w 0x247e22084b0923b 0x75a0bec17d0229 0x1324353492182ee 0x8ec26a816a8d4f) (w 0x1d66264875889ab 0x14c410e49238cb2 0x14342a7492589b2 0x24a60bc875c924f))))) (q (q (q (q (w 0x11c3a8492b8322 0x1bfe21c86fe8ea3 0x1d4243cc4d310f1 0x109444747518372) (w 0x24b607485a8911f 0x24be1b9837b0029 0x23ea498c8071069 0x102a47dc373125e)) (q (w 0x9a434b4933886e 0x39c0ca84c08d2f 0x24d60c48766832b 0x24e643d893783da) (w 0x7ca2a9c553085d 0xc241ef42418482 0x24ee06480d087bf 0x21a249ec2110ecd))) (q (q (w 0x218249fc27304de 0x98c4994861824e 0x22ee45d81089267 0x8044a0c1750545) (w 0x251617e82889287 0x251e04e82730dd5 0x24161d483b11209 0x2476127891d0491)) (q (w 0xf6a22dc0ff08b5 0x9f24a4c2db05a6 0x3a405d494b807e 0x253e07480bc929b) (w 0x6ca4a8c0c50cc5 0x25561258953841a 0x16d62da81fb0e29 0x1b42499c1171265)))) (q (q (q (w 0x10ec460495788aa 0x256607e81d69183 0x90237bc4c70ded 0x4942df42418486) (w 0x144613585108487 0x13522dfc17908d5 0x1132396c23b0e5a 0x324071444d917a)) (q (w 0x257607f81da92b7 0x257e35182630819 0x10224b0c0ab0add 0x258e07c85d9089e) (w 0xcca4b2c1cd03b5 0xa41934967813a 0x25ae04a80b892d3 0x19524b6c19d0ed1))) (q (q (w 0x1344284865581fe 0x35a284c4f709ea 0x39a4b7c04f0126 0x25ce1d1897180c6) (w 0x11c2284c50901d5 0x11a24bac17702de 0x1b14205497785e6 0x8cc2578217086e)) (q (w 0x1b161c3895f0906 0xd661c5831906b1 0x2164149842112ed 0xc5c12d851c8843) (w 0xfb42a7451d820e 0xfb619985f30632 0x7ec48782410d7d 0x243e0e581d88483))))))))) (q (q (q (q (q (q (q (q (w 0x257e1318437081d 0x20d24bbc3370d12 0x24cc34449798636 0x162a4bdc6ab105a) (w 0x24436b497d8122 0xccc10d89788daf 0x25e604f8833105a 0x25ee1c3809f12f5)) (q (w 0xb540cd891901c9 0xcc19b491985ae 0x260605181ed12ff 0x215a4c1c263050d) (w 0x215e145828904ae 0x1a242f982c90f65 0x134445847b3866e 0x261629e825c9163))) (q (q (w 0x8ca4c3c2a9050d 0x1ecc34483330322 0x262608f84e48f67 0x27c416897f12f1) (w 0x25fe152825292f3 0xe2c4c5c3190665 0x11bc21482ee931b 0x153c47382f308e2)) (q (w 0x10a618d88aa85df 0x22ae10d81190d49 0x10a418a8189059d 0xc6c05081d10e72) (w 0x5d40e482d108b6 0x1d2a050c6850b72 0x72405081d18146 0x164437381dc8143)))) (q (q (q (w 0xb3c3df43158202 0x16460e486188853 0xcc22d7c1c90b5d 0x27c2d746e7890e) (w 0x1d2e18c82928e73 0x1de23dfc48b0cbd 0x9542c7498f8306 0x2646184890c8b1f)) (q (w 0xfc21cbc3971019 0x114a406c10304b6 0x1db443d4453846a 0x197c24385c28edb) (w 0x48413488a69327 0x16d607c85b4914f 0x1cfc375821701a5 0xe8c1ee40d3813e))) (q (q (w 0xdfc19b49958606 0x146a069c09f01a6 0x195c22e49978432 0xa2417885148caf) (w 0x37c1af80e69333 0x26760c684f09337 0x1ada0dac1b502d5 0x10e44364895912a)) (q (w 0x267e12d861e90db 0x268625781910891 0xfb2119c4830466 0x6343f743ed84ca) (w 0x1c462e387110a2a 0x13723f7c26901a5 0xffa4d1c08d0116 0x100a4d2c4870656))))) (q (q (q (q (w 0x25824d2c9a51052 0x9a41434961814e 0x26a64748544934f 0xbcc091801f0621) (w 0x269c14481490296 0x7e24d5c2690b6e 0x177c06949ad8156 0x216c25581e0935f)) (q (w 0x12ae0b7872e83c3 0x9ce04e8273066d 0x232a2e9c31b0ba5 0x1baa465c2690b6e) (w 0x27c39f8669095a 0x134412c82869363 0xb341c885d70ace 0x202437583370632))) (q (q (w 0x16dc134809f0bd2 0xe461f6833684b3 0x26b2094c18d0251 0x135c28f413d827a) (w 0x17a61a3833c87db 0x134a4d6c4c907b5 0x4643d249b3811a 0xe641b883d68f4b)) (q (w 0x26de158842e936b 0x1b9e3f682c30dcd 0x7b23f6c1bf02d5 0x22c04687a50c4a) (w 0x206413f49b98392 0x26ee3ea82889033 0x60c0a549bd8176 0x9fa4dfc1010daa)))) (q (q (q (w 0x12d24e0c2d30022 0xc3a25ac389087e 0x130425e82d708e6 0x1af61ba86bc9387) (w 0x2716213841f10c9 0x25624e3c22d03e9 0x1e7405d49598422 0x272e129833c9393)) (q (w 0x1cda4e6c38d10e5 0x124444742f785ee 0x230423447378926 0xf5e1bc83d6939f) (w 0x274618c834d0661 0xe3a0d6c2af0359 0x79c334467d8cfa 0x274e133828283cf))) (q (q (w 0x13024eac2c709e1 0x1012172c0e705ca 0x9fa4ebc12704da 0x120413a49d985a6) (w 0x276e221826707fe 0x13c24eec265066d 0x3bc0c382710f26 0xd9420f847108d2)) (q (w 0xbec2ea858b06ce 0x3c00580130ad6 0xfb61f681a68f27 0x1e4e17d8793077d) (w 0x11a43c9843711e5 0x26f2479c41f05f6 0x137c2b9837f0772 0x4c47985d9070e)))))) (q (q (q (q (q (w 0xbec3c9800f0016 0x2c009856b083e 0x1ed23c9c5d5001e 0xd943eb48f38432) (w 0x27861ce871693bf 0x278e19e89d90e05 0xf624f2c2b707b1 0xe2c4b349e786e2)) (q (w 0x22c1b4845d0632 0x17124b3c55b011a 0x17542ec848f0e0e 0x185c0d0889e93d3) (w 0x2ec05c81d50296 0x2c007858b0f26 0x7ec04a85630026 0x3e411681f303f2))) (q (q (w 0x162c4f4820f0422 0x3c009800b0baa 0x27b64dc851693d7 0x1d024f7c8ab0142) (w 0x2344bc885d095a 0x27bc43d85cb0436 0x176424789eb0aea 0x162c4f4820f0422)) (q (w 0x2c009800f0baa 0x21740c4872a895b 0x10e440f87270e82 0x27a4108820f095a) (w 0x17542c585d9091e 0x12b600780130016 0x26ac14484650dd5 0x20942b180951186)))) (q (q (q (w 0x9a406985750b6a 0x3c2ea858b01f2 0x12b4263800b0026 0x9f2069c7930b82) (w 0x107c2e2427d9292 0x103c21b85d508d2 0xca4263837904fa 0x1e4c2e080d30b92)) (q (w 0x34e07c84ad001e 0x34c17483a5115d 0x1e4c2e084ad098e 0xddc1b882a481a7) (w 0x131c1ce89e284fb 0x9dc13e867e854b 0xe742f48347054a 0x4c00580d30ae6))) (q (q (w 0x9f63c985c1001e 0x11a421c87250b91 0xba407c856b083e 0x1e4c2e084790fbe) (w 0x2c06985730bb2 0x117c0b3800f0026 0x7e2069c5d504fa 0x1cb207cc0af045a)) (q (w 0x103c2c14167815e 0x7bc21b8439022e 0x254057857510b6 0x9f60698253068a) (w 0x1a3a152c4250941 0x11960de88390712 0x48414588830c49 0x148423281a710da))))) (q (q (q (q (w 0x5cc28b84d9059e 0x10e417d876908d2 0x219c1cf85e8895b 0xa6c12984ad0b6b) (w 0x86406982970542 0x94c2da44ad8436 0x34c14b82a10536 0x101c0cb82608b6b)) (q (w 0x4c420b4197881a 0x94c14d84a9032e 0x912098c45f01a6 0x85c09f8153029e) (w 0x94c14d84a9032e 0x4c6098845f01a6 0xa6c2548417032d 0x4fe22f80d304a6))) (q (q (w 0x4ba098c131026a 0x85c09f81fb015e 0x94c098840f04c2 0x117c069829b0952) (w 0x148423281a6825f 0x11a40b984d9059e 0x5042da82fb0ed2 0x103c1308181086e)) (q (w 0xa6c25482190262 0x15d422f80d304a6 0x117c0cb8417025e 0x12a4069829b04a6) (w 0x4c624786ce825f 0xd1425680af0ae9 0x34c129868306fe 0x15b409785830872)))) (q (q (q (w 0xdfc330856c825f 0x4be097827d025e 0x4fe09783af0add 0x53e06982530bd2) (w 0x54e234843711e1 0x107c0a7886705f6 0x4bc2b7813f0ada 0x34c14b82a10536)) (q (w 0x224384412f8ad6 0x8440828910827f 0x10e42e1414f8dc6 0xbb43a5883c82e7) (w 0x504234812b05e6 0x10342078417086e 0x162c129845f0b06 0x1f042b6856b083e))) (q (q (w 0xa8414b829b025e 0x1faa13ec11701a6 0x9f413485b70ef6 0x62428b82cf0a1a) (w 0x27c0e4887b03da 0x15ac20f8271029e 0x4bc3e0856d0b16 0x34c15082970536)) (q (w 0x2304472827284fb 0xf843bd82571196 0x9a4461878f0b8e 0x105a232c41f04e2) (w 0x103e2078407026a 0x45c09a86d50ac5 0xc644728330895b 0x60442082608663))))))) (q (q (q (q (q (q (w 0x105c0a083ed08be 0x11ac17f84ad081a 0x160c207843708d2 0x9c413e857508ca) (w 0x162c2b5841f029e 0x1f042b6825308be 0xa8414b829b025e 0x61c3af412f81a6)) (q (w 0x127423484710f02 0x9f6241833484c3 0xa5e05d82dd0179 0x1862150c08b09a1) (w 0xc2c3a642dd8db6 0xac4b44335860a 0x1e416c807087db 0x11961c28336881f))) (q (q (w 0x1d442b7809112a1 0x2a4056856e893b 0x16d6048856e895b 0x172620382e10679) (w 0x26ca2eac02f0175 0xdfc4de46db8116 0xdd4207800c8e13 0xdd4006472586fa)) (q (w 0x1c42d4472b86fa 0xbf44de472d929a 0x1d8c2d4474b81d2 0x9dc37947518e96) (w 0x12b41bc83ec8de7 0x103c2d44763868e 0xdf41ba874d129a 0x44407b817b012a)))) (q (q (q (w 0x1e4e01187630c7e 0x5ec1f683390ea1 0x8c01480f70f26 0x44c3b1863f0222) (w 0x1a4e34986508673 0xd6c16d837d0e99 0xb6e1f683430682 0xa416d832101ad)) (q (w 0xb6e19c81110226 0x35a19cc3470d0d 0xac1288325057a 0xaf6349864884a3) (w 0xaf41a1827b0b69 0xc8c015825501f6 0xae01584ad04a2 0xc9c1b188450cb9))) (q (q (w 0x22437442518cb6 0x180c32e841f04a2 0x15ba128c0fb0cb6 0x185404881fb0162) (w 0xa430180890d0a 0x22fa191c2db01f6 0xf84201867b031a 0xafc13182770ca2)) (q (w 0xc941d6833c864b 0x83c1be83750e9a 0x1874301842d122a 0x3ec191832706c6) (w 0x1924015825108be 0x9461bb83de8057 0x1d22015c02b0cb9 0x10c2191c135015e))))) (q (q (q (q (w 0xf04192c7f506ca 0xd142a7857b06fe 0xa04133845d09a6 0x5b4201807b04c6) (w 0x2c411581170ade 0xf840fd89c903ee 0x1ee12d82570f0e 0x3a42d4849d0229)) (q (w 0x1ee32480fb00f6 0x7ec03d810b0455 0xc8c32882bd015e 0x1ee1a3863f01f6) (w 0xa04058c68b1379 0xb6c03d802a822b 0x210c1a783c280f7 0xc8e19283c28457))) (q (q (w 0xa0405d81e50805 0x1a3c1ab83c7091a 0x13742a7822b0646 0x7963f284d3000e) (w 0x25c05b808b0c05 0xaf43cc825b03ca 0xfd41f087871392 0xd1c31f832901f6)) (q (w 0x1ec30a86490056 0x72430141e58af6 0x8ac41f42bd83da 0x123424d83c68457) (w 0x8ac2a7855105d6 0x123410484988647 0x1fd43548843069a 0x1c26e83230862)))) (q (q (q (w 0xaf404b862503c6 0x15ec28781411236 0x5f6012817c8413 0x102423982bd80f2) (w 0x92c1228155029a 0x1b420881c30b52 0x13843b4804d0cb6 0x18940c58191030a)) (q (w 0x180c34f86d30ece 0x85c1f086510fee 0x3ec32480bb03c6 0x11740f28208809b) (w 0xfbc1f8879904b6 0x3ec05d8097009a 0x1b241a3863f0652 0xb6c015807b0c2a))) (q (q (w 0x23ac115404d8c92 0x1640d584470862 0xbac17e82fb0a9e 0x16042bc852309c6) (w 0xfbc1f881150512 0x18fc0a0832901f6 0x7940038625068e 0x1b24026873b08ba)) (q (w 0xb6c015807b0c2a 0xf9414340598c92 0x1b6208840d04c6 0x187208ac1550579) (w 0x454386879706ca 0xbac17e854f0b52 0x98c036828905d2 0x196c20881c3081a)))))) (q (q (q (q (q (w 0x20d40c1818d0ed2 0x16424481e9022e 0x18fc0a080fb0bb2 0x7943288625068e) (w 0x1b24026873b08ba 0xb6c015807b0c2a 0xe4c42f404d8c92 0x15a4026828d051e)) (q (w 0xd1c31f83290c4a 0xae03d86150056 0x2ec01586d30c05 0x1a7c108865c8057) (w 0xac026c0fb0c06 0x24d2015c07b0c2a 0x2d40f581ed009a 0x180c34281c90d3e))) (q (q (w 0x1ec30a80fb0056 0x13610b86768057 0xde406c872d0c7d 0x3dc0bd80d7019e) (w 0x6c40cd4059812a 0x253409d84590b52 0x36431f874d02d6 0xde41be8375018e)) (q (w 0x8ec04a80d7019e 0x42c02c406d8bb2 0x194202cc0250046 0x242a036c06d0b56) (w 0x134c03685ef03f6 0x1640b581810a2e 0x31c48a8211041e 0x9406b80cf06c6)))) (q (q (q (w 0x224045808d12c2 0x197407d85d912d6 0x88c12240258c06 0x1660fd81df0386) (w 0x17641da84cb1239 0x5f406b406d83f6 0x244348856e80f7 0x18fc1bc807b0052)) (q (w 0x1660fd805900da 0xb541e180731259 0x5ac03280e706fe 0xdf431f874d018e) (w 0x35c1ae836306f2 0x4340118029019e 0x19608885d90476 0x1b4c474853b0785))) (q (q (w 0x16a44a680e905f2 0x88c12584cb0f6e 0xdf431f874d057e 0x35c1ae836306f2) (w 0x1b60bd865d0cc6 0x92c26486170cb5 0x17bc4a7863f0446 0xb5419a83b280e7)) (q (w 0x39c06f807506be 0x1cc2d4822300b6 0x22401480910ade 0x444032817b00da) (w 0x18cc07d860300b2 0x96015802503be 0x7b434f81891279 0x3ec30181c910f6))))) (q (q (q (q (w 0xac319809f0cba 0x1e92012c0250c2a 0x22c0468029841e 0x7b4342869f12b2) (w 0x24dc0f5402b8392 0x196154825c80b3 0x1b60b8816f03b9 0xd6c16a82b71211)) (q (w 0x2b405489ca80e7 0xc24484407b8682 0x23ec1ec40d98606 0xcc207bc7050e1e) (w 0x134c23b854f083a 0x203421b844305d2 0x16dc3f185c70512 0x194c2fd83e10bbe))) (q (q (w 0x18042fd85db0bf2 0x42e20f88d681f7 0x176c2fc80fb0bfe 0xa2207dc6010bf6) (w 0x21da086c2e90bbe 0x180423f8111886e 0x45608680fb0386 0x4ee300881f0bf5)) (q (w 0x21ac19583fb03c1 0x17c404f89b10d12 0x85c124814d83f6 0x4542ff86050276) (w 0x165207dc0fb0bf6 0x91435a819d09b6 0x17ec0a684b1042e 0x18142ff8601091e)))) (q (q (q (w 0x17e208ac0fb0992 0x17fc08a85db0216 0x17ec30080fb0992 0x45616f88d481f7) (w 0x108c397816f0f0d 0x53613d88048277 0x20020aac3af0f75 0x86c3ae416f8922)) (q (w 0xbec234417b8432 0x6ae06480e482fb 0x11c20f0c0c91211 0x222c2fd41e38346) (w 0x7962d8819d0fe6 0x2422104c22503f1 0x2bc1a2422586ea 0x8ee05780e28457))) (q (q (w 0x103a146c37301b1 0xc8419e42bd8092 0xb6e15b80730fa2 0x7b40f5850b1235) (w 0xf3437988fa85f3 0x270a16dc2b705b6 0x17dc4688603046a 0xd8c16d85f506f2)) (q (w 0xb6e2ff82b700e6 0xb6a190c1b100e1 0x22342ca428d851a 0x17dc1b182e9060e) (w 0xadc11282db051a 0x16541838224851b 0xba41e382b701d2 0xf3407b422586c6)))))))) (q (q (q (q (q (q (q (w 0x1cc11285f707a2 0x207c390846e81ef 0x27041d586030c0a 0xba41e883731212) (w 0x17ec07b85ff056e 0x5ea112c601051a 0x1f4419e417b82f2 0x3dc15b8073044a)) (q (w 0x1d540bd881e844b 0xaf414d417b8cf2 0x2a405681fd019a 0xd140d8880301ca) (w 0x5ec3018239046a 0xb5c16c822b0be2 0xf34079830f0fa2 0x16c407b85ff044a))) (q (q (w 0xadc039836305d2 0x3ce14685fb0c02 0x2cc2ca80350641 0x1b442fb85b101d2) (w 0x39404280c7019a 0xb5c16c823501ce 0xdd42fb8909078e 0x1cc1b182e906f2)) (q (w 0x17da039c0f3056e 0x1cc30188cf06f2 0xd8c17480f30bea 0x2161f0875680e7) (w 0x2422059c7850fd1 0x162a066c3a7075a 0x73c10540f38152 0x5ee220851a81ef)))) (q (q (q (w 0x12ca112c3890e89 0xb24141428d9342 0xa6e1c482eb095e 0xade1c482eb077d) (w 0x804250892b0d05 0xaf624786610cf2 0xb261ee807307b1 0x2061aa80811099)) (q (w 0xebc05682350e85 0xd0a16dc0e90b2a 0x71c03b432184f6 0xba417e85ff0b2a) (w 0xfc13182890d62 0x260c1a143238072 0xb22192c32704aa 0x25f2164c39d098e))) (q (q (w 0xdf4066432b8126 0xd5e1bb8908866b 0xc94079c0ad01e5 0xcd4066832704be) (w 0x9544c1833c866b 0x73c4ce435b866a 0x20bc34681eb03de 0xaf41c482bd0706)) (q (w 0x5e421580af0be2 0x17e433c84df012a 0xc9c1b183410c02 0xd6e19a85f706b6) (w 0xd6a1aec4010961 0x2044141435f86f2 0xc9c19e825504c6 0xa0e19a835b06be))))) (q (q (q (q (w 0xcd62a585371101 0xa0c1a183230655 0x132412843238bee 0x1fe41a6867c84a3) (w 0x9442ff87270d9e 0xf841da82a70652 0x123c2fc83210bf6 0xa0c19583230c02)) (q (w 0xc8c056832a8647 0xdd435d43238506 0xcfc13c83439212 0xa0c19580cd015a) (w 0xdd449d42838646 0xd6e4dd80b88647 0x13c3e387db0fd9 0x31c13c858b06bf))) (q (q (w 0x25ac0708345018a 0xba41a185b100c6 0xbf42ca82fb0bfe 0xa0c1a385f706b6) (w 0xc8c20789088687 0x12404481c1009e 0x26221adc34301e6 0x200a1cec1ef0e76)) (q (w 0x85c07283ab818e 0xc8c4848063073a 0xd6c2ed81fd009e 0x17c400c894d0b2a) (w 0x25419d822b01e6 0x17dc1a180890b62 0x782191c283068e 0x78607380e300c6)))) (q (q (q (w 0x35c06d807300e9 0x8c40d88051019e 0x36e2d881e1044e 0x224191894d0b2a) (w 0xd0c14183470bee 0xa24018829686b7 0x153a1cec2fd0f4e 0x78417582170d2a)) (q (w 0xc4047828909ce 0xa1a03ec07d0002 0x165403e82970fa6 0xd6c05a87f7073a) (w 0xd1c2fb83430646 0xdf406b407d8506 0xc8e195829780a6 0x6c21a1c07d04f6))) (q (q (w 0xe403880e1018e 0xcec1a1827f007e 0x14c14a82830b62 0xcac3ec40e180fa) (w 0xd1405683228677 0x165203ec07d01c2 0xd1c2fb807d0e96 0x16c03a407d8506)) (q (w 0x14c191c33b01c3 0x6f42ca8363038e 0xba403e80cd06fe 0xd1c2fb82fb0bfe) (w 0xaf4300433b8506 0xcee03e837f0676 0x14c18681c70645 0xd0e35981b08647)))))) (q (q (q (q (q (w 0xd0c06a80dd02d1 0xd8c02983230b62 0x1654066833b077e 0x17dc03e837f037a) (w 0x1f62548283068e 0xb22066c32b01ad 0x1f430180dd868e 0x180c16d80cc8507)) (q (w 0x33614185f700fa 0x14c02780f301b5 0xb6c19583af019a 0x1f430182830bee) (w 0xa0c2fb80e90b2a 0x17fc17d89bc819b 0x180c0668681098a 0x36e14185f700fa))) (q (q (w 0x36a16dc4c50f35 0xd8c03e8603075e 0xc8e056881c81b7 0xa82195c37106ad) (w 0xb0437342a1811a 0x6c411388508583 0x7e401e80de844f 0xcc4439403d818e)) (q (w 0x1f9c03241f989be 0x7c0bb83eb136e 0xdbc147836a8677 0x174c1dc80ba86af) (w 0x4bc2b8435b8132 0x34e06985d086d7 0xdbe1b883771219 0xdc625282011251)))) (q (q (q (w 0xccc0c484830942 0xe7604f88330d6e 0x19ea155c48b0555 0x7b21d9c7311052) (w 0xa221e0c1eb1236 0xab442543cd858a 0x1a0a1e8c1ad09be 0x3921eec6610322)) (q (w 0x258c06943df818e 0xfb6262845281a7 0x271a1f8c39f0c59 0xec41724423815e) (w 0x10c613b85c885cb 0x119211dc22d0475 0x22c4b2444784ca 0xb6616c891888a7))) (q (q (w 0xdaa1cbc4c3072d 0x3240628459801a 0x306060835888cb 0x161c149838b0519) (w 0x5dc34f435991a6 0x137a23bc211118a 0x144c2af888f06d2 0x126e43984de8933)) (q (w 0x1276248834d0949 0x80e101820103d5 0x356118805101a9 0x12b61cf89e50e05) (w 0xa92163c2c70c95 0xb0c34142a5855e 0x10943b242c3858a 0x1294250820302f2))))) (q (q (q (q (w 0x6240c8840489b7 0xa24032828689c3 0x139e1d4895a89c7 0xcf2291c39913cd) (w 0xdcc1b0433d9032 0x3a42d343618192 0x15a61fe86888a77 0x12f22b8c6690f65)) (q (w 0x13143c643a98752 0xe1c37e82988b17 0x22cc46245b584d2 0xd9415e45c7885a) (w 0xe1c1ee45c9870e 0xf8437d835c8ba3 0xf7c0d887c68bb3 0x24240f0806301e6))) (q (q (w 0xdd42ca83af046a 0x334074807306fa 0x33603e86030b62 0x17fc03e87bb0c05) (w 0x1f430183af0d52 0x19b2066c0db019a 0x39407182390076 0xe1c30180c7046a)) (q (w 0xc0407483c506fe 0x183a01dc5f50b2a 0x1a7426e84e9011e 0x107c4ef87ab08e2) (w 0x13041bf85d30bf2 0x58c30085b10452 0x226c26e408f8bea 0xef434e8467017a)))) (q (q (q (w 0x223c15e85d308e2 0x110421f85c9070e 0x25b421b808f0c06 0x7fc01d81c10bb6) (w 0xee0ce86010bea 0x27404c889b09c9 0x176c2ca894d129e 0x16c401d81570362)) (q (w 0x269201dc19d0bea 0x26642bf408f890e 0x8f41bf87b081b7 0x180c13488090be2) (w 0x23a079c5ff070e 0xe141c080f301b6 0xaf2047c269070e 0x7422580bd077a))) (q (q (w 0x152c40082870b0a 0xffc16082f1031a 0x1c6c24383190512 0x1804134808f0cbe) (w 0x110c19a85a2811f 0xc6430083d11362 0x36e243826907fe 0x15fc28a89870511)) (q (w 0x36c1e680f38896 0x100c1ff818d0632 0x102a06dc48704d2 0x17da0abc2630f5a) (w 0x215a0f0c0cd0506 0x11b4132875f06b6 0xbec358899f03c6 0x17d4300841f13be))))))) (q (q (q (q (q (q (w 0x5bc367423983c2 0x524287812882df 0xccc018809f08ba 0x5bc439834f0662) (w 0x1fc423880f5058a 0x174c11c841f0f56 0x4a60f085f50c02 0x92c376822f03f9)) (q (w 0xa0e2d8816f898e 0x180c3ad88e30eb9 0x6840d185950506 0x504094819d034a) (w 0x4a611c85f70c02 0x21cc07a82a50515 0x239424784df071a 0x180a0d1c601083e))) (q (q (w 0x6942ca81a302de 0x17d40a085b1033a 0x4a411c85f703c2 0x1a840ab81f882df) (w 0x117c0a08149082e 0x11c407a87f1086e 0x3d42a58585083e 0x23940b784710c72)) (q (w 0x7842fa82390252 0x4a630085fb083e 0x55e20f88a10fe1 0x9a42db833110d1) (w 0x131c415416f8ca6 0x5bc2fa80cd0bee 0x42c301878f04ae 0x10dc20f87870206)))) (q (q (q (w 0x4a430081570876 0xa3c07a88568207 0xa2a085c4dd06b2 0x1cf207ac25701ea) (w 0x2e41c5807f10e6 0x42c47485d30636 0xa24145826b04b6 0x1fe07a8359091e)) (q (w 0xc9a085c2650f45 0x6fc0da415784be 0x68e23384dc82df 0xcd414684611189) (w 0xd941c3848f109e 0x1e7c2a5858506ce 0x123c1fa81df078a 0x18041b38365070e))) (q (q (w 0x6d61c38601057a 0x6fe247837109bd 0x6fc1de82c70511 0x6d41c385d10cc2) (w 0xec0b441b58c02 0x8b41da832908be 0xec0da869a8077 0x19840df836506ce)) (q (w 0xfd41c3884f0ba2 0xa2201dc6030c02 0x180416381698586 0x1a6c1a580d8836b) (w 0x19e420e82b308fa 0x7fc100866b0366 0x161c21b8539043a 0x16c414683dd0d06))))) (q (q (q (q (w 0x7e62ff84c9091e 0xfd4174807f0bf1 0x7e4330407f8c02 0x132403f83db06fe) (w 0x18042fb85ff07ea 0x17dc1bc81df036a 0x4d42d8824080ff 0x176c09485f8836b)) (q (w 0xec03f83f5036a 0x1f42fa403b8c06 0x10a201dc6030076 0x1fe15b867911c6) (w 0x113c26287c30495 0xec2d881030bfe 0x35a094c1b50bb6 0x4a42fc40218042))) (q (q (w 0x21201dc03b047a 0x22410f412984aa 0xefc15684a0836b 0x3342fa41f986ce) (w 0xec46485fa843f 0x23c2fa4239843e 0xec2fd8239019a 0x23c3ac85f6811f)) (q (w 0xfb419583da819b 0xec08684c9074a 0x224a11cc08f0bee 0xd8c250824b0676) (w 0x197a120c48f07b6 0xa24120837f01b6 0x43422f8269134e 0x17ec11682390c06)))) (q (q (q (w 0x132406685db0c02 0x33601d808f0bee 0x6cc0a481170411 0x2bc2ed824b033a) (w 0x13242d8822d0eb2 0x23c06685f50bee 0x2543618414819b 0x177c37580fb080a)) (q (w 0x33403e86050bea 0x23c2fb803b0bf6 0xe9426388f68077 0x23c2fb803b0c06) (w 0x125c10c80f68077 0x33613084a6811f 0x1dda06dc42703c5 0xec2ed85f103ca))) (q (q (w 0x176c2fc81030bfe 0xb1c34d40f78c06 0x10fc06d882e81f7 0x42c34d410385f6) (w 0x19840fc81031122 0xe1c2e8884f0b92 0x3dc03e848f0bea 0xec2ed85f70be2)) (q (w 0x25ec2f840f78c02 0xe0c44741038076 0x20bc3a988c4821b 0x86c07881f9111e) (w 0xbec33085c90432 0x17c424783870bfe 0x79c38d41e38076 0x17ec208810283cb)))))) (q (q (q (q (q (w 0x19840f181e501ee 0xe1c300803b0be2 0x40e2fb807d0bea 0x27720f1c32d0919) (w 0xec2f88385013e 0x69c23741e58bee 0x8841ce815d077a 0x246c05d83fd01d2)) (q (w 0x152c28f850f0a6e 0x120c18c81f90a26 0xcdc19981890066 0x3dc0a0882d1066) (w 0x17dc04f81e50206 0x79e300803b0be2 0x17c4104c3b91139 0x8e62fb81e70076))) (q (q (w 0x7b40c487370199 0x79426d84850ce2 0x180401d85f1013e 0x8e42fb81e70702) (w 0x3da066c5f705f6 0x17fc0818603120e 0x3362fb821f019a 0x3de0e184110b15)) (q (w 0x17ec01d89af0be1 0x180c06e80cc8207 0x3341f6832a81bb 0xc0c1d083da83cb) (w 0x245a0f3c0cd0992 0x11f407b843503fa 0xe5c22780d91212 0x13242d881030fe6)))) (q (q (q (w 0x17d40f281e7019a 0x376301803b01ba 0x3341cf89ad0199 0xa9c18c80fa81ef) (w 0xcdc341866907ba 0xf6c1bf86730666 0x3dc2fa809f0c02 0x17c406684c908be)) (q (w 0x33207bc0dd0076 0xc2406c83610ce6 0x2e206cc0cd01ee 0x44423e40f78136) (w 0x137c0fe841d0386 0x13242d886010e02 0xd8c06e803b019a 0x33206cc0d900e6))) (q (q (w 0x1992039c0730cfe 0x1ce03980cd06f2 0x3341e783c9115d 0x180c066882100e6) (w 0x17c4399883281bb 0x5c445e40fb8076 0x128c23484710d42 0x7ac40381cf111e)) (q (w 0x1cd4174873303de 0x17fc08183f5013e 0xf4c1e5803b0be2 0x1cc06680d901ba) (w 0x40e30185f50c02 0x17e2088c2650511 0x444081834d0d9e 0xf4c1e5873501f6))))) (q (q (q (q (w 0x1cc04f80dd05d2 0xec2f885f50c02 0x180c06c85ff019a 0xb24066834700e7) (w 0x1ce30180cd00e6 0x202206ec09f1129 0x121c23883f30502 0x1d742e380ef02ea)) (q (w 0x107c3ad809f0406 0x17c406c85ff00e6 0x110430085f90076 0x17d406c85ff00e6) (w 0x109c24d40fb83c2 0x17d442e8859071a 0x86410d868300fa 0x17c407d868d0e82))) (q (q (w 0x17fc06683b50076 0x1cc300848f01b2 0x1ce1d580ce8077 0x1ab203ec19d1115) (w 0x134c17740cd855e 0x36624a828c819f 0x15aa07dc2ab03a1 0x173a081c0870156)) (q (w 0x173a088c6bd0762 0x173a0e7c3990746 0x1b820e8c3ad074e 0x1adc30541e186ea) (w 0x45c01b856b010e 0x5ac0d880770336 0xb8416a8629041a 0x18c027837f03a2)))) (q (q (w 0x8c402981e10b9e 0x1da01bc5c500a2 0x15ac01a804105b2 0x39407381b1018a) (w 0x18c118803707be 0x1442e281e10b9e 0x132a01bc04f00a6 0x73e08881cf08e6)) (q (w 0x73c0cd820d02d5 0x1442e280770496 0x39406f8041006a 0x13c048856b00b6) (w 0xd602980370196 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2535603286540910613948541442342918),(3,220453289377796),(6,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(16,120955675418757),(18,17047003262),(19,14765719700),(20,2535452245765937192140834678652932),(21,4611933745546703175702),(26,855780695955578980),(27,81373592395876),(29,52),(30,7600914345114155008144),(34,7305658333200229924999),(38,105007051874326),(42,8117387143231828967478),(44,4648854256392002174998),(48,792729751416569992),(50,1459221260285812740),(51,69823398966405338145874054),(54,29140346839060),(57,7010591499411440935052),(61,999917878961782916),(62,97313691721769),(63,21104030011618116196143109909187510316),(64,3505268729207736336405),(66,563012082741321796),(67,1499283),(71,571990141984759834),(80,38386604767472320273260564),(88,118204010201120),(89,463924641380319239),(96,85233956170207278378991634),(102,68727664648261),(103,2576145821316349534419402820206596),(105,127558852305022),(106,990896932254859409),(108,110621398472192531379216462),(109,563012081197359145),(110,572018181410316326),(112,936845489248239751),(118,17114734737),(119,68726255132717),(120,69826572378191),(121,38085295888482371839246382),(122,8389435469),(123,3691151367),(124,14429905062),(125,47832447131655),(129,100615448461412),(132,10773348923201055662084),(133,6510272591),(134,2576175538829759720132764454305838),(135,17531416839961858464342022),(136,140202699489380),(137,11275640964),(138,15436669071),(148,887277853652869221),(149,10847144907794660253702),(150,38387453479846891496267846),(151,80273342496881),(152,572025879736918108),(157,572019281996062765),(158,127006345191559),(159,118760409899029),(162,454892702644117542),(166,1040450275608289415),(167,563012082606710829),(169,1148539958354346064),(170,17114734807),(171,990910679035838597),(176,220455974060076),(178,62125561405457),(179,8191322743263783567505),(180,69827377619014),(181,102266259734690),(183,1085469776657268881),(185,572019281996038231),(189,14905541230839850287148),(190,62129789829217),(197,30239925592079),(199,3318039),(202,9408920467961177161878),(203,9372026980913873797318),(204,563000534513369133),(209,1842020078497972228),(213,122060489080974),(214,6241755206),(216,102266460979345),(217,132503634845858),(218,123709555245077),(222,6510329873),(223,4686035995257410584622),(232,122609976574052),(240,1794196),(241,4501446954582133850135),(252,563017030140936269),(257,33539064520726),(260,436901396899094583),(273,12818825270),(274,38387970002196153164841036),(275,797226204553945230),(276,140200551743650),(277,122060220711095),(280,12819202210),(281,110621398472192531379150926),(285,122060220588186),(287,27203708975707365268570116),(289,56628540219439),(291,828759096983265374),(296,132506252411085),(297,896305396087570564),(300,567510184340676663),(312,68726724976693),(313,56631157776391),(314,572024229798355023),(318,67625804152854),(319,126457663250566),(326,110621398517234025747955790),(329,224306412503116),(331,13758529681),(332,572013783833829438),(333,572024229395554372),(335,67627347927078),(336,216057591799814),(337,558479892791279660),(338,563017031214538821),(347,69825498677327),(352,56630687965263),(353,69827377635407),(355,69827377619015),(357,105015575674934),(359,224854020571180),(360,454893802491289620),(365,1148550411634589886),(366,4612140932571314167849),(370,140201625632918),(375,119688342123799251673104425),(379,508967237811183693),(380,118478493705750165850341382),(392,3689691126247949647876),(394,8117540225481078906921),(395,454892702778163205),(399,1751949738842415122),(400,1040450275608019079),(401,122060220784775),(402,990910679706943636),(408,563009333156831302),(410,314474552378742799696000426038),(412,15101255830),(413,504463087085592613),(414,1035949974583173326),(417,990889235673391244),(424,441403896880578610),(425,432396696753373211),(427,191323345518685),(428,123315119578146137243762764),(430,4686022494356817854511),(431,72845455315074671814230149),(437,131951194325124),(439,1013431426019033128),(456,4169419075903608242180),(468,140754602909886),(473,110621361578704934185582662),(480,88859811125191751070040070),(486,7449731142),(488,69827377602630),(491,123709958062288),(494,69827377741871),(495,122058542899342),(497,213861857525859),(499,37782953708079925550268453),(502,17114734799),(504,15101255863),(512,56631426015279),(519,932341889620869256),(521,123709823836368),(524,68723436593188),(525,68725986926624),(528,123315119582654135857242190),(529,14429913271),(532,33854018585804027250196524),(536,1044962121640239311),(537,37480722248671019093557292),(542,508963388110798895),(547,53332153065494),(550,38085258954455229361668140),(553,3557064723),(555,1787976885586771972),(556,8855419053362740609158),(557,314454301432251563378183651334),(558,222652312633348),(561,27203708975711765798461486),(562,1080977173958058118),(563,5838733319),(566,508966136889860137),(570,309515537338333352333466976260),(571,572025875844210733),(572,15101255888),(573,3320801288466613714948),(588,2576175538829280073252304631316526),(589,38388006945224446039408716),(590,68725852823612),(597,4685981960860659458085),(598,1153045214162247885),(602,572019281593229374),(604,5839126535),(605,1153061708514517182),(614,213856219611140),(615,122058542596243),(616,216055242866692),(617,218254266122244),(618,8191178623127905386646),(619,213858904293420),(620,216057927548972),(621,2535603291981593446170169648250902),(622,224851335888900),(623,69827377856604),(624,56629546967087),(625,178127595159556),(627,140202430939286),(629,3186967),(631,3173083187703512612868),(632,3320765255823988736044),(638,3318049),(639,3350817),(641,3219749),(642,3252517),(644,2069043480382467280590435206168582),(646,3252519),(648,27204041017110589860069415),(649,213861052039244),(650,216060075294796),(651,217707194990636),(652,220458121805900),(653,222105241501740),(654,55528894136325),(657,140752589643992),(659,3350833),(662,3350845),(663,3187007),(665,508950742586228783),(668,3350847),(669,79173159493665),(671,3219781),(672,3252549),(673,3318085),(676,69825901322327),(677,222657145061452),(678,1787978535861379090),(679,217709342736460),(680,1801489334743490578),(681,33853944789819433645621292),(682,218259904036963),(683,224307217989731),(684,222108194734179),(685,3318109),(686,3318111),(689,756685010740740136),(692,38387195225429858958237718),(693,80273342496868),(694,80273342496892),(695,1143994578694602878),(696,4685977449563376762884),(697,963850593599782998),(698,819735405523927094),(705,1035908187637710950),(708,1008886589873487968),(710,486444288650321940),(711,887268506998317097),(712,454896551404675113),(716,18135842856281025699545094),(725,56627600588807),(727,463901001746030614),(729,1712198),(730,6789226047682825166935),(731,6912925715),(732,32989040254996),(733,33539064520742),(735,508967235126427693),(737,60480052543575),(741,5838921748),(742,30829748429675369062522886),(744,572025878663061551),(745,6308945939),(746,2617507847),(747,4649011904371877331020),(748,2576168108166914279373718675644460),(756,123709958054086),(761,1787980734951243780),(766,508950742452011053),(775,5838635015),(780,454896551270432809),(781,4612194980714644938793),(782,563009333827960868),(783,7584096324),(784,563000534983155732),(785,31131979875570177766735876),(786,218256749289476),(801,15089900570890291265540),(810,88859811120689800777089029),(811,122406949338767741249798148),(815,56631157776466),(816,69827377741886),(819,463909248217432086),(820,56631157776406),(821,68726724984891),(823,47832447057940),(824,67624126308374),(826,51682885394454),(827,34088551882774),(828,69827377725500),(829,60480052568134),(830,3542202753600629358668),(833,69827377872990),(834,30240126828564),(838,69827377872958),(842,69825498669118),(843,572019281996062807),(844,76775054650753708889129102),(845,33854018585810625662386222),(847,32989040255012),(849,572010484829143110),(850,34088551882790),(851,1085491217603944610),(852,62128917282848),(853,572010484829044791),(855,7315521613),(856,7584096326),(857,14765482124),(858,104465954054289),(859,51682885427238),(860,1220630),(862,2089179),(863,12349530288),(864,12752191537),(866,70126220757660545743331415),(867,140203706245310),(868,3691249671),(869,1013422079700615318),(870,30240126844950),(873,3557031941),(874,55528894308390),(875,1802387),(876,936845491127328910),(877,218256615055366),(878,9371909852130196578344),(879,72543814246061062355009672),(881,563017031214342189),(882,4649007398023202455628),(885,495452589698629654),(887,7583875089),(888,572024230469492830),(889,1040455223477985487),(890,1013430327178879174),(891,2089185),(892,60480052568102),(893,38387490413869084560539692),(895,572024780225306694),(896,140753663099042),(898,9445818456959042117839),(899,563017031214735420),(900,118203875983392),(901,7583858705),(902,140749837713553),(903,1153054010859307213),(904,311994743623349231121865490508),(905,15089896049145970720774),(906,140200082071718),(907,123709958054038),(908,14765482132),(909,56631157776422),(910,1080981565830127687),(911,56630687973398),(913,1630288),(914,8154253593838028390533),(915,572025879736934494),(916,62129655119889),(917,14832746629),(919,572019282331623472),(923,4612240023311276949550),(924,463918594066391081),(925,4161200147),(927,47833453936695),(928,563017031214809165),(929,999903580948406407),(930,558497487125069900),(931,558498586838024268),(935,17181958320),(938,572019282331623504),(941,572025879736918076),(944,1080987068220760240),(947,567488191758975020),(948,62129789739056),(949,13355589729),(950,1153018267469013045),(951,563003834994483255),(952,68725651243067),(953,69827176046639),(954,69825296998447),(955,17114734768),(956,4132331908230449299472),(957,6778568709),(958,167681563672652),(959,30239858483222),(960,68725651152941),(961,2662705),(962,56631425687559),(963,59380540940324),(964,56631426277455),(965,12027736550504988786694),(968,96114288681857373186736174),(970,69825297080375),(971,141295700902000),(972,454917444944371744),(974,56631627014151),(975,572024229395554336),(976,53332421533776),(977,6510207046),(980,34637837885481),(983,53332622827552),(985,38387527302855832113430532),(986,69826370846779),(988,1085494518219399313),(989,17114734814),(990,33853944789827131569438764),(991,56631157776435),(992,981902380337037398),(994,140753663148177),(995,936845489248256133),(996,1613894),(997,1824027674583752780),(998,1783495277937418316),(999,563012082606932016),(1002,122060219670551),(1003,68726725247067),(1004,120960037585041),(1006,792713258406576263),(1008,436893149622231072),(1009,68726255534157),(1010,463924644199129120),(1013,255033179546539802133392408580),(1015,1153061699252314167),(1016,563012083211083824),(1017,1148550411634221218),(1018,62128917299232),(1019,6510190624),(1020,62129319985231),(1021,62128917299292),(1022,824251100920053800),(1023,62129789599789),(1024,3468393257657849970692),(1027,62127776063527),(1028,47834259308599),(1029,131404458352765),(1031,441397847553171511),(1033,9445881516150522241214),(1034,1153061708313141438),(1035,123709555400727),(1037,127008492937351),(1039,572025879736934462),(1041,1085480221950484616),(1042,140200014823574),(1043,1153045214564941905),(1047,38386715538020300621275180),(1048,118478530806414892184436742),(1050,30829305680793252013326340),(1051,563017029805056045),(1052,62128917282833),(1053,140202833543351),(1054,391858251249393671),(1057,1801492083522560018),(1059,15101264020),(1060,17181425713),(1062,3320801288470640820242),(1063,572025879535558743),(1065,131399223705680),(1066,15101263893),(1067,30528697751059807661604868),(1068,69826371084375),(1070,38386900045993434027507756),(1071,53332622811168),(1072,255033179546521786635035754500),(1073,79173159493713),(1074,247606143699950350403966746630),(1077,495452587550883862),(1079,572013781216305199),(1080,454892702778335252),(1081,432396697558696012),(1082,572024230469533775),(1084,29319956398883712532529156),(1085,47832917008437),(1086,558479892791304238),(1087,3320805788221507297284),(1090,441397847553171506),(1091,55528894365737),(1092,463904850171043881),(1093,56628540211241),(1095,37783101318059662709833774),(1099,222657547345936),(1100,562982392705753108),(1102,5838921760),(1103,3542036096222341898256),(1105,3542180229004751282192),(1106,391851654179504150),(1107,56630687752233),(1108,549493036447842323),(1109,571987392802971689),(1110,999908531435126919),(1111,140752589668560),(1112,30829600833200381726081028),(1113,55531914371117),(1114,62129655373895),(1115,118209849516198),(1116,31131795439656287464644612),(1117,30225285519868054475153412),(1120,34156250045217882449068076),(1121,4612194981816908029993),(1122,69827377856572),(1123,6912925776),(1124,62129319977047),(1126,2576175538225075449395465706487852),(1128,572019281593335895),(1132,122060220317776),(1133,255033179546553315131432206357),(1134,563003286044237904),(1135,17181368496),(1136,59926403948580),(1137,69825297096763),(1138,68726725271643),(1139,1783487578738401321),(1140,224855966539780),(1142,123314603001751481291939888),(1143,140203706269759),(1145,69826370822199),(1146,37480722248671019093499948),(1148,5839028231),(1150,855785096552431751),(1151,69827377356839),(1152,237713202851774116047855476780),(1153,68726724984883),(1154,1148540514217672758),(1155,17114734761),(1158,981897982156013608),(1159,32989308690452),(1161,18112131077400955559801738128393388038),(1165,10847144917140509089798),(1167,572024230469156911),(1168,490925348289396781),(1169,1013410532814717040),(1170,283758665985802284),(1171,162184005533772),(1175,123709890871443),(1176,279805279438555332391464910852),(1177,1044962114592628775),(1178,567488191758958631),(1179,38083487882363923601915926),(1180,311987186287242951571613777942),(1183,31133160660864922755940356),(1184,558479892791279653),(1185,558480992504234021),(1186,6510133265),(1187,60480052453383),(1189,117661570228367),(1190,6509740049),(1191,6509723665),(1193,132503903281314),(1194,140753663148194),(1195,1148544913472348343),(1196,562979093835259945),(1197,122060489080982),(1198,238718270792957957),(1199,127004733988935),(1200,1144014920800567422),(1203,1002769818758124531896023425045),(1205,1237012),(1207,14765138053),(1208,999912929481638033),(1209,1013423728363749521),(1210,62127776047141),(1211,8523143429417253658646),(1212,38387158331941710465400836),(1215,65894058146399393546289284),(1216,423386197420032007),(1218,1747451636101980164),(1221,51683154124822),(1222,69825095983126),(1223,4132331908230315040784),(1224,72846082648514208631947304),(1225,60480052510807),(1226,1153054010859258063),(1227,14905541203348301398060),(1229,120409275154574),(1233,224853684822022),(1235,6912925764),(1236,178676478173188),(1238,1085491220154384592),(1240,572013783363928119),(1242,123709756735696),(1243,13429734148748914237484),(1244,119988027666791615414214677),(1246,122060219744288),(1247,55528894357545),(1248,1035947775090065607),(1250,2535581007850779731441294495596550),(1252,56631627087879),(1254,38386936975519726462230604),(1255,279807093676060184251115978796),(1256,51133398310982),(1257,56630218186820),(1258,28715308972093318854197292),(1259,60480052191239),(1260,126457864577158),(1261,69825901371471),(1264,140202833797270),(1270,17531453764976303055118357)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2509049,get4 s2509049 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2509049 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7040ff80a10bc9 0x18a430580350362 0x4440e881030c92 0x14c2e280e501be) (w 0x16c01d80cb0112 0x13c01b80910ad6 0xd602885c50462 0xf7a01bc06f044d)) (q (w 0x1060d881bb0462 0x55a050c6ff0de1 0x2441b540cb86ee 0x116c0a340e58126) (w 0x16bc10c80970136 0x64a081c1210d4a 0x62c22281250486 0x1b4c31241118436))) (q (q (w 0x23444c82208317 0x7e42a5893f0a6e 0xcdc241831904de 0x49443d83330ba6) (w 0x64e0e4809f03da 0xaa0d8c20f0ee1 0xde41ec402b8202 0x80c0c48940839f)) (q (w 0xb720e8c1ed03d6 0x163c19341e586c6 0x21820f3c363093e 0x72433b81ed0312) (w 0x38c17180de83df 0x87e0e688a8841b 0x66a11cc27109e1 0x77202ec13900ba)))) (q (q (q (w 0x844462813982ee 0x96e38c81b28483 0x198212fc3671199 0x10c0734261924a) (w 0x8fe046823e8503 0xa0e0ec808b10c9 0x4ba153c2d7061d 0x68a155c96f0dae)) (q (w 0x79a0d1c08d0116 0x40430e858d0112 0xab615d82a683cf 0xc52157c0ad0641) (w 0x68c05e41e583ca 0xd9417582930347 0xaee1e183c510be 0x22c215ec22d11f9))) (q (q (w 0x9dc20542c58baa 0xe044c542c988a2 0x34395815685ab 0x28c135833682af) (w 0xb5e1d7807a8147 0xa211cc6e30471 0xf12014c1d70422 0x4422c42d98e8e)) (q (w 0xdec497837305bb 0xb7600a82dc85c3 0x1194068804f0625 0xe0446e40098012) (w 0xb8e21f888e81a3 0x7b2180c7cd0f29 0x19da014c1c90052 0xc4e417830f8c4a))))) (q (q (q (q (w 0x46428b89b90b95 0x4660e4809f03da 0x128a18ac5131309 0x46218dc2111242) (w 0x16e208cc1c912b2 0xc860e4895913da 0x2432195c39f0c51 0x14c486432d8606)) (q (w 0xd864a2859286b7 0x148c12889951219 0x4a609485e484a3 0xdc61d787bb0bd5) (w 0x8d41d780a9099d 0x130420f885286e7 0xdf44b7437b8bca 0xebc1bd43978ac6))) (q (q (w 0xdc417d85ed046a 0x3b42f543718bde 0x3a41dc859309b6 0x19c41c08385113a) (w 0x17aa1cec5ed0cee 0x7242f384db05b6 0x6240c881ed10d6 0x129425081790ece)) (q (w 0x14ca1d0c5ef046a 0x1e043b343ab8efe 0xe8439b84a708e2 0xbec04f839d0756) (w 0xdfc2f785ed0bd6 0xdc42f08381070a 0xe762f7837f0f76 0xbf42f580ed0b25)))) (q (q (q (w 0x17bc1ce83bf05f6 0xe860de8592873b 0x99449343c981da 0x232419b86750782) (w 0x28c1e485eb013e 0xd9c1b283710bc2 0x8242f785ed073a 0x8261b885e1073a)) (q (w 0x8bc3dd837b0bd5 0x17741bf83b70bda 0x2ac01b834286e3 0x17742d682ab0e9e) (w 0x1d41d8835a806f 0x2ac02d80e7044e 0x1af411785ad0556 0x5ac089817e86b7))) (q (q (w 0x243402e80530572 0x89c1d884b7018e 0x2ac02d80e701be 0x8bc2d682ab12de) (w 0x17ac01b835b0d7a 0xe842ee836301da 0x16c1cb403786e2 0x17ac48688390b26)) (q (w 0xdcc07382e509ce 0x8bc1d780af0f76 0x25c202ec0370bba 0x1f142c940df8762) (w 0x1eec1bf83c301d2 0xdf41ad40ed898a 0x158c3fe87428227 0xad41a483270126)))))) (q (q (q (q (q (w 0xbec1df837f0226 0x21c11783b506fa 0x1f1c15384c08227 0x18c06f80410ffa) (w 0x164c089890d0762 0x1af407685eb1072 0x1774117803700ba 0x17bc2d683b50412)) (q (w 0x176424846e806f 0x172076c08d0171 0x131c11a84bf086e 0x17bc01b85e3074a) (w 0x17417488ae80bb 0xdc2f184c7074a 0x9a42d9405d8bde 0xb6c1b785e707b6))) (q (q (w 0x131c1d2823507da 0x178402e85eb0bde 0x94401b85e3068e 0x17bc01b85e3098e) (w 0x13c201bc05d0bd6 0x1b742e881f911c6 0x12940bc84a90bc2 0x17601b848f0942)) (q (w 0x44e330882f0669 0x179a098c8730261 0x5fe2f58037103e 0x1d041c6821b0931) (w 0x2164341868d11e6 0x1dd42374209891e 0x58c1af42518882 0x16b404381670ac6)))) (q (q (q (w 0x9e416982df06c2 0x58e1d6822b04c6 0x59e03b87c70095 0x1b64038803913b1) (w 0x59a038c11500a2 0x266a0b3c11513b2 0x1dc18689c10462 0x1c40b380390086)) (q (w 0x16b408a8361038e 0x10c0b3403984c6 0x1da408a819d01ce 0x85c050837f06c2) (w 0x98c1ff84810962 0x179c01c85eb0872 0x64403f4039806e 0x1c61c186950d06))) (q (q (w 0x32404383971219 0x20bc2ee80af01c6 0x25ba03fc037042e 0x177404385630e56) (w 0x57c0c682130d4a 0x9ec03f868d0d36 0xdfc149852d06c2 0x5e41fa80710226)) (q (w 0xadc1e884df0cf2 0x9dc01c8263006e 0xadc1fa807100ba 0x137c33c81790072) (w 0x17b413186b1006e 0x17440b4869a80bb 0x158a038c5e1109e 0x9ec03fc96f0dae))))) (q (q (q (q (w 0x17b41b2876b00e2 0xd8402e8363035a 0x98c01b803907ea 0x176249821e8073) (w 0x2432038c3850f5d 0xd941e140a1875a 0x1d4359816e82cf 0x24c048856300b6)) (q (w 0x1d602985ad0fb2 0x256a048c23d0751 0x5be04a822d0732 0x13244d6870f0659) (w 0xe441c581308427 0xdfc2b8421f81e2 0xde401b85eb0426 0x9ac10f831084f3))) (q (q (w 0xbfc3858289054a 0x4c4271421f891e 0x17cc135838b07a2 0x13dc27c853f0542) (w 0x9e4078821f01d6 0xed405c808d0116 0x83c0bd421f806e 0x123c37187070842)) (q (w 0xe2c3a0829282f7 0x106428d83dd0882 0x1174283817b0212 0x1b8c04e809911d2) (w 0x13dc075417b891e 0x11bc28a82ff04f3 0x11043b9838b0e82 0xa9624780f107ba)))) (q (q (q (w 0x198419783d110b9 0xa9e0b08535043a 0x83c33581cb1389 0x1b8c05e82a5054e) (w 0x27404c809f091e 0x3c401d817b011a 0x1dcc237417b806e 0x1d6c14142a58882)) (q (w 0x123c371820f0396 0xad613489b0854f 0xa2a15cc1770e5d 0x19f2169c0cd05e6) (w 0x123c2588661059a 0xc4631280b885b7 0x1f63f9807d0c55 0x15ca196c0fd03b9))) (q (q (w 0x2552053c0ab014e 0x18bc26485bd045a 0xd2c2ae838e86b7 0xc0c10787c10a36) (w 0xb3438788af000a 0x1a34330818d06fe 0x8c4318816d091e 0x19dc0f486330136)) (q (w 0xed410b82350e76 0x72431784c90b7a 0x92c1ad86070076 0x178431781c30992) (w 0x7a60fe870082db 0xd6c31784c90b7a 0xb721adc16d0282 0x116a1afc37506fa))))))) (q (q (q (q (q (q (w 0x2344ae43618432 0x8043b9846286e3 0x231443a846b11ca 0x123c3a086830d1a) (w 0xe5e417868c86f7 0x2d4269885f0a9d 0xfc4309439d811a 0xeb631e83a18c62)) (q (w 0x169a1dbc1490bd9 0x7ec23782ff0d6a 0xeda1e0c613076e 0x184c31e83c11246) (w 0x86c0c281890322 0x13e407543b7842e 0x3f447043c189a6 0xf2e159842e8793))) (q (q (w 0xadc1df82a50219 0xbec33c820f09be 0x644352410d891e 0x107c45d43cf831a) (w 0x12940cc84a70926 0x58429a822087a7 0x6841e7846e8443 0x8d4262824887b3)) (q (w 0x9c408083ca87b7 0x1dda1e5c15d0832 0x241c31743f38fe6 0x181c2de807c882b) (w 0x18bc20a87770bc2 0x16f44a9877680fb 0x1f603e862f045e 0x184a20ac1a10879)))) (q (q (q (w 0x1b4c18944218d0a 0xc4e1c487cd0772 0x1adc355856912f1 0x23421ac387013e) (w 0x2243e48326887b 0xdbc37a82630172 0xf52225c3470de6 0xf5618483470992)) (q (w 0xdbc225890d073e 0x112e04a83470de6 0x2432228c30308f1 0xe7c228836f07aa) (w 0xa741ca833c87ab 0x1c5c1a3844b07aa 0x25438b429d873e 0xdbc013839f0d72))) (q (q (w 0x4a4193433d868e 0xa742f585ed06f2 0xd1c19e86f30bce 0x254365833e8253) (w 0xa540bf82170172 0x1bcc14e80890736 0x17b4094833d068e 0x5fe26188128253)) (q (w 0x13f439480eb0175 0x17342878171084e 0x82422080dd0256 0x37604f8203056a) (w 0x3742f584c903d1 0x17742f683b50b5a 0x37601b81290bc2 0xe3441781790935))))) (q (q (q (q (w 0x28c1e8873f0716 0xed42ee80dd04d6 0xdc09485e10bda 0x17b410f80ba81bb) (w 0x24c3fe80e282f3 0x7a61cc81e10192 0x92c1d1803d0365 0x17ac26482130f8a)) (q (w 0x7a40bc809502f6 0xed42d683790076 0x8b409485e10bda 0x27c10e40dd81ba) (w 0xd6418c85390666 0x262c24c41798d36 0xdc341817902f6 0x5ee13482650bda))) (q (q (w 0x5ec0f4c49d10e5 0x231424784a50566 0xed42f6803701ba 0x5ee09485e104ca) (w 0x129415983b503d1 0x762104c037091e 0xa3401d858512ce 0x1792109c037076a)) (q (w 0x824109821f8eb6 0x123c25282b3040e 0x17b401b80dd118a 0x4a42f0826904ca) (w 0x5ec0f483dc840f 0x12941598265040e 0xdc06e88c5091e 0xed409485e10bda)))) (q (q (q (w 0xdc1da89cc82f7 0x874297855e83d3 0xf7419b809f06d2 0xed446282b303d2) (w 0x374252817b13a2 0x17842f68037091e 0x3c443942078252 0x274446282b3076a)) (q (w 0xdc24780dd094a 0x82609485e10bda 0x5bc15f899108f9 0x10dc2ee88730366) (w 0x1a0c3ca833703fe 0x17ac26481e9040e 0x16b40bd89d10412 0x123c25282b3083a))) (q (q (w 0x17b401b80dd118a 0x5be1da81290bc2 0x5bc330849d03d1 0x37446284a50566) (w 0x17842f68037091e 0x106401d40dd8252 0x187c35b801f043a 0x200428685311236)) (q (w 0x23441b2854f0a2a 0x123c0fc86610ba2 0x17b406e85e3070e 0x6fc10784a48253) (w 0x4a434d836502f2 0x1744427826904d6 0xe1c24781f90cc2 0x3742f185ed058e)))))) (q (q (q (q (q (w 0xcd41ce81d88253 0xc6404e803b0f46 0x1aac35183370916 0xe1c2e981f90252) (w 0x3742f185ed091e 0xc3403a4129806e 0x144033407586fa 0x39c06b803f022a)) (q (w 0x2f41a284d50112 0x177434180af06fe 0xd8c10b882f0322 0x16b40c0836506ce) (w 0x177401c822a807f 0xfc330837f0626 0xd9c14982cf007f 0x5be1b2848f0f3e))) (q (q (w 0x12940b7842d0bc9 0x123c09485e1118a 0x5be01b80dd0bc6 0x123c3cf803f0bc1) (w 0x1ee4486403f8422 0x2240f085e700ea 0xbf405e85d90b26 0x137c1e385eb085e)) (q (w 0x13c42bb803f0d52 0x1e7c09485e10a26 0x84406e85e3091e 0x5e61c18166807f) (w 0x5bc0bc841b007d 0xfe06e85e3006e 0x5be17880cd0515 0x3742f18037091e)))) (q (q (q (w 0x39c1d3890c82f3 0x2b402d8217057e 0xee403f86610226 0x3742f1836306ca) (w 0x243203fc1290bc2 0x91c1a581fd02c6 0x84409485e10226 0xadc0748593038e)) (q (w 0x12c2089c0dd0bc6 0x1774417817b879e 0xdfc1c1822b09e2 0x1d403f82b70226) (w 0x164c24781290bc2 0x178c01c821101d2 0x21d4278407f81ba 0xbec1528365093e))) (q (q (w 0x178c03f85eb021a 0x5e4108848f01ba 0x28203fc03f006e 0xe417340a1874e) (w 0x178c4868063060e 0x4a42f080a101ba 0x4360fe82448073 0x28401c80c90476)) (q (w 0xb8c2f58075038e 0x198421b82170322 0x12941b283b90d06 0x3a42c9807f118a) (w 0x123c09485e1007e 0xe606e85e3006e 0xfe11d80d50219 0x23c48681630bb9))))) (q (q (q (q (w 0x28401f80bf0192 0x178406e85e300ea 0x16b40ff81b30252 0xfc10f85ea807f) (w 0xdc10781bd0b26 0x42201fc0dd0bc6 0x1f34040850507ce 0xd9c046803f0712)) (q (w 0x106425281d906c6 0x574107866b0396 0x4a406e85e30072 0xde01d8037091e) (w 0x89201cc7090379 0x17b201fc7f70706 0xbb42344037806e 0xa94403829e80eb))) (q (q (w 0x60c14f407f8872 0xbc33b40818ee6 0xa6c2a740a18d4a 0x35601986ee817f) (w 0x4b206ec21b02f5 0x4361618443071a 0x1332089c3d10f95 0x265a094c0970136)) (q (w 0x13ba096c21b08ee 0x107c31a41638062 0xfca0bcc1a50e52 0x45c452417b8b82) (w 0x27c203840904c6 0x64610087b48307 0x247a0dfc2cd0851 0x10943aa41e9876e)))) (q (q (q (w 0x1924042865083f3 0x59a042c65d0cb6 0x2bc0534167893a 0x55e0498156814f) (w 0x2020ffc04f0e49 0x8dc01e4081830e 0x436137810c807b 0xda0f2c1e703c9)) (q (w 0x6e401b41b7836e 0x7060e080368373 0xda0e1c1c3006d 0x7ec01b41e78822) (w 0x7160e2803683f7 0xda0d7c1af006d 0x11c01b40498092 0x4de09b8036808f))) (q (q (w 0xda09ac135006d 0x4cc01b415182a2 0x5660ac80368267 0x105a01bc15b006d) (w 0x504025415b8282 0x5060a081fc8097 0x7f610883c91189 0xd7201bc1c3006d)) (q (w 0x94c2034207888a 0x15bc1b5844f01a6 0x1064017847481a7 0x40436a89bf110e) (w 0x2ec045856b0413 0x84e2b686d3017a 0x87e09a81fb03e1 0x1e742ba8583045a)))))))) (q (q (q (q (q (q (q (w 0xa4c2a784dd0c4a 0x1f841444225812a 0x7540b3822505d6 0x2f405d87f70116) (w 0x8de083856d0426 0xfba123c7770add 0x76c0ee8489093e 0x22c11280ba84a7)) (q (w 0xd941298225811a 0x15b420d82370426 0x91a11bc0b105d6 0x2f2123c36b0706) (w 0x8dc1e18247044a 0x15b420d80b105d6 0x15ac1b582130386 0xb4405a802a8163))) (q (q (w 0x51c077898e8057 0x40420c80ef8296 0x3a42b6812f0427 0x108a097c56b0162) (w 0x1a142ba822583f6 0x91e0fd86be846f 0xf3c2b7812d0d19 0x117410785170eee)) (q (w 0x26c04b85b90c4a 0xdac0748017038e 0x2c411b8105020e 0x15b42b5812f0172) (w 0x8dc1238574846f 0x2c40748017038e 0x1a0a11bc12f06d6 0x102433c84370772)))) (q (q (q (w 0xdac2b681e701a6 0x12941a7855081a7 0x49c249876f000e 0x34c2c183e103de) (w 0x234194869f020a 0x15d436681170116 0x3a400b81c7048e 0x2c411b80b506d6)) (q (w 0x34e2b6856b025e 0x79c164897f0819 0x78414b81ef0b06 0x45c0698211041e) (w 0x2d412385750d9a 0x8dc044808d0116 0x3a400b81c7025e 0x5e2b6836b0162))) (q (q (w 0xd1c264839f039d 0xdac00b85890163 0x70c0fd824c802f 0x8b443d857481a7) (w 0x4be00b8573042e 0x92c0ce88870385 0x4be2b5812f06d6 0x4ba0e7c36b0992)) (q (w 0x1a12097c36b098a 0x1364298821d1372 0x195c29b42378a2e 0xc6c10e808d0916) (w 0x174411b84770482 0x123c1c386610ba6 0x15b420c812f0ade 0x73c2c480170ae6))))) (q (q (q (q (w 0x27433a831a846f 0x87429882a109b2 0x1744247808d086a 0x2492126c3870cc2) (w 0x8dc12686850482 0xe1c33085d10832 0x73c2c4812f0ade 0x8de2b680170ae6)) (q (w 0x10d42ba81fb0489 0xdac0e1856b020e 0x15bc1c38661042e 0x15b400b8573025e) (w 0x15aa00bc1cf0b12 0xec11b80170202 0xc643218586802f 0x16dc13487110766))) (q (q (w 0x9a40768834820f 0x7ec01b412f8066 0x73e0e08246806f 0x8de09a81fb0e29) (w 0x138a126c34301c1 0x10ec03a42538a8a 0x21c126801680eb 0x20241fd86cc84df)) (q (w 0x153a14ac487013e 0xa2c26982f305da 0x22c193825511f2 0xa5e07680b90112) (w 0x196c14ec8c30c91 0x2342cc82a6856f 0x7da164c20f0002 0x7de09a8977012a)))) (q (q (q (w 0x10640ec801b0211 0x140c26c820f0396 0x79620f81e485a3 0x73445c802f1161) (w 0x404438851d0172 0x239433042e38daa 0x92c43a8239042e 0x132c247841f05a6)) (q (w 0x26fc0a5819d0c7a 0xb9e080863b0952 0x912189c11501cd 0x6340a243338382) (w 0x1a120a2c1a10fe2 0x88200ec01f003a 0xcd620f814f04e2 0x11a219ec20f121d))) (q (q (w 0x97219fc0db089a 0x6b4250434b8a82 0x1f721acc901084a 0x6e4028835d808e) (w 0x1a0c20089d48373 0xf8437d84b10cf6 0xe1c139436f891e 0xa24160810684e7)) (q (w 0xf8413487e30ef6 0x440068016872b 0x148c382800d802a 0x1a9a008c347095a) (w 0xdc4400401583f6 0xe6e32f848b0632 0x92a1d1c8df0c25 0x8f40ca43a78386)))))) (q (q (q (q (q (w 0x5c42fe4195875e 0xb94273800c8767 0xd3e1a7835087ab 0x1dc029805f05b9) (w 0xc1416e405f81c2 0x32070c05f0616 0x5fe261817f0752 0x43a1a8c0630019)) (q (w 0x49c333410f831a 0xea611a8312824f 0x187a1f7c1fb1075 0x127c4e743f3803a) (w 0x2da203c36506ce 0x90c235418b8316 0x84424f87eb1182 0x114c20c81d7011a))) (q (q (w 0x22ea206c1c90d0a 0x16e4342833d0422 0x9c439d87ea8823 0x105e0e4841f066a) (w 0x10761f982fb1261 0x4dc02380ad0089 0x257c0d6404584f6 0x61c0d341ad85ee)) (q (w 0x107c3e7814f08d2 0x1504292828b04ba 0x61e17d854f0a96 0x24d213dc26b0ddd) (w 0x120c1dc84a5106e 0x20d441e89810176 0x23404586cd0312 0x48e09181488847)))) (q (q (q (w 0x652214c26d0d61 0xecc3b34195815e 0x11460d087688897 0xa24237815b1265) (w 0x6960d282ff0292 0x51420f88b50471 0x201c0688510828b 0x17426640d185f6)) (q (w 0x97429e84d707c6 0x5240a381a101fe 0xbec06d80d10daa 0xcfa02ec26b04d2) (w 0x174212827108da 0x1ac4145810b04d2 0x50c34f405d85f6 0x22d443984a081a3))) (q (q (w 0xcfe387817e8287 0x256222cc23d0c25 0xc4428b445b8392 0x130c11e833e8623) (w 0x1186085839a867f 0x113c26282351029 0xd0404a804c88c7 0x1241b5404d897a)) (q (w 0x14c1ae4047808e 0x2c00780168093 0xcf4203400b8026 0xa0413f400f8b72) (w 0x13c2074013822a 0x9fc02183a88503 0x165c05682aa8087 0xd7c04a8609129a))))) (q (q (q (q (w 0x15e02b80d684ff 0x35e1b582dd0126 0xd7c05480ad0d7a 0xa02021c043068a) (w 0x169c054c1c1008e 0xb942b68095129a 0x18f4191823506e6 0x2a42cb40ad8086)) (q (w 0xb941b58095129a 0x1824111832306e6 0xd940c342818952 0x112c34f83d306ce) (w 0x12a44a686770756 0xb761f982fb0392 0xafc16e809505c9 0xcd431a42dd846a))) (q (q (w 0x25433b86cd0312 0xa0411a82dd05ca 0x2b602184a9015a 0x2544a680a90b49) (w 0x8d419182e506d6 0x10c056863b06e6 0x12f402682228087 0x12a40218347098e)) (q (w 0x7ec05781f48087 0x10c054c22f009b 0x28420e40438076 0x2362056c73b0d4a) (w 0x184417d828104fe 0x113445a828883eb 0x107c1388469079e 0x23bc33b427f85f6)))) (q (q (q (w 0x115413b8345012a 0x26c4a681a684ef 0x112c16882830a42 0x107c21b846f030a) (w 0x12a40a984c1084e 0x2b410b82fb0392 0x1af41b980d682a7 0x35e13b881b06be)) (q (w 0x10a0fac04303ea 0x7d60fa860901ae 0x2c16b86bd02ad 0x7d402183470de6) (w 0x7d616c83c68087 0x55401d80a90085 0x2a631286cc8087 0xa060ae87bd04e1))) (q (q (w 0x19642d787d50d61 0x10c31e86130c9e 0x1834461860a85af 0xc4c1a242d98c22) (w 0x16bc4448095042e 0xac32042dd8086 0x10c16e82fb137a 0x15e41e581b085bb)) (q (w 0x25c31282430fd6 0x193409085af0292 0x72422d837105ba 0x4a090c04305b2) (w 0x25410b834505ca 0x182431b85af1112 0x4e02182d70242 0x165c049804f00e5))))))) (q (q (q (q (q (q (w 0x206c1b980e906d6 0x184417d8223137a 0x4c02181410952 0x206c155404f8016) (w 0x35c027407386be 0x9dc039404f8026 0x18ec30481a50b3a 0x4e0218013009e)) (q (w 0x3941b5837d00ad 0x2bc40d808707aa 0x554009822f032a 0xeac11040138076) (w 0x9540da80b88087 0x278404a8347050e 0xebc00985e904c6 0x1a144a085b88027))) (q (q (w 0x208c1a88076809f 0x15c183800c80af 0x2b202bc1c51046 0x1ce47982190872) (w 0xa8a06bc135116d 0x110422841218322 0x7644a181da82ab 0x150c12e829a832b)) (q (w 0x18642bd80ff0f7a 0x9c410783cb0832 0xd9c247815d0396 0x1e1405241b586ca) (w 0xc14185800c838b 0x1860d7806084ef 0x13c20e7c1cf0a75 0xa6e2dc833d0422)))) (q (q (q (w 0x8fa16bc2110659 0x97211fc26704da 0x22b411542d9803e 0xc34029824c85bb) (w 0x2340ed424d8016 0x35a16cc25d05b2 0x2c00a40d783f6 0xb9636b8016802b)) (q (w 0xc161be83750019 0xc1e10782110a2d 0x1bc031835f0685 0x522037c00b044e) (w 0xcc14442278ef2 0x45608a822a8617 0x19e07382dd00cd 0x8c20b5c00b02d5))) (q (q (w 0x2c38042318016 0xc4e005870c85bb 0x13520d9c00b0365 0x2c03d43238016) (w 0x8a6005822880f7 0x10212dc00b04b5 0x2c13740418016 0x45608a80e68017)) (q (w 0x922137c2eb13a5 0x83c44742318462 0x93c0db82308493 0x4560578114836f) (w 0x47608e80810291 0x8c604b89370e75 0x1832196c3770019 0x2a19ac63707e2))))) (q (q (q (q (w 0x3ac0d1405380a6 0x16e419e821c8683 0xf743308801011a 0x2e210ec5190a6a) (w 0xf744924343865e 0x268a1a2c38b0cc2 0x111c33782930972 0xd4604f82fb0772)) (q (w 0xa4a1b5c4c70979 0x16e405189a3088e 0x72449c40a3813e 0xcca1b9c211013e) (w 0xf2199c22f03f6 0x71c0d980c7041a 0x31e125803d845a 0x5620d9c4c90495))) (q (q (w 0x252a0e3c1fb026a 0xa8a106c69905be 0xe9419f42df8766 0x17c156819a867f) (w 0xf7c0b581af00c2 0x17e0dc805b0452 0xe2411c82490b71 0x21bc17d81f90706)) (q (w 0xa22030c727091e 0xbec0fc8383047e 0xaf2030c0610e4e 0x4ce04380170266) (w 0x7044b7804703fd 0x66e4b7813282d7 0x5ae043816b0265 0xe0c371823f0b31)))) (q (q (q (w 0x9b417d8415091e 0x6360c68402835f 0x11dc0dcc21b1175 0x192431a8073015a) (w 0x76400d86470c8a 0x7b20ffc1c90d3e 0x145c31284d30616 0x1cc17d80ad0436)) (q (w 0x196432e821b8392 0xfac2a680be8453 0x123c1b3836507ce 0x1a7c0e48679118a) (w 0x92613f865a817f 0x8a434f8105017e 0x7240ec808b0036 0x8a213fc69f020a))) (q (q (w 0x6c13f84350492 0x4140e481d90116 0x18f2114c69f03fe 0x8a431d863f0eb6) (w 0x1cc0dc41ff83fe 0x86a0dcc0ad07e6 0x22c04682fb0766 0xecc0dc81da8437)) (q (w 0x172a0dcc2fb0436 0xcc2714229887a 0x134c31281ed0493 0x192213fc5170a82) (w 0x6e60e486450372 0x18d2156c1c10495 0x4ac2dd41b98372 0x134410a850b02be)))))) (q (q (q (q (q (w 0x74409480970a52 0x1734054412982ea 0x83c06e83070153 0xc5c0ba8129091e) (w 0x4a60e480f703b6 0x253410b82ad0b49 0xc1c26986250142 0x132c32c848f01ba)) (q (w 0x4a4046808b0436 0x6143b440a18372 0xbec056844b079e 0x145a050c0a10cb6) (w 0x35407540a98152 0x189427d86c903da 0x37418381610152 0x18f423b848f041e))) (q (q (w 0x18ec31f8129011a 0x7fc0e481b90142 0x35636480a88143 0x1cc21c87ff0fd5) (w 0x1a7c00d811105f6 0x4ae0e481d90116 0x19dc061862509e5 0x1e5410c820b0706)) (q (w 0x22c34f801b092e 0x1962061c1c903b2 0x30c3f5815f88ee 0x76400d808b0256) (w 0x4ae0e481110d3e 0x18417d807305bd 0x44a030c1c90222 0x1a94330868d07fa)))) (q (q (q (w 0x16940e0824b042e 0x25040c580e90996 0x4ac08885170a36 0x1962039c1c903b6) (w 0x4ac0308073041e 0x18943fb87cc80e7 0x80c47180b5030b 0x1cc046808b0fd6)) (q (w 0x57c09581c90222 0x49a030c12b00c2 0x27141b2823f0136 0x197413881b1084a) (w 0x76404583f30fd6 0x90c3b440738392 0x25d4039409b879e 0x1ce04d82fb0d3e))) (q (q (w 0x16431283070cb9 0xfcc04d80730766 0x724030865b05f6 0x1fac0bb84aa80c3) (w 0x1a7c0ec801b0116 0x44402740738392 0x49e21c88f30392 0x1d0420f82d90e15)) (q (w 0x49c247837b01d6 0x13f428b85410316 0x44421c88f30a36 0x44428b86db0392) (w 0x10e447989d70392 0x4ae0b885be824f 0x4444798073024e 0x18431d863f0872))))) (q (q (q (q (w 0x23b2030c0a10392 0x1fdc30f80e9034e 0x147c34a84b50a96 0x146c16784d7124a) (w 0x25340d3847080e7 0xbec14584ef07d6 0x7da050c4d10a42 0xe1c309864f03f6)) (q (w 0x6c050828282bf 0x2860ec808b03ae 0xf8c24687a1063d 0x1df20bbc1090a02) (w 0x11c424681a70f42 0x253412b83eb07d2 0x28430f82890062 0x76400d808b02ee))) (q (q (w 0x1cc24b81cb03ae 0xe2425740a185f6 0xd9c10e41a7887e 0xe1c468815f11ba) (w 0x1cc24b81a70142 0xbdc14940a185f6 0x75c00d84dd0506 0x23d200dc1d90116)) (q (w 0x123c0eb861f07d6 0x5f41c18389090a 0x2842208251054a 0x151c3c540a185f6) (w 0x184a0d3c2fb09a2 0xc405d81b9839e 0x1b8c0af81a70512 0x75c0ee8485011a)))) (q (q (q (w 0x1ffc21f897508a6 0x2492050c2fb0142 0x57e247868d054a 0x6e417d87f703e9) (w 0xb4c27841a7887e 0x123c10789250d2a 0xecc220843f034e 0x1f2a0d3c2fb0142)) (q (w 0x854128852b0d5e 0x57c17d83b30546 0xecc0d3817d0322 0x6da050c2fb0142) (w 0x18440afc1fb0996 0x1852050c0610142 0x28403081a782be 0x6de13682888143))) (q (q (w 0x1bc413a83830035 0x1fc03984970396 0xbec0db84390ffe 0xa8c492881e8037) (w 0x1fc3ff801b0322 0x18ba00dc2fb0872 0x18440fd85b5044a 0x18405081a70036)) (q (w 0x1840af86088037 0x6143fa401b8036 0xc4c29d40618176 0x1ce1f980610996) (w 0xc1a050c0c30641 0xb4c01580a10696 0xfcc0308073091e 0x18600d81550c3e))))))))) (q (q (q (q (q (q (q (q (w 0x132c18981a50b2d 0x6c0a080610c1a 0x1fd401f86a880c3 0x1ce47182a2807f) (w 0x2bc0afc06f0495 0x4f40724185845a 0x234409ec363064e 0x8b40c283490c62)) (q (w 0xfc265864f0a76 0xfe030861f04aa 0x5140d3c2c90629 0x1fec3308365124a) (w 0xbec06d81550c3e 0x1ac4163848f05a6 0x5140d384f08373 0xb4c16381b90706))) (q (q (w 0x77c01f848f01b6 0x187c17d86b100c2 0x192201fc01b02aa 0x132c127819d110e) (w 0x18601f801b0282 0xdfc0de81850b51 0x51635882630456 0x132c0a2805d0c65)) (q (w 0xfc03081df0cba 0xbac06c403f8036 0x1f341e183c506da 0x268c31285650b0e) (w 0x2f405d86c90fee 0x253a030c1c906e2 0x83c18385a51372 0x22ac23b80a10626)))) (q (q (q (w 0x1912050c6110282 0x2f405d808b0412 0xe1c3d940d98da6 0x25405780ff0c5e) (w 0x237c0ce806f0296 0x28406c80e90b4a 0xfc32d86590996 0x12543a2403f8036)) (q (w 0x1ac413386f10ff6 0x187c21c817d0562 0x72c0c8861880df 0x1bc1c184f10866) (w 0x10e40be87ff0562 0x99c17d84150c3e 0x6ba037c65d0d62 0x1c9c0fc89250402))) (q (q (w 0x10543588103103e 0x230c32482fb01b6 0x1be00d803f00de 0xe6a050c1850c21) (w 0x18bc38e838707a2 0x36407485a50142 0x276c08184cb0cb2 0x6c01f806f0cb6)) (q (w 0x18d2037c63d007f 0x2f405d808b0412 0xac31a40a18da6 0x8b40af40d98142) (w 0x6142ce41458b3a 0x18ec06c860902f2 0x1174124814682ab 0x129428d81d50a86))))) (q (q (q (q (w 0x1ea448f415f8362 0x2540a2417d8342 0x263443941458172 0x23404580b502be) (w 0x55431380f1028a 0x36430482e702f2 0x5f416986e30142 0x1bc265863b091e)) (q (w 0x6e00d803f0c7e 0x7b41d5812f0511 0x2b42e5809f0116 0x4c30986310392) (w 0x6b4323403f85f6 0xbec354807103ea 0xccc29d406f826a 0xfc327863100de))) (q (q (w 0x181a01fc01b0026 0x1fd41bf801302a6 0x1fd420d835080df 0x2512038c6a906ca) (w 0x17a06cc94d065e 0x1b5c1558047026e 0x1af406c859700bf 0xfc03780710c1a)) (q (w 0xd8c3fa837f0036 0xdfc0a9406f8d52 0x16c15f86de80e3 0x1b5c1558187008e) (w 0x1fec1b1836706ca 0x166c1f981c100e2 0x1c607480130c0e 0x2b404f81990085)))) (q (q (q (w 0x10e0d882fb0392 0x130202fc6bd00bd 0x8d402f835f08aa 0xee4021860d0b2e) (w 0x1c407484a906fe 0x10e00d803f00de 0xd941b383730145 0x12448240a38ff6)) (q (w 0x165c0e0805f0556 0x1fec1b180a30c1a 0xfc25480710086 0x10e03780e90036) (w 0xafc0ab80a71049 0x18ac37281350d7a 0x66a024c0130952 0x36411b85a103f6))) (q (q (w 0x6c00983490092 0xd8c3fa841b0086 0xfe01f86a906ca 0x1684024c1fb02d5) (w 0x10c00d823700bf 0x21ea01fc03f01d2 0x7242e5809f0846 0x184411b801a8087)) (q (w 0x193431786590086 0x6c00984a9007e 0x112c06888ec807f 0x172c4d181ed05aa) (w 0x7241ec809f10f6 0x18c430980fb0216 0xd7a037c61f05f6 0xcbc14b807192ae)))))) (q (q (q (q (q (w 0x28e358837f0702 0x8f4051813d0ff5 0x12a4327863100de 0x95400d80130692) (w 0x9fa037c03f0c3e 0x28e0e483210462 0x29e19e813f0361 0x36c1ec83f30145)) (q (w 0x17430340a385f6 0x17431440ad8146 0x79405380ad03be 0x12a430f825500de) (w 0xfc00d80130692 0xaec045887880bb 0x1b4c05e841b08ce 0x6c4159828080df))) (q (q (w 0x27c08c82d504e2 0xae037810b0056 0xa4c13580ff0e25 0xd9c1b282891002) (w 0x1bc08583b9077a 0x2240388326815b 0xa2412a832f0172 0x1c61bf83bb0516)) (q (w 0x1043e3804b00ed 0xec406f80630156 0x14c0064041846a 0xba4020830502ae) (w 0x18440568071077e 0x1bc07485a50056 0x193431786590d7a 0x4c1a4803f00ba)))) (q (q (q (w 0x4c318402b8036 0x6c17d88c7007f 0xa0a020c6590056 0x1ffc33d8489093e) (w 0x99c21d87f900ea 0x1fd435483650dca 0x12e17d81b70836 0x66428b8221061d)) (q (w 0xa0a029c1c90362 0x25d4007841703aa 0x14c1b38365081a 0x181c0e4809b07e6) (w 0x12c074859b0092 0x3e31782fb036e 0x1bac200838501e5 0x21ec0c9829505aa))) (q (q (w 0x16940248611013e 0x3c13489451192 0x6c00984a90082 0x1ac432c400f8056) (w 0x3b2020c03f04d2 0x1fea025c003014a 0x97414783670726 0x13b42b385450096)) (q (w 0x29c05184d9059e 0x187c20a826704aa 0x1ac406d81e50852 0x1182029c62f05f6) (w 0x1bc14482f10776 0x3c020805304d2 0x4c1a484a90056 0xa8417c400f8036))))) (q (q (q (q (w 0x7242e5809f0d92 0xbcc18c85d68057 0xa24404833705da 0x22c3668189025e) (w 0x1062e5809f10f6 0x130421b86c108d5 0x107c076839106fe 0x8bc0f88635012a)) (q (w 0x4c31e862703f6 0x12a40208609026a 0x6c00986270c76 0x18d2029c00f0c6e) (w 0x18e31e805d83ca 0x1c613282ed0511 0x4c029834900c5 0x14e007863b0036))) (q (q (w 0x1fe418c86e306b1 0xa54404866904fa 0x18e134809f10f6 0x16740e081fb0ec1) (w 0x18c30482690dde 0x18ec00986270c7a 0x14e007801b00a6 0x3b438f83190629)) (q (w 0x18f402e805280eb 0x4c1a4800f0c76 0x26d4196400f8036 0xd1c32786f30826) (w 0xd1c42a80b68037 0x1c8c2f44053902e 0xba400d405d873e 0x6e318800f00ba)))) (q (q (q (w 0x1b4c06e82a70151 0x17624786e30d92 0x1a0c174837f07ad 0x1de2478441054a) (w 0x22029c34700a5 0x1ec07280098196 0xde41cf82af08f2 0x3aa04dc6510de6)) (q (w 0x2a427e801d0e16 0x11dc19e80f70a36 0x225a051c48f01ba 0x20d409680330dde) (w 0x22c05a86cd03d6 0x123c06e80a3011a 0xed404d80a38392 0x98c2f4409b868e))) (q (q (w 0x1984075837f0dde 0xed428d892509fa 0xb443858278814b 0x83c053875b04aa) (w 0x123c3718077014a 0xd1c1da80530136 0x1dc06b861480ef 0x14c1da809b066a)) (q (w 0x3dc10880a880a7 0x1b0439440778b72 0x124116841f0b36 0x26e303862903f6) (w 0x176029863300ba 0x17431980a30135 0x1832029c3b500a6 0x14c007405d844a))))))) (q (q (q (q (q (q (w 0xcf418840538036 0xa408f83608137 0x22c05a86cd03d6 0xa60e483710136) (w 0x19041318431032d 0xc9c12a828702b6 0x224045815f06c6 0x1c5a04dc0ed0172)) (q (w 0x1b8c04d80950656 0xd1c0f2848f02fa 0x192400d8053001e 0x6c029834703ca) (w 0x74c1a7409b801e 0x138c0198369028e 0x15042aa84d30ab6 0x57c04585170a36))) (q (q (w 0x29604582d30dc6 0x2ec04582090c51 0x227a053c6d3017a 0x186c31440ab8dc6) (w 0x29c0d280ab041e 0x18cc315848f02fa 0x3c1da80530136 0xae40ee401b8036)) (q (w 0x4ec323405380da 0xed409383ac8137 0x26e00d800f0136 0x1972029c12b00a5) (w 0x8fc0b4409b8136 0x123c3a087270cfa 0x13bc05d40a78872 0x83c49284e104da)))) (q (q (q (w 0x22c09380a7093a 0x1c9c40f80bd011a 0x422055c48f0dc6 0x140c275804b8096) (w 0x3ac0ed84f709ea 0x138417f848904da 0x49c492807f0802 0x107c24786e3103e)) (q (w 0xcf4055843906f6 0xbfc13683c0816f 0x83c492807f09c2 0x23404580a7093a) (w 0x1b8c0558127016e 0x1fe40f8727091e 0xde419382550109 0xce2042c089068e))) (q (q (w 0x84402c80ab812a 0x13205bc1c90b72 0x21405b86150446 0x26c03f863307ea) (w 0x13600d800f076a 0x2492029c43900a5 0xd340af407f867a 0x1fc046808b014e)) (q (w 0x40c24786e302fa 0x1fe461881f0e4e 0x88c1cf81150c29 0x18cc04283f5016e) (w 0xed4026809b00fe 0x1bdc00d83f5001e 0x25ac10f401b801e 0x193c2e58613045a))))) (q (q (q (q (w 0x1954269404d8036 0x694284407f8a1a 0x172c30780b90132 0xed4327804d017a) (w 0x1972026c01b001e 0x644492409b856a 0x12040ec81e90962 0x10e40b980530912)) (q (w 0xed4026809b0cba 0x21fa026c01b001e 0x1bbc00c80b905a6 0x7ec1a2805f0266) (w 0x1944306848f0482 0x50a029c5cb067a 0x1bbc15282d3111e 0x6aa02fc48f05fe))) (q (q (w 0x38402883990596 0xaac023805b06ba 0xde436b85970382 0x7ec11681f2808f) (w 0x17c023809b826a 0xed40788241068a 0x26c30a4047867a 0x172c029804700bf)) (q (w 0x3ac0b28148808f 0x1fc27c851711ce 0x172c30780b90132 0xed402380bd05ae) (w 0x13844924047867a 0x14e19e881f0482 0x14c30a80490b51 0x11c03182690dde)))) (q (q (q (w 0x14c14e4099876a 0x11c13480630132 0x6c00783b5009a 0x9ec17988a2808f) (w 0xedc41a812f0512 0x21ec015898d0d9a 0x3c4045808d013e 0xbfc1c58856809b)) (q (w 0x7ec32385a703ee 0x23402686130092 0x13632780f10116 0x3ec4c68219019d) (w 0x22c046809f10f6 0xb4155405381e2 0xbba03fc08b00fe 0x78a04cc4f30182))) (q (q (w 0x151408084e30aae 0x2ec24b81cb1162 0xd5c04c84670346 0x1fc27c856101d6) (w 0x13402981a50b4e 0x193c078808b011a 0x197402383b506f2 0x94a026c01b001e)) (q (w 0x10e434b89471346 0x6c32e804d04d2 0xaa026c047011a 0x115c143402b8146) (w 0xa9a029c3150a9e 0x1b8c4c68345013a 0xb4c029407f891e 0x1fc16981310133)))))) (q (q (q (q (q (w 0xae078848f0056 0x259c0e58559069d 0x2340af8099014a 0x5f437180f10116) (w 0x8e203fc48f05a6 0x107c104839111ca 0xac0be82d300fe 0x3c4247808b011a)) (q (w 0x1944020805e8057 0xac32440418056 0xed400d8047009a 0xd341c8402b801e) (w 0x3d4107861d09e2 0x107c4df814f0412 0x1c4015861b0202 0x134045808d0082))) (q (q (w 0x11c00783b50036 0x1a5c2a480988057 0x1852020c48f01e2 0x16a41da80630092) (w 0x12613486ef0082 0x12202fc9a909c5 0x1340158041056e 0x3c023808d0116)) (q (w 0x1474458401b8036 0x6c37b800e8057 0x10648181d88037 0x5a023c01b0cb1) (w 0x85c07180c51036 0x6407686a5012a 0x37405485cd073e 0x4c32d864d01ee)))) (q (q (q (w 0x53407280268033 0x9e308834706f2 0x11dc247833d0031 0x4c32d864d004e) (w 0x1bcc004807a8033 0x2241a3837908f2 0x11c326839f0032 0xa2004c01b001e)) (q (w 0x6fc34640199156 0x19a013c9250cc2 0x5a014c181045a 0x16c03c82e10042) (w 0x6ec028827712e6 0x9c0c083230052 0x8ec07380c9018a 0x196c326839f045a))) (q (q (w 0x6430886590026 0x2f416b80b9012a 0x1964009865b067a 0x2241a388468043) (w 0x3c00480210053 0x26c30840098036 0x11e32685cb0043 0x33407582f50509)) (q (w 0x86442e804989fa 0xc6c1b5865b025a 0xcdc13e85d506fe 0x85c0c4812f106a) (w 0x72404f887b0d9a 0x22c0468659076a 0x3c3268021008e 0x8600d80090c5e))))) (q (q (q (q (w 0x268c0d8857d0795 0x11e2e580fb0232 0xb5c026c2e30c89 0x12028c659008e) (w 0x5240ea81d30236 0xf743b9838d0296 0x15ea002c48f0116 0x9c41e582b312ce)) (q (w 0x234023815f004e 0x16e002848f0116 0x3d420c885d0f65 0x7f402d81010412) (w 0x16045808d000a 0x14400286f70cb5 0x18bc0108659076a 0x2600d800f0012))) (q (q (w 0xa4010c0ab0171 0xa600d800f0c5e 0x1bec27884e10d19 0x4342a483d10482) (w 0x1842028c33d04d2 0x16e26387ef07de 0x122c0d8819906dd 0x234321887300a6)) (q (w 0x15241e880510526 0x14e2db8269021a 0x1964029805b0cb5 0x6c00783b50052) (w 0x1ce402640298012 0x196416b80210c5e 0xc9405786108043 0x4c04283470206)))) (q (q (q (w 0x841bc808907ea 0xaa402f8074809b 0x14c14483950582 0x134317871d134e) (w 0x19641da8021011a 0x3c00d80090052 0x3a417e80388013 0x218c29d8038801f)) (q (w 0x6e034863d0c62 0xc14010c96f05c9 0x18c4014c7b9008a 0x24327801b0b4e) (w 0x1324008816c8037 0x2400d801188be 0x1944009862a8037 0x11603e86328073))) (q (q (w 0x13630380130c29 0x16e05d8163050d 0x1b1201fc03f0cb9 0x193c1148613026a) (w 0x132410b83a680c7 0x18c31e861310f6 0x18f400a864f03ce 0x2432781e700c6)) (q (w 0x79c0c140638036 0x1022033c64f089e 0x113c0338613026a 0x18c32781e70cba) (w 0x21f200dc0090036 0xb12031c0b50406 0x40422986d50da6 0x184031859080cf)))))))) (q (q (q (q (q (q (w 0x2422f86130842 0x6c44389bf0202 0x191c36a811701f2 0x186318801b0c7a) (w 0x18e0a084c905b9 0x31a034c1df0741 0x1a40314071845a 0xfc00d80610012)) (q (w 0x27c1b887b280c3 0x3b43d940698392 0x27405a802a80eb 0x191c080806700ea) (w 0x117c1c385d300d2 0x18e03180088057 0xe8a033c09500e1 0x19c05c808904b6))) (q (q (w 0xac31e84c906f2 0xac31e806303be 0xae030801b0012 0x117c0a0879705b9) (w 0x116425d40618012 0x77c32e845f0f2e 0x193c00d800900c2 0xe0c1cb401b8056)) (q (w 0x106c3cf828d0892 0xef40bb402b891e 0x1a7c33c808d0116 0x11dc0e4848f0b72) (w 0x210c148823280c3 0x22c03b40638a9a 0x155424680630006 0x184107830702c2)))) (q (q (q (w 0x724168857f0056 0xe24780dd08ee 0x15fc2c082a10315 0x37423b802b0d92) (w 0x4a405f402b891e 0xa32030c097016a 0xf4414487cb0586 0xb3c05485870066)) (q (w 0x19dc3668219025a 0xc015806101da 0x1834001c47701ba 0xa030c48f0c6e) (w 0xd3416d4003891e 0x6c410c87950856 0x1b4c06a406784e2 0x1c628e807680d3))) (q (q (w 0x137c149834d0519 0xa2414383e50586 0x1b34019848d07a2 0x22c05a80a900c6) (w 0x161c0348071011a 0x19c16781610a2e 0x37423b81c90c6a 0x6c22f8003091e)) (q (w 0x21341f340038012 0x6c40b3808b0067 0x72c19e841904e2 0x18e247879f041e) (w 0x19e108842d1189 0x1a62c087cd0519 0x251418287b90b2d 0x2ec016803100aa))))) (q (q (q (q (w 0x234045806909a6 0x9c0c080bd0112 0x123c20d879f00c6 0x181c22f860b00ce) (w 0x3a40148596805b 0xc3038609005a 0x6c004845f00c2 0xb602e862a8007)) (q (w 0xdc0ac80230265 0x4d40f381c303f6 0x2400181df005a 0x7f400c802a8007) (w 0x26fc20c80268047 0x182c015c1fd0202 0x6c004845f0046 0x6405040238006))) (q (q (w 0x6c0fe80230c12 0x23fc0a440198006 0x6c2011c48f0ee6 0x8c0fe8027036a) (w 0xb40158634805b 0x6c0ef802b88be 0xe00180190012 0xd6a00cc0090162)) (q (w 0x64016c00908be 0x2c400440038006 0x11fc40581b28033 0x12448040318992) (w 0x11742ea812f071a 0x26343668075025a 0x21ec06e808d0116 0xde2e58477013e)))) (q (q (q (w 0x82024c48f0452 0x9140a8805706ea 0x254106840b026e 0x1d421b8597042e) (w 0x213c0e181bd0cc2 0x183430481e7070e 0x6c004845f0092 0x8600183290952)) (q (w 0xed422f848f006d 0x90419e8026806f 0xc240f0800c804f 0x79c04480310606) (w 0xd0c14440498386 0x9c1ee803105d2 0x18340f381c30092 0x2422f8021006e))) (q (q (w 0x91a010c0030036 0x8601080090386 0xae22f80470055 0x11c0118005004d) (w 0x6c010802b076a 0xe004845f0006 0x1ddc31980290b51 0x117c022800f0386)) (q (w 0x86058863e800b 0x117c0228013000a 0x3c1098648800b 0x1422f80450026) (w 0x1400c863e800b 0x2422f80450026 0x1600180390036 0x10c30a8025038d)))))) (q (q (q (q (w 0x1db430a40198ca2 0x6431f84c9002a 0x6632881e70386 0x6400481c30eed) (w 0x14001801b0012 0x168412680168033 0x341828157010e 0xfb430680e90122)) (q (w 0x18dc023806f098a 0x3ba00bc45f0ca2 0x9632480238202 0x1bc05680e90362) (w 0x9e22f863f008e 0x2a014c14107b5 0x341828157061a 0x1b1c1f6859f006a))) (q (q (w 0x8c004844f047a 0x1bc05680e90362 0x5c013802902f6 0x1402383290692) (w 0x6c00c845f0006 0xcfc306400b8012 0x24c4b0400d8ca2 0xde446f825b007a)) (q (w 0x3423186150992 0x2422f80470016 0x1400c80030036 0x13c0c583008007) (w 0x1f341a783c2800b 0x22c4d184d30526 0x1b4c3f28799000a 0x7241f080b30222)))) (q (q (w 0x1a5423d880e800b 0x6540ec851d0e76 0x1a7a005c1c9009e 0x8643f581051166) (w 0x23404580b50cee 0xf8400280b30016 0xc32381c90222 0x89430940058c7a)) (q (w 0x184a002c0050c62 0x44004400b802a 0x30a002c03f000a 0x72446d400d841e) (w 0x123418e836e8023 0x7bc20883e10fc6 0x11dc247801101da 0xac1c90222)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,835637),(2,68175492718632),(3,220453289377796),(4,1966133),(5,1085491213576355880),(6,4686035998005921243189),(7,14429200401),(8,31131979925116371207553045),(9,2089175),(10,314474552710640065188769103894),(14,37936842579973),(16,1144046810932691040),(18,628911625732481493942806061072),(22,123709420126261),(25,170159296240665455230585544269274248683538),(29,52),(31,8456732758),(32,563009331076177940),(34,117656200806486),(37,48522460603633246280051659475993796614),(38,100064014549046),(40,4686036001306335158292),(41,4686036001306939416629),(44,4648854256392002174998),(45,3173146255141665652740),(47,450407796190666756),(50,1459221260285812740),(51,572025878931218477),(54,29140346839060),(57,4686031492757160575020),(64,69825900978223),(71,571990141984759834),(88,16175079639),(89,463924641380319239),(105,1153054008510177320),(118,3556950021),(121,38085295888482371839246382),(129,572013781216305193),(131,311994743623349229471994052612),(132,10773348923201055662084),(135,33549831559837081724575750),(136,572013781216280623),(137,14942434725583399936070),(138,1035949974515859639),(142,69825900961833),(144,4686031501553253597228),(145,56628070391815),(156,490925348289355796),(183,68727664812109),(191,1148550411231789246),(197,1787959292192882708),(198,499956190064197679),(199,3318039),(202,4575076286196907098132),(204,563000534513369133),(216,68725651234869),(219,6912868359),(225,16174686248),(226,84024144933895957916082194),(232,4575067280097163911190),(247,255033179546553311831286497284),(250,4575229423429523963936),(253,12416639016),(259,572024229798363183),(272,567488191557648428),(273,12818825270),(274,14429904936),(275,33852062978711942066389008),(287,3800434644936837996565),(288,572025875709927444),(289,56628540219439),(300,567510184340676663),(303,314474553005990655443782287404),(304,38388006882153158119112748),(311,56631359037508),(312,68726724976693),(313,572013784035155975),(314,572024229798355023),(320,309518863434048459936100737077),(329,224306412503116),(330,463925193283657781),(332,572013783833829438),(333,309512213530320777191709065236),(335,67627347927078),(336,216057591799814),(337,558479892791279660),(346,69825901289527),(352,56630687965263),(359,224854020571180),(363,562979093499682836),(364,11953940561512599298098),(369,3726485526409218695188),(394,3689754181594427990020),(395,454892702778163205),(397,563017027187785773),(408,563009333156831302),(413,504463087085592613),(414,68723436593172),(415,140203907621047),(416,15090733741769492963344),(423,53882311630898),(425,432396696753373211),(440,29140413915141),(458,4649142518107792515159),(461,31133308234818612279812137),(462,1967626491485306554722645574828038),(470,68176164077622),(484,59926940852265),(485,110016861775403971802210345),(486,7449731142),(487,61026586763311),(524,68723436593188),(525,68725986926624),(553,3557064723),(556,140200551350326),(558,222652312633348),(571,572025875844210733),(614,213856219611140),(623,69827377856604),(624,56629546967087),(625,178127595159556),(631,3173083187703512612868),(638,3318049),(639,3350817),(642,3252517),(651,217707194990636),(653,222105241501740),(659,3350833),(673,3318085),(676,69825901322327),(677,222657145061452),(681,33853944789819433645621292),(686,3318111),(716,18135842856281025699545094),(725,56627600588807),(731,6912925715),(732,32989040254996),(737,60480052543575),(747,4649011904371877331020),(780,454896551270432809),(784,563000534983155732),(785,31131979875570177766735876),(786,218256749289476),(816,69827377741886),(820,56631157776406),(830,3542202753600629358668),(833,69827377872990),(834,30240126828564),(838,69827377872958),(849,572010484829143110),(873,3557031941),(874,55528894308390),(885,495452589698629654),(892,60480052568102),(909,56631157776422),(911,56630687973398),(956,4132331908230449299472),(961,2662705),(962,56631425687559),(963,59380540940324),(964,56631426277455),(968,96114288681857373186736174),(971,141295700902000),(977,6510207046),(991,56631157776435),(997,1824027674583752780),(1003,68726725247067),(1013,255033179546539802133392408580),(1019,6510190624),(1028,47834259308599),(1043,1153045214564941905),(1048,118478530806414892184436742),(1051,563017029805056045),(1057,1801492083522560018),(1085,47832917008437),(1090,441397847553171506),(1092,463904850171043881),(1093,56628540211241),(1107,56630687752233),(1111,140752589668560),(1137,69825297096763),(1138,68726725271643),(1145,69826370822199),(1161,18112131077400955559801738128393388038),(1170,283758665985802284),(1191,6509723665),(1225,60480052510807),(1233,224853684822022),(1235,6912925764),(1243,13429734148748914237484),(1252,56631627087879),(1261,69825901371471)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2509049 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0xbc41de855309bd 0x189400e83170516 0x145c008818b002a 0x3423b81c90222) (w 0x1a0c1fb834e801b 0x152c2a988e509be 0xa1c145826705ea 0x1894075801d062e)) (q (w 0x145c00a84fd0316 0x724088833d0a36 0x110c1a9401588ee 0x6c4479808f0566) (w 0x54008820f04e2 0x7240888477001a 0x10ac0db804a801b 0x97c3e584df05e2))) (q (q (w 0x63c282868d0cc2 0xcf428d8517124a 0xf8430540118482 0x562478011040e) (w 0x146c0c781c50171 0x114c0ed8489040e 0x9140fd8014802f 0x44222868d042e)) (q (w 0x340e1848f002e 0x90419e800908be 0x44a008c0050006 0x249422e866104da) (w 0xe0c11f40158a36 0x1114346868309c2 0xa0200bc48f02de 0x9c40d883650066)))) (q (q (q (w 0xa1a00cc1cb0832 0x20dc1b2823f062a 0x5bc046827500ce 0x5c00c8015091e) (w 0x5bc045808d04ea 0x340088015891e 0x2422f8003000a 0x189c11286088023)) (q (w 0xc22f800d0022 0xb2006c009000a 0x36004800d0162 0xef414d842f0fad) (w 0x15f4137828b05e2 0xb3c369801d062e 0x5d40e4833d0fd6 0x1922008c5b90d0a))) (q (q (w 0x4409283cf0df2 0x4c0e48059012e 0x1a140ba845f008a 0x11400980210b72) (w 0x894026401788be 0x117c02280170037 0x10bc1b284a0802f 0x1be420d8579047e)) (q (w 0x2d4312829f080a 0x1fac0f78125079e 0x760e4808b011a 0xbac13781b71225) (w 0x9c40d882b30032 0x22c00e820f0832 0xf34149401d8392 0x2cc11f89a307fe))))) (q (q (q (q (w 0x664240849106ce 0x6c0e4801d0636 0x4c00b80b10c7e 0x117c002800d008a) (w 0x138a002c0030012 0x150c22e826d1392 0x5e13684e2801b 0x146a00dc54308ba)) (q (w 0x6240ca400d801a 0x1a8c38d82990916 0x761348051070e 0x74005c00b0c79) (w 0xe7200ec2b500a2 0x9cc4c986690886 0x862a485b7070e 0x7401080530015))) (q (q (w 0x7442dc400b856a 0x760e4809f0d0a 0x74309822301a5 0x4200ec45f0f2e) (w 0x9a42db887b09c2 0x7641dc87be8023 0x1efc0ed40218c42 0xa1c144801f0776)) (q (w 0x150c271402384d2 0xbc08740278a0e 0x122c2e184030e3e 0x9a408481db0912) (w 0x8c01382110053 0xcf400883950042 0x2c134845f003a 0x5d40f74011817a)))) (q (q (q (w 0x27c34285b901da 0x100a00ec33d0b6e 0x84424485c3021e 0xa1c00f81dd03b6) (w 0x619e82690002 0xa410881390081 0x741ca8001004e 0x184a000c269067a)) (q (w 0x18f412c865d067e 0x2c22f80010022 0xc643c480f28003 0x202433486eb09c2) (w 0x9a404f887b052a 0xb340c680f28023 0x1c7c37584870632 0x20c200ec2690cd2))) (q (q (w 0x7404e805f0542 0x2c000808d0022 0x24002826908be 0x1b415140018006) (w 0x52c0ee81cb0102 0x2212002c0ff06e2 0x3f409082a307ee 0x734229808303b2)) (q (w 0x40c05c800509de 0x1a32002c26d023a 0x1de4492814907fa 0x40c002833d05ae) (w 0x762005c94f023a 0x1e143bc848911c6 0x1cc2cc40118246 0x1b40a540118022)))))) (q (q (q (q (q (w 0xcf4130401f81fa 0x2c14483bb0022 0x7c05c80bd129e 0x1e12005c11d0206) (w 0x462cc81d90912 0xfe4075806b0291 0xd542a2848d09fe 0x238c1b8867d00ca)) (q (w 0xa8c22181cb040a 0x2c17180bd0242 0x7c081811d0022 0xa1c14482a90172) (w 0x154c4724005800a 0x1574221838f051e 0x146c49284b30962 0x44002820f091e))) (q (q (w 0x40c08e82e30016 0x882002c01f0172 0x2e444888b0486 0x114009894f0049) (w 0x117c002803f067a 0x88c1cf81148023 0x4431f800b009a 0x114009803f067a)) (q (w 0x117c002801f07ea 0x1600080030012 0x272416c87830351 0x13bc02d82fd0246) (w 0x343fb81cb03ea 0x276c081811d0176 0x3631182268017 0xfec25788430919)))) (q (q (q (w 0x14840d4814907fa 0x72c13682a1000e 0x22c08e800d092e 0x6a40914007811a) (w 0x14f42a284cd0a4e 0xeec471861909c6 0x340e580070512 0x23400a800b01d2)) (q (w 0x1e081811d0116 0x188c28d86d50035 0xeb2005c08b011a 0x1e081845f000e) (w 0x15ec2668543002d 0x6c430c83cb0aee 0x2c0e58007041e 0x474045808d08be))) (q (q (w 0x138c1fe8790800f 0x75c2a28531090a 0x1e1c0b889a30542 0xf240a585ab028e) (w 0x234003815d01fa 0x1e8a003c11d0206 0xd9c1b28019047e 0xfc012808b0362)) (q (w 0x4c058863f001e 0x14003845f008a 0x1600080030012 0x14c31e84c9115d) (w 0xe6c1bf82e9070e 0xa2416089a70552 0x11640bf400784d2 0x1e5c32e882706ee))))) (q (q (w 0xd02005c45f0c7a 0xcf42a984ff033e 0x26dc19d857d0296 0xaa422f800b0662) (w 0xeec17185d7003e 0xdfc45380bd003e 0xb044d382a90736 0x2e00382690512)) (q (w 0x2c046810700bd 0xb041548007003a 0x1413489a70512 0x2422f80030002) (w 0x76 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h4 h12 h14 h15 h28 h33 h36 h44 h52 h53 h58 h59 h60 h64 h76 h78 h79 h94 h96 h100 h106 h122 h188
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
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
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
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
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2509049 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1449 21),(R (R (R Z2616 u52 52) u59 59) u179 179),(R (R Z4048 u90 90) u126 126)⟩,⟨(R u1 Z415 1),(R u36 Z1819 36),(R u57 Z2923 57),(R u1 Z415 1)⟩,⟨Z898,Z2031,Z3488,Z898⟩,⟨Z1129,Z2383,Z3821,Z1129⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1577 u15 15) u32 32),Z2765,Z4096⟩,⟨Z528,(R u101 Z1898 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z528⟩,⟨Z945,(R u122 (R u106 Z2155 106) 122),Z3546,Z945⟩,⟨Z1189,Z2416,Z3911,Z1189⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z1641 96),Z2815,(R Z4141 u114 114)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u37 Z1959 37),(R (R Z3263 u123 123) u125 125),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨Z989,(R (R Z2219 u105 105) u123 123),Z3635,Z989⟩,⟨(R u96 Z1225 96),(R (R Z2457 u44 44) u176 176),Z4000,(R u96 Z1225 96)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1761 u100 100) u114 114),Z2862,(R u79 Z334 79)⟩,⟨(R (R u79 Z772 79) u80 80),(R u101 Z1998 101),Z3375,(R (R u79 Z772 79) u80 80)⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R (R Z2325 u105 105) u125 125),Z3745,(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩,⟨Z1352,(R u57 Z2490 57),Z4024,Z1352⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1462 21),(R (R Z2642 u113 113) u123 123),Z4056⟩,⟨Z459,(R (R (R (R u36 (R Z1843 u4 4) 36) u44 44) u52 52) u164 164),(R u57 Z2927 57),Z459⟩,⟨Z906,Z2051,Z3498,Z906⟩,⟨(R u21 Z1140 21),Z2390,Z3854,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u96 Z1583 96),Z2769,(R Z4125 u114 114)⟩,⟨(R u79 Z551 79),(R u37 Z1906 37),Z3211,(R u79 Z551 79)⟩,⟨Z957,Z2170,Z3598,Z957⟩,⟨(R Z1206 u32 32),(R u79 Z2424 79),Z3917,(R Z1206 u32 32)⟩⟩,⟨⟨Z179,(R u96 (R (R Z1655 u80 80) u94 94) 96),(R Z2829 u53 53),(R Z4147 u114 114)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u37 Z1970 37),(R u96 Z3310 96),(R u79 (R u78 Z648 78) 79)⟩,⟨(R (R (R (R Z1014 u4 4) u28 28) u52 52) u148 148),(R (R (R Z2274 u76 76) u100 100) u124 124),Z3645,(R (R (R (R Z1014 u4 4) u28 28) u52 52) u148 148)⟩,⟨(R u57 Z1239 57),Z2462,Z4004,(R u57 Z1239 57)⟩⟩,⟨⟨Z353,(R u36 Z1773 36),(R (R (R Z2880 u52 52) u64 64) u184 184),Z353⟩,⟨(R u12 Z795 12),Z2011,Z3420,(R u12 Z795 12)⟩,⟨(R u85 Z1073 85),(R (R Z2351 u14 14) u42 42),Z3753,(R u85 Z1073 85)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2551,Z4029,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1518,Z2680,Z4061⟩,⟨(R u106 (R u78 Z492 78) 106),(R u37 Z1879 37),(R u57 Z3111 57),(R u106 (R u78 Z492 78) 106)⟩,⟨(R Z932 u114 114),(R Z2059 u100 100),Z3506,(R Z932 u114 114)⟩,⟨(R u21 Z1144 21),(R Z2406 u15 15),Z3899,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u96 (R u79 Z1587 79) 96),(R Z2777 u53 53),(R Z4131 u126 126)⟩,⟨Z558,(R u37 Z1911 37),(R (R (R Z3233 u59 59) u64 64) u191 191),Z558⟩,⟨Z969,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3608,Z969⟩,⟨(R u96 Z1216 96),(R u79 Z2428 79),(R Z3984 u90 90),(R u96 Z1216 96)⟩⟩,⟨⟨(R u78 Z287 78),(R u101 (R u65 Z1692 65) 101),Z2838,Z4153⟩,⟨(R (R u78 Z719 78) u80 80),(R Z1983 u167 167),Z3319,(R (R u78 Z719 78) u80 80)⟩,⟨Z1023,(R u37 Z2284 37),Z3666,Z1023⟩,⟨(R u57 Z1251 57),Z2475,Z4010,(R u57 Z1251 57)⟩⟩,⟨⟨(R Z400 u80 80),Z1783,(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z400 u80 80)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z2022 36),Z3428,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1078 21),(R u106 Z2356 106),Z3769,(R u21 Z1078 21)⟩,⟨(R Z1388 u89 89),(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z4034 u90 90),(R Z1388 u89 89)⟩⟩⟩,⟨⟨⟨Z35,Z1566,(R u101 (R u85 Z2736 85) 101),Z4086⟩,⟨(R u12 Z516 12),(R u101 Z1892 101),(R Z3129 u53 53),(R u12 Z516 12)⟩,⟨Z941,(R u57 Z2076 57),Z3522,Z941⟩,⟨(R u85 Z1171 85),(R u79 Z2412 79),Z3905,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u79 Z1595 79),Z2811,Z4136⟩,⟨(R (R (R (R u12 (R Z589 u4 4) 12) u28 28) u44 44) u140 140),(R u101 Z1934 101),(R (R Z3258 u123 123) u125 125),(R (R (R (R u12 (R Z589 u4 4) 12) u28 28) u44 44) u140 140)⟩,⟨Z979,Z2203,Z3612,Z979⟩,⟨Z1220,Z2439,Z3992,Z1220⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),(R u36 Z1725 36),Z2851,(R Z4163 u126 126)⟩,⟨(R u79 Z761 79),(R u101 Z1988 101),Z3325,(R u79 Z761 79)⟩,⟨Z1037,(R Z2299 u173 173),Z3701,Z1037⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2484 u80 80),Z4016,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z405 u80 80),Z1809,Z2907,(R Z405 u80 80)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2026,Z3471,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1085 21),(R u106 (R u78 Z2368 78) 106),Z3813,(R u21 Z1085 21)⟩,⟨(R (R Z1393 u89 89) u123 123),Z2607,(R (R Z4042 u90 90) u114 114),(R (R Z1393 u89 89) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1452 21),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z4049 u90 90)⟩,⟨(R u1 Z421 1),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u57 Z2924 57),(R u1 Z421 1)⟩,⟨Z899,Z2045,Z3489,Z899⟩,⟨(R u21 Z1130 21),Z2385,Z3823,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1578 u15 15) u32 32),Z2766,(R Z4100 u126 126)⟩,⟨Z532,(R u101 Z1901 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z532⟩,⟨Z946,(R u106 Z2158 106),Z3547,Z946⟩,⟨Z1195,(R u79 Z2417 79),Z3913,Z1195⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1650 96),Z2823,(R Z4143 u114 114)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u37 Z1960 37),Z3298,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨Z990,(R (R Z2220 u105 105) u123 123),Z3639,Z990⟩,⟨(R u96 Z1226 96),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z4001 u114 114),(R u96 Z1226 96)⟩⟩,⟨⟨(R u79 Z335 79),Z1765,Z2863,(R u79 Z335 79)⟩,⟨(R (R u79 Z773 79) u80 80),(R u101 Z1999 101),Z3385,(R (R u79 Z773 79) u80 80)⟩,⟨(R u85 Z1062 85),Z2329,Z3747,(R u85 Z1062 85)⟩,⟨Z1353,(R (R Z2511 u33 33) u53 53),Z4025,Z1353⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1470 u157 157),(R Z2643 u113 113),(R Z4057 u114 114)⟩,⟨(R u12 Z462 12),(R (R (R (R u36 (R Z1844 u4 4) 36) u44 44) u52 52) u164 164),(R u57 Z2928 57),(R u12 Z462 12)⟩,⟨Z921,Z2052,Z3500,Z921⟩,⟨(R u21 Z1141 21),Z2394,Z3866,(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u96 Z1584 96),Z2770,Z4126⟩,⟨(R u79 Z555 79),(R u37 Z1907 37),Z3227,(R u79 Z555 79)⟩,⟨Z959,Z2181,Z3603,Z959⟩,⟨(R Z1208 u32 32),Z2425,Z3981,(R Z1208 u32 32)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u96 (R (R Z1656 u80 80) u94 94) 96),(R Z2830 u53 53),Z4149⟩,⟨(R u78 Z702 78),(R u37 Z1971 37),(R (R Z3311 u124 124) u126 126),(R u78 Z702 78)⟩,⟨(R (R (R (R Z1015 u4 4) u28 28) u52 52) u148 148),Z2276,Z3661,(R (R (R (R Z1015 u4 4) u28 28) u52 52) u148 148)⟩,⟨(R u57 Z1242 57),Z2466,Z4006,(R u57 Z1242 57)⟩⟩,⟨⟨Z373,(R u36 Z1774 36),(R (R (R Z2881 u52 52) u64 64) u184 184),Z373⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u36 Z2016 36),Z3422,(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2352 u14 14) u42 42),Z3755,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2560,Z4030,(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1521 u14 14) u32 32),(R (R (R Z2697 u100 100) u114 114) u124 124),(R Z4063 u126 126)⟩,⟨(R u106 (R u78 Z503 78) 106),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z3112 57),(R u106 (R u78 Z503 78) 106)⟩,⟨(R (R Z933 u90 90) u114 114),(R Z2060 u100 100),Z3517,(R (R Z933 u90 90) u114 114)⟩,⟨(R Z1154 u151 151),(R Z2408 u15 15),Z3900,(R Z1154 u151 151)⟩⟩,⟨⟨(R u1 Z104 1),(R u96 Z1588 96),(R Z2778 u53 53),Z4132⟩,⟨(R Z562 u76 76),(R u37 Z1913 37),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z562 u76 76)⟩,⟨Z970,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3609,Z970⟩,⟨(R u96 Z1217 96),Z2429,Z3985,(R u96 Z1217 96)⟩⟩,⟨⟨(R u78 Z288 78),(R u101 (R u65 Z1698 65) 101),Z2840,Z4155⟩,⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R u101 Z1985 101),Z3321,(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1024,(R u37 Z2285 37),Z3668,Z1024⟩,⟨Z1296,Z2478,(R Z4013 u126 126),Z1296⟩⟩,⟨⟨(R Z401 u80 80),Z1785,Z2893,(R Z401 u80 80)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z2023 36),Z3445,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1080 21),(R u78 Z2359 78),Z3773,(R u21 Z1080 21)⟩,⟨(R (R Z1389 u89 89) u123 123),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z4037 u90 90),(R (R Z1389 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1571,(R u101 (R u85 Z2742 85) 101),(R Z4088 u114 114)⟩,⟨(R u12 Z520 12),(R u101 Z1894 101),Z3166,(R u12 Z520 12)⟩,⟨Z942,(R u57 Z2080 57),Z3524,Z942⟩,⟨Z1180,Z2413,Z3908,Z1180⟩⟩,⟨⟨(R u65 Z125 65),(R u79 Z1596 79),Z2812,Z4137⟩,⟨(R (R (R (R u12 (R Z590 u4 4) 12) u28 28) u44 44) u140 140),(R u101 Z1935 101),(R (R Z3259 u123 123) u125 125),(R (R (R (R u12 (R Z590 u4 4) 12) u28 28) u44 44) u140 140)⟩,⟨Z980,Z2205,Z3613,Z980⟩,⟨(R u96 Z1222 96),Z2444,Z3997,(R u96 Z1222 96)⟩⟩,⟨⟨(R u79 Z331 79),(R u36 Z1728 36),Z2855,Z4164⟩,⟨(R u79 Z764 79),(R u101 Z1995 101),Z3326,(R u79 Z764 79)⟩,⟨Z1040,(R u101 Z2304 101),Z3703,Z1040⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2485 u80 80),(R Z4017 u90 90),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z406,Z1811,Z2908,Z406⟩,⟨Z883,(R u36 Z2028 36),Z3472,Z883⟩,⟨(R u85 Z1103 85),(R u78 Z2370 78),Z3816,(R u85 Z1103 85)⟩,⟨(R u96 Z1425 96),Z2610,(R Z4043 u90 90),(R u96 Z1425 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u21 Z1456 21),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4052⟩,⟨(R u65 Z443 65),(R (R (R u36 (R Z1840 u4 4) 36) u44 44) u164 164),(R u57 Z2925 57),(R u65 Z443 65)⟩,⟨Z901,Z2046,Z3491,Z901⟩,⟨(R u21 Z1131 21),Z2387,Z3824,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z67 65),(R u96 Z1580 96),Z2767,Z4102⟩,⟨(R Z538 u15 15),(R u101 (R Z1904 u69 69) 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z538 u15 15)⟩,⟨Z954,(R u122 (R u106 Z2160 106) 122),Z3550,Z954⟩,⟨Z1201,(R u79 Z2418 79),Z3914,Z1201⟩⟩,⟨⟨Z139,(R u96 (R (R Z1653 u80 80) u94 94) 96),Z2824,(R Z4144 u114 114)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u37 Z1961 37),(R u96 Z3299 96),(R u79 (R u78 Z645 78) 79)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R Z2222 u105 105) u123 123),Z3641,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1227,(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z4002 u114 114),Z1227⟩⟩,⟨⟨(R u79 Z346 79),(R u36 Z1770 36),Z2869,(R u79 Z346 79)⟩,⟨(R (R u79 Z774 79) u80 80),(R u101 Z2000 101),Z3412,(R (R u79 Z774 79) u80 80)⟩,⟨(R u85 Z1064 85),Z2332,Z3749,(R u85 Z1064 85)⟩,⟨Z1355,Z2547,(R Z4026 u114 114),Z1355⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R Z2644 u113 113) u123 123),Z4058⟩,⟨(R u12 Z473 12),(R u37 Z1873 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u12 Z473 12)⟩,⟨(R Z930 u90 90),Z2053,Z3501,(R Z930 u90 90)⟩,⟨(R u21 Z1142 21),Z2399,Z3868,(R u21 Z1142 21)⟩⟩,⟨⟨Z88,(R u96 (R u79 Z1585 79) 96),Z2771,Z4128⟩,⟨(R u79 Z556 79),(R u37 Z1908 37),Z3231,(R u79 Z556 79)⟩,⟨Z962,Z2185,Z3604,Z962⟩,⟨(R u96 Z1213 96),(R u79 Z2426 79),Z3982,(R u96 Z1213 96)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u96 (R Z1657 u80 80) 96),(R Z2832 u53 53),Z4150⟩,⟨(R u78 Z706 78),(R u37 Z1972 37),Z3317,(R u78 Z706 78)⟩,⟨Z1017,(R u37 Z2278 37),Z3663,Z1017⟩,⟨(R u57 Z1245 57),Z2472,Z4008,(R u57 Z1245 57)⟩⟩,⟨⟨(R (R Z374 u4 4) u136 136),(R u36 Z1775 36),(R (R Z2882 u52 52) u184 184),(R (R Z374 u4 4) u136 136)⟩,⟨Z830,(R u36 Z2017 36),Z3424,Z830⟩,⟨Z1076,(R (R Z2354 u14 14) u42 42),Z3756,Z1076⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z4032 u126 126),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1524 u14 14) u32 32),(R (R Z2698 u100 100) u124 124),Z4064⟩,⟨Z512,(R u101 Z1889 101),(R u57 Z3117 57),Z512⟩,⟨(R (R Z934 u90 90) u114 114),(R Z2062 u100 100),Z3519,(R (R Z934 u90 90) u114 114)⟩,⟨(R u85 Z1167 85),Z2409,(R Z3901 u90 90),(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u96 (R u79 Z1589 79) 96),Z2795,(R Z4133 u114 114)⟩,⟨(R u12 Z566 12),(R u101 Z1932 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u12 Z566 12)⟩,⟨Z971,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3610,Z971⟩,⟨Z1218,Z2435,Z3986,Z1218⟩⟩,⟨⟨(R u78 Z290 78),Z1712,Z2849,(R Z4159 u126 126)⟩,⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R u101 Z1986 101),Z3322,(R (R (R u78 Z721 78) u80 80) u94 94)⟩,⟨Z1029,(R u37 Z2287 37),Z3670,Z1029⟩,⟨Z1305,Z2482,(R Z4014 u126 126),Z1305⟩⟩,⟨⟨(R Z403 u80 80),(R Z1791 u33 33),Z2902,(R Z403 u80 80)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z2024 36),Z3469,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1081 21),(R u106 (R u78 Z2362 78) 106),Z3774,(R u21 Z1081 21)⟩,⟨(R (R Z1390 u89 89) u123 123),Z2594,(R Z4040 u90 90),(R (R Z1390 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1574 u15 15) u32 32),Z2753,Z4090⟩,⟨(R u12 Z521 12),(R u101 Z1895 101),Z3167,(R u12 Z521 12)⟩,⟨Z943,(R u57 Z2083 57),Z3525,Z943⟩,⟨Z1182,Z2414,Z3909,Z1182⟩⟩,⟨⟨(R u65 Z126 65),(R u79 Z1598 79),Z2813,(R Z4139 u126 126)⟩,⟨(R (R (R (R u12 (R Z591 u4 4) 12) u28 28) u44 44) u140 140),(R u101 Z1938 101),(R (R Z3260 u123 123) u125 125),(R (R (R (R u12 (R Z591 u4 4) 12) u28 28) u44 44) u140 140)⟩,⟨Z982,(R (R Z2217 u105 105) u123 123),Z3632,Z982⟩,⟨(R u96 Z1223 96),Z2450,Z3998,(R u96 Z1223 96)⟩⟩,⟨⟨Z332,(R (R Z1737 u33 33) u42 42),Z2856,(R Z4167 u126 126)⟩,⟨(R u79 Z766 79),(R u101 Z1996 101),Z3327,(R u79 Z766 79)⟩,⟨(R u21 Z1046 21),(R u101 Z2311 101),Z3706,(R u21 Z1046 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2486 u80 80),Z4018,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z408 1),(R Z1813 u100 100),Z2909,(R u1 Z408 1)⟩,⟨Z894,(R u36 Z2029 36),Z3473,Z894⟩,⟨(R u85 Z1108 85),(R u106 (R u78 Z2373 78) 106),Z3817,(R u85 Z1108 85)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),Z2613,(R Z4045 u90 90),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u21 Z1458 21),(R (R Z2641 u113 113) u123 123),Z4055⟩,⟨(R (R Z455 u89 89) u105 105),(R (R (R (R u36 (R Z1842 u4 4) 36) u44 44) u52 52) u164 164),(R u57 Z2926 57),(R (R Z455 u89 89) u105 105)⟩,⟨Z903,Z2047,Z3495,Z903⟩,⟨(R u21 Z1133 21),Z2388,Z3825,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z68 65),(R u96 (R u79 Z1582 79) 96),Z2768,Z4124⟩,⟨(R u79 Z550 79),Z1905,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u79 Z550 79)⟩,⟨Z956,(R u106 (R Z2165 u105 105) 106),Z3551,Z956⟩,⟨(R Z1203 u32 32),(R u79 Z2421 79),(R Z3916 u126 126),(R Z1203 u32 32)⟩⟩,⟨⟨Z173,(R u96 (R Z1654 u94 94) 96),(R Z2827 u53 53),(R (R Z4146 u114 114) u126 126)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u37 Z1969 37),(R u96 Z3300 96),(R u79 (R u78 Z647 78) 79)⟩,⟨(R (R (R (R Z1013 u4 4) u28 28) u52 52) u148 148),(R u106 Z2250 106),Z3644,(R (R (R (R Z1013 u4 4) u28 28) u52 52) u148 148)⟩,⟨(R u96 Z1228 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4003,(R u96 Z1228 96)⟩⟩,⟨⟨(R Z349 u69 69),(R u36 Z1771 36),Z2875,(R Z349 u69 69)⟩,⟨(R (R u79 Z775 79) u80 80),Z2009,Z3415,(R (R u79 Z775 79) u80 80)⟩,⟨(R u85 Z1065 85),Z2343,Z3752,(R u85 Z1065 85)⟩,⟨Z1358,Z2548,Z4027,Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1507,(R (R Z2646 u113 113) u123 123),Z4060⟩,⟨(R (R Z484 u14 14) u42 42),(R u37 Z1875 37),(R u57 Z3106 57),(R (R Z484 u14 14) u42 42)⟩,⟨(R (R Z931 u90 90) u114 114),(R Z2058 u100 100),Z3505,(R (R Z931 u90 90) u114 114)⟩,⟨(R u21 Z1143 21),(R Z2404 u15 15),Z3872,(R u21 Z1143 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u96 Z1586 96),(R Z2776 u53 53),Z4129⟩,⟨(R u79 Z557 79),(R u37 Z1910 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u79 Z557 79)⟩,⟨Z967,Z2188,Z3606,Z967⟩,⟨Z1214,(R u79 Z2427 79),(R Z3983 u90 90),Z1214⟩⟩,⟨⟨(R u78 Z284 78),(R u96 (R (R Z1658 u80 80) u94 94) 96),Z2837,(R Z4152 u126 126)⟩,⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R u37 Z1974 37),Z3318,(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨Z1022,(R u37 Z2281 37),Z3665,Z1022⟩,⟨(R u57 Z1248 57),Z2473,Z4009,(R u57 Z1248 57)⟩⟩,⟨⟨Z382,Z1782,(R (R (R Z2884 u52 52) u64 64) u184 184),Z382⟩,⟨(R u21 (R u1 Z836 1) 21),Z2019,Z3427,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1077 21),(R (R Z2355 u14 14) u42 42),Z3765,(R u21 Z1077 21)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4033,(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1553,(R (R (R Z2699 u100 100) u114 114) u124 124),Z4084⟩,⟨(R u12 Z515 12),(R u101 Z1890 101),(R u57 Z3118 57),(R u12 Z515 12)⟩,⟨Z936,(R Z2063 u100 100),Z3521,Z936⟩,⟨(R u85 Z1168 85),Z2411,Z3902,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u79 Z1591 79),Z2806,Z4134⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u101 Z1933 101),Z3245,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨Z972,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3611,Z972⟩,⟨(R u96 Z1219 96),Z2437,Z3990,(R u96 Z1219 96)⟩⟩,⟨⟨(R u78 Z291 78),(R u36 Z1724 36),Z2850,Z4161⟩,⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R u101 Z1987 101),Z3323,(R (R (R u78 Z723 78) u80 80) u94 94)⟩,⟨Z1035,(R u37 Z2290 37),Z3697,Z1035⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2483 u80 80),Z4015,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z404 u80 80),Z1808,Z2906,(R Z404 u80 80)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2025,Z3470,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1083 21),(R u106 Z2366 106),Z3810,(R u21 Z1083 21)⟩,⟨(R (R Z1391 u89 89) u123 123),Z2606,(R Z4041 u90 90),(R (R Z1391 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1576 u15 15) u32 32),Z2764,Z4094⟩,⟨(R u12 Z522 12),(R u101 Z1896 101),Z3178,(R u12 Z522 12)⟩,⟨Z944,(R (R Z2086 u33 33) u42 42),Z3545,Z944⟩,⟨Z1188,(R u79 Z2415 79),(R Z3910 u114 114),Z1188⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1639 96),Z2814,Z4140⟩,⟨Z618,Z1958,(R Z3261 u125 125),Z618⟩,⟨Z983,(R Z2218 u105 105),Z3633,Z983⟩,⟨Z1224,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3999,Z1224⟩⟩,⟨⟨Z333,(R u106 Z1756 106),Z2859,Z333⟩,⟨(R (R u79 Z771 79) u80 80),(R u101 Z1997 101),Z3328,(R (R u79 Z771 79) u80 80)⟩,⟨(R u21 Z1050 21),(R u101 Z2317 101),Z3742,(R u21 Z1050 21)⟩,⟨Z1341,(R Z2487 u80 80),Z4021,Z1341⟩⟩,⟨⟨(R u1 Z414 1),(R Z1814 u100 100),Z2910,(R u1 Z414 1)⟩,⟨Z897,(R u36 Z2030 36),Z3475,Z897⟩,⟨(R Z1128 u94 94),Z2382,Z3820,(R Z1128 u94 94)⟩,⟨Z1447,(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z4046 u90 90),Z1447⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
