import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s2506950 : Store4 := (node (node (node (node (node (lf 57349) (lf 1630403) (lf 132507057823917) (lf 14227767350)) (node (lf 1532059) (lf 15906480269) (lf 16980549813) (lf 1532059)) (node (lf 792726454291169416) (lf 6308946002) (lf 3211529) (lf 792726454291169416)) (node (lf 1466419) (lf 53332622835744) (lf 3178861) (lf 1466419))) (node (node (lf 11074117765) (lf 1026932878448541828) (lf 13503584176538181550126) (lf 16913031292)) (node (lf 1859747) (lf 14966972615) (lf 17114816699) (lf 1859747)) (node (lf 1417261) (lf 68725987057755) (lf 3211559) (lf 1417261)) (node (lf 99517749035156) (lf 59380406698052) (lf 92368640737296) (lf 99517749035156))) (node (node (lf 11342585993) (lf 4698177544) (lf 132507192107217) (lf 17046683734)) (node (lf 99517413499013) (lf 101553901350691461298487312) (lf 2089087) (lf 99517413499013)) (node (lf 7449485359) (lf 15101305045) (lf 3211583) (lf 7449485359)) (node (lf 4228341787) (lf 60480052543558) (lf 1335382) (lf 4228341787))) (node (node (lf 46732801122309) (lf 1679437) (lf 2007267) (lf 16108052592)) (node (lf 88859811084653856798556166) (lf 14698586323) (lf 17249067249) (lf 88859811084653856798556166)) (node (lf 26941055115281) (lf 69825364418639) (lf 3342667) (lf 26941055115281)) (node (lf 1432213954964668462) (lf 1958123) (lf 15771959336) (lf 1432213954964668462)))) (node (node (node (lf 1597573) (lf 5704884293) (lf 8855504637150434525356) (lf 15435874358)) (node (lf 14765162636) (lf 7449747535) (lf 17114783975) (lf 14765162636)) (node (lf 1044931881915941000) (lf 15034163412) (lf 3326229) (lf 1044931881915941000)) (node (lf 3959873587) (lf 1153045214564942040) (lf 3162479) (lf 3959873587))) (node (node (lf 13221798021) (lf 6912860231) (lf 140203907735727) (lf 125358553464916)) (node (lf 29139809902597) (lf 1712209) (lf 68727731888189) (lf 29139809902597)) (node (lf 4094009381) (lf 68725987057741) (lf 3162411) (lf 4094009381)) (node (lf 1098977826827436180) (lf 130307497435301) (lf 9664380944) (lf 1098977826827436180))) (node (node (lf 11610988677) (lf 745551) (lf 9445818464107210014896) (lf 131956428636256)) (node (lf 8412490009117514285188) (lf 123709085556881) (lf 69827176546366) (lf 8412490009117514285188)) (node (lf 4228243471) (lf 139103053717709) (lf 3350935) (lf 4228243471)) (node (lf 1126004372998078618) (lf 9076870068535266394310) (lf 1925283) (lf 1126004372998078618))) (node (node (lf 1482901) (lf 6241755205) (lf 2023651) (lf 139654083887216)) (node (lf 1384489) (lf 50583239802948) (lf 17249050849) (lf 1384489)) (node (lf 11215841098488869093392) (lf 15101321435) (lf 3178845) (lf 11215841098488869093392)) (node (lf 17114325167) (lf 68727060930661) (lf 12080037940) (lf 17114325167)))) (node (node (node (lf 2483101701) (lf 5704818693) (lf 62129856897103) (lf 17046683702)) (node (lf 19327623184) (lf 7449862223) (lf 8389615675) (lf 19327623184)) (node (lf 1342104577880981538) (lf 6376087635) (lf 3244321) (lf 1342104577880981538)) (node (lf 1482805) (lf 1859683) (lf 3309935) (lf 1482805))) (node (node (lf 1122313) (lf 56630687883271) (lf 1974385) (lf 138552693194836)) (node (lf 55528894275589) (lf 7583965261) (lf 68727664771132) (lf 55528894275589)) (node (lf 11879686309) (lf 12839492372788973043788) (lf 3309867) (lf 11879686309)) (node (lf 4161200178) (lf 9003056068993060733092) (lf 138548129792016) (lf 4161200178))) (node (node (lf 13892968591) (lf 1794253) (lf 1007699) (lf 15772450916)) (node (lf 25841275035655) (lf 1728595) (lf 9445881521099734106302) (lf 25841275035655)) (node (lf 16040468655) (lf 9298167940976811344076) (lf 3293509) (lf 16040468655)) (node (lf 1423205656064114740) (lf 9076870067985174806694) (lf 98967321215016) (lf 1423205656064114740))) (node (node (lf 14295670933) (lf 14027432133) (lf 2056403) (lf 14295670933)) (node (lf 26940786647049) (lf 9003002018649834406084) (lf 3187075) (lf 26940786647049)) (node (lf 16174686383) (lf 17114587355) (lf 3211615) (lf 16174686383)) (node (lf 17248542897) (lf 68727060930605) (lf 123157382692916) (lf 17248542897)))) (node (node (node (lf 4630814725) (lf 11953940565911115702276) (lf 69826438291535) (lf 15302418532)) (node (lf 811043) (lf 14027448519) (lf 17114833147) (lf 811043)) (node (lf 1925295) (lf 14832853147) (lf 3195173) (lf 1925295)) (node (lf 32988906012708) (lf 1876069) (lf 3219847) (lf 32988906012708))) (node (node (lf 2751602697) (lf 4765294601) (lf 62129789829168) (lf 15435874390)) (node (lf 125905692598437) (lf 7584096337) (lf 1153060609606975708) (lf 125905692598437)) (node (lf 15906218125) (lf 14832853205) (lf 3277107) (lf 15906218125)) (node (lf 4228358203) (lf 61029808365639) (lf 442403) (lf 4228358203))) (node (node (lf 5570207763) (lf 1925327) (lf 679987) (lf 15772467302)) (node (lf 56627600613383) (lf 6107619411) (lf 9408965512754617893054) (lf 56627600613383)) (node (lf 1450033) (lf 53332690001999) (lf 3195211) (lf 1450033)) (node (lf 69823216672815) (lf 132506789388457) (lf 11274993704) (lf 69823216672815))) (node (node (lf 1777801) (lf 15906480325) (lf 1728691) (lf 1777801)) (node (lf 26391030824968) (lf 9003002017000365523092) (lf 3260675) (lf 26391030824968)) (node (lf 11879653521) (lf 53332690051105) (lf 3195235) (lf 11879653521)) (node (lf 17181425840) (lf 13429734148748914294828) (lf 131953475846196) (lf 17181425840))))) (node (node (node (node (lf 155655) (lf 1728707) (lf 139104396091565) (lf 704566)) (node (lf 1794203) (lf 1695823) (lf 16443547861) (lf 1794203)) (node (lf 1044931881915957412) (lf 5839142982) (lf 3178773) (lf 1044931881915957412)) (node (lf 3691421747) (lf 53332488618016) (lf 3244397) (lf 3691421747))) (node (node (lf 13221601413) (lf 1026937276495052932) (lf 140203907735783) (lf 17047249022)) (node (lf 1351717) (lf 16040845519) (lf 2072701) (lf 1351717)) (node (lf 3288703013) (lf 68725718605909) (lf 3227943) (lf 3288703013)) (node (lf 134152566751396) (lf 59380406698020) (lf 98965710602256) (lf 134152566751396))) (node (node (lf 9731940485) (lf 5369282568) (lf 132507192107185) (lf 125359358771296)) (node (lf 125906229502117) (lf 132506252353743) (lf 69827243532351) (lf 125906229502117)) (node (lf 4228243495) (lf 139103322218701) (lf 3244351) (lf 4228243495)) (node (lf 8254906427) (lf 60480052543526) (lf 15033720928) (lf 8254906427))) (node (node (lf 1243022085866012676) (lf 5436448837) (lf 2007251) (lf 16913358972)) (node (lf 88859811120685952352403462) (lf 1744981) (lf 17249067233) (lf 88859811120685952352403462)) (node (lf 62125695672361) (lf 12913153249393756520526) (lf 3178833) (lf 62125695672361)) (node (lf 1564859) (lf 1925347) (lf 131952670539816) (lf 1564859)))) (node (node (node (lf 13020446852) (lf 6778626117) (lf 9298240007368015970476) (lf 1925174)) (node (lf 1564827) (lf 6375989319) (lf 2056315) (lf 1564827)) (node (lf 385069) (lf 1794139) (lf 3326235) (lf 385069)) (node (lf 3691405331) (lf 1153045214564942032) (lf 3211631) (lf 3691405331))) (node (node (lf 2617319431) (lf 6912925767) (lf 140203773452495) (lf 126458065109076)) (node (lf 55528894308389) (lf 6510223439) (lf 68726792364093) (lf 55528894308389)) (node (lf 7315234853) (lf 68725718556749) (lf 3195179) (lf 7315234853)) (node (lf 134152566636692) (lf 9003074085041039229124) (lf 123154966773776) (lf 134152566636692))) (node (node (lf 918828891648401540) (lf 181425459019852) (lf 9445818464106941382832) (lf 138553498501216)) (node (lf 8412526040113556504708) (lf 1080978823360118928) (lf 69827176415294) (lf 8412526040113556504708)) (node (lf 7449600047) (lf 14832804045) (lf 3178821) (lf 7449600047)) (node (lf 68723570860085) (lf 9076870068535266394278) (lf 16107462768) (lf 68723570860085))) (node (node (lf 1745045) (lf 7315497029) (lf 2023635) (lf 139654889193596)) (node (lf 26940786663461) (lf 50583239802900) (lf 17248952545) (lf 26940786663461)) (node (lf 11216124826914795126800) (lf 140202833862863) (lf 3244381) (lf 11216124826914795126800)) (node (lf 2089151) (lf 62129722662989) (lf 13087703092) (lf 2089151)))) (node (node (node (lf 4630585349) (lf 6778560517) (lf 62129856897071) (lf 14228676692)) (node (lf 303139) (lf 6375989263) (lf 8523833435) (lf 303139)) (node (lf 1417379) (lf 8255168603) (lf 3293473) (lf 1417379)) (node (lf 33538661834773) (lf 6913040483) (lf 3342703) (lf 33538661834773))) (node (node (lf 1140924423) (lf 12027736550504854511622) (lf 62129856716849) (lf 139652204838996)) (node (lf 88255274378863047984037892) (lf 5436448785) (lf 68726725247036) (lf 88255274378863047984037892)) (node (lf 15906250925) (lf 123709890978005) (lf 3326251) (lf 15906250925)) (node (lf 3691397158) (lf 9003074083391570215076) (lf 139647641436176) (lf 3691397158))) (node (node (lf 113261375783055) (lf 1925325) (lf 1007667) (lf 131956697071716)) (node (lf 56628003282983) (lf 5839167571) (lf 9445881521099733975230) (lf 56628003282983)) (node (lf 12819226791) (lf 1826911) (lf 3342661) (lf 12819226791)) (node (lf 1423205656064114732) (lf 132506789404901) (lf 11274731560) (lf 1423205656064114732))) (node (node (lf 12147925125) (lf 14832771277) (lf 2056371) (lf 12147925125)) (node (lf 26391030841380) (lf 8117540287063797563540) (lf 3195139) (lf 26391030841380)) (node (lf 11879686313) (lf 17114587343) (lf 3318163) (lf 11879686313)) (node (lf 1556656) (lf 62129722466349) (lf 125356405981236) (lf 1556656)))) (node (node (node (lf 10000343173) (lf 125908377247941) (lf 69826438291503) (lf 15436636262)) (node (lf 1351843) (lf 14966989007) (lf 16980599003) (lf 1351843)) (node (lf 1532067) (lf 9224371956933029675162) (lf 3227941) (lf 1532067)) (node (lf 32988906012692) (lf 59930162520133) (lf 3309947) (lf 32988906012692))) (node (node (lf 9740061023700435124228) (lf 5436399625) (lf 508967238280806448) (lf 1925206)) (node (lf 99517145063557) (lf 6510223377) (lf 1153060609606910172) (lf 99517145063557)) (node (lf 1433647) (lf 16980353243) (lf 3178813) (lf 1433647)) (node (lf 4094124083) (lf 61029808365607) (lf 1335350) (lf 4094124083))) (node (node (lf 369322658980069395) (lf 1794243) (lf 67076786634802) (lf 131956831289446)) (node (lf 56628540203047) (lf 5839151123) (lf 141304359002353) (lf 56628540203047)) (node (lf 26941189333009) (lf 69825498701911) (lf 3244363) (lf 26941189333009)) (node (lf 1432179320012849198) (lf 131957033582760) (lf 123156577386536) (lf 1432179320012849198))) (node (node (lf 14496727176) (lf 13758931085) (lf 9224480056518695862450) (lf 14496727176)) (node (lf 97318121824421) (lf 9003002018649834291348) (lf 3293443) (lf 97318121824421)) (node (lf 16174686377) (lf 53332689952801) (lf 3228003) (lf 16174686377)) (node (lf 17181425840) (lf 13429788193594314162220) (lf 138550545711156) (lf 17181425840))))) (node (node (node (node (lf 1161947396767268868) (lf 1859779) (lf 139104127590605) (lf 15033172022)) (node (lf 10335977612) (lf 5436465223) (lf 16443547829) (lf 10335977612)) (node (lf 1044928033423917192) (lf 6308945990) (lf 3227925) (lf 1044928033423917192)) (node (lf 3959857203) (lf 141302345474265) (lf 3309933) (lf 3959857203))) (node (node (lf 11074183301) (lf 1630279) (lf 132507192058063) (lf 14227783764)) (node (lf 29140078370853) (lf 16040714383) (lf 68727732019293) (lf 29140078370853)) (node (lf 4094042157) (lf 53332555767885) (lf 3309863) (lf 4094042157)) (node (lf 134152566751380) (lf 55531914428452) (lf 9664118800) (lf 134152566751380))) (node (node (lf 11611021453) (lf 5369266184) (lf 132507192074417) (lf 126458870415456)) (node (lf 125906229436549) (lf 123709085573265) (lf 69826438225983) (lf 125906229436549)) (node (lf 3154436111) (lf 15101305037) (lf 3277119) (lf 3154436111)) (node (lf 4501284810151336230938) (lf 56631426072614) (lf 15302156388) (lf 4501284810151336230938))) (node (node (lf 1243039678052057092) (lf 6241787981) (lf 2007219) (lf 17047576702)) (node (lf 127005338443943) (lf 51132995624981) (lf 141304224686305) (lf 127005338443943)) (node (lf 62125695672337) (lf 12913288357932669026382) (lf 3211601) (lf 62125695672337)) (node (lf 17114325179) (lf 2056427) (lf 138549740404776) (lf 17114325179)))) (node (node (node (lf 1089541) (lf 5167947781) (lf 1957999) (lf 16107044918)) (node (lf 1826971) (lf 7449731143) (lf 8523849851) (lf 1826971)) (node (lf 483373) (lf 6376104027) (lf 3178785) (lf 483373)) (node (lf 92484965266054652776169490) (lf 1153045214564909264) (lf 3244399) (lf 92484965266054652776169490))) (node (node (lf 4764803079) (lf 5839052807) (lf 140203773452463) (lf 15772319828)) (node (lf 55528088969221) (lf 62128917192783) (lf 68727664902236) (lf 55528088969221)) (node (lf 7315365933) (lf 12839366271999406669900) (lf 3244331) (lf 7315365933)) (node (lf 34638307680295) (lf 9003074085041039229092) (lf 15771762704) (lf 34638307680295))) (node (node (lf 11745239183) (lf 1695949) (lf 9445818463007429755056) (lf 139653010145376)) (node (lf 1368103) (lf 1080987069898670224) (lf 69826371108926) (lf 1368103)) (node (lf 4058562945784431820814) (lf 16980353237) (lf 3195205) (lf 4058562945784431820814)) (node (lf 68723570810925) (lf 8781695141208057757862) (lf 16912769148) (lf 68723570810925))) (node (node (lf 12147925125) (lf 7315628109) (lf 2023603) (lf 12147925125)) (node (lf 22542605918217) (lf 46734747664404) (lf 1157564759124345056) (lf 22542605918217)) (node (lf 11879702697) (lf 15101321423) (lf 3277149) (lf 11879702697)) (node (lf 17114325179) (lf 62129722662957) (lf 116560312827956) (lf 17114325179)))) (node (node (node (lf 2483200005) (lf 55531042086981) (lf 69826572574799) (lf 1597526)) (node (lf 319523) (lf 7449731087) (lf 8523833403) (lf 319523)) (node (lf 1532077) (lf 4501428942933745877018) (lf 3326241) (lf 1532077)) (node (lf 29140480991253) (lf 1594330349893869602) (lf 3252619) (lf 29140480991253))) (node (node (lf 2751537159) (lf 13826056386) (lf 62129722499121) (lf 15033172054)) (node (lf 88255274414894044026257412) (lf 62128917192781) (lf 9445872513900345131228) (lf 88255274414894044026257412)) (node (lf 11611185293) (lf 139103322218715) (lf 3178801) (lf 11611185293)) (node (lf 4161200166) (lf 9003074085041038983332) (lf 11275624488) (lf 4161200166))) (node (node (lf 26940249612297) (lf 1695939) (lf 811091) (lf 138553766936676)) (node (lf 30239321546759) (lf 6107603027) (lf 9445881521099197104318) (lf 30239321546759)) (node (lf 16040452239) (lf 53332690034775) (lf 3227975) (lf 16040452239)) (node (lf 1564735) (lf 128108608659625) (lf 13087604776) (lf 1564735))) (node (node (lf 14295408773) (lf 15906513101) (lf 1859795) (lf 14295408773)) (node (lf 22542538801160) (lf 9003002018649834406036) (lf 3227907) (lf 22542538801160)) (node (lf 11879686289) (lf 1843297) (lf 3342687) (lf 11879686289)) (node (lf 17181425840) (lf 68726792429645) (lf 126455917625396) (lf 17181425840)))) (node (node (node (lf 11074084997) (lf 125908377182341) (lf 13503521126143398363182) (lf 1925315)) (node (lf 1368227) (lf 16040730831) (lf 16980598971) (lf 1368227)) (node (lf 1925307) (lf 1810525) (lf 3260709) (lf 1925307)) (node (lf 29140413874196) (lf 59930162520101) (lf 3342715) (lf 29140413874196))) (node (node (lf 9731907717) (lf 5436383241) (lf 62129789599792) (lf 16107044950)) (node (lf 125906229469349) (lf 7583965201) (lf 1139548161054703836) (lf 125906229469349)) (node (lf 3288719399) (lf 123709890928845) (lf 3277117) (lf 3288719399)) (node (lf 4094124059) (lf 56631493189671) (lf 1597603) (lf 4094124059))) (node (node (lf 1220629) (lf 1925339) (lf 2023669) (lf 138553901154406)) (node (lf 56628003266567) (lf 6107586579) (lf 141304359002337) (lf 56628003266567)) (node (lf 62125695688745) (lf 69825498701903) (lf 3260747) (lf 62125695688745)) (node (lf 1432213954964701238) (lf 131957033566376) (lf 125355600674856) (lf 1432213954964701238))) (node (node (lf 155037179535378) (lf 15906611405) (lf 16980549861) (lf 155037179535378)) (node (lf 128104984289447) (lf 52232641470535) (lf 3326211) (lf 128104984289447)) (node (lf 16174686353) (lf 53332622934096) (lf 3309923) (lf 16174686353)) (node (lf 2097328) (lf 13429788191944442740780) (lf 139650057355316) (lf 2097328))))) (node (node (node (node (lf 1335429) (lf 1613893) (lf 139104127590573) (lf 15301640246)) (node (lf 14765211796) (lf 6376005711) (lf 16443416757) (lf 14765211796)) (node (lf 1044931881915957384) (lf 15101272277) (lf 3277077) (lf 1044931881915957384)) (node (lf 3557187603) (lf 1013431976714764496) (lf 3342701) (lf 3557187603))) (node (node (lf 13221666949) (lf 5839118407) (lf 140203907735759) (lf 123159530176596)) (node (lf 55528357437477) (lf 8781650092566125265038) (lf 68727732019261) (lf 55528357437477)) (node (lf 7315267629) (lf 68725987057749) (lf 3326247) (lf 7315267629)) (node (lf 1098977826827436180) (lf 59380406452260) (lf 13087408144) (lf 1098977826827436180))) (node (node (lf 13758505101) (lf 647245) (lf 132507191877809) (lf 15772418144)) (node (lf 6641602578041397330052) (lf 132506252353741) (lf 69827176546398) (lf 6641602578041397330052)) (node (lf 7449468967) (lf 16980386013) (lf 3326271) (lf 7449468967)) (node (lf 12819325083) (lf 60480052314150) (lf 15436374118) (lf 12819325083))) (node (node (lf 1220741) (lf 7315529805) (lf 2056439) (lf 138554572243056)) (node (lf 95668787273890) (lf 51132995510293) (lf 17249050865) (lf 95668787273890)) (node (lf 62125695639569) (lf 140202833862875) (lf 3277139) (lf 62125695639569)) (node (lf 1564847) (lf 1941613) (lf 139649252048936) (lf 1564847)))) (node (node (node (lf 1409359877) (lf 6778691653) (lf 69826572574823) (lf 16912449590)) (node (lf 122058542629006) (lf 5302181903) (lf 8389615707) (lf 122058542629006)) (node (lf 483375) (lf 6241869907) (lf 3211553) (lf 483375)) (node (lf 12550840499) (lf 1153045214430691536) (lf 3285391) (lf 12550840499))) (node (node (lf 4765048839) (lf 56630687948871) (lf 140203773255855) (lf 131955623329876)) (node (lf 55528894341157) (lf 6510223437) (lf 68727664902204) (lf 55528894341157)) (node (lf 3984766962290204639244) (lf 12839492374438441861196) (lf 3260715) (lf 3984766962290204639244)) (node (lf 34088551858214) (lf 8707908163813707907236) (lf 131951059927056) (lf 34088551858214))) (node (node (lf 13892722831) (lf 1679555) (lf 1007715) (lf 126459138850916)) (node (lf 30239724216359) (lf 1080987069898653840) (lf 9445881521099734106334) (lf 30239724216359)) (node (lf 12819243183) (lf 16980353229) (lf 3227973) (lf 12819243183)) (node (lf 1423171021246464044) (lf 9076870068535266164902) (lf 17046986878) (lf 1423171021246464044))) (node (node (lf 14295408773) (lf 6241755149) (lf 2056419) (lf 14295408773)) (node (lf 26940786663433) (lf 50583239688212) (lf 3162371) (lf 26940786663433)) (node (lf 11879702673) (lf 17114603743) (lf 3342685) (lf 11879702673)) (node (lf 17114325167) (lf 68727060930637) (lf 12080300084) (lf 17114325167)))) (node (node (node (lf 4630683653) (lf 55531042021381) (lf 69826572574767) (lf 15033983072)) (node (lf 417827) (lf 4058707078566841466894) (lf 13946306041455445753914) (lf 417827)) (node (lf 1925293) (lf 14967087323) (lf 3178789) (lf 1925293)) (node (lf 33538661720085) (lf 15504023779) (lf 3187075) (lf 33538661720085))) (node (node (lf 2751537157) (lf 5436399685) (lf 62129789829200) (lf 15301640278)) (node (lf 99517413531813) (lf 62127843418129) (lf 1153060609606975724) (lf 99517413531813)) (node (lf 15906218149) (lf 139103053766869) (lf 3326257) (lf 15906218149)) (node (lf 1531963) (lf 1892455) (lf 12080930868) (lf 1531963))) (node (node (lf 3422724115) (lf 1794255) (lf 811059) (lf 139653278580836)) (node (lf 56628540153895) (lf 5704933395) (lf 9445881518900173848766) (lf 56628540153895)) (node (lf 8781505959783715618958) (lf 69825498701915) (lf 3162443) (lf 8781505959783715618958)) (node (lf 69823216705591) (lf 132506789404841) (lf 116559507521576) (lf 69823216705591))) (node (node (lf 14295670933) (lf 14832738501) (lf 1859763) (lf 14295670933)) (node (lf 26391030841352) (lf 9002984002601856041108) (lf 3252619) (lf 26391030841352)) (node (lf 16174686381) (lf 53332690051153) (lf 3162467) (lf 16174686381)) (node (lf 2097342) (lf 68726792429613) (lf 15772057652) (lf 2097342)))) (node (node (node (lf 13221568645) (lf 954875284410613892) (lf 13503584177088541343790) (lf 16107724912)) (node (lf 1466531) (lf 14027448463) (lf 17114816731) (lf 1466531)) (node (lf 1053944579064430754) (lf 53332555817045) (lf 3309861) (lf 1053944579064430754)) (node (lf 32988905898004) (lf 59930162274341) (lf 10939924496) (lf 32988905898004))) (node (node (lf 11342520453) (lf 5369282628) (lf 62129655382064) (lf 16912449622)) (node (lf 125905424130181) (lf 62128917192721) (lf 1153060609204256988) (lf 125905424130181)) (node (lf 4228259887) (lf 139103322218709) (lf 3326269) (lf 4228259887)) (node (lf 8254890043) (lf 61029808136231) (lf 14228414548) (lf 8254890043))) (node (node (lf 46732801122323) (lf 1053962173398220994) (lf 2056437) (lf 139653412798566)) (node (lf 56628540137479) (lf 12470404365078758055954) (lf 17249067261) (lf 56628540137479)) (node (lf 62125695688721) (lf 69825364451415) (lf 3293515) (lf 62125695688721)) (node (lf 1432213954964701230) (lf 1941739) (lf 126455112319016) (lf 1432213954964701230))) (node (node (lf 155037179789339) (lf 14832738445) (lf 16980549845) (lf 155037179789339)) (node (lf 128104984289445) (lf 51682885648454) (lf 3350935) (lf 128104984289445)) (node (lf 8855234388183685070992) (lf 53332622934048) (lf 3342691) (lf 8855234388183685070992)) (node (lf 1614019) (lf 139104396091621) (lf 1597494) (lf 1614019))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbfa336c22b05fd 0x11940d5466f86b2 0x119605d81a18342 0x1234265407380e6) (w 0x19ce16983008ce3 0x7940f4c1e9023d 0x19d622884ca83cb 0x12a33bc4e3071d)) (q (w 0x117c25d467984f6 0x8ac18244bb897e 0xebc23083b4897f 0x76406781ae875f) (w 0x145c29680b30222 0x13bc27a84f109ee 0x55402943b5800a 0xffc013822080a7))) (q (q (w 0x126c25a82f105ea 0x97a0aac2e108fe 0xc0233dc36d06d2 0x118c179467d88b2) (w 0x60c0d842f385f6 0x118e16982ea85f7 0x69233fc48d0961 0xffc314468188ba)) (q (w 0x47a341c62f0c62 0xf020f1c1e303ce 0x137c25c41e78726 0x16642ac46858932) (w 0x175c18385da8d0f 0x1a2e24c84b88d13 0xe22346c4810d09 0x1a461b7868f89c6)))) (q (q (q (w 0x131a349c4550749 0x60c0ce4695891a 0x1a6622884c68d2f 0x1234264469b85fe) (w 0x1a7e24c84b68d3b 0x1a5a350c173023d 0x6ba351c011001e 0x7f20a2c149028a)) (q (w 0xf9c25e414982f6 0x1a9e1ff84ba8d4b 0x157a354c40f0879 0x44412585310ae6) (w 0xa3c14a869a8d57 0xa5605b81a0851f 0x7ea34dc4810971 0x13fc29941fb83d6))) (q (q (w 0x115c1d245338222 0x1abe24e811e8d5b 0x1ac6034806b0bd9 0x12ea359c131023d) (w 0x139c0fe46b587ce 0x14c408846b782f6 0x1ae61b7838c8a63 0x97a35dc40f0999)) (q (w 0xe3c150831704ee 0x185400546bd871a 0x16fc00546158b82 0x19c03d46138c26) (w 0x92c343858a8d7f 0x126426746c1883a 0xec409b840a899f 0x60c0cc46c38756))))) (q (q (q (q (w 0x1b1e2ca855a8d8b 0xbfa364c44f0745 0x60c0d746cb86b6 0x13f627f84fc8d9b) (w 0x13fe17484550741 0xbfa367c0ab01e5 0x123425646d185a6 0x1b5605583a48da7)) (q (w 0x47a36bc2b90705 0x83c17446d98942 0x13dc27a80048db7 0x13de10785f289eb) (w 0x47a36ec26b0959 0xfa42f146df81ca 0x1b8e15c82428dc3 0x8fa372c17903e5))) (q (q (w 0x14b408846e78572 0x1ba622b81ae8a5b 0x92a375c44f0741 0x20c18d455b8ab6) (w 0xeb218dc49f06e2 0x114c2654371880e 0x13c427780048ddb 0x13c60ac81f289df)) (q (w 0x134236cc3e50db1 0x60c0d946ef8932 0x1bce22c81b28de3 0xc0a37ac21d0761) (w 0xfa425646f788b2 0x1bee22984b08df3 0x179a37ec0490111 0x136237fc5d906b6)))) (q (q (q (w 0x20c043470183da 0x1c1602e82ea8e07 0x1c1e1f881cd095d 0x1a1e12586870ae1) (w 0xeb2380c4a10e01 0xbca384c3b104f2 0x115c1d1470b840e 0x11541e0470d833a)) (q (w 0x68a388c3030e1f 0x4cc25b84730262 0x1c5620784c68e27 0x68238bc42d023d) (w 0x134a38cc1fd0262 0x81c1d9471b86de 0x1c7e1c983c28e3b 0x68a2a6c5990a99))) (q (q (w 0x45608a818f0192 0x1aaa390c0a30341 0xf12391c4190836 0x740d3472588aa) (w 0x19ea393c06d00f6 0x78a33dc5eb0bee 0x1ca60fb81fd02ee 0x1cae16984f705d9)) (q (w 0xf42396c3e9095d 0xfa41d3472f844a 0x1cce18e82f28e63 0x91239ac0690341) (w 0x1ce601c8737857a 0x7dc0fe817503c5 0x13602681568e77 0x55e1c9822b0789)))))) (q (q (q (q (q (w 0x12e239ec7250605 0x2040e4473f868e 0x6c00e81a08e83 0x7602e87208037) (w 0xbfa3a1c081010d 0x12da392c22b0e4a 0x8ac181474587fe 0x1ace0a786b28e8f)) (q (w 0x7f40d281ab031e 0x1d2603882f68357 0xf6a3a5c40f0d29 0x9d41c7474d87a2) (w 0x13f627e80048e9f 0x10fa3a8c0390489 0x59c2d94753857a 0x8ac1e347558cd2))) (q (q (w 0x121406281a68eaf 0x1d6e20784388eb3 0xf123aec40d09b1 0x122c25e475f8726) (w 0x1b64268476187ce 0x1d9600f82f68ec7 0x135c26984290db1 0x92c363854e8853)) (q (w 0x1c040f484288d8f 0x7f20f4c4890846 0xf7c25b470182ee 0x7dc0d281ab08e6) (w 0x135423384d68357 0x8409a80c889ab 0x14e152805289af 0x135a152c0230cf1)))) (q (q (q (w 0x80411a44d78136 0x87e0ff821e846b 0x88a110c1ff0441 0x274073422383fe) (w 0x10261ef840881cf 0x322205c3df0815 0x26c06340c98136 0x32e04d80ca818f)) (q (w 0x69233cc09b0d65 0x11b434046b380d2 0x38e04a80e28d03 0x632070c09501c1) (w 0x24c059418d812e 0x2d604980b48167 0x1bd21b8c47d06e1 0x121c3a446f58906))) (q (q (w 0x1af60ff86bc8e93 0x55208ac11b0229 0xd84147411b84b6 0x24e04983b482ab) (w 0x12147c4fb0009 0x13e400243b589e6 0x13ce2948110800b 0x44227cc52b0221)) (q (w 0x14e40c641118a5e 0x13ee2ab824a831b 0x92a294c5590495 0x157c125452b8aba) (w 0x92e2b0824a8a5f 0xe5216fc56705bd 0x15fc1ca45398af6 0x15662bc83948aaf))))) (q (q (q (q (w 0xe522aec57d0729 0x167424b43958aee 0x125e2cd84968abf 0x13ca2b0c5970b11) (w 0x165c27d44f38b2e 0xe562cb839489f7 0xed228cc5990a31 0x166427c43b58b32)) (q (w 0x14a62cc852889f3 0x14122acc5990ab1 0x165428d45058b2a 0x148e2ca85228a37) (w 0x15522a7c5950a9d 0x165429c45558b2a 0x14762c7851c8a73 0x442002c58f0009))) (q (q (w 0x163c29541118b1e 0x144e2b985128a57 0xa3a2a8c5730aa1 0x15cc297428f8ae6) (w 0x151e2a485468a5f 0x149a285c5490a15 0x152428445278a92 0x14fe2a4853e8a13)) (q (w 0x14da28ac5490a29 0x187400545378a92 0x95612a800a8a93 0x2a101c2030015) (w 0x80400541ff83fe 0x816102800a8403 0x2a127c24f0015 0x1754005425b84b6)))) (q (q (q (w 0x15ce30c800a8acf 0x2a2bbc6210015 0x187c00545798c46 0x15f62ff800a8af7) (w 0x2a2bfc61b0015 0x17ac00545898c2e 0x2e2d3800a8b1f 0x97a2cac5bd04bd)) (q (w 0x17242ca40098012 0x15262e4854884bf 0x155a102c0a10409 0x2642ae45578132) (w 0xe5604c83948abb 0x14e22acc0990ab1 0x16d42b340998132 0x159e2e285728a73))) (q (q (w 0x15e22b9c5cd0aed 0x172c2bd45778b9e 0x15ee2dd857c8af3 0x16222bec5c70afd) (w 0x16dc2c7457f8b86 0x2e2cf800a8b13 0x46a2c7c4810e25 0x115c0ce411b84a2)) (q (w 0x165e055870c8b2b 0x11d425983e70765 0x120c17982f7063a 0x166e05583a68b33) (w 0x167605586ad0331 0x11fc17a84710971 0x60c0cd459f867e 0x16f61f487528b4f))))))) (q (q (q (q (q (q (w 0x13d22eac22b0be9 0xc0418282db045a 0x17e420785f48bd7 0x185e0f581f68bff) (w 0xbe230cc0ab0331 0x114c30c461b840e 0x940d1461d8e5a 0x45608a818f004b)) (q (w 0x187e0d084d70111 0x18861d1844f0959 0xe92311c2b90489 0x17422a81a10146) (w 0x1aba386c2ef05d2 0x1abe25d84b90266 0x692389c49909a5 0x47a08ac18f022a))) (q (q (w 0x7ca3b3c17502de 0xad4125476983aa 0x124c18a476b855a 0x1db61f58436862b) (w 0x1d023b7c0d70e3d 0x1d9c24e8771831e 0x16141fe477383f2 0x62c0d843fd8a5e)) (q (w 0x1dde07180f28eeb 0x7823bcc31d0d69 0x18420eec1dd021e 0x11640d841e183d6) (w 0x32609880c88ef7 0x1df627d85690661 0xf123bfc34d0979 0x7ac26a478181ae)))) (q (q (q (w 0x10dc3b084c68f07 0x1e1622981ae8ec3 0x15da3c3c0d50365 0x1c4a3c4c6650012) (w 0x103c21b478b89be 0x1e3e1f483a08f1b 0x73a3c8c48d0e59 0x6fc27987938a76)) (q (w 0x1e4a3cac4b3095a 0x4442a2479789f6 0x10f23ccc1b903be 0x3c4122479b8572) (w 0x1e7e0ea81f88f3b 0x1e8613d80230441 0x62422d47a385f2 0x1e9e24884b08f4b))) (q (q (w 0x1ea620980d30785 0x1eae09f81410991 0x7ea3d6c4df0d3d 0x1e143d547af89c2) (w 0x14d23c2c13f027a 0xe9a3d8c16b09e6 0x13ec2b147b3802e 0x1ed622b83c48ac7)) (q (w 0x1ede09f813d0369 0x116a3dcc13f035d 0x49425947bb8726 0xfd410a84fe8f7b) (w 0x98c37584ac89ff 0x4f438f47bf87ea 0xe4c1d147c18282 0x1f160ea81ae8f87))))) (q (q (q (q (w 0xe823e3c1c303bd 0x2b43d947c98726 0x183c273860c8f67 0x9a413683a68f97) (w 0x6a423984b88f9b 0x125426541a98902 0x137c27386688f9f 0x199c270866a8fa3)) (q (w 0x9b41d047d18fa2 0x1f5621184d48fa7 0x131a3ebc3f7074d 0x1f661ae83810512) (w 0x1f6e1fb8125095d 0xe76252839d08b5 0x90a375c6eb095d 0xa40ff47dd8556))) (q (q (w 0xfdc36487da8fbf 0x1f8e00a80f48fc3 0x1ef23f2c0090acd 0xaac1c047bd824e) (w 0x1fa603b82f88fcf 0x1f7a3f5c1d50995 0x163420e47df8136 0x1fbe24a84c88fdb)) (q (w 0x7ac214817703f1 0x16141fc442989c2 0x164c20e47f18a5e 0x1fd624784b08fe7) (w 0x1fde31d80090c29 0x5dc0b881e50ec5 0x5f40fc476389c2 0x1fee24e84b68ff3)))) (q (q (q (w 0x1ff61ae83570a5d 0x1ffe1ae83570ab5 0x10fa400c4210871 0x5c408f480387d2) (w 0x26c0d1417782ee 0x98c1d04805813e 0x202624784ac900f 0x3ca012c0250349)) (q (w 0x11c044480b81ae 0x203e03b81a4901b 0x6ca408c0d70841 0xe8204ac095012e) (w 0x88204bc20b07ea 0x37c0d9427984f2 0x20560c0845a9027 0x10e240bc2a10469))) (q (q (w 0x1c640f2481987d2 0x12040d5471989c6 0x12d240dc4e90357 0x83c386481d87fe) (w 0x122421187628e1b 0x207e26f86ee8ec7 0x10fa410c2b90701 0x8a41e04823857e)) (q (w 0x5440bf48258822 0x1c040f281f682a3 0x1c0606281a082ff 0x118a413c22b047d) (w 0xae41be482980ba 0x20b61cb83ac9057 0x1a12417c2b9087d 0x56421c4831869a)))))) (q (q (q (q (q (w 0x20d620a84c69067 0x7ca0aac155052d 0x28c31042978ece 0xc3418882ea906f) (w 0x7dc0e386789073 0x123422d467983fa 0xbc401382f49077 0x1afe01f86be804f)) (q (w 0xbe441ec7df0341 0x21060c1845a907f 0xf2a421c0bd0341 0x5ec0fd40fb81f6) (w 0x19e633c81a0908b 0x13521d4c3a905f1 0xdcc26a484786de 0x1dfa213c4271093))) (q (q (w 0x11f434f477f88fe 0x129c1d0484b880e 0x213e02e819a909b 0x2072428c1e303e5) (w 0x1d3c25d481d88fa 0x214e207869c8e9f 0x1132223c44703f1 0xffc3fd444d82f6)) (q (w 0x1d1623e87448ff7 0x1352418c47f1061 0x12d242ac29b053a 0x9c413a82f108e2) (w 0xaf421e427588fe 0x1d1624c874490af 0xba242cc069010d 0x136c25a485b864e)))) (q (q (q (w 0x217623e849907fe 0x217e19f847f05e1 0x21860388487034d 0x31a0d3c485034d) (w 0x19f40d94863826a 0x18b400486128cfb 0x7b60f6877090cb 0x68a3b8c0670c25)) (q (w 0x1a820d1c0bd031e 0xb4c18146a182da 0x21a624483c890cf 0x92a435c2350799) (w 0x1aaa436c26d061a 0x31a437c1d703b2 0x14f40e948718052 0x14f60a581b90222))) (q (q (w 0x12ea439c4e30c2d 0x18427e487589ce 0x242bc487780be 0x13f443648798cc2) (w 0x12c40cd84af002a 0x14cc3f9487b8332 0x131c0ec81d70512 0x734258487d8996)) (q (w 0x118423784b690ff 0x146c3c380b29103 0x220e298852d051e 0x12ca442c3130abd) (w 0x221e0e681990256 0xc0a444c4e303ed 0x1d1a445c1b3005e 0x121c407488d85a6))))) (q (q (q (q (w 0x22461f48620911f 0x224e26c83530601 0x6aa34cc6990601 0x12da44ac4e900d2) (w 0x7e244bc3430812 0x1224377489982b2 0x9ac11f489b8846 0x12f418e837c913b)) (q (w 0xb7e29582de913f 0x2286246835b098d 0x1ea451c48909a5 0x2542dc48a5807e) (w 0xf3414c886a812b 0x68e24281a28b73 0x229e20a83610d31 0x22a614081390811))) (q (q (w 0x22ae25d808908fa 0xbe2456c34d0971 0x17438548af88e2 0x22c614d838e8e17) (w 0xcc2459c49308b5 0x1144365433184ca 0x10fa45ac7d9050a 0x87a45bc26d04ca)) (q (w 0x75444c48b98052 0x22f60ac81fc9177 0x1e823a7c3430e9d 0xbd404482f30906) (w 0x212e26f884a8f43 0x1eba44dc4db1135 0x9cc13a48bf82fa 0x1fee23e87fa84eb)))) (q (q (q (w 0x46a3a2c4db0e89 0xcac27f411b866e 0x5fe270817e89ff 0x1f8241fc487107d) (w 0x93416647e18246 0x11a41e7424d859e 0x9943df42cd879a 0xf360558696859f)) (q (w 0xc7e18f83250495 0x12ec0d484710751 0xf3e03b834d0972 0x11c417c802904f1) (w 0x1dc34d81a90976 0x166a014c47f069a 0x2220d4c6db0ef2 0x1de625d82799152))) (q (q (w 0x116a3dfc0d70de1 0x2c40ce48a98aae 0x230e26e84ce9183 0x22e2462c0d70365) (w 0x6ec0d748b984ee 0x1ba41e148c78372 0x186a374c141027e 0x232617f823f05a2)) (q (w 0x228e24c84df1145 0x12ea3f2c6510fc9 0x8b418148cb8806 0x14a42b88364919b) (w 0x234618e8382919f 0x115410583eb0741 0x23560c581b291a7 0x235e19586dd05d1)))))))) (q (q (q (q (q (q (q (w 0x18a46cc1470841 0x236e04a84ef0a06 0x119246ec1230169 0xc1c03d446580e2) (w 0xae415d85ae91bf 0x4640b688508b5f 0x68405b8487100a 0x152408f48e180e2)) (q (w 0x63c402846511c2 0x1c40d080b7034a 0x16f43304465890e 0xd6c3f581f28b7b) (w 0x1b2439647eb891a 0xf8438b46c987d2 0x2a38bc48907a2 0xe22470c5ad0012))) (q (q (w 0xd1c25e48b19162 0xc3c188837c91c7 0x4f40a3843c91cb 0x20d6228883491cf) (w 0xff238dc1eb0e35 0x23a621b843d024e 0xe8c13583ed0d55 0x131a475c095074a)) (q (w 0x1aaa476c49306be 0x23be04a835f06c2 0x11d6230847505f1 0x23c61c0826506fd) (w 0x13ba391c0950e45 0x25400244ef812a 0xed604a83b4800b 0x13d227ec09509f9)))) (q (q (q (w 0x25414744f5812a 0x14c604a8530851f 0x14b2299c0950a65 0x254279452d812a) (w 0x13e604a84f889e7 0x17aa088c0950221 0x2543ca45eb812a 0x1aae04a86aa8f2b)) (q (w 0x1e623d8c0950f61 0x25443e4799812a 0x14f604a853c90fb 0x21ea437c09510dd) (w 0x25443b487b812a 0x25604a888290ef 0x382441c2ab0d55 0x15b2479c28f0a4a))) (q (q (w 0x1762198c3310a56 0x16c247ac6370156 0xa3c28f48f78576 0xd6c26648f98166) (w 0x191c004857e91f7 0x23fe27e824a91fb 0xf0a480c0d702ad 0x20ca481c1b308ae)) (q (w 0x764366483387ce 0x4e4044490581b6 0x1b7e04e86de8273 0x241e27d85690659) (w 0x6640cd801511f1 0x1a740a386cc91f3 0xcac191886f0d56 0x10da484c1cd0396))))) (q (q (q (q (w 0x242e20a84c7050e 0x83c1768197074d 0x37420d83c6921b 0x156c43b8099045a) (w 0xbfa06ec6ab0496 0x24461b0890f844e 0x8ac11688770aad 0x245605781989227)) (q (w 0x245e1ac83550ab5 0x23fa48cc1410839 0x334397491b8412 0x247e1a384ba923b) (w 0x12da490c1eb0cc9 0x248e1ef83e508fa 0x182a492c23507a1 0x19c2493c1d505f6))) (q (q (w 0x7ac332892986b6 0x5f4330492b83aa 0x16b615d82b90b5a 0x3e21e5c3d30795) (w 0x11e43a4492d8156 0x121c03881a5107a 0xf8407f80fa907b 0x96411a40fb87c6)) (q (w 0x24be012854881ff 0x238207ec0fd01cd 0x5640bc817b0b7a 0x16f612e825904a6) (w 0xf8c1f080ff07a1 0x24c42de80e69263 0x1f9424086630232 0x249c2fb892f090a)))) (q (q (q (w 0x16f612c825304ba 0x17dc2de845d0d65 0x39c49245bd924e 0x152403681a101f6) (w 0x249c2fb85bd08da 0xf8c12c811907c2 0x16f6480860a81f7 0x9622e846d0049)) (q (w 0x12da492c88d0c59 0x249e1ef83e50902 0x116c26483bb035d 0xb4c0ea8921091a) (w 0x1a430581a50302 0x198c31d80fb0cb2 0x6ba0f8c1f1124e 0x11942f0892181ae))) (q (q (w 0x60430581f10c5a 0x19640ea8069034a 0x121c49241f181f6 0x3ec32c863b03e2) (w 0x249606b80f683e3 0x182c490c1831241 0x17dc2f0865903aa 0x7ac3548664925f)) (q (w 0x5ec4708661057a 0x94c0ac892f02f2 0x3ec32c825d04b2 0x35c30540fb83e2) (w 0x56401c80f703e3 0x9640be88e10bc2 0x182a354c25304ba 0xd4c415480b9016)))))) (q (q (q (q (q (w 0x23f4276832709b2 0x10f411d83c6925f 0x24bc2718665081e 0x96412983e107ca) (w 0x3dc331866104ba 0x120c23e81f10c5a 0x178407d815908ba 0xf6a497c6510d52)) (q (w 0x3cc05183ad076e 0x24c62f083e307be 0x24bc49881f10bc1 0x7c632886a902b2) (w 0x1d5a497c3e1108d 0x123426388ef01a6 0x12c40dc87f7081e 0xaa41a9838b063a))) (q (q (w 0x10f426383ef07e2 0x103c24688530eb6 0x964129892f0cca 0x1d5e2f0866104ba) (w 0x19b2429c40f0f35 0x13541a9863b05a6 0x1d5c47e88530cca 0x56431689230cc6)) (q (w 0x97412c825307c2 0x1944354866101f6 0xf6c1d641f183e2 0x1d5e24183e307be) (w 0x7c43ab80a31015 0x194435483b702b2 0xfc435541f18bc2 0x96412e87f68d53)))) (q (q (q (w 0x16f40f8475784a6 0x237a0f8c7570bc2 0x138c42345bd80de 0xfa421f82bf0c8e) (w 0x117425b475787c2 0x3ec1ef84df103e 0x198a25bc3e507c2 0x23840ac84b70eae)) (q (w 0x94c12e825902f2 0x3ec0f8817b0cc2 0x117423686b2896f 0x17dc0e581988eaf) (w 0x152400680250166 0x1364355851b0312 0x12fc1a98355122e 0xfbc1f884130822))) (q (q (w 0xf84074843f087a 0x138c47e82bf07ca 0x97412c88e103ee 0x56431d860b04a6) (w 0x7c40bd866102f2 0x248a012c4b701f6 0x1944012866309be 0x56442b4025896e)) (q (w 0x97412c817911c2 0x5ec330840f04a6 0x96012866503e2 0x24b20f8c9270cc5) (w 0x94c1e987e50072 0xeaa25bc25d04b2 0xf22405c3ad10e2 0x1bc43054847846a))))) (q (q (q (q (w 0x9641f0886b019a 0x214e012865907c6 0xa3c42bc2db08b5 0x72c29985310aae) (w 0x3b401b8199039a 0x5f425b88e090d7 0x97412c825302b2 0x7da25bc0250cb2)) (q (w 0x16b444f487181f6 0xf9447e84ed06b6 0xf7c12e825904a6 0x123443545ad8982) (w 0x11742d684e90cc6 0xf7411a839907a2 0x19641f1825907c2 0x35406788710306))) (q (q (w 0x12dc01286f10c76 0x116a25bc8530bc2 0xb6c18085ad8986 0x75c29680990c76) (w 0x1bc406781830362 0x3e405280ab004a 0x75c0d8486b82b2 0x2a4435809310e3)) (q (w 0x12dc07c80ab014a 0x60c0ac86f101aa 0x205c38b44b78bc2 0x12dc332848909b2) (w 0x17241f083e5022e 0x196407d83e3023a 0x464073860b004a 0x66429e81b0822f)))) (q (q (q (w 0xd7c180411d8306 0xed4294863b05b6 0x91401980e10a42 0x1bc408e80b1073e) (w 0xfac15e8417082a 0x207a08ec3e907da 0x3a408e44b78912 0x198c25b8665087a)) (q (w 0x238415e843f07d2 0x5ec330815902f2 0x214c08b83d50fca 0x196412c825304ba) (w 0x182c1f080fb004a 0xf4407e83c881f7 0xf8407d85f70eae 0x9432c83e30232))) (q (q (w 0xd041c5402581fe 0x3f637681ae81f7 0xbfa07fc19705dd 0x120c1d6411785b2) (w 0x476118873c8233 0x14b2129c0d70e49 0xc8c25642598a36 0x1ed40d7425d891e)) (q (w 0x14cc2c943c981ae 0x14f60518198896f 0x12ba2e4c4130d55 0xd6c1be46ed891a) (w 0x1aaa392c2b90e2f 0xbb21f6c3ed07d6 0xc9c386473d841e 0x1d5e01281f28e1b))))))) (q (q (q (q (q (q (w 0x131a3dac1850331 0x86240fc35d0832 0xd7c17f45538aa6 0xb02429c22b05b2) (w 0x85c1d245638ac6 0x8c43af486b815a 0x9a41c140d981b2 0x238a118c2af048a)) (q (w 0x1d7e1ef83e50902 0x1c7e38f80eb0f85 0x3da44fc40f0eb6 0x35427a48e18286) (w 0x7ac49748e38a5a 0x138c26a492389c6 0x123c18684ac924f 0x12440e584ae925f))) (q (q (w 0x24ce27481f89263 0x1aaa49ac4170a59 0x49c21b4937824a 0x15b41974939887a) (w 0x15b61b0852b8a56 0x1fa49dc2690a55 0x13e4290407f8382 0x24f601287688383)) (q (w 0xfbc2568265086d 0xa1c145823e927f 0x7060e080e09283 0x235a3afc75f0cc5) (w 0x84427e48d785a6 0x1c8639088ea9287 0x1984475c4eb03f9 0x51c3ac86510e42)))) (q (q (q (w 0x15240c084570312 0xd7c03481b1036a 0x24f433884c90522 0x1d7c305848d004a) (w 0x13a448f47218c76 0x23fa3afc3df0eb3 0xc8c02f89111116 0x60c183862d05a6)) (q (w 0x15740eb8920923f 0x116c445828f0126 0x540c182d300be 0x248404c49458156) (w 0x2444186886f0ab6 0xbd4168845b0602 0x19444a2862d0906 0xc740c1848d0156))) (q (q (w 0xfc2a4465180ba 0x247c32885e100f6 0x174095826d002a 0x12c42d384af0332) (w 0x1d7c3318183091a 0x194630587210bee 0x1b6c339835f01b9 0x116c488890908c6)) (q (w 0xc1c31682d311ae 0x72c0e68183091a 0x1522484c7210bee 0x1ac17980890046) (w 0x51c47745498682 0x75433886cd0992 0x152431688d703e6 0x19440e681cb1212))))) (q (q (q (q (w 0x1d7c331848d004a 0x18ec30587210bee 0x8ac1e445498c8e 0x19461a082f28793) (w 0x152433289230c8d 0x9427681fc8a93 0x1c92323c54906ea 0x1204390c4bd063a)) (q (w 0xf7c1f284310c8e 0x19c2323c5490cca 0x2426012875f8ed2 0x242433184e703e1) (w 0x19941ad86470cc2 0x19d433641f18a92 0x242622783c28c8f 0x247e279853b03a5))) (q (q (w 0xf943bf86730c59 0x940fc84ed07be 0x7542a4835b06ea 0x14b2316c4310cca) (w 0x66400a80a50bd6 0x60c2a4835b0b4e 0x90a491c1d903ae 0xe0411380910072)) (q (w 0x15241ad887d083a 0x14cc289859304a6 0x123445081cd0a62 0x7e433084e70cc6) (w 0x75c0ec89230c5a 0x19941ad802503aa 0x18b60f885f70a92 0x15241ef83e50e41)))) (q (q (q (w 0x60c31681b087cb 0x17840f885f70c16 0x89422e83d08bc3 0x334365865907ca) (w 0x1b3433a86bb0cc6 0xf843ab81d51256 0x7c42fb860b07c6 0x7c62a4866506b6)) (q (w 0x139c32c83d70891 0x19c433a86630cda 0xf840f88661127a 0x19941ad802507be) (w 0x94a0f8c5e10a92 0xc8444143df86a6 0xf8e18e808687c3 0xf9619482af0705))) (q (q (w 0x7ca2a4c14b0879 0x7c401285e183d6 0x7c61aa824a804b 0x4722fbc79910f5) (w 0x52c1e140df81be 0xc9c25843c38286 0x83c2ca86d48c17 0x4b421f45958156)) (q (w 0x196610786928c5b 0x10f2012c0250c75 0x3e231dc291050e 0x3e2330c00f015a) (w 0xa2c18146638032 0x1a4e272873e8ccb 0x1aee10a87d305d1 0x133a36ac28d0d29)))))) (q (q (q (q (q (w 0xcba267c4230912 0x113c26447218492 0x164c12589190d76 0x115c35d85288e7f) (w 0x125420e81c50b16 0x142c299807d0fde 0xc8c3fa407d8e7e 0x1f603e88ce838b)) (q (w 0x38a35dc21505d1 0x1cfe07a80f9027a 0x18823abc02f01e9 0xc7433c84eb0dc2) (w 0x135c051861f010a 0x19e601283990342 0x12ba370c1eb1145 0x42c07147d38922))) (q (q (w 0x1cfc46e80b501ee 0x125e24b845a8feb 0xa3c290851f0fe9 0x824125487d876a) (w 0x228e092843e9107 0x237607a88dd01ed 0x1dcc099844302a1 0x137c3d681f909aa)) (q (w 0x195c32a81eb0902 0x77a3b9c0250b8a 0x49448f49238296 0x123446b824a9257) (w 0xbaa49ec35f06c2 0x2516176893b9276 0x116a4a3c0690c3d 0x149c3fa43b98772)))) (q (q (q (w 0x25261ca85570a2e 0x252e108822711fd 0x19324a6c4e903f9 0x6fc22d494f8d1a) (w 0x198e009866292a3 0x3e23f1c00f0fc5 0x10da4a9c00f002a 0x6aa142c285051a)) (q (w 0x120430284e9100a 0x255e0ad852c92ab 0x3e24acc4930495 0x244c459495b824e) (w 0xb4c10782091296 0x83c43e48b380be 0x4b41fd487d802e 0xfee0558597033e))) (q (q (w 0x257611c822b0e7d 0x1f3a4afc20f0351 0x294049496183ae 0x132a049c0ab0306) (w 0x10ea24ac4950372 0x258e0ae80f7028e 0xf4c211839710d1 0x15a411384fa90d3)) (q (w 0x15724b2c269065e 0x89c11589678a5e 0x12a44b5c45b12d3 0x125a4b6c26912ca) (w 0x125e11389690a5e 0x25be0b1815d0a59 0x25c619583230ab5 0x190a0b0c16112ad))))) (q (q (q (q (w 0x72c3da4957868e 0x6fc3dd80e28f6b 0x8e443e47bb821e 0x91c390487d8456) (w 0x92c29380e28e43 0x157a071c2270456 0x25bc07941bf837e 0x33c0794973918e)) (q (w 0x184054869692eb 0x193c1b781e892ef 0x9432b85c50ca6 0x17c4346864a83d3) (w 0x70c22d464f8c9a 0x12b24bcc1af0ca7 0x25440cd497b88a6 0x25a44a58187092e))) (q (q (w 0x21742fc495185a6 0x1a6c2fe85f30bf6 0x2074306469b8fa2 0x136c324485d8932) (w 0x8b44a844dd89ba 0x217426d860c92a3 0x8b44a5485d8c0e 0x25fe181897d8412)) (q (w 0x257a3abc02d0ead 0x18224c0c2d309ba 0x245c27a80d9099e 0xb4c26d81a9042a) (w 0x1844c0860d06a6 0x1d5c18140d980be 0x92c3e686ba8353 0x133e3538606842b)))) (q (q (q (w 0x183c30387450c19 0x139c26744db8c22 0xbac18e860f0c1a 0x28c44083b28e8b) (w 0xffc12588770352 0xb4c267895708fa 0xc741748209040e 0x183416984e7099e)) (q (w 0xd7c1b087450c1e 0x133e16984db06b6 0x61c1fd84f50b05 0xbb40ce87cd042e) (w 0x183a1fdc0ab05d6 0x6a41fd861101b2 0xb4c33984cf0156 0xd7c1b0821481b3))) (q (q (w 0x6a41fd887701b2 0x19cc16984cf0156 0x856135843e81b3 0x218a1fdc8b70a55) (w 0xc341fd44cf8042 0x85412543fb8c76 0x13a432642158ed6 0x160e0f081f689b7)) (q (w 0x184226dc4df09b5 0x7e22c1c58309be 0x135420687ad1066 0x11f43a2c4df03c2) (w 0x183c1a986110c0e 0x25123abc0d90ce6 0xd6c1af836105a6 0x25fa419c7570ce6))))))))) (q (q (q (q (q (q (q (q (w 0x22061af886385a6 0x10c2bd48b780be 0xfec0b385a50112 0x17445b82e9063a) (w 0x19cc1ad82d31066 0x13f206cc0d90eae 0x67410b886d030e 0x2ac17582ed0b2e)) (q (w 0xcba10bc2d30cca 0xba43e6830d122e 0x21dc27a856f041e 0x6a410b806100be) (w 0x19cc16980d90156 0xfee4b2830281b3 0xfec1ad89510605 0xbac176883904d2))) (q (q (w 0x52c20f43fb85a6 0x157406b8921078e 0x924189845b1226 0x107e2c982d30306) (w 0x155c22d81c30abd 0x157e0c186cd078e 0x155c0cc81bf08b5 0x90c2af80d701da)) (q (w 0xd9414582870522 0xec20dfc5750306 0x136c26a865708fa 0x19ac493864a8abf) (w 0x231c0cc80a30abe 0x754206841303be 0x35c49083db078e 0x244c1c8855d076e)))) (q (q (q (w 0xc4c20f845b0862 0xa3c43b8353037e 0x81c02f80050a8a 0x220a002c2d30306) (w 0x21dc002835f06c2 0x21dc16981be800b 0x35c26188a8837f 0x6fc1c8c1b30362)) (q (w 0x21dc00282e9061a 0x222c4bb867307f6 0x1606c82d30306 0x245c18f820905d1) (w 0x21dc27a800506b2 0x25dc33983fb00be 0x36416981831116 0x12e41a38644800b))) (q (q (w 0x1264269845d0912 0x1f34186832e837f 0x15bc05582d30db6 0xc7c35d432f90ee) (w 0x13d41978359122e 0x2ac34b805f10ee 0x60c4bb888b000a 0x1633982d301b2)) (q (w 0xc0a06cc63b07f1 0xcbe16981871296 0x34c1b28723078d 0x14a435580990ae2) (w 0x3b412143fb8ab6 0x5322afc557078e 0x77412180f101da 0xd842af85470a66))))) (q (q (q (q (w 0xfec14382930522 0x72c254896d08b6 0xcbc0ce819b014a 0x20e4175832b064e) (w 0xb020eec2d305da 0x90c07b815d02b6 0x8b401a856501a2 0x61433285290d56)) (q (w 0xc0a068c1a9014a 0x3440cd815b92da 0xbac195832703ba 0x34616982ed1072) (w 0xed4290895d0605 0x18416981950352 0x19944b841dd80be 0x18416981a909ea))) (q (q (w 0x774174829380be 0x65606882d3032a 0x25f4489831308b5 0x776169805f0606) (w 0x12241cb84230795 0x3440ca81dc8583 0x77633288ce832b 0x65633981950009)) (q (w 0xb4c43b86650495 0x8b401a8240865f 0xc34195832f0797 0x19cc068819505d2) (w 0x1b6a068c2d3000a 0x2ac0d482170526 0x1433982d301a2 0x66c193815a81a3)))) (q (q (q (w 0x60c17582ed1072 0x35c1e3415b85a6 0xb9c4a08970832b 0x222c0ad805f09ea) (w 0x85e4bb82d30306 0x71406b819712e5 0xc4c20f845b0aae 0x25dc02f84f5051e)) (q (w 0x222c0ad8877127a 0x14c2149c2d30306 0x65c0e5816112ea 0xe0c44384b30122) (w 0x92c1b2826304d6 0x12ca0b0c5750306 0x66405280f101b2 0x3ca06cc2470306))) (q (q (w 0x14c406786cd027e 0x124406c8197039a 0x90c0ca855708b6 0x58414582870522) (w 0x143410b82e90526 0xa3c27a8587127a 0x56c02f887709de 0x222c4bb80050ce6)) (q (w 0x36606882d30306 0x33c367813f0d99 0x72c0e6828f0a62 0x2ac34b819900be) (w 0x60c4bb888b01b2 0x16169800501a2 0xc0c3a382390fe9 0x36609580f881a3)))))) (q (q (q (q (q (w 0xb4c17688391275 0x19cc16986650ce6 0x18443a2885c82b7 0xbac18e85e90902) (w 0xd6c307835305a6 0x56e002867302b6 0x34628f852501a1 0x586169887d0605)) (q (w 0x17430789550bd1 0x233429780d0842f 0x34616980170412 0x85a149c46f0755) (w 0x7da0adc15b000a 0xd6c2c1421789be 0x56e339815b0c1e 0x17d42ea840d0329))) (q (q (w 0x7ac24483fb89aa 0x107e27484990e36 0xc0c0d889690b59 0xd8412584fd0316) (w 0x2334108841f0bfa 0x9a441c83530be2 0x157e16982eb05da 0x137626e84810d15)) (q (w 0xffc2b2c3d30755 0x195c32f8669072e 0xb2a26ec48109ba 0xe2c25d873b080a) (w 0x9434685cf0cae 0x65426e8431129e 0x233c141828b0522 0x1dd2202c35309b6)))) (q (q (q (w 0x250c2c1c18b0b5a 0x3d22c3c2d30aba 0x235427e80190026 0x16b406b85868b5b) (w 0x2334297824b0b0f 0x157c202836105a6 0x9a4103831d1072 0x101616982eb05da)) (q (w 0x157e32588730cd5 0x20e413484050ada 0x101616982eb05da 0x17f42fa82c10bf1) (w 0x3c122468b8be6 0x136c2e781aa8d77 0x9438c81f68e77 0x694236878a8e33))) (q (q (w 0x190c2e1884b03ca 0x23723a2c0250902 0xed406a8303005a 0x1f1426a45198a32) (w 0x6541e2840d08ae 0x10ac43c445781ae 0x1d5e24482c11186 0xd0c3ab85c70e31)) (q (w 0x137439d874503d2 0x10ea0f4c4db0d16 0x4840f4896f01b2 0x33406788d90a5a) (w 0x145c22d88dd0312 0x13f427a84ef0aae 0xc4c11682370472 0x15c42c583650616))))) (q (q (q (q (w 0x81c1a982d30a32 0x7a639d85fc81b3 0x3643ba81d5037d 0x7a426d801706a6) (w 0xc0c169874700ba 0x366169866505a6 0x792185c3970ac9 0x9408f41e5804a)) (q (w 0x10ee01286bc823f 0x1b0a0f1c02503c5 0x9439444dd804a 0x2601280088acb) (w 0x1d9a345c0250d5d 0x940bb46af804a 0x5fe012817e82ef 0xa5a35ec0250ec5))) (q (q (w 0x943504297804a 0x1b0e01288508d43 0x14ba012c0250dbd 0x25f42c1855d0412) (w 0x3641b0835f05a6 0x1aec28c46df880a 0x15c40df81d50eea 0xd4c467836504ca)) (q (w 0xc3402e81e909b6 0x19cc20280d905d2 0x1425182d302b6 0x101406c894101d2) (w 0x128c0ad8673000a 0x258c0ef41bf81d2 0x15d40c4800f0a8e 0x6cc46d826d04ca)))) (q (q (q (w 0xa2c4678365036a 0x35c22b88d5023a 0xc74186869b037e 0x7a406c849905d2) (w 0x1741a982d309b6 0x14251815b080a 0x1aea06cc0e90ce6 0x99411f41bf84ca)) (q (w 0x14ac0df88da83d3 0xd841af81bf8796 0x101416982e901b2 0x19cc00284a302b6) (w 0x3b4097451981d2 0x14cc0e8824501de 0x9bc13682650a7e 0x14ac1c880cf03ae))) (q (q (w 0x146402b88d50eea 0xd841af8005080a 0x128c0ad82e901b2 0x366074867305a6) (w 0xb4c06c86df0605 0x19cc251800502b6 0x1f8c46d40d981d2 0x36406b88d5023a)) (q (w 0x56c0028673080a 0x25e206cc0e90946 0xd54431411d8312 0x17d2097c67301b2) (w 0x116a0e8c5fd0dc2 0x194c24b42658f8e 0x1dd4181820912d2 0x56c169812f00ae))))))) (q (q (q (q (q (q (w 0x3641aa835b0946 0x19a2097c0e90ce6 0x1dcc34687d10d4e 0x18a137c4a311d2) (w 0x74224bc8d50fc6 0x9be06b88d904de 0x13ec2c88503092e 0xc741bb83250a5e)) (q (w 0x14169812f05d2 0xd64251815b06a6 0x19cc06c835506b6 0x9bc2d6412f81d2) (w 0x14bc466831f0b22 0xbb418e8377064a 0x14169812f05d6 0xd64251815b06a6))) (q (q (w 0x19cc06c835506b6 0x9943ba40d981d2 0x16b427e80cf00ae 0x2644668547002e) (w 0xd6c1ac824b122e 0x19cc169820906aa 0xd541ac800501a2 0x2d2097c0e90ce6)) (q (w 0x236447440b58256 0x10a42c884970cce 0xc7c402852f0a12 0x12241748377064a) (w 0x195432e866b090a 0x4bc42d815b0bf6 0xb4c1ac835b06aa 0x3a43398353000a)))) (q (q (q (w 0x6ec0c6412f81b2 0x145c28e839508b6 0xc4c49781c5016a 0xc00b815b01a2) (w 0x19cc00286650352 0x252205ac2d301d2 0x15c181845b0472 0x3a400282d302c2)) (q (w 0x19cc0688313002e 0x199405a80e9000a 0x171a05ac2d30ce6 0x17142e785cb0582) (w 0x199427d40d1813a 0x40b0c0630a06 0x20ec467418d8006 0xc0c02b828b12d2))) (q (q (w 0x199429441c591b6 0x3c00a873f0a42 0x10fa0c6c18d038a 0x71621b842102ba) (w 0xba4186832b0319 0x14169815b016a 0x2d609780e90ce6 0x12c20c6c2d31199)) (q (w 0x155c2a381df0372 0x8e6467831308b6 0x19fc369812d10dd 0x1dd4067823906be) (w 0x63446d805711aa 0x19cc16983030516 0x2d409780e9000a 0x160a0c6c01705ce))))) (q (q (q (q (w 0x92c2ad84fd0132 0x19ac1af8361119a 0xb4c0c6864b10e6 0x2d409780d90ce6) (w 0x1c620c6c209002e 0xcac2af420989c6 0x246211cc30d119e 0x254c47784c902c6)) (q (w 0x116c46d8189035a 0x35406785910b06 0x142424b852f0132 0x24f4246832b12e2) (w 0x19cc186800505a6 0xc3429541ad81d2 0x99633982d305d2 0x4d402586af0d85))) (q (q (w 0x2240d080810042 0x17ec242880510b2 0x6b432a826504c2 0x3a400286730472) (w 0xc74097805d01b2 0xb4c05a818d05d2 0xa1c0c6823e816b 0x2d633980b50516)) (q (w 0x1aca097c4910f49 0x223405a4135890a 0x6362758564816b 0x251c0d080c50af5) (w 0x8e61938462835b 0xcac339883903b9 0x2d416982eb0472 0x8e6004858883bb)))) (q (q (q (w 0x35c46c88e90fa1 0x14bc2d681f70b22 0xddc192831f119a 0xd540f582eb05da) (w 0x56c335840506b2 0x1433982d303ba 0x36605a80d901d2 0x3a418e80690359)) (q (w 0x23342c341ad8bd2 0xd7c169893d0a5e 0x6b4195867306c2 0x14169846305da) (w 0x6b607480d9016a 0xd6c0d6840502b5 0x1433980b501b2 0xb4c36d40b581d2))) (q (q (w 0x1dda0adc0b501b3 0xc34467416b82d6 0x77616981ad8cca 0x56c193832b0ce6) (w 0x51c0a1869c84cb 0x5ac24687ab01e6 0xfdc1ce873f0072 0x5ae24686eb0e5a)) (q (w 0x9be07b823b087d 0x9bc07884330489 0x6e43dd84c9083a 0xe9c05381cf021e) (w 0x116c1c9816b0956 0x123400180570606 0x1cfa02bc52f0b22 0x3c00a886b0726)))))) (q (q (q (q (q (w 0x14dc02b80630002 0x24f429385090a7e 0xc34169826506c2 0x1405a832b0ce6) (w 0x15e0ad82e701d2 0x1cf2031c4f30f25 0x15e05a82d300ae 0x233a087c20f0169)) (q (w 0x29c3eb416b90de 0xc0c145820f02d6 0x15c27f82d30eea 0x19cc1868327016a) (w 0xb4c0b5807c839f 0x2d402b84ff0ce6 0x19843f180cf0cca 0xfa4255839311b6))) (q (q (w 0xe9c1d281a907ee 0x19cc1868327000a 0xbb40ad81cf01d2 0x2d402b82d3021e) (w 0x15c00a816080af 0xc340e7810f05da 0x1433982d302b6 0x15e05a84ff01d2)) (q (w 0x6d203ec1d10bf5 0x1dbc06b811d1246 0x251c2f4410f8726 0xe640748005063a) (w 0x1f208ec15b016a 0xc7c2a3810f128e 0x14169835906b6 0xc7402b839906a6)))) (q (q (q (w 0x474074867302b6 0xe644a3407d816a 0x3a40ad831d016a 0x17ec20f85fc821f) (w 0x4743398353021e 0x56c18e807d0c9e 0x586074800500ae 0x235429580ed0f99)) (q (w 0x13dc122872b037e 0x17ec274838b0552 0xd4c002810f0be2 0xc3418e80570732) (w 0x1f405a811d02b6 0x3a4339816106c2 0x15e004857c800b 0x192203ec8730c95))) (q (q (w 0x176a05ac4e309c2 0x222a087c5b50412 0x21142fc411d8306 0x58608e887682b7) (w 0x141698705021d 0x5cc0f281f6821f 0x210c32141bf83fa 0x1ec00d8538839f)) (q (w 0xb8c08783750612 0xb4c00282eb00ba 0x110c22283aa821f 0x135422e84690f5e) (w 0xd4c27081eb0852 0x90a0e8c2070b6a 0x25f404880338066 0x17c10a851510ee))))) (q (q (q (q (w 0x7ac1bd84f1042b 0xba41ac83550dae 0xf1a132c2d305d6 0x8dc22d855d01b6) (w 0x56421e8439094e 0xa3c26a81f9081a 0x23e40e5853103d6 0x60c08e8887051e)) (q (w 0x9942ed84e30ba6 0x174402f81d10bc6 0xbac1748017021e 0xb4c2f385e50bba) (w 0x43e06c8353000a 0x27c04d81a70b89 0x159c18486be834f 0x1741ba884305c6))) (q (q (w 0x1740d38209039e 0x11b40298892834f 0x1b64040808f0392 0x5b40bc81730d42) (w 0x216a029c1eb03e6 0x199c169835512fe 0x72405a86168393 0x21120e4c5f900be)) (q (w 0x43c0d381c909c2 0xfc2c441c981b2 0x174171830900f6 0x7460af8090839f) (w 0x854132c1eb09e1 0xba436b837b039e 0xb4c1ba835906aa 0x72406c810f034e)))) (q (q (q (w 0x72627181be834f 0x14e169835300a5 0x21cc2e141cf821e 0xeba0d3c1a7039e) (w 0x73e1ec80b90802 0x1b0a137c8870d55 0xb4c42d8207039e 0x73e32b817b0b9e)) (q (w 0x5ec0e788eb0c99 0x22f410a41cf8cd2 0x1b5c1bd88430bfa 0xdd41ac835509da) (w 0xba4218865700ba 0x364087866b039e 0x197a0e7c2d3034e 0x40c29683d501b6))) (q (q (w 0x13d447c80cd0396 0x2e40c1811d0d9a 0x1b0c0ea81e10242 0x8562e7865703e6) (w 0x1afc0f1838503ed 0x21c04283450096 0x5e40b986a10102 0x17f402f85cf042a)) (q (w 0x5c0e7864d1086 0x69c335865705d2 0x36400282d300ba 0x1c2bd40d9821e) (w 0x36606c8462821f 0x69e08e88771105 0x73e28881d10a59 0x78c0e8c6a103e5)))))))) (q (q (q (q (q (q (q (w 0x137c2db81be842b 0xb9e00485388583 0x185a0dfc4df037d 0xd1606c831389be) (w 0xe560d080bb0aed 0xe7600285e71052 0xb4c17481a70c21 0xe742fe835506b2)) (q (w 0x71c35041a788c6 0xd1c0fe81f7010e 0x193426d85cf00ba 0x68c24e8896838f) (w 0x5b42c786a10d16 0x526240894d0292 0x179c0d381c705d5 0x36400282d3068a))) (q (q (w 0x586169816081b3 0x15ca0d3c4530331 0xef407041c78012 0xe760398572868b) (w 0x12f402280470811 0x1242bd43c78112 0x2240438081023e 0x103426a4401821e)) (q (w 0x1a341ce85e4880b 0x364193831d000a 0xcac346807c873b 0x364186831d119e) (w 0xa2c433407d873a 0x7242e8407d80fa 0xc9c2f885b7000a 0x17421cec07d01b2)))) (q (q (q (w 0xe742fd80050582 0x14c2ed407d80fa 0x36419385c3000a 0x1dd403f805a80a7) (w 0x674176801909ea 0xb4c08e818302c2 0xc4c307405b8a16 0x156c02d807f80a6)) (q (w 0xc341ac831f064a 0xbb20b0c07d01b2 0xd94134857510ee 0x15aa160c30d119e) (w 0xb04390856f00b6 0xb06169811d061a 0x364029816100fe 0x7242e9405380fa))) (q (q (w 0x1fe02980050b76 0xcac16983750359 0x116a0b0c05301b2 0x58416041ad868a) (w 0x1fc029837501b2 0x1f6308805380fa 0x364193832b03b9 0x58604081d080ff)) (q (w 0x16c2fe80690729 0xd64192831f122e 0x142f380d9061a 0x12a02dc07d00a6) (w 0x1a4c1e384bd0502 0x2240d08473016e 0x1a403986b31086 0x36418e864d0902))))) (q (q (q (q (w 0x179c03f866b00b6 0x17f20e4c053000a 0x1f402d81c90582 0x19cc06c805300fe) (w 0x16e1ad867280a7 0x1dd403ec14301c1 0x25a440a407f91aa 0xc744a38679026a)) (q (w 0x1d1c03f897d05d2 0x23341af805d0606 0x123446b82d30ba6 0x14029893d0a4e) (w 0x176c40d85e50ce6 0x142da805d00b6 0x1d1c03f405b80a6 0x14942e988cd09fa))) (q (q (w 0x19cc1af852f0496 0xbb417582690422 0xb4c2e8891100b6 0x21a02dc053000a) (w 0x20410a40d982c2 0x12a09ac08701c3 0x2140f9827f02f2 0x12e07081e3026a)) (q (w 0x68404d80b70176 0x526274814881c3 0x6cc26181d90359 0x1a407041618362) (w 0x1bf409a40e180b6 0x116c4b486db063a 0x162400684fd0316 0x17a446685b70606)))) (q (q (q (w 0x123449e88d705a6 0x384029805b06be 0x7f40b981e28317 0x72627481ad83ee) (w 0x17ec0c580670b11 0x3842db85f10392 0x19cc02d805306b6 0x386108891a80b7)) (q (w 0x25aa0c5c4170991 0x746169848d0646 0x183a072c0e50801 0xbb4197832b0392) (w 0xd7c02d82d3119a 0x14c1ad86050b76 0x6620eec2d305d2 0x7742e942118256))) (q (q (w 0xe6c06e41dd800a 0x25f40c381d081bb 0x123446b8303041e 0xb4c02d805306be) (w 0x37422d41d183ba 0x1b4c43f81930396 0x235c0e8867f08c6 0xd7c02d82d3091a)) (q (w 0x37602981dd06c2 0xd7c06e82690ad9 0x376029835b03ba 0x16c02f888103b9) (w 0x37602980dd08c6 0xa4a0e8c4170871 0x20741ec83ff08fa 0x13e42a081da83bb)))))) (q (q (q (q (q (w 0x37606e867283b7 0x116c2ab890d1229 0x130c0eb84f910da 0x6c429085270286) (w 0xb4c11581610366 0x1418183610306 0x16c06e82d3023a 0x382002c67300a6)) (q (w 0xba4029835f06c2 0x14175805f023a 0x38602d80dd05a6 0xbac07088b30da1) (w 0x4740c1800505d2 0x37402d805305a6 0x3c00b8622800b 0x16e096806280a7))) (q (q (w 0xd4c3ae40dd8296 0x2e605c837081c3 0x1ce03982950095 0x47608f86d903d9) (w 0xeb20b0c267047d 0x245a0f6c3ff07b2 0x1eac0e8421589ea 0xa061f786a884ff)) (q (w 0xb32149c42f09b1 0x3340d94295881a 0x36404580868583 0xcac19186aa8117) (w 0xbb60a1879885a7 0xb1c1c7431f8366 0xcbe2918916864b 0xd1604d809d0205)))) (q (q (q (w 0xa521b2c1cd0f31 0x9640594295844a 0xdc60bd877884b3 0x6e41cac129123d) (w 0xe7615d82428737 0x7b604d81ed0b95 0x24a1e3c1e303ed 0x53c34540938152)) (q (w 0xa8414c838a829f 0xe2e15d87508543 0x1b8a200c84b03c9 0xa8c389441f8072) (w 0x165a217c49909a2 0x100c0f144338d6a 0x1a8401281028887 0xe5c0d180bd0172))) (q (q (w 0x40e3fd8176804b 0x109621184250f11 0xa52201c403023d 0xf4c4164295819a) (w 0x12d4237880a888b 0x11a6049819888c7 0x662237c4110b91 0x1ac3b84497814a)) (q (w 0xf3e24283ce896b 0x7b2268c4e30e35 0xf5401241ed8142 0x13de06d86e8804b) (w 0x38a001c00300fd 0x11e441f407f845a 0x1dc240834d034a 0xa61e7802881c7))))) (q (q (q (q (w 0x23fa0f6c47d03d9 0x100a1e7c2b1006e 0x100e25c84bb093a 0x142624d83350971) (w 0x902285c12d0871 0x10821e7c23f079e 0x7bc1494515896e 0x14407341ef86e6)) (q (w 0x3f414a84cc80a3 0xe2207ec35b0d96 0xe1a149c33506d2 0xd241734373858a) (w 0xd3425d4337866e 0x7e40b7868a8693 0x1c1a68612899b 0x100c0b881f88a33))) (q (q (w 0x10340ac879a82e3 0x1d4044440383f2 0xd0c43240438086 0x48c21f4335866a) (w 0x53c0fe41238256 0xd0e274814f83ee 0x14761cb80bf0de9 0xc561af82d90629)) (q (w 0x2c446082130d59 0xb64469855a8a4f 0x5c2295c3010bd6 0x5c61a683490886) (w 0x1a62221c1850335 0x239c0a64295852a 0x7640a28785082e 0xae40e9853b09e6)))) (q (q (q (w 0x3f20e9c35b092a 0xc1207ec35b0cea 0x22b2017c1b3005e 0xac421e453788fe) (w 0x86c12f81fe8a77 0xa343f6453f843a 0x150618286990bd6 0x19d22a3c54b0431)) (q (w 0x150434c83010296 0x2ac05280948a83 0x126429b40958306 0xb022afc64d0abb) (w 0xaf401942c18306 0x15ae16c83008067 0x140c032456d86be 0xfcc49a456f89de))) (q (q (w 0x25bc158843f087a 0x540cc43f38ab6 0xb6c18045718ade 0x1b322c1c56f0aeb) (w 0xfca2c3c1d9019e 0x163e18082d90bd6 0x16b618384e90b3d 0x14ec43745c980d6)) (q (w 0x14ca29dc35f098a 0x1dd42ba83910286 0xf3404982db11aa 0x1a5c2d381290306) (w 0x21c430bc1830f0e 0x21c4049464f8306 0x14ea329c1830f0e 0x1a943a9466181d6))))))) (q (q (q (q (q (q (w 0x5e435085ab093a 0x142a24ec1590b86 0x23ca285c53b098a 0x15d42c78305045a) (w 0x754278850a8a77 0x127624e81008b1f 0x12722d5c0a50cc1 0x28c2d58689069a)) (q (w 0x3429d858f0332 0x15fc0ec81d7019a 0x229c03c81b10366 0x60c23f83b7000a) (w 0x14ec495850a893b 0x75c0ec81b3114e 0x3425181830362 0xb6c1c885748a17))) (q (q (w 0x186405280950a66 0x142c0cc88a50bb6 0x15fc0ec81d7001a 0x60c1db849d0362) (w 0x1934302864900d6 0x217a1c8c5c90be2 0x2412f820303fe 0xe3c458811b058e)) (q (w 0x46e2728307067e 0x17430d42c78722 0x1674385819e893b 0x14cc3f944e58156) (w 0x60c2b885a68a17 0x5c623f81708a77 0xe4416384e70b86 0x15c6110885e858f)))) (q (q (q (w 0xd1c25d8139078d 0x6b42eb864f00ba 0x13a42f685bf0c02 0x16fc0e44139800a) (w 0xf1e1f3871c8393 0x4e600281390c4d 0x18ca2c7c47d0889 0x4e600282c70272)) (q (w 0x16ae035834d0ef1 0x1c4230dc1830c31 0x205c1e84405880a 0x7d2327c09d0142) (w 0x173c0b841f582f6 0x127624e859a8cc3 0x11ea0d5c0710355 0x27c050825f05c2))) (q (q (w 0x77424d853e88f7 0x81c2cd41dd903a 0x2b410983a48ccb 0xe962e181ac815b) (w 0x15c2213c1eb084d 0x9e19f847f004e 0x21222b8c8310c99 0x7fc1784673881a)) (q (w 0x11c4037827504be 0x12e42cf838f0a12 0x142619f847f060e 0x14242cfc3071161) (w 0x9d41c74509867e 0x11fc25c8471004e 0x97c1014027867e 0xb0c1b6838c8cf3))))) (q (q (q (q (w 0x176c37f84be8d17 0x16d40b8468d8f7e 0x15bc49589528d27 0xd6c2c384950aea) (w 0x198434dc1830f0e 0x128c34983cd0c32 0x1912330c183000a 0x64434686610272)) (q (w 0x19842dd81708cc3 0x17140b845bb9062 0x16dc0b845bb8b76 0xd222ddc5bb0052) (w 0x11a22ddc5bb07fe 0x60c3c3857503ae 0x1e1c3e7809288d3 0x60c2ba84690332))) (q (q (w 0x102409981fa88d3 0x11fc24e84328267 0x10ce2dd85aa8813 0x7ec0ac86730871) (w 0x1a7c34283e7066e 0x16d42f185e70802 0x208c2d941fb88fe 0x133419bc6690eaa)) (q (w 0x12ec1f3840703c6 0x157423f834d0b9e 0x7ee21985bb03f6 0x10ce38a84510cd9) (w 0x11a424a869b0c2d 0x14251846986b6 0x6ac2fc449d8bc6 0x6ae2e5860d093a)))) (q (q (q (w 0x122c21f88bb0995 0xc7425d84b907ce 0x11fc1ad82b90e4a 0x6ae0fd85bb0356) (w 0x118a0fdc8050b6d 0xedc3ad83e707b6 0x6ac2af446388fe 0x118c45d84c8893b)) (q (w 0x122c1638645081e 0x11fc25d84b9080e 0x13042dd81ab0c92 0x11c42048643093a) (w 0xa429b83e70be2 0x6ac2ed834d0692 0x1dfc23887a28357 0x11fc03582790112))) (q (q (w 0x6ac2738407869a 0x1dfa231c3750813 0xe0213cc34d04f2 0x1742cb4471916a) (w 0x133616d8302893b 0x178c26f86ff1041 0x15761ba81ab09ce 0x157e263814b0839)) (q (w 0x1b8c11f80370431 0x42c1fe45ab8572 0x16ac11581c50842 0x13ec294854b0b16) (w 0x1f42085c2b911d2 0xcc21fec4a31042 0xdfc1fe84710ad6 0x141ba81ab0702)))))) (q (q (q (q (q (w 0x1ac17943318946 0xd5408587d087fb 0x128c198835b06b2 0xe641ba81ab000a) (w 0xa5a198c55d08c6 0x137c2e7833703c2 0x13e41da81b711aa 0x3bc11581c50b16)) (q (w 0x8c411f83cb006e 0x5741348431048e 0xe0c136843f02c6 0x23c41ad87d1056a) (w 0xdd40d583310946 0x1bfc2b542318aba 0xcc61ba81ab09be 0xc042f387690ce9))) (q (q (w 0x1df4136843f02b2 0x1c9445382b90662 0x139c2f386ff0bc6 0x6ac00284a309be) (w 0x11a43e5433186ea 0x128c3e880e30bf2 0x163219bc4e7000a 0x188c0e280370bd6)) (q (w 0xbe4085820704da 0x8ac11382d105b2 0xae41be831d1192 0x14251806b0602) (w 0x21ba085c39908fe 0x6407c873f02c6 0x19d427e80370c46 0x1494125843305b6)))) (q (q (q (w 0x144404844338a5e 0x188c39c803709ea 0xb6c3be82690796 0xe5c1ed43cb85b2) (w 0xf9c05183b3075e 0x1d4421f80f9040e 0xc021edc1670072 0xdf408588a70796)) (q (w 0x1425183370572 0x6ac198823108c6 0xf140e2410b86ea 0xed421f858b01de) (w 0x8fc01b803504d6 0x115416d82fd0dc6 0x15da077c35906b6 0xf6c2d9834d0086))) (q (q (w 0x42c1ad837b0fa2 0x11fc25184df09ce 0x8c423183750356 0x1434048410b8662) (w 0x13bc2a5423189f6 0xcde35b810a8663 0x89c29543c5880e 0x14e029856e8797)) (q (w 0x22a203c4e70899 0x7b41a6844d80d6 0x74c2e7844c83db 0x169c34b831d0252) (w 0x7b415c805306fa 0x15d400284a30626 0x60c017810b078a 0x7ec1a6808a80a7))))) (q (q (q (w 0x11fc00280530d62 0xcdc30680538216 0xf5407282cc8117 0x18443b0840d0c12) (w 0x2324112822b1062 0xae41be831d00d6 0x14c1e2847f0116 0x23440ee40538216)) (q (w 0x101c22482a9053a 0xffc1ec84e702f6 0x39607185fc8117 0x22e1e2808b0215) (w 0x90c11f80130431 0x8ac46c81b283a7 0x153c2c588e903a6 0xd641ad89170a52))) (q (w 0x11320eec2b906aa 0x173c15c8383063a 0x22c1ad83130cd2 0x6b2045c0530216) (w 0x42c30884df021e 0x13d20f6c05306b6 0x84c1058917099a 0xa7611580df047e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1324114369231257619),(2,712789),(4,119860593524869),(5,9664757776),(13,12147826821),(14,12147007509),(18,9335092958717185171618),(19,9445872501804441993429),(20,140754468642997),(23,423386197420032007),(25,62127104729095),(33,120960574431365),(37,774712055513120900),(38,8781505959783715618961),(40,113810729132175),(41,1139527810223423575),(43,1035947774888738918),(45,490925898380771374),(49,274751466596843564),(57,99517145038996),(62,10847144917140509089798),(63,27204041017110589860069415),(69,1139527810223366176),(73,314454301432251563378183651334),(74,143617669242685872977993678852),(75,68726255534157),(76,218259904036963),(86,55531914207237),(89,10773348923201055662084),(90,141304357847136),(92,9335097462319832473769),(99,810742502202318980),(100,1026918033095172228),(101,1026919682631049348),(104,734156016010969188),(108,990896382968873108),(110,4095668111361614233652),(111,56630687752199),(112,9408965512751395758175),(113,16980287669),(114,1144053407868239924),(115,11678318759),(119,279803768834894829692186632233),(125,1153045214564884688),(126,70126220505421030774784055),(127,3394583752918373408805),(129,9445872508951535689890),(133,1139527814988177495),(135,1335350),(136,220455974060076),(138,1099003665954807976),(139,51683154124870),(140,8707908163813708046500),(141,139104395993301),(142,1148517422460141730),(143,102266259734690),(145,62127776047141),(151,563003834994483255),(153,9445881515601571905740),(154,990886487364223124),(156,9372085527155850346583),(162,30239925592079),(164,1139534412930949282),(167,1153060609204125858),(168,8855513613009849483408),(170,38387453479846891496267846),(171,56631627538470),(173,9445881482611658719284),(176,59928551669828),(181,237713202851774116047855476780),(184,1153060609002741922),(187,132503634845858),(191,17114734754),(197,572024230469156911),(198,16175079586),(202,495452588557656105),(208,12148048020),(209,125906632220841),(211,67623992074276),(212,391858250309730311),(213,9445872499604613038167),(214,17181253794),(223,140204712468642),(224,30829748429675369062522886),(226,906210194089666827543739220009),(227,1135026966690889852),(228,1139534415011323988),(231,14610330245024983646241),(232,572019282331172911),(233,11953940565911384195142),(237,283758665985802284),(238,20605326094568736482241858568037261362),(240,12818825270),(241,12819202210),(242,140200551743650),(243,60480052568134),(244,51132458647620),(246,1139527810223366198),(247,1148555360443424943),(248,15052980065543490486348),(250,140753663148201),(253,16375898164),(255,13221773444),(256,13355991172),(257,14161297540),(258,1859716),(260,1148541612185632916),(264,490925348289396781),(266,29319956398883712532529156),(267,17114833086),(271,116561924366468),(272,125358017388676),(273,125358554259588),(280,405366852517371920),(282,1687751),(284,981897982156111924),(293,224306412503116),(294,131956429430928),(295,13758644356),(297,463922444504588329),(298,13892862084),(300,30225285519868054475153412),(301,14698168452),(302,68726725238869),(303,119860593524899),(306,2089009),(311,2535529008627396288674104045092910),(314,9445872495206566863053),(316,9335178533160573640852),(319,572024230469533743),(320,37783101318059662709833774),(322,62129655373895),(327,222652312633348),(329,1153060607929049304),(330,70126220505419381507416103),(331,104466088214673),(334,31133566534280987074494519),(336,1153045214430617799),(338,108313439240333),(352,11207630901),(355,76776124638478873618284631),(358,1071984270166769830),(359,68726255394893),(361,37782363340203724858834988),(367,27204004159657838140555282),(371,981897982156013608),(374,567488191758958631),(377,990910679573102740),(381,4161200181),(389,9003096605238333579460),(393,2089213),(394,572007736318550042),(397,140202498285778),(399,4648863266890127392812),(402,9445818456959310561485),(407,1328615222764298316),(408,178671847522308),(410,9335065932723455115348),(417,1139544861244620962),(418,127555161366691),(420,140754468831445),(434,4649142491166938669102),(440,77380587534779237413494932),(441,8302034753247350743185),(453,53330877685777),(456,628950013370541408948631371863),(458,558479892791279653),(461,558480992504234021),(462,53331011706888),(466,140752522125408),(468,604186376475677435718452682900),(471,1062977070777794724),(474,216055242866692),(476,4501505510174121058354),(481,56631426015279),(482,1139536064345284695),(483,9003042556540749717573),(484,463918594536169513),(485,4169419075903608643588),(486,454893802491289620),(487,279801652587444636142385905670),(493,604187283169807904525403889681),(495,1004359347591372841),(496,309514329703929954547395837996),(497,10335977565),(498,68725986926624),(502,34156176249234388490338350),(505,119688342123799251673104425),(509,42540468449085759573716914625845821481),(510,120960776315076),(512,1148557008569884834),(513,1153052908997976161),(514,77380661294717436846334022),(516,9335079445171671466071),(517,1135039063399170220),(527,508960088904769553),(530,8892407130847169839230),(531,140754603090127),(532,1148553161084747938),(535,9445881522749001294014),(537,172882219708903692861737798104266140098566),(541,9445746394416664862917),(545,32989308690452),(546,9003096605238333579428),(547,1153054011798724798),(555,77380661294669605875671081),(562,14295670953),(564,314474250257954852979207479337),(567,34156250045217882449068076),(570,1022438075987951764),(573,75566940622994009411387555),(586,69825297096763),(587,270245118056177705),(590,671095724884533289),(602,1220692),(603,201764276387884),(605,140754468831452),(607,6912983127),(614,5839044627),(615,98967322140813),(616,140204511772897),(618,1153061708313116862),(619,125355601207437),(621,141304223744096),(622,623995533130310267332200071364),(626,66498890031566697129222185),(631,213856219611140),(632,1556529),(633,213858904293420),(634,218254266122244),(635,56628540219439),(636,216057927548972),(637,213861052039244),(638,224851335888900),(639,68726255427661),(642,3252501),(644,140754468741333),(645,33854018585804027250196524),(649,3318049),(650,38085258954455229361668140),(652,139103053307988),(653,3252517),(654,8560329707623531487365),(657,3252519),(659,55528894136325),(660,216060075294796),(662,217707194990636),(663,222657145061452),(664,222105241501740),(665,224854020571180),(667,140754468946133),(668,11275370536),(669,3099323250600973582342),(670,90713736257586),(671,1031444175731146949),(672,4685977453961893568516),(675,14315123807345938309124),(676,508950742586228783),(678,3219781),(679,3252549),(680,3318085),(681,15052993570294320373764),(682,3252551),(683,224307217989731),(684,216060880781411),(685,217709342736460),(687,906210496653181138927253831743),(688,3187055),(689,33853465129440271045066768),(690,17181843618),(691,15301902436),(693,6308978775),(694,8523571287),(695,378313914779222020),(696,1139533865322266720),(697,16912515196),(698,6308945939),(699,17046732926),(700,16107208816),(701,1081398),(702,15436120166),(703,15033466976),(705,3468379745205874638852),(707,571987392802971689),(708,12080676916),(711,9335137998565105508516),(714,454910295165706260),(715,486444288650321940),(716,567041827846159126976353247292),(717,486444289657053225),(718,454900949786730537),(719,1153045214430666959),(723,32989040254996),(726,139103322153108),(727,131951059804241),(732,8781695141208057847974),(733,77380587593328234008477783),(734,123709353427077),(740,16980386005),(746,1035926876180766772),(752,2089136),(757,218259367059460),(763,1405117108963543684918484574712225697196294150),(767,8855473082259450224692),(773,563017030140862524),(777,14228160596),(778,1081430),(779,38386604767472320273260564),(780,454896551270432809),(781,454896551404675113),(782,4612194980714644938793),(783,1026941673467609236),(784,563009333827960868),(785,62128917086216),(790,508950742452011053),(797,62128782958640),(803,572013783833829438),(807,1108016365720821923),(808,1013428677709955220),(809,4685720721841541390354),(812,55531042136100),(817,37936372719621),(818,887268506998317097),(822,56631157776466),(823,436896998114320454),(824,69827377741886),(826,69825297276990),(827,1148541614803321040),(828,981900731069595780),(829,1013432525396541492),(830,51682885427238),(831,69827377725500),(832,16577372308),(833,8744711522236567945300),(834,140204713083100),(835,192970331111500),(836,977373484559269928),(837,1153054010859258063),(839,1148541614937571544),(840,140202833838296),(842,69827377872990),(843,30240126828564),(844,69826371108951),(846,69827377872958),(848,102266461036706),(849,30240126607365),(851,1153060609002873052),(853,3320765255823988736044),(855,102266460979345),(856,9999908916),(857,16376045746),(860,1153061707440652496),(862,1148550411634221218),(863,14496899205),(864,33854018585810625662386222),(865,11812569250),(866,32989040255012),(867,178676679950412),(868,563012082606768164),(869,572010484829143110),(870,34088551882790),(871,454892702644117542),(873,69827377856604),(874,572025878461669447),(876,1148555905367113890),(878,563017029805252677),(881,62128917102600),(882,12752068753),(883,62128917102660),(885,563009333827764284),(886,69827377856572),(887,9445881522749001547966),(888,3691421734),(889,5570486310),(890,8560320698775009263749),(891,5839044659),(892,563017031214735452),(893,68725651243059),(895,1144006670839177256),(896,125906229297285),(897,14765744276),(899,563017031214342189),(900,9003056068993060806820),(902,815220258809585749),(903,60480052420678),(904,60480052453446),(907,572010485164728400),(911,4058770141607484596265),(913,38387490413869084560539692),(915,1098997068482363525),(918,563017031214735420),(919,9076870067985174544455),(920,563012082606833700),(921,972894630654935133),(922,1482916),(923,62126970511368),(924,62126970707985),(926,55531042127892),(928,137451705688242),(929,14765482132),(931,6912925778),(932,972894631594852533),(933,572025879736934494),(934,609139043659283615057878253734),(935,1153060607929024717),(937,62129655119889),(940,16980476129),(943,96765547094110),(946,73752444949314401467441285),(948,1441855),(949,1837530776884428881),(950,508967237811044429),(954,4161200147),(957,5570543671),(960,463924642386993193),(961,140754603065566),(963,30239925542919),(966,572019282331623504),(967,563012082607079492),(968,572025879736918076),(970,4612172457768168833068),(971,27203708975711765798486060),(972,567488191758975020),(973,62129789739056),(974,360325356873654309),(975,17181311039),(976,990910679573217428),(979,68725651243067),(980,508963389318750249),(981,69827176046639),(982,140204713083116),(983,17114734768),(984,4132331908230449299472),(985,486444287844851717),(986,68723436593188),(987,3691388975),(988,247725470584791078),(990,68725651152941),(991,56628540252201),(992,56631627227183),(993,59380540940324),(996,59380540940356),(998,55531578957860),(1000,141295700902000),(1001,68726724984891),(1002,9445881516150925017278),(1004,572024229395554336),(1005,563017030409003053),(1006,53331616120840),(1007,1613989),(1008,68726255132717),(1009,22542538678277),(1010,1026940575633997924),(1011,53332622827552),(1012,9003002017000365523125),(1013,792703361794973783),(1015,69826370846779),(1016,33853944789827131569438764),(1019,119860593524822),(1020,140753663148177),(1022,1824027674583752780),(1023,1783495277937418316),(1024,906210194089666827543604756526),(1025,563012082606932016),(1027,486444291670548557),(1028,68726725247067),(1030,120960037585041),(1031,134154714259634),(1032,906210194015744717419274641447),(1033,56628540227591),(1036,563012083211083824),(1037,1139534412930891924),(1039,572024229798355023),(1040,62128917299232),(1042,62129319985231),(1043,56630687957060),(1045,62128917299292),(1047,62129655521328),(1048,17114833109),(1050,572019281391935567),(1051,743162665241452636),(1052,52232909922324),(1054,14497259701),(1056,549493036112338997),(1057,125906229469332),(1059,9076870068535266394318),(1062,4612240016713468903485),(1063,81917643235378),(1065,69825901322327),(1066,1153061706366836926),(1067,549493036447842323),(1071,9335065929974743187652),(1072,117110136520868),(1074,981901280825409620),(1076,1148550411634647238),(1079,38386715538020300621275180),(1081,2089185),(1082,139104396083420),(1085,2535603286540910613948541442342918),(1087,563017029805056045),(1090,15053110685878018891834),(1091,563000534513369133),(1092,17114603710),(1095,14295670962),(1096,563012082607030308),(1098,139103321890978),(1100,17181425713),(1101,1148557009375518910),(1102,59928753053766),(1103,4685981960860659916841),(1104,572025879535558743),(1105,508966136889974829),(1106,118758598410373),(1107,69826572378191),(1109,9445872511151297495188),(1111,9261364524271848161428),(1112,1153045214430691535),(1116,121510263562405),(1119,17114734737),(1122,56628540227625),(1123,33539064520742),(1124,604181237950323938583386914886),(1125,1153060609002799277),(1126,5839142919),(1130,3691298835),(1132,13503584176538181550119),(1134,88255274414892394825711620),(1135,123709353525384),(1136,283753167957860360),(1137,143617668984422448746939432964),(1138,53332421533776),(1139,62127776063527),(1141,16175079600),(1142,69826371084375),(1143,38386900045993434027507756),(1144,53332622811168),(1146,1026913079789002789),(1147,1134986279256858705),(1149,572017632325853246),(1150,1008926177124515936),(1152,463926292795285545),(1153,60480052191270),(1154,572013781216305199),(1155,3542193746401240399948),(1156,67627347927078),(1157,572024230469533775),(1159,51682885648463),(1160,69824827506767),(1163,1783478785128718412),(1166,9076870067985173766183),(1167,558479892791279660),(1168,463904850171043881),(1170,463901001410486280),(1172,572025878663061566),(1174,454892702644117512),(1175,68726725271643),(1176,68726724976693),(1177,139103321964720),(1179,27203708975711765798461486),(1180,62129789599789),(1183,563017031214809165),(1187,125359090999464),(1193,26391030702085),(1196,1837538475210555468),(1197,490917101146767368),(1199,77380586962747861326274601),(1200,69825297080375),(1203,3763586205431351590988),(1204,3689794720588882346055),(1211,382836208453361669),(1213,68726725247027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506950,get4 s2506950 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506950 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xae466802b0de5 0xec28084cd0769 0x37c11f82430026 0x9ac3a9403b8456) (w 0xec11f824300aa 0x1ac025403b8456 0xe5c1ea80b90a3a 0x1f440ee803b0cbe)) (q (w 0x3a400284a3035a 0x173c045837b0216 0x60c029835b1062 0x20c407283c50732) (w 0xee0f6805306b6 0x1ca025c4e702e1 0x14e2e785fd00ee 0x16ea02ac4e70691))) (q (q (w 0x1812045c4e70236 0x6ac26d840f032a 0x192401d822b0bb6 0x22e045803b0c8a) (w 0xb4442f40b98a12 0xd4c11f866d040e 0xc1c1c783890552 0x15a072c22b067e)) (q (w 0xc1c1c782750526 0x2e202bc33f0b3e 0xc6a045c08b09d2 0x139c1d240b985c2) (w 0xadc21b410b8076 0x7763bd874682e3 0xd0a0f6c03b0ae1 0x7b419f88310b9e)))) (q (q (q (w 0x103c38841ed88fe 0x170c0d684e70c92 0x7b4045803b0456 0x22c27480e48117) (w 0x191427480568117 0x193202bc08b0076 0xec20485c3037e 0x394260839081cb)) (q (w 0xec02b810b08ca 0xf2c18240e58812 0x3962e480e48217 0xec16384df0355) (w 0xea425e41ab80ae 0x203c0d0847308f2 0x6ac072834d08fe 0x7b20d5c1ab00e2))) (q (q (w 0x940f6c2c70982 0xec2e180e500ae 0xec0f640258356 0x94274802900ae) (w 0xee2798534804b 0x238a02bc31906a1 0xdb41b940e5819e 0x7b613583f88357)) (q (w 0x1d02135c2130e61 0x17ba13ac46708da 0xade2f68293800a 0x94163c0050c25) (w 0xc6e00285be8633 0xcde112840d0e99 0xd0e3fb800510c9 0x125a05cc3390171))))) (q (q (q (q (w 0xc3c1804351839a 0x258420a814b0502 0x6c2187c6950ce2 0x14bc0c585310312) (w 0xc3c1b0830d10de 0x6261f8826d091a 0x1802187c3210495 0xf6a1b9c603000a)) (q (w 0xad43b6437b857a 0x12442478280856b 0xe9604b86aa8723 0xea600280250c4d) (w 0xed62f78025056d 0x163a1a2c17b0689 0xd041c343c587fe 0xbc61a082f08797))) (q (q (w 0x74a0f4c26903d1 0xd8a203c3e9086a 0x127c23d43638d0e 0xbcc18e84b28813) (w 0x11261a08088886b 0x466050809b0231 0xe7e103839f0869 0x26c23e83ff0765)) (q (w 0xa2c35544358142 0x17c16b82ea889b 0x11c6003861488c7 0xb6c262836510f5) (w 0x1d1c388830508a2 0x6cc06f80db0456 0xedc04585cd0362 0x11c418d84710306)))) (q (q (q (w 0x1852045c0070af6 0x21842df8365800a 0x1c2db809f0136 0x12040fd408b8116) (w 0x104421e41fb8b6e 0x4040ac817b0b96 0x1fe223dc09d0136 0x754208857909c2)) (q (w 0xe449081950016 0x90c018847b0a72 0x22c11482ab000e 0x142e0447b821e) (w 0x11ec2db88610b7e 0x207a23dc09b013e 0x106411483c1089e 0xf06045847b0b9e))) (q (q (w 0x17040f5836f0809 0x8a41e085c309c6 0x1a542e642298116 0x1854003831906c2) (w 0x1c11485cf0832 0x26c384408b8116 0x8a61d6840b0142 0x17321d6c0070631)) (q (w 0x115410983ad0f1e 0x8a21d6c3010216 0x8a6050809b0226 0x10cc12283c70389) (w 0x8a41ea8539006e 0x156c29785eb0b22 0xdf4113822d0652 0xc042e382d9060a)))))) (q (q (q (q (q (w 0x26c21884a3097e 0x184c24182b90142 0xeb42e28007000a 0xeb418c85cc875b) (w 0xeb60038615000e 0x1be201dc03b02d1 0x1364294848b0652 0x10840f584890b16)) (q (w 0xd4c087829d0b8e 0xeb4148840d125e 0xae421f84370282 0x1c30a84c107d2) (w 0x5a61ad8614821f 0x159c087829d8b9e 0x43e2e683ad000e 0x10ac1f3853f0765))) (q (q (w 0x94420443c1886e 0x10341e0425184ae 0x95e24180a10136 0xd416d80ef0429) (w 0x8941218303006e 0x14e4128825707a2 0x1c04585c707aa 0x8a415c80a1013a)) (q (w 0xeb4218810f0906 0x22c2be40ef88e2 0xa7400380ef0912 0x1702077c3ad000e) (w 0x75c3f7410f804a 0xc6c08780ee842b 0x2022077c0070c2a 0xccc1c4410f8642)))) (q (q (q (w 0x26c04f88608453 0x1cf422a878e813f 0x26c39a429d841e 0x12bc0c4857a875b) (w 0x17342e7848d0962 0x97a0c4c0070632 0xbcc13d82a50356 0x2240438083060e)) (q (w 0xd04089861700ba 0xbcc02082a48107 0x12d418388df0112 0x1c30983410226) (w 0x173c2bd80830b6a 0x6240e580050c26 0xc642e683ad0b12 0x20e07785c3000e))) (q (q (w 0x95a089c2a10469 0xfa42e2848304a2 0x103418c85cd086e 0x138c1a0811307a2) (w 0x170c04585c70912 0x284041800701de 0xdbc07d40a1813a 0x20c27180a10552)) (q (w 0x97a041c0ef0b86 0xc6a050c33d0666 0x20e00386150106 0x1be2077c3ef0959) (w 0x22ac3424113891a 0x94602e87328313 0xca419083590d55 0x10fc1c183810282))))) (q (q (q (q (w 0x2bc0d34257886e 0x1b920d3c707039a 0xc743f4425f83d6 0x12d417942a1890e) (w 0xc7419088fd060e 0xbc618382f08637 0xeb615c835506f9 0x1f9424182f111fa)) (q (w 0x7fc247831b0df2 0x15cc00286130406 0x93c12a87f70632 0x3ca178c08304b6) (w 0x14e4140815d11ce 0x15f422d83d50376 0x74c11582fd12d2 0x13741d9854f0146))) (q (q (w 0xfbc1ac89170906 0x12b41be87e507ce 0x81421886f90962 0x15cc002861303fe) (w 0x93c12a87f70632 0xae4178808304b6 0xf0611383048637 0x50412b86ab06f2)) (q (w 0xfa421b843f1262 0x12d417c84830ace 0xca415085890e0e 0x7fc15c831b063a) (w 0x15cc00286130406 0x93c12a87f70632 0xa86178808304b6 0xa8447e830707f9)))) (q (q (q (w 0x9543fb80050c26 0x20c0ff825b049e 0x184c15088fd0682 0x93c12a87f7000a) (w 0xeca150c08304b6 0xfa43f284830a7a 0x7fc10284b307ce 0xa8422980050c26)) (q (w 0x9543fb83190ae6 0xc6e041825b049e 0xc6c2538265087d 0xa8424685770572) (w 0x9543fb83190ae6 0x996041825b049e 0x23f418dc3070ca1 0x184c0ff84b504ca))) (q (q (w 0x93c12a87f7000a 0x1e52132c08304b6 0x10dc21f87bd0282 0x4721fec4a7078f) (w 0x1f9409d83b30186 0x12cc1f383e90722 0xae41be835907fa 0x121c3a4830711fa)) (q (w 0x7fc10282650b12 0x15dc00286130406 0xc642b982a1091a 0x96c12782550fee) (w 0x121c3f4413b8106 0x1aac1bc890e84cb 0x10fc057814104ae 0xae419483a3086e))))))) (q (q (q (q (q (q (w 0xc1c24188fd0ace 0x113c17882f305f2 0xa84252849108a2 0x9942c483190ae6) (w 0x14309813b063a 0x96c12782550fee 0x213c04181ff0406 0xc7425482650b12)) (q (w 0x184c15084530276 0x1fdc18c8573000a 0x7fc12a824f0406 0xc0a09dc08304b6) (w 0xf430a420388a2 0x95e01f8614807b 0x15d2132c6fb0c31 0xba2150c003065e))) (q (q (w 0x89c29742e98cb2 0xc66035863285e3 0xc92197c27b0111 0xd340444325867a) (w 0x32c0e680210cd6 0x173c02980730d8a 0x6cc17681210146 0x7c41bf40218362)) (q (w 0x32e0e580e480a7 0x1b12090c31f0361 0x2fc30881830042 0x17f403580a30aee) (w 0x482010c63308ca 0x18440c186c506a2 0x19ac01085e70146 0x7c63198641004a)))) (q (q (q (w 0x7dc176c17709d9 0x1c040f181f3022a 0x190401285cf0182 0x63c176431f890e) (w 0xff635981f303ee 0x7c42fe831f0aed 0x7c618c86330042 0x18cc183883d0bf9)) (q (w 0x133c224431983e2 0x7c418c806b0322 0x862010c6330042 0x113c42641f184c6) (w 0xc66035831a84c7 0xc6403d801f03fd 0xa6c1398238803f 0xb1411c429b862e))) (q (q (w 0xd411943178592 0xc7e1f4889e8637 0x2492202c3070bd9 0x76403144098072) (w 0x58c21f440b83ae 0x17d420485a28857 0x16dc0ac86bd02fa 0x10ce18382b682fb)) (q (w 0xe9211ac23510d1 0x123c248815f02ca 0xfa437c843f089e 0x596096840a82bf) (w 0x2042db82970499 0x8e414f81eb011e 0x9cc14d83410672 0x10c42f780050bda))))) (q (q (q (q (w 0x9ce1a085f0849b 0x7ac270844709a9 0x93614d824d0bf2 0x9342fe871704e5) (w 0xaa42f780050bda 0x153c0e9424d863a 0xa6e1c9878e84e7 0x132a081c4e70205)) (q (w 0xa3411f429f8abe 0xe961ae82ab098e 0x8fc122802d0465 0xd74155837c8467) (w 0x12b406e86948817 0x1234338867f0372 0xe34126838881bb 0xc4402c82de888f))) (q (q (w 0xc46037876485bf 0x8e2224c4e3088d 0x13ac1924239867a 0x11c1a5808888e3) (w 0x11ee27087d4808f 0x24211cc3330471 0x97c276448b8072 0x9ec10f425f835a)) (q (w 0xb6c1e744978046 0x52c25b43cf85b2 0x23b4338829f092a 0x18fa24fc48d06be) (w 0x18ca252c631000a 0x12f632084b7800a 0x172a265c13b0af1 0x142ec44cd8106)))) (q (q (q (w 0xcf417344db8bae 0x22e41e244dd8666 0x4ea185c3ff0616 0x23321e2c1a1018a) (w 0xf841c0450188b2 0x6ca1bfc8f106fe 0x58203ec1b100fa 0x7a414786d3041a)) (q (w 0xb6420d87230a62 0x75c26285750cda 0x58611580df03ba 0x7a436982671139) (w 0xe06477830483bb 0xf86338814b0d29 0x342047c081011d 0x10d426640838106))) (q (q (w 0x109e270842681a3 0x147219ac33f0669 0xd14266443587aa 0xba610782e8868b) (w 0x132a1bdc0e906f5 0x259c22d44cd8012 0x92c1af829e8a13 0x1b121afc9590b26)) (q (w 0x14760e686ed0256 0x15a4140832d0da5 0x241c369432d89f6 0x14ae00286288a4b) (w 0x6c229ac7b901e5 0x68229ec1bb0372 0x94315406d80da 0x1b5229fc639000a)))))) (q (q (q (q (q (w 0x9a4077455d8516 0xa24143869481df 0xa940b781f2850f 0x30c17c81eb023e) (w 0x68423c818f0112 0x1dc3598465128e 0xfbc3cb416f890e 0x12c4256853d025a)) (q (w 0x179401285d68513 0x90c0f88240854b 0xbe618384a483e3 0x2212114c3690451) (w 0xbe403d43698386 0x157e098811c85f3 0xc4618884790e4d 0x121c03882f90ae6))) (q (q (w 0x7ca17cc64b060e 0x71c0f581ef0abe 0x17340b7834b0672 0x121c359847308da) (w 0x1972038c0710342 0x33420686cb0e5e 0x6bc47d86750c8e 0x19ac1fe835b03aa)) (q (w 0x11b40c0847700e2 0xdd424385cd0d66 0x1294307863f05f2 0xb5443781b080e3) (w 0x11c433d41c788b2 0xc8406e41ef888e 0xd6c1f040dd86b6 0xdf4070843c85ab)))) (q (q (q (w 0x10fc15c85f881c3 0x1ac446442f98bf2 0xff622485f087c3 0x18a223c3b50bf5) (w 0x1e72224c791092a 0x241c3e682cf01de 0x24bc24686d306c2 0x1b4a23bc44707d2)) (q (w 0xff41c385fd063a 0xd4c15c85f1060e 0xff622382a907d2 0x1144131823705fd) (w 0x8de1f486f90966 0xc6405382070e61 0x1e440e8849500c6 0x8dc18e86770bfa))) (q (q (w 0xff417c85f1060e 0x10c415b843f0552 0x7462f7844707d2 0x25ec07581b30bd1) (w 0x111c0e883e90c42 0x3c414286e2846f 0x113c24883a30d56 0x43c0e8816302ba)) (q (w 0x111c11b832907d2 0x10b4066804c81e3 0x16dc2f481e5035e 0x17f41ad8494809b) (w 0x6ec022811f009a 0x18c04481b70372 0x16dc35880f10e5a 0x58c0ae81590bea))))) (q (q (q (q (w 0x17bc0e881670b46 0x8dc18e84470526 0x1a3c1b38316808b 0x11dc224404d8cee) (w 0x17c4183804d0bfa 0x17bc11b831d008a 0x58c2d182930bda 0x111c0e8816702ba)) (q (w 0x136219804c808b 0x8ac0ab80ed0dc5 0xc7402685f10bde 0xfa43e1831f0bfa) (w 0x2062026c447008a 0x11ba078c3e90e3e 0x1be424784910416 0x1f0c05387c9009a))) (q (q (w 0x111c02280f107d2 0x168c0b38752808b 0x11622383e9008a 0x13610582cf0489) (w 0x6c2053c2270fb9 0x120c22240f18dee 0x6ee22a83a282af 0xa6a0e8c6b10111)) (q (w 0x99c25641e5840e 0x1a5211bc32906fa 0xd446e42638ffa 0x17a428d84f501aa) (w 0xa6e1f8842a81ab 0x16440e9822b0841 0xd5448b852f0a9e 0x204446342cf86b2)))) (q (q (q (w 0x1aac29787d30b22 0xbe411383e085f3 0xb3c1be831d0642 0xb8c21f84370282) (w 0xae414d85f30906 0x15d419842f98bd2 0xd640e9802b006e 0x74218bc227014e)) (q (w 0xe5c10383b3099e 0x74c01b85d50c46 0xc842ad854f01aa 0x17cc2ba837d063a) (w 0x17a42e882b9062e 0x1e6c0a581b481ab 0x4bc140815d019e 0x153c0e982fd12d2))) (q (q (w 0xc5c06a8355122e 0x17a417182f907ce 0xae42f984830ba2 0xca41f783c681ab) (w 0xfea06ac2b901aa 0xd4c21381eb046a 0x6d627085ef0bd2 0x74611288690ba9)) (q (w 0x1e042fa84270469 0x6d40e882ff08aa 0x17442f480d50bf2 0x3562f985ef0bfa) (w 0x17442f4817d0f5d 0xadc06a80450bf2 0x1162fe85d10be2 0xae420a829b10dd)))))))) (q (q (q (q (q (q (q (w 0x5f61e086c081ab 0x19c411b80d504a6 0xd6c16a88a101ba 0x17a4022848d0bde) (w 0xed42fd85d10be2 0x21bc45186ec808b 0x76445382370502 0xae433880dd03ae)) (q (w 0x17a4246835b0bf2 0x5f625f817c81ab 0x8dc06e80d50862 0x19c40ec88a1091a) (w 0xd6c1da85fb0bd2 0x7d206ac5f10bde 0x13840ad40dd89c2 0x11406a85fd0862))) (q (q (w 0xab41ac837c82b7 0x17c41ac83c0836b 0xb6c3a382a083a3 0xac12141f589fa) (w 0xab60fa82a1845a 0x1142db81eb01b1 0x1ac418e80d50bfa 0xed42fd85f1064e)) (q (w 0x104c07782ce81b3 0x175438888270406 0x17cc2c484350bea 0xadc02281d102be) (w 0xed42fd837d000a 0x56c2fc82b901b2 0x168a06ac0d50be2 0xed42db80d504be)))) (q (q (q (w 0x1162f7804502b6 0x11427581ef0866 0x1a4402240d5856e 0xd0433b40d9849a) (w 0x1142f780050bda 0x142f6830701b2 0x3662fe80450bde 0x10dc21e81270075)) (q (w 0x9842b5832c8077 0xdd41a9867b12c2 0x1140028415082e 0x3542fc85ef0bd2) (w 0xf42077c0d9088e 0x8e423582a700a2 0x87417982f7049a 0x10342c4806f114a))) (q (q (w 0x142f6848301de 0xc1c1cb80450bde 0x17bc02280050bda 0x114002840480a3) (w 0x1f6c29e806280df 0x1bc1c382a9087e 0x1e441f486f9063a 0x17a407780510be6)) (q (w 0x36420b8447091a 0x1142f780d50bf2 0xd841f8852480a3 0x1be2f788ef11da) (w 0x75c0ec86950526 0x17a4028869d127e 0x3542fc804506ea 0x14606c8447091a))))) (q (q (q (q (w 0x1be022837500dd 0x7640eb848d127e 0x17fc2fc86950d3a 0xa4c2f480d901aa) (w 0x17ba028c44700a2 0x17a4028822501e2 0xcb408b85ee81df 0x1141ba81dd0526)) (q (w 0x105420b8051044a 0x75c06a85f901b2 0x3642f480ef098a 0x17e40378694808b) (w 0x76414980d901aa 0x123449f869d03ae 0x3542fc80d90bd2 0x5da022c447008a))) (q (q (w 0x5ec2408103022a 0x1462e084e703fa 0x1892037c5c10359 0x14403884650e1a) (w 0x14603784eb0c6a 0x2f41ec82570211 0x1460bd80510c6e 0x14da037c0cf0a69)) (q (w 0x11205ec47f115e 0x9a436e40d58346 0xd9c1b587f681b3 0x3c6280878681df) (w 0x70c261853306d1 0x45e012852a8213 0x1c0a017c02f0b05 0x62c3f8415b8672)))) (q (q (q (w 0x19c426482910d56 0x19d441a886e82bf 0x5d40f1808e8347 0x1e4188408f8d5e) (w 0x8dc4374079890e 0x5d6246851d0ce2 0x106c06d84f70299 0x1e9a06dc1d9028a)) (q (w 0xd041c441458396 0x70e18e8264829b 0xc74255866505e5 0x68405d84ca83a3) (w 0x7be0c388568177 0x8e631c80050c55 0x67a126c9310d55 0x4ae0e686ed0256))) (q (q (w 0x1b212bc74302ed 0xea431a40c18182 0x45e08b863684bf 0x4ea0edc1db0ce1) (w 0x1740e842618086 0x74605586210b2e 0x1392132c7cd120d 0xa8c16641c38386)) (q (w 0xa4e113838084d3 0x15aa02bc0570109 0x8b418242a386aa 0xade0018064854f) (w 0x32a126c7070499 0x17c03080cb839a 0x1bac1cf86c880c3 0x2433c42cf87d2)))))) (q (q (q (q (q (w 0xa7400e873085ef 0xacc125401d841e 0xcec1a784cc853b 0xbe627d85468567) (w 0x8460e68211095d 0x8a4238868b05cd 0xfa41f781d28623 0x7960f285dc862f)) (q (w 0x175a18fc83109b5 0x1140d88181111e 0x11ec2f1433185f6 0x240c0c185df0512) (w 0x1e640a1814b0366 0x7ac25884ad025a 0x1edc2a442898bce 0x10fc3de87988677))) (q (q (w 0xcec14483910966 0x178c15c80050662 0xd4c2f3831f0bca 0xa262ec835506b2) (w 0x11b43a081770f5d 0xd4c144842908ce 0xa262f381eb0b6a 0xaec2f188bf0b41)) (q (w 0x179c144837d0572 0x1ebc03582568513 0x1b32198c5d70b6a 0x11bc0a081c10f32) (w 0x72c0e68437087e 0x5bc022853b0956 0xcc42f182b9063a 0x17642da8575054e)))) (q (q (q (w 0x175c1948321063a 0xc7c2f28289064e 0x4156416f8bce 0x7d400685388383) (w 0xd641bb824b0382 0xa24190832902de 0x179c18f85e50bb2 0x226421e416f8ba6)) (q (w 0x138c0f584d5081a 0x179c0b785db06de 0xaa407d84da8383 0x176c271836f0382) (w 0x22ba0e0c5e702de 0x5bc34441f588be 0x176c271831105c6 0x7042f185e702de))) (q (q (w 0xd741be416f89b6 0x76419641c1850e 0x1a7410a893f06c2 0xa2624688ed0d2a) (w 0xa7a013c4e9004d 0xaac1bb85290b16 0xa9600282a48553 0x112155c4bf0d81)) (q (w 0xd643f3407780ee 0x1a60348044855b 0x14e218fc4590421 0x10f203ac80d00ea) (w 0x4e2198c4170f56 0x18ba1a7c25f112a 0x137c44d86ef0806 0x134412f43678912))))) (q (q (q (q (w 0x126424481eb06ce 0xd3a1b3c005004a 0x1401283670b7e 0x15040568628869f) (w 0x2b61db843107a6 0x83433181630345 0xfcc27a80370c46 0x33416680ad0c5e)) (q (w 0x1154112828d081a 0xc1415186990cfa 0xa9c00280250602 0xd3c1ad89610aea) (w 0x1401283670c66 0x13040a48138815b 0x6fc31941398b7e 0x942df825f0272))) (q (q (w 0x139c35f84ca8273 0xdd418485bf035a 0x128c05682a50272 0x232a056c005004a) (w 0x78c499413989ce 0x18ac48082a502f6 0x1d6409c8683015a 0x16fc21884a3068e)) (q (w 0xae414d4139800a 0x9120a4c6ab065a 0xc0a0b1c0d90562 0xcc411d823d079e) (w 0x68e01a88a7091a 0x14cc2cd855703dd 0xac4207842b00c6 0x52427a80d9127e)))) (q (q (q (w 0x68c14086ed07e6 0xdc01a88a7091a 0x20f402240638ada 0x2de05b80448293) (w 0x1120d1c6b30089 0x68402241a5834a 0x6b624080448343 0x112106c4870089)) (q (w 0x63c022423d890a 0x30e0618044831f 0x31a062c0c50089 0x6c02240c78322) (w 0x45608a80448037 0x1120c8c61f0089 0x119402242819086 0xa60148044859b))) (q (q (w 0x112196c70d0089 0x251c02242098412 0x47608e80448663 0x1121a7c81b0089) (w 0x1cc02243678d02 0xda639a804480e7 0x112071c0e30089 0x27c022436b911e)) (q (w 0xdde44a8044813f 0x1121c3c3c50089 0x1b4022407180e2 0x2ee05d804480db) (w 0x112028c0510089 0x1e402240c18182 0x7600e804480f3 0x53a022c16701f1))))))) (q (q (q (q (q (q (w 0x7f207cc4e9035a 0x23d439e805d06e2 0x83c1d083a708aa 0x170407c8625022e) (w 0xd1c27484bb07ce 0x3e423e814e81f3 0x3e61a384e90b82 0x242c12e827f0499)) (q (w 0x18da0a7c48d07d2 0x18f4034801d0502 0x189407c84a500a2 0x1afc1c28134803b) (w 0x7cc30a817300ce 0x170417d81d503ee 0x4d641c815e80a3 0x7630180510039))) (q (q (w 0xd8a028c4ff029d 0x123426486710522 0x1a41c3833082bf 0x742e0818d0c7a) (w 0x1fe42d4425d863a 0x176427582430072 0xb94420427f803a 0x65425585570b4e)) (q (w 0x18f40a784151216 0x14cc143855d04fe 0x75c12e851d05a6 0x176430181d503b2) (w 0x1294195848d003a 0xcac0af862501f2 0x3e425283750646 0x17042b2414f8c4a)))) (q (q (q (w 0x1b4a0afc63d09d6 0x12340a784b102ca 0x59630180f9094a 0x6ce0c180610365) (w 0x1a5c16b80350125 0x123425881b305d6 0xa1c2ae8242806b 0x65c17581c70367)) (q (w 0x1a5c03080f484bb 0x75c0b2803504ba 0x1234258812d0c06 0x57c1f7801d0bb2) (w 0x1294312814f0da6 0x18409a403581f2 0x4b424686cd0396 0x14f402d40618ce2))) (q (q (w 0xfbc01a818b00c2 0x12c4369815f0226 0x3e4252848d029e 0x742ec86250c06) (w 0xbec0348208803b 0x7425e86030b82 0x7444484bc806b 0xeba01ac03503aa)) (q (w 0x90c23080cd066e 0x81c05183e7087a 0x1d4c15e837b01ee 0x59c01c8737008a) (w 0x90a022c0e90862 0x24a02dc0f7123a 0x1eac49b406183ae 0x242c21c892f0372))))) (q (q (q (q (w 0x24fc34a869d0dda 0x9c31f4093891a 0xd41838637059e 0x9e30185a700ba) (w 0x1664066c21d0c29 0x28c01385ad0c7e 0x60c2d3805d0332 0x9e3018035060e)) (q (w 0x17040138077003d 0x1332013c035060e 0x3d6274874f1162 0x6440d0831d106d) (w 0xc1c00f40f987d2 0x19f414a8304803f 0x2284144412d898a 0x18ac0568624826b))) (q (q (w 0x57e437869c829f 0x73407981270dd9 0x2944ad40f3814a 0x596278892c824f) (w 0x154a0b3c37b0c79 0x161c0eb80d90a66 0x18fc3208351091a 0x17042b2804b09c2)) (q (w 0x120c0b382e30306 0xe2c0ea81650c6e 0x64613683f882cb 0x18d212ec7fd06fd) (w 0x9b61718327006a 0x9fe0d080c50c29 0x5942d4428180ee 0x1764018803d05f6)))) (q (q (q (w 0x3430188a500f6 0x3418c8634801b 0x3630a821d0502 0xf60a3814b0d99) (w 0x14541c888e50771 0x14c41f7828d0a5e 0x9d4070414b87e2 0x15440a5831704da)) (q (w 0x3540c1803d0a62 0xfa41f88637087a 0xafc0db86410ea6 0x1a8431a85a90db2) (w 0x138c0ac817902e6 0x37431e81f703e6 0x17040df863f03d6 0x5b40f940d58c82))) (q (q (w 0x35632081eb01aa 0x52c289841f0121 0xe4430581cb0a62 0xe0c1be843f0c76) (w 0x5643cd82b9007a 0x1764136818306a2 0xb8c01a863501aa 0x4442a281de82cb)) (q (w 0x7ac0b281f2837f 0xf421e41658c82 0x154418b426d82ba 0x1abc0db85310296) (w 0x10c42e081670b52 0x10fc21e86250906 0x60c1a8826d02b2 0x3418386350572)))))) (q (q (q (q (q (w 0x59431285e100d6 0x3542ec86410c6e 0x5644178634801b 0xfa40fb81f309c6) (w 0x3632081eb001a 0x52e0f584e103ed 0x18f400682170c7d 0x3632081eb0296)) (q (w 0x18fc1c380f90c6d 0x18f40f581f709be 0x3403485c102fe 0x9fa006c0d50c82) (w 0x2ac0c840d580d2 0x52e08687b51262 0x17040b2c6bd0f5d 0x16a40ac84088323))) (q (q (w 0x64431c88bf0f5e 0x180c0f580dd0bb2 0xb8417b40dd8c7a 0x6de1ad874a8323) (w 0x1044117870f05fd 0x13ac188421786b2 0xbcc24181e484eb 0xdb41e541e585ea)) (q (w 0xc446f427f858a 0x1ac18c82070e6e 0x168445884eb0bc6 0x24a13fc34104fe) (w 0xf741f48847081a 0x117423084830bba 0x178c0f282f50bbe 0x6420f2c5d9054a)))) (q (q (q (w 0x137417981e5065e 0x1ac0b7827504fe 0xb427e41e5860e 0x7dc17681f2805b) (w 0x19c40ea81a3031e 0x16d40b784c106b6 0x7942ed8025054a 0xd2c03a41a3841a)) (q (w 0x5be260816e80eb 0x75421884ed03ed 0xa942ed86ff0ce2 0xc840be82758bce) (w 0x228401282bb0e2e 0x179c246823705aa 0xa940f285db0dfe 0xa0c0ad82e682fb))) (q (q (w 0x6f4285415b80d6 0xc54336887f0962 0x56c15582d90642 0xb5445081a300ea) (w 0x7942ed848d046e 0x179c0128275054a 0x16840f285db0dfe 0x132203ac16f02fa)) (q (w 0x1d42ec415b807a 0x10e1a6804280eb 0xbea0b7c899087d 0x4f4484417d83aa) (w 0x9dc02b413d8f56 0xc741984057892e 0x3fe07f82e88347 0xd203ac07509b5))))) (q (q (q (q (w 0x167a0dec2e3000a 0x7220f2c4e9067e 0x131433641c9837a 0x1e0422b8455097a) (w 0x72403a83c9032a 0xd40a7822b06da 0x7960f284e9037a 0x87e003821f01a1)) (q (w 0x46e08d81390069 0xc1c25c849b01e9 0x1d207ac4e908fe 0x3d40a781c90f7e) (w 0x7940de83350236 0x3d40fd837681eb 0x46e16d874681eb 0x11209cc1d902b5))) (q (q (w 0x11607483db08ba 0x53e2ad856304e5 0xa1c20c836102a9 0x56e0ee87fc82ab) (w 0x91411f800f0059 0x6f636c80e0805b 0x2220e4c9310a61 0x3d4301405780ae)) (q (w 0x100415c816e83b3 0x18d406e84df0b82 0x11fc3d683e703b2 0x1eb413e84df0266) (w 0x374218847f0d0a 0x35c463891e8267 0x1154244853f0f52 0xc7415982eb085e)))) (q (q (q (w 0x45c052847d0d0a 0xf342d3869703d6 0x189421884df0946 0x4ce30180dd0266) (w 0x14fc244817d085d 0x10c426f82b30f7e 0x1740c4860301ba 0x137c06e84310266)) (q (w 0x5be00686028267 0x1dc03d80790c29 0x354196863680f3 0x6bc06b86c082fb) (w 0x102c0ea83570d3a 0x28c03781f30ebe 0x684301818102ee 0x18f41fa836b022a))) (q (q (w 0x18dc2e081130da6 0x1d403b820d01aa 0x5bc0be8625059a 0xb3406a81a280ef) (w 0x1de03b817d0c4a 0xcc4051831d05d1 0x1a403983690c4a 0x35431b85c101c6)) (q (w 0x1e203bc0770c7e 0x1dc31a801d060e 0x6b40d2401d82de 0x1e604585c680ef) (w 0x1b206ac1c1038d 0x24a42bf406d818a 0x7416382e30042 0x1b0c0f981d50182))))))))) (q (q (q (q (q (q (q (q (w 0x9403881a10136 0x68400e80c9058e 0x2ec0bd86c28043 0x2de0d0809b016e) (w 0x1b0c0c781770995 0x8411e80c3034a 0x8605b81a10136 0x834012811505d9)) (q (w 0x1b0c03d81f70612 0x304036801b03c6 0x26c05b801d0042 0x11cc0d2401b8342) (w 0x1cc07c402188be 0xcb431740738136 0x5fc29580730c92 0xdac0d0809b0412))) (q (q (w 0x69411e807700e2 0x26c0bf4073803a 0x23404240778342 0x1b4265408589ae) (w 0x136405b808500db 0x684010836703d6 0x4c40a8402180ee 0x2dc0f581f3052e)) (q (w 0x1cc0c781a10136 0x18a2010c02100ee 0x1c4002862f01f2 0x2ec00e809b069e) (w 0xc1c0a4401d8342 0x1c4036801c80e3 0x6a00ec0210036 0x26c00e818d0042)))) (q (q (q (w 0x7a00dc0690342 0x41403a401d80d6 0x2a406586f0803f 0xbc4120402185b6) (w 0x14c401b801702c6 0x8434b806f0ade 0xb6c16c853b0396 0x60c1a8878708a2)) (q (w 0x116c247852e8043 0x1cc42ab82270562 0x5c06b8241048a 0x712034c0370fc6) (w 0x123c253852f0562 0x24bc132406d891a 0x116c2ab83e90df2 0xc0c3a3828b00da))) (q (q (w 0x164c03484f50aea 0x1ed429685310a66 0x1e1c34b806f0d8a 0x2002034c18306a2) (w 0x3ac22d848d0722 0x14cc46a80990b26 0x2a40c180950a5a 0xc344b4406d8156)) (q (w 0x169c258858307de 0x72c2488931025e 0x3da038c1830f0e 0x9b4067815d0476) (w 0xd44115807100da 0x2ac05480210306 0x24c40cb861680e3 0x111432683e70dda))))) (q (q (q (q (w 0x894115864510d2 0x1ce05586430146 0x2ac32184830606 0xa6422540778c4e) (w 0x21a421182350d7a 0xe02042c3d309c2 0x592046c64d03ba 0xfd42cd409b8b86)) (q (w 0x36422d8557016f 0x89c14f835f05fa 0x26c326808d091a 0x14cc2c988c50c8a) (w 0xd44218806f0f6a 0x214326408d8306 0x191407686cd00c2 0x1cc2a5878103e2))) (q (q (w 0x115416d848309de 0x2a405580770c86 0x143138787011a 0x1fba030c1830b86) (w 0x3fc2ce40738372 0x257c107859505ca 0x1e32042c07500ef 0x941b9408d87de)) (q (w 0xf4c03c40bb8c06 0xc1c275838e8183 0x30e265827104ee 0x46422085b900f1) (w 0x8840ff809d040a 0x88406084cb0186 0x31606181ff0996 0x3060ff80c10995)))) (q (q (q (w 0xe3421d82690141 0x30403c8307071e 0x132c27581ff013a 0xb1c0618221018a) (w 0xf5c1a2409d8c2a 0x11c00540a180f2 0xb8c25a82210716 0x28403a809d0afe)) (q (w 0x7fc11182070996 0x87c13b88748017 0x2c26585cd07fe 0x125c02b40c183fe) (w 0x128c19382ef00ba 0x15fc10386130182 0x1640164057813a 0xaa40c9824b0a12))) (q (q (w 0x1b4c37683290642 0x55c24683a507ce 0x22c03c809f0106 0x81c09d84cb0732) (w 0x2742bf80570fbe 0xc6a016c1ff0016 0x91411f82d50aaa 0xc8415486ab0ab6)) (q (w 0xf9c36989310652 0x1d4246812b074a 0x28404f808302ae 0x132c016808b00f2) (w 0xe643ef82070276 0x15fc00581ff00ae 0xffc02a402d813a 0x15c265802d0b9a)))))) (q (q (q (q (q (w 0x132a005c00b03fe 0xf9c24e402d8142 0x14640148349017a 0x139c00580d10ace) (w 0xb403a85bf0996 0x28404240298ae6 0x2c06885670036 0x15cc01484cb09ce)) (q (w 0x15cc265804b0053 0x954127825b0686 0x11f418540298052 0x1560a0813c805b) (w 0x25202bc22f02a9 0xfbc20340798152 0x216124849e8107 0x1d2045c1d10385))) (q (q (w 0x5b403a409582e6 0x27e0bc8074813b 0x1d2050c17b00e9 0xf5c03a40bd87aa) (w 0x10602080748183 0x1d201fc03f00e9 0x40403a40bf817e 0x1d608380748187)) (q (w 0x31a062c0e901cd 0x1409a40c781d2 0x32e218837a8193 0x7f2022c4310089) (w 0x49c37640d18142 0x4dc06340d9839a 0x342063c3b10756 0x39e26580e389c2)))) (q (q (q (w 0x235401e83590bed 0x94c4908351089e 0x8ac3c080d7032a 0x1d7a01ec18301be) (w 0x39c2bb80a102d2 0x15fa06bc4cb0052 0x2c06b80e78632 0x3a63fe829e81af)) (q (w 0x61c00b81a90add 0x18642ce819f08b2 0x94a07cc2e30156 0x15f42bd803d06b6) (w 0x2c24180c707a6 0xa406b84cb040a 0x31e00580e70c2a 0x15ea005c00b0631))) (q (q (w 0x312073c0d70f7e 0x1af41e881f902a6 0x15dc21284e10912 0x93c10082050996) (w 0x102c36040c584b6 0x244207fc62107ea 0x3fc28584ab0376 0x3fe16a88a1010a)) (q (w 0x1224211864f0f05 0x3fc2bb80c509c2 0x1ed40e680e70afa 0x4ec005857f01f2) (w 0x2ac30a84cb0052 0x6c06b80c70ace 0x2c1b286128017 0xa624183b28017))))) (q (q (q (q (w 0x262062c0f504bd 0xb44110845b0732 0x1e84296827b0046 0x16f2063c1cb0112) (w 0x11d401440d7807e 0x39e00a80b28053 0xbca07cc3e90115 0x1bd207fc34b0436)) (q (w 0x40605e8397017e 0x41611581610e21 0x192c30281078a3a 0x7a08ac01b04be) (w 0x1dd443d401f817e 0x12344b081d70396 0x8422d40bf8306 0x229c05f85330aae))) (q (q (w 0x45403080f10c92 0x181409c81830a3a 0x18612f864b091a 0xe6403081010afd) (w 0x6c31381150c8a 0x84c1d34061800a 0x190c001828f0162 0x148c298811500c2)) (q (w 0x147424681390a5a 0x2fe12f864b0c0a 0x1ecc3e688ef0b05 0x12b405f83cd0156) (w 0x190c28e848d0272 0x181412f864b00c2 0xfa4477829e817f 0x14cc2c9848d07ea)))) (q (q (q (w 0x7cc04e811e81e3 0x15fc0ea80810092 0x1e1c03580870112 0xb4c31380bf05f6) (w 0x170c07884ad063a 0x60c28e80610c86 0x192c08a848d0272 0xc12024c60504be)) (q (w 0x192c02483610aba 0x75c17d404984be 0x6c302804900c3 0x6c37886048093) (w 0x27c0f940878286 0x20640a386ce817f 0xbec30240f182ba 0x1a5a043c01b010e))) (q (q (w 0x15fa00bc019002e 0x24c40df4115807e 0x7a08cc3e9034e 0x15fc08c8643017a) (w 0x97c325809b0c92 0x21c0d8801b0c9a 0x45400d80490306 0x1a200fc01b0582)) (q (w 0x72c03c41158042 0x192a03cc6970b4e 0x49e002825f022a 0x1e1c09380a90add) (w 0x192a093c0050306 0x1a4002825f00e2 0x15d416d83030516 0x97c3258005024e))))))) (q (q (q (q (q (q (w 0xb6c31d806c80d3 0x1e407581cb0aea 0x1bc403486970b4e 0x21c0c1801f06a2) (w 0x97c32583b70036 0x124326809b0c92 0x1a60e58442803f 0x21e181828b0601)) (q (w 0x12b200fc01f0c09 0x5ac04dc3ef03d2 0xa4426a80b50422 0x80c16c840d06a6) (w 0x7543a38711060a 0x193412f864b0362 0x8ac00d81830092 0x7e302801f0c8a))) (q (q (w 0x79c34a83c30899 0x12341c987230992 0xfdc05783a28093 0x8ac1ef8456815f) (w 0xb601686a6816b 0x1802093c79f1241 0x25408f40f581ea 0x13540fc84a1085a)) (q (w 0x24005412b89a6 0x1e003800a8013 0xe2416183330011 0x3ee18380fb064a) (w 0xc94114836d0011 0x2a07dc30701f6 0x7c31a403f807e 0x496092862c825f)))) (q (q (q (w 0x56404a809d0379 0x27408e413183e6 0x4760f581f3012a 0x4d600b86a30c45) (w 0x1304002800d06e5 0xc425a807a826f 0x8ac31382b90486 0xc4071862e8063)) (q (w 0xc2409b862b0c4a 0x73412c403190e6 0x4ee2d3869700d2 0x1ea09ec3130949) (w 0x1c08e407b807e 0xce1168032823b 0x506291800309e9 0x51e1f289171041))) (q (q (w 0x4a405981cf1005 0x1a5c2d380690a3e 0x2ce2ba8583051e 0x51c05983790261) (w 0x7ac09a82b90282 0x12241db82b90542 0x4dc00380310c02 0xcec08c813a8253)) (q (w 0x148c00182fb00ca 0x4a431241198a0a 0x18bc31383130c62 0x4aa094c0e3026e) (w 0x138c244836f03d6 0x4740948031000e 0x4a60928798823b 0x4ae0e584910c15))))) (q (q (q (q (w 0x1bc2072c0e50de1 0x12ac02d86c501da 0xae43cd843f081a 0xfa4142824c8263) (w 0x4dc300414981e2 0xe441aa850882a3 0xe5c09881b506fa 0x200c21f862907de)) (q (w 0xae413680210306 0x15bc03c41318c56 0x1b120a9c1830f0e 0x1dd446a812901d6) (w 0x18ac244813102a6 0xae409a803d04da 0x189c0a8813d0982 0x47409b862f0c4a))) (q (q (w 0xd4201ec8730036 0x2d431241318306 0xf4270862b0c02 0x59205ac137023a) (w 0xf601e80b5000e 0x24c205ac90704dd 0x34208ec10d0fe2 0xe542d340d189ce)) (q (w 0x1cc48f41378d2e 0x66c1cd819c80e7 0x154410c83a4827b 0x18642c280a90fe2) (w 0x24c40e5814b0f6a 0xca4246810d030a 0xb24004410d8642 0x6410c414b858a)))) (q (q (q (w 0xd2c19c80088033 0x72c0e6852c82a3 0x47e003811e82ab 0x1b620abc00703c5) (w 0x1c0254161800e 0x40e00381028097 0x23a0b2c00704ad 0x1c00e408f800e)) (q (w 0x760ab81f6800f 0x7202dc40d00b5 0x3da00ec1fd012a 0x23202ac0d300aa) (w 0x2361ab87fd0ed6 0x10f418b84110d8d 0x49448f40d3887e 0x8c0fa827882af))) (q (q (w 0x592011c0890202 0x2263d7842702a2 0xb2a0a8c19105e9 0x1ac03d41658296) (w 0xc84485852e82d3 0x44c1f485310652 0x1d2a089c48d0396 0xd74263408d811a)) (q (w 0x13b400e416d882a 0x574470818a82df 0x1ed41f4801882bb 0x1554298824d0466) (w 0xd5c1ad83270a9e 0x20841c187ff0ffa 0x6624682b907ca 0x5120b9c53f0cb9)))))) (q (q (q (q (q (w 0x10fa0bbc06904a2 0x51444383ef039e 0xcc0598379122e 0x4d408c85110122) (w 0x1b12059c2b90306 0x21c181812100e2 0xae414d81830042 0x21e19083ac80e3)) (q (w 0x143c0e283ef0a51 0x74a0bcc50d0ac2 0x15340bc8247044e 0x1f840e441798a1e) (w 0xbe42a787c10106 0x4c2ad852f01a6 0x76431f40138486 0x34e07a86308107))) (q (q (w 0x60c09d800100f9 0x62d381550a46 0x149c08584c50361 0x60c06481390002) (w 0x84036407d891a 0x229c098869700d2 0x15b428440218b0e 0x1b141f7865305b6)) (q (w 0x1b624681830dda 0x1b207ac1970229 0x229c01080f50c3a 0x57447781da8043) (w 0x1234383806302c6 0x1b606e864080c7 0x57a06ec1330c81 0x1f6414f841d06ae)))) (q (q (q (w 0x12207ac48d07ca 0x2ec307410b85ba 0x157410580e88177 0xaec246839d048a) (w 0xd841ad816a81d3 0xac15382fb009a 0x2c429680850282 0x1a5c03485a70002)) (q (w 0x98a000c48d0272 0x91437883bf055e 0x5c008802b8482 0x116c085828e8023) (w 0x4ec1c98813012e 0x1a5c03485310022 0x4624689050306 0x3e00b800f0055))) (q (q (w 0xeec1de815b0d29 0x123446a805908b6 0x3c032402b8306 0x44429885070056) (w 0x3e0088061120a 0x1b2a008c393015d 0x842015c48d063e 0x13611581830406)) (q (w 0x3d4048803901d1 0x13e4298850f0b16 0x16605587b50b0e 0x122a04bc10d0289) (w 0x142c27c80a70a1e 0xd6c450809706fe 0x14c2053c00505aa 0x2be00282d5012e))))) (q (q (q (q (w 0x47401c80550d55 0x12202ac1dd029e 0x2bc02a80ab0f6a 0x214c02b81dd0a5e) (w 0x53a024c22b000a 0x4406c802b0072 0x214c02b81dd0092 0x169a008c22b000a)) (q (w 0x5c2024c6c501ce 0x116a02ac6ab07da 0x15424984c705be 0x15e041863480ab) (w 0x10da041c0d30c4d 0x12f2057c3eb100e 0x9406940b1807a 0x34e12f8057000a))) (q (q (w 0xc3a06cc03d0c65 0x14e02980e78652 0x1c1c30e80f10225 0xf9c01440e9891a) (w 0x1ed4498831d0146 0x114c3834029828a 0x145c02440f586a2 0x12610a807309e6)) (q (w 0xd2039c4eb01f5 0x7a003c12f000e 0xdcc30680fb80e6 0x3ec003410b800e) (w 0x17401f88de81f7 0x3ec333851d0002 0x42c003801f004a 0x3ee05088ea8003)))) (q (q (q (w 0x7c00280010c5e 0xc1c0b44001800e 0x436003801f0217 0x1f40cb826b00c9) (w 0x13cc29085030006 0x24c0e5841709f2 0xfa41b9851d0dda 0x408686290106)) (q (w 0x362000c007000a 0x400f80050216 0x4040054001800e 0x4b417d40658002) (w 0x20c07d862f0192 0x19401e863306e6 0x7c0028001017a 0x42c11c4001800e))) (q (q (w 0x6003801f0002 0x10404f82c10185 0xad42ac81ee800f 0xcec46c85210212) (w 0x163446a87750006 0x5042b78359122e 0x1c2d880330b06 0x6640cd80a30246)) (q (w 0x409a82b90306 0xc09281208007 0x19ac07186670572 0x34012818305c6) (w 0x51a001c3b70002 0x415c80b30232 0x141429182b6800f 0x66400a802e803f)))))))) (q (q (q (q (q (q (w 0x512017c1830336 0xbc48b81df0652 0x150c17d86f10286 0x6640cd8015003e) (w 0x1a00ac0010306 0x482003c001026a 0xce0e6801f8306 0xedc171800d002a)) (q (w 0x38c30840038006 0x2041f180e0802b 0x47c0b084890c1a 0x27404a84ed0b5e) (w 0x7cc0fb80bf02b2 0xedc000837503c2 0x94001806b002a 0x13b2001c0030c06))) (q (q (w 0x7540f981f70142 0xd6c26083750ce2 0x2843b480fc802b 0xdd400e84ed0182) (w 0xc01280010982 0x1fac001401d876e 0x5bc05083b70002 0xc01284c106ea)) (q (w 0x7430783b70002 0xb0403a401d804a 0x5bc05080c1007e 0x13041db800106ea) (w 0x18fa001c4a30006 0xfe001801d01a2 0x18fc1a680230c29 0xfc0358003003a)))) (q (q (q (w 0x2c4001c01d0c06 0x128c00a8000803b 0x1ec03386148047 0xdd41848023007f) (w 0x7400183b70002 0x1294056803e803b 0x41ba8309003a 0xc1b98003076e)) (q (w 0x1c071865a8007 0x1e001865d0cbe 0x7606f811b0a75 0x1c0c1804d0242) (w 0x72011c2e3004a 0x23dc092401f803e 0x7cc0fb809f0fa2 0x19ac0f5801f003a))) (q (q (w 0x9417180070046 0x26a003c00d021a 0x85c37380130406 0x38c30680870572) (w 0x3600186090456 0x18440068873025d 0x1c05d800705c6 0x340038602801b)) (q (w 0x1c00a810c800f 0xd6c25f400d804a 0x4bc06b85728027 0xc00681730026) (w 0x3a006c025000e 0x18e4003851d05c6 0x1852007c003001a 0x34007863501ae))))) (q (q (q (q (w 0x152007c00d0c06 0x4dc1c980af104a 0x8540c180db0092 0x85449c803b081e) (w 0x60c06d840f0572 0x7c068863c803f 0x18e400382e300ae 0x34007863f0006)) (q (w 0x312003c00f0176 0x12940b980bb0026 0x3e2518014801b 0x3c000810706e5) (w 0x1c01884b7001a 0xc2401f40018006 0x60038001006a 0x161c30d853d02ad))) (q (q (w 0x139c03b40038002 0x362348000800f 0x3431f804b0c79 0x10c30a400f85c6) (w 0xc08b81670b52 0x3c15c843108fe 0x4171800d0c7e 0x19ac04486668007)) (q (w 0xbea007c06b0006 0x415c826d0252 0x1e6c244805a8027 0x3ac0768173072e) (w 0x1b1400e86f10caa 0x3c15c80130c36 0x19ac31f82e30002 0x372007c0bb0006)))) (q (q (q (w 0x4001800f004a 0x9842d840038176 0xc641a082070e72 0x4bc03986670002) (w 0x21540b2400f81a6 0x7ac35c8229067a 0x4e271869100e6 0x912001c003001d)) (q (w 0x1b4c1fc81ed04ce 0x972007c1b301ce 0x3c01c809107ca 0x13cc29985130b02) (w 0x3e00080970a62 0x144c04680910031 0x16200ac5310a66 0x161c098800f0f7e))) (q (q (w 0x11400a400f8002 0x3a40b682b90c6e 0x161c2468061001e 0x3e000813105c6) (w 0xbec0df80cd0051 0x56000806b0262 0x5431b81210c35 0x3c03682b904da)) (q (w 0x3e00081310306 0xa8c182855d02e9 0xca408e401586b6 0xa8c0df8359028a) (w 0x4c401982fb005e 0x14a00ec0150002 0xe404883e5055a 0x13bc09f850d01ee)))))) (q (q (q (q (q (w 0x235436680a909fa 0x1e1c00e80cf00de 0x186a00ec0010306 0x5400e80010066) (w 0x403882e3001e 0x3e171800f002a 0xc641a087bf018d 0x1234039863d004e)) (q (w 0xc1c09881830b0e 0x4035800f025e 0x3fc077814c803b 0x1b427180f90c6e) (w 0x4035801d0c82 0x76007812f060e 0x6cc122829d0f61 0xb6400b803712a6))) (q (q (w 0x7bc22d807902a6 0x18429685330132 0x41424685870306 0x2d200bc0010262) (w 0x1ed404283f50526 0x5c055861b0116 0x4c40c182e3020a 0x161c007812f060e)) (q (w 0x8200fc01d0002 0x409882e3020a 0x7600e800f003e 0xc1c03980130cd1) (w 0xc00e800f025e 0xc6410e800a803f 0x7418380130cae 0xc1c000801f01f2)))) (q (q (q (w 0x2e001800f025e 0x3cc43f832100fd 0x400880a70056 0xd6c11b82d5091a) (w 0x12340058603025e 0x2c30680730006 0x18340358088801f 0x3e005800f0c22)) (q (w 0x5b411b82310031 0x123416a835b036e 0x46000808701ea 0x143c0bc82170a51) (w 0x20ac41083290122 0x4e04382b90002 0x24027808f03e5 0xd4c05c806b008e))) (q (q (w 0x4430881e10026 0x181c24180cb0b4a 0x180c00182e30002 0x26005812f001e) (w 0x52422a866f0d55 0x43c1d1820b0952 0x3c439888910f6a 0x24055861d07d2)) (q (w 0x3d40058603025e 0x260008003001e 0xc7410d81ab02a1 0x1a40a2817700ba) (w 0x52a008c483060e 0x184427186b90452 0x32c2d2801100c6 0xc1c07c86070906))))) (q (q (q (w 0x2c301800f0012 0xe00082e30006 0x40c016812702e5 0x26252800109ce) (w 0x18f40048007022d 0x12941b980010c4a 0x1400640078006 0xdcc01e84bd000e)) (q (w 0x392003c003025e 0xc9c095897708c6 0x4bc00381310c4a 0x26000800306e6) (w 0x2400280150c65 0xdcc01e812f000e 0x34c25240078006 0x26001800706ea))) (q (q (w 0x1e0018035000d 0xdcc0038005002d 0xc004803d097a 0xa7c01b81b28017) (w 0x1424680010b06 0x23bc10580b6801f 0x1ed427c858b001e 0x2c05587bf079a)) (w 0x2409880070f0e 0xf400084bd0b0e 0x1e00183730306 0x2600182fb06e5)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,434216),(1,1744949),(2,712789),(3,917557),(4,507957),(6,38387970002191754514063413),(10,4686035998007800291381),(13,52),(16,21104030014091275970213767162513236009),(26,15101231190),(30,2089172),(40,4686036006804833083445),(70,123325376035417760293773409),(98,16979329079),(100,4686036006805437079607),(106,2576175533993429198325948898271276),(114,17531453764975203341975556),(149,563003285439995957),(151,1835104),(152,562980193548214313),(158,4575076286196907098132),(171,4575301481022420893742),(441,1736758),(594,16913170556),(606,17047388286),(664,222105241501740),(665,224854020571180),(683,224307217989731),(707,571987392802971689),(866,32989040255012),(873,69827377856604),(1056,549493036112338997),(1211,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506950 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (w 0x17c36280a501c9 0x240eb813d02ae 0x4bc00381830572 0x19042c3862512ee) (w 0xc0008373007a 0xfbc06a88408013 0x14cc369808d0aae 0xc9c09580510a62)) (q (w 0x161c0048131091a 0xf400086250c82 0xc097800706e6 0x18cc00a800c8013) (w 0xf40978009000a 0xd4004c00306e6 0x314252400b8006 0x103c010400d86ea))) (w 0x2c002800d0192 0x1c0048375097a 0x4001803d06e6 0x36))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h14 h15 h28 h33 h36 h44 h52 h53 h58 h59 h60 h64 h75 h76 h78 h79 h92 h94 h96 h100 h188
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
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u73 := (R u79 (R u76 (R u75 Z539 75) 76) 79)
  have u67 := (R u79 (R u76 (R u75 Z543 75) 76) 79)
  have u91 := (R u79 (R u76 (R u75 Z544 75) 76) 79)
  have u107 := (R u79 (R u76 (R u75 Z545 75) 76) 79)
  have u12 := (R u76 Z565 76)
  have u80 := (R u79 (R u78 (R u76 Z804 76) 78) 79)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2506950 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u101 (R u65 Z1698 65) 101),Z2792,(R Z4054 u91 91)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 Z1941 101),(R u121 Z2979 121),(R u79 (R u78 Z647 78) 79)⟩,⟨(R Z1036 u92 92),(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),Z3352,(R Z1036 u92 92)⟩,⟨Z1235,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3810,Z1235⟩⟩,⟨⟨(R u65 Z67 65),(R Z1761 u100 100),(R Z2832 u53 53),Z4100⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1995 101),(R u121 Z3144 121),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1076,Z2332,Z3500,Z1076⟩,⟨(R (R Z1335 u92 92) u94 94),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3900,(R (R Z1335 u92 92) u94 94)⟩⟩,⟨⟨(R u76 Z184 76),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2888,(R Z4132 u107 107)⟩,⟨Z926,Z2035,Z3211,Z926⟩,⟨(R u21 Z1133 21),(R u78 Z2368 78),Z3608,(R u21 Z1133 21)⟩,⟨(R u21 Z1461 21),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3998 u107 107),(R u21 Z1461 21)⟩⟩,⟨⟨Z479,Z1905,(R u121 Z2932 121),Z4155⟩,⟨Z959,(R u121 Z2096 121),(R u96 Z3299 96),Z959⟩,⟨Z1194,Z2399,Z3670,Z1194⟩,⟨(R (R Z1578 u15 15) u32 32),(R u101 (R u85 Z2742 85) 101),Z4029,(R (R Z1578 u15 15) u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u36 Z1723 36),Z2802,(R Z4058 u91 91)⟩,⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R u37 Z1961 37),(R u121 Z3036 121),(R (R (R u78 Z723 78) u80 80) u94 94)⟩,⟨(R Z1041 u92 92),(R (R (R Z2270 u100 100) u107 107) u124 124),Z3420,(R Z1041 u92 92)⟩,⟨(R u57 Z1248 57),(R Z2484 u80 80),Z3818,(R u57 Z1248 57)⟩⟩,⟨⟨(R u65 Z71 65),(R u36 Z1771 36),Z2841,Z4116⟩,⟨Z897,Z2011,Z3168,Z897⟩,⟨(R u21 Z1081 21),Z2343,Z3517,(R u21 Z1081 21)⟩,⟨(R Z1339 u94 94),Z2586,(R Z3908 u107 107),(R Z1339 u94 94)⟩⟩,⟨⟨(R u78 Z290 78),(R u37 Z1879 37),Z2907,Z4137⟩,⟨Z932,Z2052,(R (R (R Z3233 u59 59) u64 64) u191 191),Z932⟩,⟨(R u21 Z1143 21),Z2372,Z3613,(R u21 Z1143 21)⟩,⟨(R Z1496 u94 94),Z2641,Z4008,(R Z1496 u94 94)⟩⟩,⟨⟨(R u78 (R u76 Z497 76) 78),(R u37 Z1910 37),(R u121 Z2936 121),Z4164⟩,⟨Z989,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u96 Z3306 96),Z989⟩,⟨(R Z1203 u32 32),(R u79 Z2412 79),Z3742,(R Z1203 u32 32)⟩,⟨(R u96 Z1588 96),Z2764,(R Z4034 u91 91),(R u96 Z1588 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u36 Z1727 36),Z2812,(R Z4064 u91 91)⟩,⟨(R (R (R (R Z798 u12 12) u14 14) u15 15) u32 32),(R u37 Z1972 37),(R u57 Z3112 57),(R (R (R (R Z798 u12 12) u14 14) u15 15) u32 32)⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u37 Z2287 37),Z3471,(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩,⟨Z1288,Z2488,Z3824,Z1288⟩⟩,⟨⟨Z141,Z1785,Z2859,Z4122⟩,⟨Z903,(R u36 Z2023 36),(R (R (R Z3181 u58 58) u64 64) u190 190),Z903⟩,⟨(R u85 Z1103 85),(R Z2354 u14 14),Z3524,(R u85 Z1103 85)⟩,⟨(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),Z2591,Z3916,(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u79 Z346 79),(R u101 Z1891 101),(R u57 Z2924 57),Z4143⟩,⟨Z942,Z2064,Z3259,Z942⟩,⟨(R u85 Z1159 85),Z2376,Z3639,(R u85 Z1159 85)⟩,⟨(R (R Z1523 u14 14) u32 32),Z2646,Z4017,(R (R Z1523 u14 14) u32 32)⟩⟩,⟨⟨(R u76 Z501 76),(R u101 Z1932 101),(R u121 Z2940 121),(R u76 Z501 76)⟩,⟨Z1001,Z2164,Z3318,Z1001⟩,⟨(R u96 Z1217 96),(R u79 Z2424 79),Z3752,(R u96 Z1217 96)⟩,⟨(R u96 Z1641 96),Z2768,Z4041,(R u96 Z1641 96)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1737 u33 33),Z2823,Z4088⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1985 101),(R u121 Z3132 121),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1068 85),(R u101 Z2311 101),Z3489,(R u85 Z1068 85)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2541,Z3868,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u36 Z160 36),(R u36 Z1822 36),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4126 u107 107)⟩,⟨Z922,(R u36 Z2028 36),(R Z3207 u94 94),Z922⟩,⟨(R u85 Z1112 85),(R u78 Z2362 78),Z3559,(R u85 Z1112 85)⟩,⟨(R u21 Z1449 21),Z2606,(R Z3985 u91 91),(R u21 Z1449 21)⟩⟩,⟨⟨(R u1 Z415 1),(R u101 Z1896 101),(R u57 Z2928 57),Z4149⟩,⟨Z946,(R u57 Z2076 57),Z3263,Z946⟩,⟨Z1182,Z2387,Z3663,Z1182⟩,⟨Z1571,Z2686,(R Z4024 u107 107),Z1571⟩⟩,⟨⟨(R u76 (R u75 Z600 75) 76),(R u101 Z1937 101),(R u121 Z2944 121),(R u76 (R u75 Z600 75) 76)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2168,Z3323,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R u96 Z1225 96),Z2439,Z3767,(R u96 Z1225 96)⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),(R Z2776 u53 53),Z4046,(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u101 (R u65 Z1703 65) 101),Z2794,(R (R Z4055 u91 91) u107 107)⟩,⟨(R u79 (R u78 Z648 78) 79),Z1958,(R u121 Z2980 121),(R u79 (R u78 Z648 78) 79)⟩,⟨(R Z1037 u92 92),(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),Z3412,(R Z1037 u92 92)⟩,⟨(R u57 Z1239 57),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3813,(R u57 Z1239 57)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1762 u100 100),Z2837,Z4102⟩,⟨Z883,(R u101 Z1998 101),Z3158,Z883⟩,⟨(R u21 Z1077 21),Z2335,Z3501,(R u21 Z1077 21)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3901,(R (R Z1336 u92 92) u94 94)⟩⟩,⟨⟨(R u78 Z284 78),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2889,Z4133⟩,⟨Z927,Z2045,Z3227,Z927⟩,⟨(R u21 Z1140 21),Z2369,Z3609,(R u21 Z1140 21)⟩,⟨(R u21 Z1462 21),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4000,(R u21 Z1462 21)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R u37 Z1906 37),(R u121 Z2933 121),Z4159⟩,⟨Z962,Z2117,(R u96 Z3300 96),Z962⟩,⟨Z1195,(R Z2404 u15 15),Z3689,Z1195⟩,⟨(R u96 (R u79 Z1582 79) 96),(R u101 (R u85 Z2745 85) 101),Z4030,(R u96 (R u79 Z1582 79) 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R u36 Z1724 36),Z2803,(R Z4060 u91 91)⟩,⟨(R u79 (R u75 Z762 75) 79),(R u37 Z1969 37),Z3105,(R u79 (R u75 Z762 75) 79)⟩,⟨(R u21 Z1044 21),Z2276,Z3449,(R u21 Z1044 21)⟩,⟨(R u57 Z1251 57),(R Z2485 u80 80),Z3820,(R u57 Z1251 57)⟩⟩,⟨⟨(R u1 Z91 1),(R u36 Z1773 36),Z2849,Z4117⟩,⟨Z898,(R u36 Z2016 36),Z3178,Z898⟩,⟨(R u21 Z1083 21),Z2346,Z3519,(R u21 Z1083 21)⟩,⟨(R (R Z1340 u92 92) u94 94),Z2588,Z3909,(R (R Z1340 u92 92) u94 94)⟩⟩,⟨⟨(R Z296 u69 69),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2910,Z4139⟩,⟨Z934,(R Z2060 u100 100),(R (R (R Z3234 u59 59) u64 64) u191 191),Z934⟩,⟨(R u21 Z1144 21),(R u78 Z2373 78),Z3632,(R u21 Z1144 21)⟩,⟨Z1507,Z2642,Z4010,Z1507⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(R u37 Z1911 37),(R u121 Z2937 121),Z4167⟩,⟨Z990,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u96 Z3310 96),Z990⟩,⟨(R Z1206 u32 32),Z2416,Z3745,(R Z1206 u32 32)⟩,⟨(R u96 (R u79 Z1589 79) 96),Z2765,Z4037,(R u96 (R u79 Z1589 79) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u36 Z1728 36),Z2813,Z4082⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1973 37),(R u57 Z3117 57),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1061 85),(R u37 Z2290 37),Z3473,(R u85 Z1061 85)⟩,⟨Z1294,(R u57 Z2490 57),Z3825,Z1294⟩⟩,⟨⟨(R u36 Z148 36),(R Z1791 u33 33),Z2869,Z4123⟩,⟨Z906,(R u36 Z2024 36),(R (R (R Z3184 u58 58) u64 64) u190 190),Z906⟩,⟨(R u85 Z1106 85),Z2356,Z3525,(R u85 Z1106 85)⟩,⟨(R (R (R (R Z1365 u11 11) u28 28) u59 59) u155 155),Z2592,Z3917,(R (R (R (R Z1365 u11 11) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u101 Z1892 101),(R u57 Z2925 57),Z4144⟩,⟨Z943,(R u57 Z2067 57),Z3260,Z943⟩,⟨(R u85 Z1166 85),Z2382,Z3641,(R u85 Z1166 85)⟩,⟨(R (R Z1524 u14 14) u32 32),Z2674,(R Z4018 u91 91),(R (R Z1524 u14 14) u32 32)⟩⟩,⟨⟨(R u78 Z502 78),(R u101 Z1933 101),(R u121 Z2941 121),(R u78 Z502 78)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2165,Z3319,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u96 Z1219 96),(R u79 Z2428 79),Z3756,(R u96 Z1219 96)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),Z2769,Z4042,(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1755,Z2824,Z4090⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1986 101),(R u121 Z3137 121),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1069 85),Z2325,Z3491,(R u85 Z1069 85)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2547,Z3871,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z162 u12 12),(R u36 Z1825 36),(R (R Z2882 u52 52) u184 184),(R Z4128 u107 107)⟩,⟨Z923,(R u36 Z2029 36),(R Z3208 u94 94),Z923⟩,⟨Z1129,(R u78 Z2365 78),Z3598,Z1129⟩,⟨(R u21 Z1452 21),Z2607,(R Z3986 u91 91),(R u21 Z1452 21)⟩⟩,⟨⟨(R (R Z429 u11 11) u137 137),(R u101 Z1898 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4150⟩,⟨Z954,(R u57 Z2080 57),Z3292,Z954⟩,⟨Z1188,Z2388,Z3665,Z1188⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z2698 u100 100) u124 124),Z4025,(R (R Z1574 u15 15) u32 32)⟩⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u92 92),(R u101 Z1938 101),(R u121 Z2945 121),(R (R (R u76 Z617 76) u80 80) u92 92)⟩,⟨Z1016,Z2169,Z3325,Z1016⟩,⟨(R u96 Z1226 96),Z2444,Z3769,(R u96 Z1226 96)⟩,⟨(R u96 (R (R Z1657 u80 80) u92 92) 96),(R Z2777 u53 53),Z4048,(R u96 (R (R Z1657 u80 80) u92 92) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u101 (R u65 Z1704 65) 101),Z2796,(R Z4056 u91 91)⟩,⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R u37 Z1959 37),(R u121 Z2981 121),(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨(R Z1039 u92 92),(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),Z3415,(R Z1039 u92 92)⟩,⟨(R u57 Z1242 57),Z2473,Z3816,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z69 65),Z1765,Z2838,(R Z4114 u107 107)⟩,⟨Z894,(R u101 Z2000 101),Z3166,Z894⟩,⟨(R u21 Z1078 21),Z2340,Z3505,(R u21 Z1078 21)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z3902 u91 91),(R (R Z1337 u92 92) u94 94)⟩⟩,⟨⟨(R u78 Z287 78),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2892,Z4134⟩,⟨Z929,Z2046,Z3231,Z929⟩,⟨(R u21 Z1141 21),(R u78 Z2370 78),Z3610,(R u21 Z1141 21)⟩,⟨(R Z1470 u157 157),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4002,(R Z1470 u157 157)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R u37 Z1907 37),(R u121 Z2934 121),Z4161⟩,⟨Z969,Z2124,Z3304,Z969⟩,⟨Z1198,(R Z2406 u15 15),Z3690,Z1198⟩,⟨(R u96 Z1583 96),(R u101 (R u85 Z2746 85) 101),Z4032,(R u96 Z1583 96)⟩⟩⟩,⟨⟨⟨Z35,(R u36 Z1725 36),Z2806,(R Z4061 u91 91)⟩,⟨(R u79 (R u75 Z763 75) 79),(R u37 Z1970 37),(R u57 Z3106 57),(R u79 (R u75 Z763 75) 79)⟩,⟨(R u21 Z1046 21),(R u37 Z2278 37),Z3469,(R u21 Z1046 21)⟩,⟨Z1256,(R Z2486 u80 80),Z3821,Z1256⟩⟩,⟨⟨(R u1 Z92 1),(R u36 Z1774 36),Z2850,Z4119⟩,⟨Z899,Z2019,(R (R (R Z3179 u58 58) u64 64) u190 190),Z899⟩,⟨(R u21 Z1085 21),(R Z2351 u14 14),Z3521,(R u21 Z1085 21)⟩,⟨Z1352,Z2589,Z3913,Z1352⟩⟩,⟨⟨(R u79 Z334 79),(R u101 Z1889 101),Z2911,Z4140⟩,⟨Z936,(R Z2062 u100 100),(R (R (R Z3236 u59 59) u64 64) u191 191),Z936⟩,⟨(R Z1154 u151 151),(R u78 Z2374 78),Z3633,(R Z1154 u151 151)⟩,⟨Z1518,Z2643,Z4014,Z1518⟩⟩,⟨⟨(R u76 Z499 76),(R u37 Z1913 37),(R u121 Z2938 121),(R u76 Z499 76)⟩,⟨Z992,(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3311 u124 124),Z992⟩,⟨(R u96 Z1213 96),(R u79 Z2417 79),Z3746,(R u96 Z1213 96)⟩,⟨(R u79 Z1595 79),Z2766,Z4039,(R u79 Z1595 79)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1729,Z2814,(R Z4084 u107 107)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1974 37),(R u57 Z3118 57),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1062 85),(R Z2299 u173 173),Z3475,(R u85 Z1062 85)⟩,⟨Z1296,(R (R Z2511 u33 33) u53 53),Z3854,Z1296⟩⟩,⟨⟨(R u36 Z151 36),(R (R (R Z1813 u67 67) u100 100) u107 107),Z2875,(R Z4124 u107 107)⟩,⟨Z908,Z2025,Z3205,Z908⟩,⟨(R u85 Z1108 85),Z2358,Z3545,(R u85 Z1108 85)⟩,⟨(R (R (R (R Z1366 u11 11) u28 28) u59 59) u155 155),Z2593,Z3982,(R (R (R (R Z1366 u11 11) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z370,(R u101 Z1894 101),(R u57 Z2926 57),Z4146⟩,⟨Z944,(R u57 Z2070 57),Z3261,Z944⟩,⟨(R u85 Z1171 85),Z2383,Z3645,(R u85 Z1171 85)⟩,⟨Z1553,Z2677,Z4021,Z1553⟩⟩,⟨⟨(R u78 Z503 78),(R u101 Z1934 101),(R u121 Z2942 121),(R u78 Z503 78)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2166,Z3321,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u96 Z1222 96),Z2435,Z3757,(R u96 Z1222 96)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z2770,Z4043,(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1758,(R Z2829 u53 53),Z4094⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1987 101),(R u121 Z3138 121),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1073 85),Z2329,Z3493,(R u85 Z1073 85)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2548,Z3872,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u76 Z178 76),(R u36 Z1831 36),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4129 u107 107)⟩,⟨Z924,(R u36 Z2030 36),(R Z3209 u94 94),Z924⟩,⟨(R u21 Z1130 21),Z2366,Z3602,(R u21 Z1130 21)⟩,⟨(R u21 Z1455 21),Z2610,Z3992,(R u21 Z1455 21)⟩⟩,⟨⟨Z459,(R u101 Z1901 101),(R u121 Z2930 121),Z4152⟩,⟨Z955,(R u57 Z2083 57),Z3293,Z955⟩,⟨Z1189,Z2390,Z3666,Z1189⟩,⟨(R (R Z1576 u15 15) u32 32),(R (R Z2699 u100 100) u124 124),Z4026,(R (R Z1576 u15 15) u32 32)⟩⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u101 Z1939 101),(R u121 Z2977 121),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨Z1022,Z2181,Z3327,Z1022⟩,⟨(R u96 Z1228 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3773,(R u96 Z1228 96)⟩,⟨(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R Z2778 u53 53),Z4049,(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1712,Z2797,(R Z4057 u91 91)⟩,⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R u37 Z1960 37),(R u121 Z2982 121),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R Z1040 u92 92),(R u76 Z2262 76),Z3417,(R Z1040 u92 92)⟩,⟨(R u57 Z1245 57),(R Z2483 u80 80),Z3817,(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z70 65),(R u36 Z1770 36),Z2840,Z4115⟩,⟨Z896,Z2009,Z3167,Z896⟩,⟨(R u21 Z1080 21),Z2341,Z3506,(R u21 Z1080 21)⟩,⟨(R Z1338 u92 92),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3905,(R Z1338 u92 92)⟩⟩,⟨⟨(R u78 Z288 78),(R u37 Z1873 37),Z2895,Z4136⟩,⟨Z930,Z2051,(R (R (R Z3232 u59 59) u64 64) u191 191),Z930⟩,⟨(R u21 Z1142 21),(R u78 Z2371 78),Z3612,(R u21 Z1142 21)⟩,⟨(R u85 Z1487 85),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4004,(R u85 Z1487 85)⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(R u37 Z1908 37),(R u121 Z2935 121),Z4163⟩,⟨(R (R Z983 u67 67) u91 91),Z2135,(R u96 Z3305 96),(R (R Z983 u67 67) u91 91)⟩,⟨Z1201,Z2411,Z3703,Z1201⟩,⟨(R u96 (R u79 Z1587 79) 96),Z2753,Z4033,(R u96 (R u79 Z1587 79) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u36 Z1726 36),Z2811,(R Z4063 u91 91)⟩,⟨(R (R u79 Z774 79) u80 80),(R u37 Z1971 37),(R u57 Z3111 57),(R (R u79 Z774 79) u80 80)⟩,⟨(R u21 Z1050 21),(R u37 Z2281 37),Z3470,(R u21 Z1050 21)⟩,⟨(R u121 Z1268 121),(R Z2487 u80 80),Z3823,(R u121 Z1268 121)⟩⟩,⟨⟨(R u1 Z104 1),Z1782,Z2852,Z4120⟩,⟨Z901,(R u36 Z2022 36),(R (R (R Z3180 u58 58) u64 64) u190 190),Z901⟩,⟨(R Z1102 u150 150),(R Z2353 u14 14),Z3522,(R Z1102 u150 150)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2590,Z3914,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u79 Z335 79),(R u101 Z1890 101),(R u57 Z2923 57),Z4141⟩,⟨Z941,(R Z2063 u100 100),Z3258,Z941⟩,⟨(R u85 Z1157 85),(R u78 Z2375 78),Z3635,(R u85 Z1157 85)⟩,⟨(R (R Z1521 u14 14) u32 32),Z2645,Z4016,(R (R Z1521 u14 14) u32 32)⟩⟩,⟨⟨(R u76 Z500 76),(R u37 Z1914 37),(R u121 Z2939 121),(R u76 Z500 76)⟩,⟨Z995,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3317,Z995⟩,⟨(R u96 Z1216 96),(R u79 Z2418 79),Z3749,(R u96 Z1216 96)⟩,⟨(R u79 Z1599 79),Z2767,(R Z4040 u107 107),(R u79 Z1599 79)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1732,Z2815,Z4086⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1983 u167 167),(R Z3129 u53 53),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1064 85),(R u101 Z2304 101),Z3488,(R u85 Z1064 85)⟩,⟨Z1305,(R u121 Z2516 121),Z3866,Z1305⟩⟩,⟨⟨(R u36 Z157 36),(R u36 Z1819 36),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4125 u107 107)⟩,⟨Z920,Z2027,(R Z3206 u94 94),Z920⟩,⟨(R u85 Z1109 85),Z2361,Z3551,(R u85 Z1109 85)⟩,⟨Z1447,Z2594,Z3984,Z1447⟩⟩,⟨⟨(R u1 Z414 1),(R u101 Z1895 101),(R u57 Z2927 57),Z4147⟩,⟨Z945,(R u57 Z2074 57),Z3262,Z945⟩,⟨Z1180,Z2385,Z3661,Z1180⟩,⟨Z1566,Z2680,Z4023,Z1566⟩⟩,⟨⟨(R u78 Z504 78),(R u101 Z1936 101),(R u121 Z2943 121),(R u78 Z504 78)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2167,Z3322,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u96 Z1223 96),Z2437,Z3765,(R u96 Z1223 96)⟩,⟨(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),Z2771,Z4045,(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1760 u100 100),(R Z2830 u53 53),Z4096⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1988 101),(R u121 Z3143 121),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2330,Z3495,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2560,Z3899,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u76 Z181 76),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4131 u107 107)⟩,⟨Z925,Z2031,(R Z3210 u94 94),Z925⟩,⟨(R u21 Z1131 21),Z2367,Z3604,(R u21 Z1131 21)⟩,⟨(R u21 Z1456 21),Z2613,Z3996,(R u21 Z1456 21)⟩⟩,⟨⟨Z469,(R u101 (R Z1904 u69 69) 101),(R u121 Z2931 121),Z4153⟩,⟨Z956,(R Z2086 u33 33),(R u96 Z3294 96),Z956⟩,⟨Z1192,Z2394,Z3668,Z1192⟩,⟨(R (R Z1577 u15 15) u32 32),(R u101 (R u85 Z2736 85) 101),Z4027,(R (R Z1577 u15 15) u32 32)⟩⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u101 Z1940 101),(R u121 Z2978 121),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨Z1028,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3328,Z1028⟩,⟨Z1231,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3774,Z1231⟩,⟨(R u101 (R u65 Z1692 65) 101),Z2790,(R Z4052 u91 91),(R u101 (R u65 Z1692 65) 101)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
