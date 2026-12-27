import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2695527 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 57349) (lf 57349)) (lf 1302559) (lf 1614019) (lf 1053968771877191842)) (node (node (lf 79790579942186610048679940) (lf 92369177608216) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 56628540137479) (lf 647245) (lf 62129722662957)) (node (node (lf 14161191059) (lf 15033172003) (lf 14161191059) (lf 14161191059)) (lf 1433647) (lf 123709085573321) (lf 17249034429)) (node (node (lf 118209782161559) (lf 15436636262) (lf 118209782161559) (lf 118209782161559)) (lf 1396149973036613654) (lf 53332555816989) (lf 3408169))) (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (lf 8191075032088930599054) (lf 117111478853765) (lf 1071984270166999206)) (node (node (lf 110512261177481) (lf 10940022812) (lf 110512261177481) (lf 110512261177481)) (lf 8486322024707295297670) (lf 6241755205) (lf 132507191861423)) (node (node (lf 83417800140907063963435012) (lf 11274838056) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040583343) (lf 8855446076609906966728) (lf 17249018081)) (node (node (lf 1261021641035644936) (lf 123159530176596) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12819325083) (lf 15101304989) (lf 3359031))) (node (node (node (lf 7231862348606289805445) (lf 3219847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1008894837821505688) (lf 127007486189767) (lf 62129454227529)) (node (node (lf 87420906365063) (lf 10940039198) (lf 87420906365063) (lf 87420906365063)) (lf 1044928033423917192) (lf 6376005711) (lf 132507057856689)) (node (node (lf 117110136348821) (lf 116560312827956) (lf 117110136348821) (lf 117110136348821)) (lf 91882494582086001678942224) (lf 120960574963908) (lf 3547567)) (node (node (lf 10404369013426366930962) (lf 15033262176) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12685058205) (lf 6376087583) (lf 3178821))) (node (node (node (lf 13355901063) (lf 100065222246416) (lf 13355901063) (lf 13355901063)) (lf 88255274414894044026257412) (lf 57729796874249) (lf 136905372803241)) (node (node (lf 114908697043081) (lf 11274616867) (lf 114908697043081) (lf 114908697043081)) (lf 1053944579064430754) (lf 16040845519) (lf 991317)) (node (node (lf 47832446984211) (lf 126456051843126) (lf 47832446984211) (lf 47832446984211)) (lf 33538661720085) (lf 118211594469526) (lf 3375385)) (node (node (lf 10478164998020038606868) (lf 16644923512) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 105015911309471) (lf 1843297) (lf 3359055)))) (node (node (node (node (lf 286739) (lf 3490145) (lf 286739) (lf 286739)) (lf 88521357615255) (lf 1613893) (lf 1892455)) (node (node (lf 110510650499207) (lf 13087473688) (lf 110510650499207) (lf 110510650499207)) (lf 100617059377319) (lf 1794253) (lf 16175177901)) (node (node (lf 7748434236364146507923) (lf 15435874339) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3154436111) (lf 123709085573265) (lf 140754267504860)) (node (node (lf 100615985488007) (lf 16643981379) (lf 100615985488007) (lf 100615985488007)) (lf 100617260679318) (lf 53332555702301) (lf 3522857))) (node (node (node (lf 2483200005) (lf 3457393) (lf 2483200005) (lf 2483200005)) (lf 8191210140077751713934) (lf 1630279) (lf 1908841)) (node (node (lf 1155085) (lf 10469531676) (lf 1155085) (lf 1155085)) (lf 10920688686960707141640) (lf 14027432133) (lf 1974385)) (node (node (lf 117108257235091) (lf 117659019165736) (lf 117108257235091) (lf 117108257235091)) (lf 3288719401) (lf 8855446076609772716176) (lf 3162371)) (node (node (lf 720660063086346376) (lf 15772319828) (lf 720660063086346376) (lf 720660063086346376)) (lf 4094124085) (lf 14832738461) (lf 3506487))) (node (node (node (lf 2617368583) (lf 3408255) (lf 2617368583) (lf 2617368583)) (lf 319523) (lf 127007083520135) (lf 57731139051561)) (node (node (lf 113810124972175) (lf 10603749406) (lf 113810124972175) (lf 113810124972175)) (lf 385059) (lf 7449731143) (lf 8892402629997261095088)) (node (node (lf 1237015) (lf 126455917625396) (lf 1237015) (lf 1237015)) (lf 132503030833321) (lf 120960574849172) (lf 3178765)) (node (node (lf 120407060603027) (lf 15435874404) (lf 120407060603027) (lf 120407060603027)) (lf 4228341791) (lf 123710025195735) (lf 3375433))) (node (node (node (lf 13745036271623) (lf 116557896908816) (lf 13745036271623) (lf 13745036271623)) (lf 99517413499013) (lf 12101532530700077023240) (lf 1117024664621465768)) (node (node (lf 7674566190327676371080) (lf 12214255651) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7315267629) (lf 53331750412361) (lf 696373)) (node (node (lf 47832446984199) (lf 136351656640566) (lf 47832446984199) (lf 47832446984199)) (lf 103915996881045) (lf 6241869851) (lf 3490073)) (node (lf 103914386186381) (lf 105015844126878) (lf 1585320401457348688) (lf 3359063)))) (node (node (node (node (lf 1335429) (lf 3359079) (lf 1335429) (lf 1335429)) (lf 122606352326807) (lf 55531042054213) (lf 1612349146718330918)) (node (node (lf 84122371432581) (lf 123155503644696) (lf 84122371432581) (lf 84122371432581)) (lf 127005875314855) (lf 1925327) (lf 62129856897103)) (node (node (lf 46730922074131) (lf 1335403) (lf 46730922074131) (lf 46730922074131)) (lf 11879702695) (lf 114912724066449) (lf 140753327849660)) (node (node (lf 6715326495144419672198) (lf 123158724870216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4094124059) (lf 14832853205) (lf 3260715))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (lf 88521357598865) (lf 47833655336967) (lf 57731273498665)) (node (node (lf 86321394720901) (lf 117658213859356) (lf 86321394720901) (lf 86321394720901)) (lf 10920940892388331913224) (lf 14832738501) (lf 13577312605488510992464)) (node (node (lf 86321931657349) (lf 11275165736) (lf 86321931657349) (lf 86321931657349)) (lf 3288703017) (lf 14698602707) (lf 3252619)) (node (node (lf 87971199107208) (lf 14362116182) (lf 87971199107208) (lf 87971199107208)) (lf 4094009373) (lf 6510338139) (lf 3350935))) (node (node (node (lf 9597689991) (lf 3539327) (lf 9597689991) (lf 9597689991)) (lf 1859747) (lf 127008023044231) (lf 66527500509225)) (node (node (lf 927828394321764486) (lf 117658348077086) (lf 927828394321764486) (lf 927828394321764486)) (lf 1417379) (lf 100949364644900102929432590) (lf 2056419)) (node (node (lf 17044108140551) (lf 136351522422836) (lf 17044108140551) (lf 17044108140551)) (lf 1080961228892078224) (lf 188022797295638) (lf 3326223)) (node (node (lf 981886983952621714) (lf 16643981412) (lf 981886983952621714) (lf 981886983952621714)) (lf 516151) (lf 123710025097375) (lf 3539273))) (node (node (node (lf 13745036271621) (lf 126453501706256) (lf 13745036271621) (lf 13745036271621)) (lf 810742502000967812) (lf 110514274869385) (lf 893035)) (node (node (lf 7674638256168252833928) (lf 1335363) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685025453) (lf 62127843418185) (lf 17181909224)) (node (node (lf 87421443301523) (lf 14228676692) (lf 87421443301523) (lf 87421443301523)) (lf 846776247694688404) (lf 16846135515) (lf 3359007)) (node (lf 121506840682637) (lf 175926021685296) (lf 123710025212065) (lf 3539287)))) (node (node (node (node (lf 1597575) (lf 3539303) (lf 1597575) (lf 1597575)) (lf 105014031999119) (lf 97926090784102505085681668) (lf 128108608643271)) (node (node (lf 110511187370117) (lf 15771828248) (lf 110511187370117) (lf 110511187370117)) (lf 127005875298439) (lf 1679437) (lf 7449927759)) (node (node (lf 29138736029701) (lf 16643981347) (lf 29138736029701) (lf 29138736029701)) (lf 12819226791) (lf 132506252353737) (lf 25636356158)) (node (node (lf 1253401) (lf 15772221512) (lf 1253401) (lf 1253401)) (lf 12685107379) (lf 15101305045) (lf 3211569))) (node (node (node (lf 13221601413) (lf 3473785) (lf 13221601413) (lf 13221601413)) (lf 123705863938201) (lf 98530627489893313900199942) (lf 66527500755017)) (node (node (lf 918828892453707908) (lf 10469859356) (lf 918828892453707908) (lf 918828892453707908)) (lf 128104447385737) (lf 15906480269) (lf 132507192107185)) (node (node (lf 117108257235077) (lf 100067638165556) (lf 117108257235077) (lf 117108257235077)) (lf 3288670225) (lf 1744981) (lf 3350935)) (node (node (lf 32437673631771) (lf 131955757547606) (lf 32437673631771) (lf 32437673631771)) (lf 12685107381) (lf 6510338127) (lf 3473729))) (node (node (node (lf 10134610055) (lf 9663963152) (lf 10134610055) (lf 10134610055)) (lf 29139809902597) (lf 1646665) (lf 136904835915977)) (node (node (lf 10035389090457605750796) (lf 10604077086) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1532079) (lf 14027448463) (lf 1859763)) (node (node (lf 47830433718279) (lf 116560447045686) (lf 47830433718279) (lf 47830433718279)) (lf 12550856883) (lf 118211661586583) (lf 3277077)) (node (node (lf 51131384569883) (lf 136354877866086) (lf 51131384569883) (lf 51131384569883)) (lf 4228341815) (lf 1008928926708973726) (lf 3260747))) (node (node (node (lf 22541666230281) (lf 85772107743256) (lf 22541666230281) (lf 22541666230281)) (lf 30239321546759) (lf 8560226109437932765320) (lf 1925347)) (node (node (lf 1812127763) (lf 14227767331) (lf 1812127763) (lf 1812127763)) (lf 11611185293) (lf 53331750363153) (lf 2056411)) (node (node (lf 100615985504407) (lf 15033983072) (lf 100615985504407) (lf 100615985504407)) (lf 1396149973036613654) (lf 14698569883) (lf 3227943)) (node (lf 121508719730829) (lf 21475328048) (lf 1153045214564941984) (lf 3277149))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 155653) (lf 155653)) (lf 10551960982613777399830) (lf 1630403) (lf 7315693637)) (node (node (lf 79791760533807327459983364) (lf 98966247473176) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 88858040197222780681601030) (lf 12175328519692063703106) (lf 62129722466349)) (node (node (lf 10403111059) (lf 15033720928) (lf 10403111059) (lf 10403111059)) (lf 3288719399) (lf 132505178595529) (lf 17248919741)) (node (node (lf 100615985488019) (lf 1925187) (lf 100615985488019) (lf 100615985488019)) (lf 105015642742935) (lf 51133398294557) (lf 3424553))) (node (node (node (lf 1409359877) (lf 3342703) (lf 1409359877) (lf 1409359877)) (lf 8191210140627843104918) (lf 117111747289221) (lf 1044962122311188646)) (node (node (lf 110512261243017) (lf 92369446043676) (lf 110512261243017) (lf 110512261243017)) (lf 1384489) (lf 7315497029) (lf 131407143362735)) (node (node (lf 83418980840616371454885892) (lf 13087604776) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 16040452239) (lf 8855378520966094717072) (lf 17248952545)) (node (node (lf 153933305790472) (lf 14227898452) (lf 153933305790472) (lf 153933305790472)) (lf 16845889723) (lf 14832804045) (lf 3408183))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (lf 1008894837821505680) (lf 113812943986823) (lf 62129454227497)) (node (node (lf 96216999387271) (lf 92369580261406) (lf 96216999387271) (lf 96216999387271)) (lf 1044931881915957384) (lf 7449747535) (lf 141303419347121)) (node (node (lf 117110136283269) (lf 117659824472116) (lf 117110136283269) (lf 117110136283269)) (lf 97318524493969) (lf 120960574963860) (lf 3383707)) (node (node (lf 87421711769747) (lf 15772418144) (lf 87421711769747) (lf 87421711769747)) (lf 12684992669) (lf 6376054863) (lf 3227975))) (node (node (node (lf 13356032135) (lf 9664225296) (lf 13356032135) (lf 13356032135)) (lf 99517413531813) (lf 12101532530700077023300) (lf 132506789159081)) (node (node (lf 114910844559501) (lf 11275624488) (lf 114910844559501) (lf 114910844559501)) (lf 1417261) (lf 14966972559) (lf 991285)) (node (node (lf 30238650327047) (lf 12214689846) (lf 30238650327047) (lf 30238650327047)) (lf 1387141674136010772) (lf 122060220711062) (lf 3408153)) (node (node (lf 88521223397525) (lf 136355548954736) (lf 88521223397525) (lf 88521223397525)) (lf 105015642808479) (lf 53332690051153) (lf 3178833)))) (node (node (node (node (lf 9518817198302440767492) (lf 3514795) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 105014166282395) (lf 46734412161093) (lf 61029942616135)) (node (node (lf 92919001325703) (lf 109961363914776) (lf 92919001325703) (lf 92919001325703)) (lf 96218610196615) (lf 1925325) (lf 1080994218401956012)) (node (node (lf 1220629) (lf 15436374118) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 132505178595473) (lf 140754267504828)) (node (node (lf 118208171532423) (lf 16644595832) (lf 118208171532423) (lf 118208171532423)) (lf 104465886920854) (lf 12839352759550854397980) (lf 3162411))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (lf 88521357631641) (lf 47834058006599) (lf 62129454243941)) (node (node (lf 42333143965709) (lf 13087506460) (lf 42333143965709) (lf 42333143965709)) (lf 10920940892388331929636) (lf 14832771277) (lf 62129856946257)) (node (node (lf 99516339626131) (lf 123156577386536) (lf 99516339626131) (lf 99516339626131)) (lf 62125695688745) (lf 14430150867) (lf 3187075)) (node (node (lf 720660063086346376) (lf 131955623329876) (lf 720660063086346376) (lf 720660063086346376)) (lf 4094124061) (lf 8265136760400524181660) (lf 3522871))) (node (node (node (lf 2617434119) (lf 3441023) (lf 2617434119) (lf 2617434119)) (lf 1351843) (lf 127008023109831) (lf 66528037642313)) (node (node (lf 96217938911367) (lf 13087522846) (lf 96217938911367) (lf 96217938911367)) (lf 483363) (lf 5302181903) (lf 9445818464107209818288)) (node (node (lf 17044108140563) (lf 12080472116) (lf 17044108140563) (lf 17044108140563)) (lf 132503030800529) (lf 1761367) (lf 3293453)) (node (node (lf 102815008776339) (lf 876644) (lf 102815008776339) (lf 102815008776339)) (lf 516155) (lf 123710025195679) (lf 3424585))) (node (node (node (lf 22541666164743) (lf 117657408552976) (lf 22541666164743) (lf 22541666164743)) (lf 810742502202319010) (lf 12101532530700077006856) (lf 1080992019110232232)) (node (node (lf 7674638247921714299016) (lf 12215148598) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094009381) (lf 62127843434569) (lf 2039929)) (node (node (lf 84022336846697872777953286) (lf 13422362691) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103366241173668) (lf 6376087579) (lf 3522841)) (node (lf 121506572230797) (lf 105015575691422) (lf 193520556818512) (lf 3424599)))) (node (node (node (node (lf 1597573) (lf 3424615) (lf 1597573) (lf 1597573)) (lf 122608365609119) (lf 46734143692805) (lf 1612345848116068390)) (node (node (lf 92918464454789) (lf 10201366552) (lf 92918464454789) (lf 92918464454789)) (lf 127004935774343) (lf 1794243) (lf 62129856897071)) (node (node (lf 15944596496389) (lf 1925283) (lf 15944596496389) (lf 15944596496389)) (lf 12819243183) (lf 132506252353741) (lf 7449862207)) (node (node (lf 7895918115861830975622) (lf 13422592072) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4228341787) (lf 121510733455517) (lf 3309867))) (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (lf 123705863954585) (lf 56629748359175) (lf 66528037642343)) (node (node (lf 95118293082253) (lf 123155772080156) (lf 95118293082253) (lf 95118293082253)) (lf 128104447402149) (lf 15906480325) (lf 13577312605488510992432)) (node (node (lf 99516339658901) (lf 15771959336) (lf 99516339658901) (lf 99516339658901)) (lf 62125695672361) (lf 14430134419) (lf 3260675)) (node (node (lf 87971199090824) (lf 126458199326806) (lf 87971199090824) (lf 87971199090824)) (lf 33538661785629) (lf 53332690001999) (lf 3375425))) (node (node (node (lf 10134560903) (lf 83572547584016) (lf 10134560903) (lf 10134560903)) (lf 1351717) (lf 7896134315035445444742) (lf 136905372803303)) (node (node (lf 927837190414786694) (lf 123155906297886) (lf 927837190414786694) (lf 927837190414786694)) (lf 1532077) (lf 14027448519) (lf 2056403)) (node (node (lf 30238650343447) (lf 12214362166) (lf 30238650343447) (lf 30238650343447)) (lf 12282405043) (lf 188022327394326) (lf 3457297)) (node (node (lf 1286173) (lf 15435915366) (lf 1286173) (lf 1286173)) (lf 4228243487) (lf 122610245099679) (lf 3162443))) (node (node (node (lf 22541666164741) (lf 9664552976) (lf 22541666164741) (lf 22541666164741)) (lf 1368103) (lf 128106595147913) (lf 909419)) (node (node (lf 1204243) (lf 1597603) (lf 1204243) (lf 1204243)) (lf 11879686285) (lf 44535388905489) (lf 2097401)) (node (node (lf 100615582834835) (lf 14362001475) (lf 100615582834835) (lf 100615582834835)) (lf 103366241058964) (lf 14967070931) (lf 3522847)) (node (lf 121508719763613) (lf 21475344444) (lf 141302345490593) (lf 3359067)))) (node (node (node (node (lf 1335443) (lf 3309933) (lf 1335443) (lf 1335443)) (lf 122606218043535) (lf 97926681115943859833552900) (lf 128108608643239)) (node (node (lf 110512261111941) (lf 131951596797976) (lf 110512261111941) (lf 110512261111941)) (lf 6715398561535624495238) (lf 5436448837) (lf 110620845065368920025317422)) (node (node (lf 46730922074117) (lf 16644333688) (lf 46730922074117) (lf 46730922074117)) (lf 11745419407) (lf 123709085524113) (lf 210014103650366)) (node (node (lf 13745439023113) (lf 131954818023496) (lf 13745439023113) (lf 13745439023113)) (lf 12685107355) (lf 123709890928797) (lf 3391797))) (node (node (node (lf 11074183301) (lf 3506553) (lf 11074183301) (lf 11074183301)) (lf 123705863938193) (lf 98531217785703672605851654) (lf 66527500754985)) (node (node (lf 1171471) (lf 131951865233436) (lf 1171471) (lf 1171471)) (lf 792726454291169416) (lf 8707854109071898083468) (lf 141303419363505)) (node (node (lf 117110136316053) (lf 12080144436) (lf 117110136316053) (lf 117110136316053)) (lf 7583703081) (lf 51132995510293) (lf 3449251)) (node (node (lf 50029859676187) (lf 136353804124246) (lf 50029859676187) (lf 50029859676187)) (lf 12685107357) (lf 53332689936415) (lf 3506497))) (node (node (node (lf 11208351879) (lf 10939924496) (lf 11208351879) (lf 11208351879)) (lf 55528894308389) (lf 57729796874311) (lf 136904835915945)) (node (node (lf 10035389090457605750792) (lf 15771877406) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1925295) (lf 14966972615) (lf 1728691)) (node (node (lf 47832447000599) (lf 117659958689846) (lf 47832447000599) (lf 47832447000599)) (lf 12282388627) (lf 122609976533143) (lf 3211543)) (node (node (lf 33537050976269) (lf 16107044971) (lf 33537050976269) (lf 33537050976269)) (lf 4228341791) (lf 1008928926708908190) (lf 3293515))) (node (node (node (lf 40133852274697) (lf 86871619387416) (lf 40133852274697) (lf 40133852274697)) (lf 56628540153895) (lf 1044945627757707400) (lf 2056427)) (node (node (lf 10134659219) (lf 14228414548) (lf 10134659219) (lf 10134659219)) (lf 15906218149) (lf 62127843385361) (lf 2056379)) (node (node (lf 118208171548823) (lf 819267) (lf 118208171548823) (lf 118208171548823)) (lf 170428463505446) (lf 9224371956933029675162) (lf 3309863)) (node (lf 8117414157133615939732) (lf 1597507) (lf 9445746397716005126304) (lf 3293533))))) (node (node (node (node (node (lf 155655) (lf 3440993) (lf 155655) (lf 155655)) (lf 10551960982613777399822) (lf 1728707) (lf 59930162274341)) (node (node (lf 84122371432583) (lf 100065759117336) (lf 84122371432583) (lf 84122371432583)) (lf 88859811084653856798556166) (lf 1695949) (lf 13429720636300764741676)) (node (node (lf 14161207443) (lf 819235) (lf 14161207443) (lf 14161207443)) (lf 4228259887) (lf 114912858284177) (lf 17248788669)) (node (node (lf 118208171532435) (lf 16107044931) (lf 118208171532435) (lf 118208171532435)) (lf 104465887019174) (lf 53332555767885) (lf 3457321))) (node (node (node (lf 2483101701) (lf 3375473) (lf 2483101701) (lf 2483101701)) (lf 8191210140627843104910) (lf 918844288368394372) (lf 1071984270166769830)) (node (node (lf 7379454313395251101828) (lf 98966515908636) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 26940786663433) (lf 7315628109) (lf 1080995317913796814)) (node (node (lf 86321931657363) (lf 109962437656616) (lf 86321931657363) (lf 86321931657363)) (lf 8781505959783715618958) (lf 8855446076609906966672) (lf 141303956250849)) (node (node (lf 153933305774088) (lf 126458065109076) (lf 153933305774088) (lf 153933305774088)) (lf 9224227824150620029082) (lf 121510330736797) (lf 3424567))) (node (node (node (lf 1543577607) (lf 3359103) (lf 1543577607) (lf 1543577607)) (lf 1335331) (lf 127008023060679) (lf 66527500738633)) (node (node (lf 113809185431687) (lf 98966650126366) (lf 113809185431687) (lf 113809185431687)) (lf 1044931881915941000) (lf 5436465167) (lf 141303419314385)) (node (node (lf 6641530511650192507012) (lf 123157382692916) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132503030849705) (lf 117112082825364) (lf 3293449)) (node (node (lf 102815008792731) (lf 131956428636256) (lf 102815008792731) (lf 102815008792731)) (lf 1564735) (lf 6376054815) (lf 3293511))) (node (node (node (lf 7305658333200028598407) (lf 13087408144) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 95119098552453) (lf 12101424440460528091144) (lf 136904835670185)) (node (node (lf 97317584773257) (lf 12080021539) (lf 97317584773257) (lf 97317584773257)) (lf 3288703013) (lf 8781650092566125265038) (lf 827477)) (node (node (lf 47830836371463) (lf 15772074038) (lf 47830836371463) (lf 47830836371463)) (lf 103915996995749) (lf 999917328870719638) (lf 3424537)) (node (lf 103914654638235) (lf 105015844192430) (lf 1585320401457348688) (lf 3391829)))) (node (node (node (node (lf 1106053) (lf 3539297) (lf 1106053) (lf 1106053)) (lf 88521357582479) (lf 55530505183301) (lf 61029808136231)) (node (node (lf 110511187370119) (lf 116558433779736) (lf 110511187370119) (lf 110511187370119)) (lf 127005338443943) (lf 1695939) (lf 1957999)) (node (node (lf 15944596496403) (lf 876579) (lf 15944596496403) (lf 15944596496403)) (lf 4228243471) (lf 123709085556937) (lf 140754267373756)) (node (node (lf 118209782210711) (lf 116561655005256) (lf 118209782210711) (lf 118209782210711)) (lf 855784546461073558) (lf 123709890978005) (lf 3195179))) (node (node (node (lf 9463472261) (lf 3506545) (lf 9463472261) (lf 9463472261)) (lf 88521357631633) (lf 56630151028807) (lf 66527500755045)) (node (node (lf 9887797121270329483268) (lf 109961632350236) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10920940888539839889416) (lf 15906513101) (lf 62129856716849)) (node (node (lf 117108525670547) (lf 11275108392) (lf 117108525670547) (lf 117108525670547)) (lf 3288719377) (lf 14698586323) (lf 3195139)) (node (node (lf 87971199107220) (lf 136353669906516) (lf 87971199107220) (lf 87971199107220)) (lf 4094074925) (lf 1826911) (lf 3391803))) (node (node (node (lf 4764917767) (lf 3473791) (lf 4764917767) (lf 4764917767)) (lf 1368227) (lf 118211393151111) (lf 66528037642281)) (node (node (lf 113810124955783) (lf 109961766567966) (lf 113810124955783) (lf 113810124955783)) (lf 10994736881380318609442) (lf 7449862223) (lf 9445818464106941382832)) (node (node (lf 30238247673875) (lf 15772057652) (lf 30238247673875) (lf 30238247673875)) (lf 1080961229026328720) (lf 52232641372183) (lf 3211535)) (node (node (lf 837756402579759250) (lf 1925220) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228309039) (lf 123710025162959) (lf 3457353))) (node (node (node (lf 40133852209159) (lf 123154966773776) (lf 40133852209159) (lf 40133852209159)) (lf 774711505958748292) (lf 114912455614661) (lf 1117020816129196200)) (node (node (lf 7674638256168252850316) (lf 548899) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7315365933) (lf 62128917192783) (lf 25233924200)) (node (node (lf 84023517438318590189256710) (lf 13423370312) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103366241173652) (lf 1558297154291458074) (lf 3277083)) (node (lf 88521223348365) (lf 4228358193) (lf 193520556802128) (lf 3473751)))) (node (node (node (node (lf 1204359) (lf 3457383) (lf 1204359) (lf 1204359)) (lf 105014032031895) (lf 55530236715013) (lf 13208364209916567142438)) (node (node (lf 110510650499205) (lf 126454038577176) (lf 110510650499205) (lf 110510650499205)) (lf 127005875364007) (lf 1925339) (lf 7584211023)) (node (node (lf 29139004497941) (lf 16107044899) (lf 29139004497941) (lf 29139004497941)) (lf 11879702671) (lf 123709085556881) (lf 25636487262)) (node (node (lf 7896026205551489900690) (lf 126457259802696) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1414164371881811994) (lf 14832853149) (lf 3326251))) (node (node (node (lf 10000375941) (lf 3424633) (lf 10000375941) (lf 10000375941)) (lf 123705863954577) (lf 56630687948871) (lf 62129454243913)) (node (node (lf 112710479126669) (lf 10469802012) (lf 112710479126669) (lf 112710479126669)) (lf 128104447402121) (lf 13758931085) (lf 13577312605488242360368)) (node (node (lf 117108525703317) (lf 131952670539816) (lf 117108525703317) (lf 117108525703317)) (lf 3288702993) (lf 14698569875) (lf 3293443)) (node (node (lf 1269787) (lf 14362173526) (lf 1269787) (lf 1269787)) (lf 11658617006051033448476) (lf 6510338135) (lf 3408193))) (node (node (node (lf 11208302727) (lf 85771570872336) (lf 11208302727) (lf 11208302727)) (lf 29140078370853) (lf 8486430125394151096454) (lf 132506789404873)) (node (node (lf 44533509398543) (lf 10604019742) (lf 44533509398543) (lf 44533509398543)) (lf 1925293) (lf 14966989007) (lf 2056371)) (node (node (lf 47830836387863) (lf 13087719478) (lf 47830836387863) (lf 47830836387863)) (lf 12550840499) (lf 1540282755446259734) (lf 3522833)) (node (node (lf 33537051025429) (lf 15772467302) (lf 33537051025429) (lf 33537051025429)) (lf 516143) (lf 122609976598687) (lf 3195211))) (node (node (node (lf 40133852209157) (lf 131951059927056) (lf 40133852209157) (lf 40133852209157)) (lf 30239724216359) (lf 1044949476249747652) (lf 1941739)) (node (node (lf 1543675923) (lf 13422362659) (lf 1543675923) (lf 1543675923)) (lf 15906250925) (lf 62128917192781) (lf 2040040)) (node (node (lf 118207768879251) (lf 14362894422) (lf 118207768879251) (lf 118207768879251)) (lf 1499191) (lf 16846151899) (lf 3178789)) (node (lf 103914386137229) (lf 175926021685296) (lf 1153045214564942032) (lf 3391835)))) (node (node (node (node (lf 1597587) (lf 3342701) (lf 1597587) (lf 1597587)) (lf 122608365592727) (lf 117111747322053) (lf 128108608413863)) (node (node (lf 92919001391241) (lf 136349643374616) (lf 92919001391241) (lf 92919001391241)) (lf 8486285992611741450374) (lf 6241787981) (lf 132507192058063)) (node (node (lf 46732801155093) (lf 98967321215016) (lf 46732801155093) (lf 46732801155093)) (lf 16040452263) (lf 132505178546321) (lf 210014103650366)) (node (node (lf 1261021641035644936) (lf 136352864600136) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 16845873339) (lf 15101305037) (lf 3506485))) (node (node (node (lf 13221666949) (lf 3539321) (lf 13221666949) (lf 13221666949)) (lf 123705863905425) (lf 98531217821735768159698950) (lf 57731273269289)) (node (node (lf 9961593105863934074886) (lf 136349911810076) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1044931881915957412) (lf 1695823) (lf 141303419347177)) (node (node (lf 99516339626117) (lf 13087703092) (lf 99516339626117) (lf 99516339626117)) (lf 62125695639569) (lf 5704818709) (lf 3482023)) (node (node (lf 32437539397651) (lf 15033204832) (lf 32437539397651) (lf 32437539397651)) (lf 103915996946589) (lf 6510338079) (lf 3522881))) (node (node (node (lf 13355835527) (lf 92368640737296) (lf 13355835527) (lf 13355835527)) (lf 55528088969221) (lf 44535120453641) (lf 128108608430249)) (node (node (lf 10035389090457605734408) (lf 131951999451166) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1532067) (lf 16040714439) (lf 137454121795762)) (node (node (lf 30238650327059) (lf 123157516910646) (lf 30238650327059) (lf 30238650327059)) (lf 12550824083) (lf 122060220809414) (lf 3277079)) (node (node (lf 51131384569877) (lf 16108052592) (lf 51131384569877) (lf 51131384569877)) (lf 4228309039) (lf 1008928926440472734) (lf 3342667))) (node (node (node (lf 40134926016521) (lf 10200834072) (lf 40134926016521) (lf 40134926016521)) (lf 56627600613383) (lf 1044949476249747592) (lf 1941613)) (node (node (lf 10403094675) (lf 14362001443) (lf 10403094675) (lf 10403094675)) (lf 15906349229) (lf 62128917192721) (lf 16846119099)) (node (node (lf 100615582834823) (lf 1597540) (lf 100615582834823) (lf 100615582834823)) (lf 170428463505430) (lf 1810525) (lf 3326247)) (node (lf 8117414155484147122316) (lf 565315) (lf 1153045214564843680) (lf 3211615))))) (node (node (node (node (node (lf 286727) (lf 3473761) (lf 286727) (lf 286727)) (lf 10551960982613777367054) (lf 1859779) (lf 13134568226422339960868)) (node (node (lf 92918464454791) (lf 10201096216) (lf 92918464454791) (lf 92918464454791)) (lf 88859811120685952352403462) (lf 1679555) (lf 16175177933)) (node (node (lf 14161240211) (lf 1335396) (lf 14161240211) (lf 14161240211)) (lf 7449485359) (lf 132506252353743) (lf 15906611389)) (node (node (lf 118209782145171) (lf 16107724912) (lf 118209782145171) (lf 118209782145171)) (lf 104465887019158) (lf 53332555767837) (lf 3506473))) (node (node (node (lf 1409392645) (lf 3441009) (lf 1409392645) (lf 1409392645)) (lf 8191210140627843072142) (lf 954875284410613892) (lf 1071983720075411622)) (node (node (lf 7379454317793297612932) (lf 100066027552796) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 57727649128487) (lf 100344827939109294114897932) (lf 1080995317913600174)) (node (node (lf 99516071190675) (lf 116559507521576) (lf 99516071190675) (lf 99516071190675)) (lf 1450033) (lf 8855446076609906933904) (lf 141303889133792)) (node (node (lf 88520954929301) (lf 14227955796) (lf 88520954929301) (lf 88520954929301)) (lf 1548349) (lf 14832803997) (lf 3473719))) (node (node (node (lf 4764803079) (lf 3383707) (lf 4764803079) (lf 4764803079)) (lf 303139) (lf 118210990497927) (lf 66527500738601)) (node (node (lf 96217938927759) (lf 100066161770526) (lf 96217938927759) (lf 96217938927759)) (lf 385069) (lf 6375989319) (lf 9445818464107210014928)) (node (node (lf 7822122132367603810436) (lf 12080414772) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 132503030849681) (lf 990909030104334484) (lf 3326217)) (node (node (lf 120407194837147) (lf 136354475212896) (lf 120407194837147) (lf 120407194837147)) (lf 4228341815) (lf 105784551419033653416149022) (lf 3342663))) (node (node (node (lf 1122313) (lf 109960827043856) (lf 1122313) (lf 1122313)) (lf 99517145063557) (lf 12101532526851584983048) (lf 1117024664621465800)) (node (node (lf 6493974569610265067656) (lf 12080930868) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094042157) (lf 1712209) (lf 827445)) (node (node (lf 47832447049751) (lf 131953610063926) (lf 47832447049751) (lf 47832447049751)) (lf 103915996995733) (lf 6376104027) (lf 3473689)) (node (lf 86322065875085) (lf 105015844192414) (lf 193520556818524) (lf 3539285)))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 1204357) (lf 1204357)) (lf 105014166282391) (lf 42336097181701) (lf 1612349146718330950)) (node (node (lf 110512261111943) (lf 117657945423896) (lf 110512261111943) (lf 110512261111943)) (lf 100616656707719) (lf 1794255) (lf 7584211047)) (node (node (lf 29138736029715) (lf 1925155) (lf 29138736029715) (lf 29138736029715)) (lf 7449600047) (lf 132505178579145) (lf 137454792966332)) (node (node (lf 118209782145159) (lf 117661166649416) (lf 118209782145159) (lf 118209782145159)) (lf 4228358203) (lf 15101305051) (lf 3244331))) (node (node (node (lf 10000343173) (lf 3539313) (lf 10000343173) (lf 10000343173)) (lf 123705863954589) (lf 56630687899719) (lf 57731273498697)) (node (node (lf 9887797121271134789636) (lf 116558702215196) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 10920940892388331929608) (lf 14027432077) (lf 62129454063665)) (node (node (lf 117110136283283) (lf 126455112319016) (lf 117110136283283) (lf 117110136283283)) (lf 7583703087) (lf 14295916691) (lf 3227907)) (node (node (lf 84122707067016) (lf 123159664394326) (lf 84122707067016) (lf 84122707067016)) (lf 4094074909) (lf 53332690034775) (lf 3277117))) (node (node (node (lf 4765048839) (lf 3506559) (lf 4765048839) (lf 4765048839)) (lf 1466531) (lf 127007486173319) (lf 62129453998121)) (node (node (lf 113811198828687) (lf 116558836432926) (lf 113811198828687) (lf 113811198828687)) (lf 1433773) (lf 6375989263) (lf 9445818463007429755056)) (node (node (lf 47830433718291) (lf 131953475846196) (lf 47830433718291) (lf 47830433718291)) (lf 1080961229026295952) (lf 188022797295686) (lf 3293455)) (node (node (lf 981886983818403986) (lf 16107044964) (lf 981886983818403986) (lf 981886983818403986)) (lf 4228309023) (lf 123710025162911) (lf 3490121))) (node (node (node (lf 40134925950983) (lf 9664495632) (lf 40134925950983) (lf 40134925950983)) (lf 810740302977712260) (lf 128106595147973) (lf 1117024664621220008)) (node (node (lf 7674638256168252850312) (lf 1597475) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879686309) (lf 53331750395977) (lf 17181909224)) (node (node (lf 84023517546408279781031942) (lf 14227767363) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 99517749035156) (lf 14967087323) (lf 3522845)) (node (lf 103914654638229) (lf 175926021685296) (lf 141302345490653) (lf 3490135)))) (node (node (node (node (lf 1335431) (lf 3506535) (lf 1335431) (lf 1335431)) (lf 105014032031887) (lf 55531042021381) (lf 1612349146650951718)) (node (node (lf 92919001325701) (lf 10201423896) (lf 92919001325701) (lf 92919001325701)) (lf 127005338427527) (lf 1053962173398220994) (lf 7584210991)) (node (node (lf 46731190542357) (lf 16107462768) (lf 46731190542357) (lf 46731190542357)) (lf 16040468655) (lf 132505178579089) (lf 25636487230)) (node (node (lf 7896026205551422750854) (lf 13422649416) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12819341499) (lf 123709890928845) (lf 3178801))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (lf 88521223381137) (lf 56630687883271) (lf 62129454243881)) (node (node (lf 918828892453732493) (lf 126454307012636) (lf 918828892453732493) (lf 918828892453732493)) (lf 128104984289445) (lf 14832738445) (lf 13577312604388730732592)) (node (node (lf 99516071190661) (lf 136350717116456) (lf 99516071190661) (lf 99516071190661)) (lf 7583703085) (lf 8043744303020015894674) (lf 3326211)) (node (node (lf 17044376608787) (lf 15772336214) (lf 17044376608787) (lf 17044376608787)) (lf 103916399665309) (lf 53332690001951) (lf 3440961))) (node (node (node (lf 13355786375) (lf 86871082516496) (lf 13355786375) (lf 13355786375)) (lf 55528357437477) (lf 8486466157489704943750) (lf 132506789404841)) (node (node (lf 10035389073414974177288) (lf 126454441230366) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 1433763) (lf 16040730831) (lf 1859795)) (node (node (lf 30238247673863) (lf 109963377180726) (lf 30238247673863) (lf 30238247673863)) (lf 12148170899) (lf 1540282755446259734) (lf 3178773)) (node (node (lf 51129237069845) (lf 131956831289446) (lf 51129237069845) (lf 51129237069845)) (lf 516127) (lf 1008928926708973774) (lf 3244363))) (node (node (node (lf 40134925950981) (lf 136349106503696) (lf 40134925950981) (lf 40134925950981)) (lf 56628003282983) (lf 936859236700815496) (lf 1958123)) (node (node (lf 1812111379) (lf 13423108168) (lf 1812111379) (lf 1812111379)) (lf 12684992677) (lf 62128917192777) (lf 17181909224)) (node (node (lf 87421443301511) (lf 15033172035) (lf 87421443301511) (lf 87421443301511)) (lf 34638307581975) (lf 14967070875) (lf 3211559)) (node (lf 121506572181645) (lf 21475344432) (lf 1013431976714698912) (lf 3178845)))) (node (node (node (node (lf 873787397950718084) (lf 3244399) (lf 873787397950718084) (lf 873787397950718084)) (lf 7010483411371519295630) (lf 112713432342661) (lf 1071984270166999238)) (node (node (lf 110511187435657) (lf 86871887822876) (lf 110511187435657) (lf 110511187435657)) (lf 8486322021408760414342) (lf 7315529805) (lf 132507192058031)) (node (node (lf 46732801187861) (lf 100066832859176) (lf 46732801187861) (lf 46732801187861)) (lf 12819226767) (lf 132506252353681) (lf 17249018097)) (node (node (lf 153933305790484) (lf 117661971955796) (lf 153933305790484) (lf 153933305790484)) (lf 12819325107) (lf 123709890863261) (lf 3522869))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (lf 725166411895472272) (lf 118211393167559) (lf 66528037642341)) (node (node (lf 9961593105864873598982) (lf 10603487262) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 8560081976655523119240) (lf 5436465223) (lf 132507057856721)) (node (node (lf 117108525670533) (lf 109963242962996) (lf 117108525670533) (lf 117108525670533)) (lf 7583703057) (lf 1531274456545656852) (lf 3514795)) (node (node (lf 50029725442067) (lf 126458870415456) (lf 50029725442067) (lf 50029725442067)) (lf 12685058221) (lf 6376087639) (lf 3547567))) (node (node (node (lf 11208417415) (lf 98965710602256) (lf 11208417415) (lf 11208417415)) (lf 55528894341157) (lf 57729259986953) (lf 136905372803273)) (node (node (lf 97316510998665) (lf 136350046027806) (lf 97316510998665) (lf 97316510998665)) (lf 1925307) (lf 13893165199) (lf 991333)) (node (node (lf 47830836371475) (lf 12214632502) (lf 47830836371475) (lf 47830836371475)) (lf 1482805) (lf 122060220809366) (lf 3326231)) (node (node (lf 10478020865789331144716) (lf 16643981419) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 4228309023) (lf 1004422578034032798) (lf 3490125))) (node (node (node (lf 40134926082057) (lf 10939990040) (lf 40134926082057) (lf 40134926082057)) (lf 56628540203047) (lf 1044949476249731208) (lf 62129722662989)) (node (node (lf 12013707411) (lf 14362632278) (lf 12013707411) (lf 12013707411)) (lf 15906218125) (lf 101553901283135817486237712) (lf 17249034461)) (node (node (lf 118207768879239) (lf 15435874371) (lf 118207768879239) (lf 118207768879239)) (lf 170427993604118) (lf 53332555817045) (lf 3375401)) (node (lf 8117414157133615890572) (lf 581699) (lf 1153045214430625952) (lf 3318163))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x153a4f2c3cf07e5 0x16cc2a749e7885e 0x20dc40249e9886a 0xdca4f6c76513d7) (w 0x27be09e8269077a 0x1c624f8c353070d 0x18427249f387be 0xc5c0e885d1044e)) (q (w 0x203a4fac2d90626 0x1fa42aa480f9086 0x27de0d187610e86 0x211c3f449f98b6e) (w 0x184a4fec7c913f7 0x1cf63f6873d102a 0x211c3d049ff8aaa 0x280e1be87611403))) (q (q (w 0x1cc0054a05833e 0x1b643104a0780d6 0x282e0ad819e9413 0x3aa506c68f0e2d) (w 0x31624b80b9018a 0x15042a1803d0849 0x3f40e64a0f8a5a 0x27ec3b041e383c6)) (q (w 0x68c509c5511423 0x1cec4258718942b 0x1b4c2a14a178fd6 0xdf250dc7091433) (w 0x211c4224a1d82ce 0x5c40bb801e943f 0x285e50b85509443 0x158a511c1670b8a)))) (q (q (q (w 0x672512c5cd087e 0x10842a24a27822e 0x8cc0d84a298286 0x28b609d85429457) (w 0x1ed2517c6650ded 0x21043ea4a319086 0x28d6241874d1467 0x211451bc8471001)) (q (w 0x1fb251dc5eb1473 0x1f9251ec8151056 0x28dc3f447e59086 0x188a51fc54f146f) (w 0x202c4044a418522 0x17ac521c7bb1013 0x1e6a523c3f5148b 0x20242f44a319462))) (q (q (w 0x1582525c84f1493 0x173c2af4a4d888a 0x294620e8540949f 0x1c62529c4470ac5) (w 0x211c3d94a5587a2 0x296631689bc94af 0x1eca0b5c75b02d5 0xfdc1bd8a5b9402)) (q (w 0x297e115821e94bb 0x22ba530c65f0ded 0x1522531c8a50276 0x1e841bd4a65883a) (w 0x29a628c85fe94cf 0x29ae2be867d0e1d 0x29b64c6813b127d 0x2044537c8471049))))) (q (q (q (q (w 0x24e409d895894e3 0x29d633286f494e7 0x29de4a8813b1359 0x29e64a7813b1355) (w 0x1f6a53dc8010bd5 0xb3424187930ffe 0x29fe147838894fb 0x4bc540c35706d9)) (q (w 0x2a16265854e9507 0x1e52543c447003d 0x150a3cac2cd0e72 0x18c1604a898a56) (w 0x2a36147838a9517 0xfda547c3c10e19 0x4d44a04a91878a 0x150a531ca630266))) (q (q (w 0x290c1fb4a938b4e 0x11f254bc5eb152b 0x1d7a54cc47b0952 0xbbc170475f8e72) (w 0x2a76421879a9537 0x262e48d898b003d 0x16a454fc6870e21 0x2a8e22385609543)) (q (w 0x2a9644d863f1125 0xe2a553c3c106d9 0x295c4224aa98512 0xfe2555c3f714af) (w 0x100c5434a319462 0x2ab636d8560950f 0x234a557c5f30e19 0xb02558c2390456)))) (q (q (q (w 0x20d2559c24b049a 0x2ad63db8835906e 0x204255bc5cf0ac5 0x1b6c1c44ab9908e) (w 0x2af637c857a9577 0xb3255fc59d0be9 0x29bc42247938f26 0x197414982c2908b)) (q (w 0x2b062d08a8e94df 0x72629a81c90af5 0x2b0e34483490d9d 0x7a562ca571419) (w 0x5d4465c8c11196 0x2342563c17b02fe 0x2b1c47f89751442 0x93c1c488ea9443))) (q (q (w 0xd4c5534ac9849a 0x112c220898e954f 0x2b3652d83f29597 0x15142588591092d) (w 0x1b9c4c94acf8a86 0xd8a569c93f15a3 0x28c612d833b1462 0x299256ac6e71361)) (q (w 0x27c0d54ad78b4a 0x2b6e19383f895b3 0x1b721bcca5b06f1 0x1d0c5334add8dfe) (w 0x29761e88a5c94cf 0xfca56fc3d106f5 0x2b341bd4ae18f66 0x210c3c04ae387a2)))))) (q (q (q (q (q (w 0x20dc3db4ae58f36 0x15dc2eb4ae78f06 0x89c10f84db15d3 0x1b7437f854295d7) (w 0x2bb637388928dff 0x3ec00f4aef9106 0x15042a1855f007a 0x15c629585710aea)) (q (w 0x1ea439f87ef0a9d 0x2bc61e885b506f6 0x212c579c8370fd5 0x1bd257bc54f15eb) (w 0xf5c1fb4af98c3a 0x1d0c3f4854e95f7 0x2bfe41b87ca95fb 0x2c0e2348b01900a))) (q (q (w 0x20dc3d24b058bd6 0xdec583c84b0f4b 0x20c43974b098e32 0x2c36005878f1617) (w 0x1e0a587c3bf05c1 0xee45874b11906e 0x1f5a589c36d161f 0x2c2e241800b1616)) (q (w 0x153a58ac35306dd 0x1b944494b178b6a 0x71c2ca857a9633 0x2c761e883f69637) (w 0x2c7e1ae86fb0db9 0xeee1dd83c305c1 0x17ac1e1ca390e31 0x2c8e1eb8b218b7a)))) (q (q (q (w 0x89c11083a107c9 0x1cde39c87368743 0xdb41f082f705c1 0x1ce61a989f106de) (w 0x2a02592c80b0fdd 0xf1438c4a818256 0xaaa594c387164f 0xb82595c64304b6)) (q (w 0x4f45534b2d86b2 0x2cc61e88b08965f 0xfca599c6f90db9 0x2cde2f38b359486) (w 0x17b251fca3f0bcd 0x1ea41bf4b3989ee 0xfda3f7c7ef0e7e 0xcec1574b3b8676))) (q (q (w 0x11a43e7873f0f0e 0x27e239fc64f09ee 0x2b6c36649f982aa 0x1f3e40587ce95b7) (w 0x1d043b54b3d8f0e 0x68a59fc1a50ed7 0x13f42f54b418292 0x2d1608b88a49687)) (q (w 0x2d1e398872f0015 0x2cea5a4c64908cd 0x24944ab899b07a2 0x2d2603f8b489697) (w 0x22b25a6c7951045 0xe1a5a7c8a300fe 0x2d461268295165a 0x1e0a5a9c35306d5))))) (q (q (q (q (w 0xd4c4a6478393d6 0x1e263a0878893d7 0xb823d5c7410f55 0x193c2344b55851a) (w 0x2d6603f8b5789ee 0xb323cfc7410f3d 0x2c042f64b0d961a 0x2d7627b846296b7)) (q (w 0x119a3c7c78f0599 0x19244e74b5f80fe 0x1f5e3eb848296c3 0xede1de83b705c1) (w 0xef627b807f1269 0x201c414c82b1051 0x2d96580846296c7 0x13dc20886410bda))) (q (q (w 0x1044320846296cf 0x2dae0e3857a96d3 0x1e6e3cd88430ec5 0x2caa5b6c6e51325) (w 0x1b944e74b6f8676 0x1adc3a0882e96e3 0x1e9456f47418f7a 0xec1b64b738f6e)) (q (w 0x2dde17b836c96eb 0x2de637286e9128d 0x251a5bdc71f0ddd 0x1e8456f4b7d8dca) (w 0x20ac3e64b7f8e86 0x2d125c0c7670f9b 0x2e040d24b45823a 0x13dc27e88669707)))) (q (q (q (w 0x2e1e05881fe970b 0x21725c4c7b707ed 0x2d5a5c5c07f00f6 0x281a5abc07f1706) (w 0xe025c6c7310e5e 0x1f943b14b8f82a6 0x1cac394800a9723 0x1cae1ef8b8e8e53)) (q (w 0x1e123f7c7ef0aa5 0x2e4e3b387859056 0x68a5cac5870bcd 0x1cbc503800b02ae) (w 0x20dc3b2472f8e62 0x67c3b2c7b70e63 0x67a5cbc3f7140f 0x2cea5ccc1490216))) (q (q (w 0x16d451f4b3b87ae 0x2e762c388a69737 0x2d325cfc155118d 0x1c64187869b0796) (w 0x1d40d24b4d8e2a 0x2c5a5d1c1191743 0x17ac40087430fd2 0x1fa6295855e8e87)) (q (w 0x257a5d2c6ad0bd5 0x2ea649c8ba78dce 0x2b3a5d5c83f0ee9 0x2b3e20184530a56) (w 0x93414d83531625 0x1cec4258a549627 0x16d42aa873b8fd6 0x2ebe40085e6975b))))))) (q (q (q (q (q (q (w 0xfe45d8c7650345 0x2ed608c81a49767 0x68a5dbc1c303f5 0x1fc4614bb99702) (w 0x16d44944bbb919a 0x4b40e18108977b 0x42c59f880c977f 0x1b9c4d14bc18bce)) (q (w 0x39c25785209787 0x211c3bf4bc581de 0x291a3d0c7a1178f 0xf7c5114a4787ae) (w 0x2f260e381fa9447 0x27c5e5c2310361 0x2f3e1eb8718979b 0x2f464d487e9136d))) (q (q (w 0x2c5a5e9c4f71355 0x1fae42588370fd6 0x1ff62418a330ff9 0xfd2519c0a30365) (w 0x16d452a4bd5867e 0xde61bc83f697af 0x15225ecc5cf0bed 0x134c2fb4bdb8812)) (q (w 0x281e50383f897bb 0x2f3a5efc52b0a89 0x5e41c34bcf8b8a 0xabc5c981a497c3) (w 0xaba5f1c07f0c9e 0x2f9e3278be580fe 0x2fa600d80170325 0x2fae21785c50aa9)))) (q (q (q (w 0xdaa5f6c0fb028d 0xbd438586d505de 0x2fbe06380ee85eb 0x29f25f8c68f0e29) (w 0x1ad25f9c1b90376 0x20dc4254bf5908a 0x2fe639286f097ef 0xb4c1f44bfb8ca6)) (q (w 0x340c94bfd859e 0xd4c0ca4bff801e 0x9b417b836d06ae 0x6565ff8be904de) (w 0x2d4a137c5cd0ab9 0x1e2a5bac35316ea 0x2eae16682611756 0x2fa629885c90ab9))) (q (q (w 0x2ffe0c385330ac1 0x219a600c1871315 0xdaa601c07f00f2 0xb4e169835504da) (w 0x301603080630711 0x183a603c4dd0d4d 0x119a604c6b314e2 0x196437a4c0b93fa)) (q (w 0x303e41b8826981b 0xa72608c8130d66 0x2aec1c38c138632 0x209435a4c158db6) (w 0x30466088610982f 0x304a60cc0550361 0x15841c48387180a 0xc41b74c138302))))) (q (q (q (q (w 0x27ca60dc1370366 0x212c38e4c1d8b8a 0x204a38ec813106e 0x20ac40a4bf797ee) (w 0x307e28385fc902b 0x2b22610c5cf0bf9 0x17f2609cc130302 0x2042611c5070b9a)) (q (w 0x197c4d54811978e 0x10a43134bc7931a 0x18741c44c258d1a 0x5241c44c278ac2) (w 0xbc0d64c2984e6 0x4cc1b94c2b8362 0x1f2e60787ca985b 0xe12607c0c70649))) (q (q (w 0x27ec4194c2f852a 0x7141d24c318aa2 0x2bd657a8550874b 0x30ce328863b1329) (w 0x30d64d5868f1349 0x30de4dc842f1335 0x307254dc3131535 0x15c3114c1d95ea)) (q (w 0x30ee09d85449873 0x11aa61ec40908d5 0x1b641b74c3f89f6 0x310e2958c3a9883) (w 0x2a622c4ad0bfd 0x9ec4ec47378e6e 0x31262e48562988f 0x312e3268647139d)))) (q (q (q (w 0x2372626c2990711 0xfa2627c96702ce 0xc641c44c51872e 0x1c6a629c35313e2) (w 0x1a3c1fa8a5794ae 0x1bec62982e098ab 0x1ad43e5846898af 0x31423e5c4fb0d1e)) (q (w 0xdba628c9f118a6 0x340cb4b7796ee 0xcec62a4c59801e 0x17141eb8c5498b7) (w 0x317e1e2838a98bb 0x21d2630c68f0d65 0x1ef2631c33b0672 0x21441fa87bd8f7e))) (q (q (w 0x319e01b81fe98cb 0x2f3a634c42f0c25 0x3142635c5c515ea 0xd4c1b68c530e72) (w 0x31be19c887698db 0x11f2638c26d06dd 0x39a639c5190caa 0x1b7263ac05500b6)) (q (w 0x340a34c778202 0x17c1c24c79802a 0x1a3c38e861498f7 0x20dc4094c7d885e) (w 0x20de2cc85429027 0x6b23b9c7bf0ee5 0x11246394c7f82f2 0x320655a83f698e7)))))) (q (q (q (q (q (w 0x92c01b82f904d9 0xa7e126829e85f3 0x115a352c6770d49 0x100c22a44578806) (w 0x1806203860088ab 0x14da229c40308a5 0x10042134537880a 0x10962008424884f)) (q (w 0xa8214dc24d0535 0x93414e42a1849a 0x1a9e33b86a6853b 0x9b2345c6750d15) (w 0x92c138426d8496 0x9ae125826a84e3 0x301a54dc24b1535 0x19c434246778cee))) (q (q (w 0xa0e12482828d0b 0xa12143c249050d 0xff420d42858492 0x10e61ff84388837) (w 0x10ea21ec3ff0879 0xff420c443b87fe 0x1a6e339869a8833 0x29ba130c24704c1)) (q (w 0x18bc6344a6f811e 0x2fae0aa8bea980f 0xb4a17ac3bf05e9 0x124c50742d385ba) (w 0x2a162e18a84941f 0x31f22b8c4930ae1 0xc544fa4c698c6a 0x1ce66298738862b)))) (q (q (q (w 0x304a3e5c6350f95 0x6406249f586ea 0x1cd639a800a818b 0x2a396c72d0015) (w 0x1e2c166400b8e66 0x1e2e3c682cc8e67 0xe52166c7910599 0x1f4c24143958f5a)) (q (w 0x1e463ea84828f1b 0x120a3d6c7d90905 0x1f7424147d38fb6 0x129e3ef84a68907) (w 0x15b2268c7e109a1 0x1fd42b647d58fe6 0x1dc642387708adb 0x1f52268c84709a1))) (q (q (w 0x210c1ca47d5908e 0x15b6421856c872b 0x1da23a9c82b0ea5 0x202c25347699016) (w 0x1dbe3df876e894f 0x1cca3aac7bf0ea9 0x20fc3c64733907e 0x1cb6420872c8f1b)) (q (w 0x1e423c5c8410f15 0x20c43bc47919082 0x1efe41887c28ef3 0xb32005c8210015) (w 0x20843d642cd9042 0x1d163ff87448f5b 0x1d3a3a5c7ff0e95 0x1ffc3e2474f8ffe))))) (q (q (q (q (w 0x1f163ff87fa8f87 0x1f4a39ac7ff0e69 0x1ec43a847d38ffe 0x1df63d8877c8ea3) (w 0x7a3a3c7b10e8d 0x101400f448d891a 0x1006200801e880b 0x7a3d8c8ef003d)) (q (w 0x100c00f43fb87f6 0x101e203801e8807 0x7a243c487003d 0x248c00f44938926) (w 0x1f6e4be801e8fb3 0x7a3eec96d003d 0x261c00f47df92e2 0x1fce4ba801e8fc3))) (q (q (w 0x7a3fac955003d 0x222400f47fb9302 0x202e4bc801e8fff 0x7a410c93d003d) (w 0x22ac00f482b90ca 0x7600e8496803f 0x125a418c8f3092d 0x6424b40138026)) (q (w 0x125e48988308033 0x1ec2300c2510c01 0x23c41fd47b1848a 0x101e128840687f7) (w 0x1f6a3ecc8e30fb1 0x23dc3ee47db920e 0x1f7e47d87de8fbb 0x1fca3f0c9170fc1)))) (q (q (q (w 0x23ac3fa47f391fe 0x1fee48587fa8feb 0x202a3ffc87f0ffd 0x239c410480b9206) (w 0x20ae42d882a9043 0xe2a00fc8a1003d 0x1224507483196a2 0xc5600a8314907f)) (q (w 0x1012062c00d0189 0x150c2a4852f0842 0x191c4c948418b32 0xc413648438ca2) (w 0x262a423c36f16ee 0x27840098019003a 0x5f40b9840090b7 0x22261e78a1c90cb))) (q (q (w 0x2144455c7ab06f9 0x1a2c17e870c91df 0x152425986d311e7 0x248e2cc8a1b0a86) (w 0x9c249ec3130699 0x197453782c105de 0x2ad41f949558526 0x4a409c87d892db)) (q (w 0x1464331847c92e3 0x1b8436f89a292eb 0x253c347894892f3 0x2606133836e92fb) (w 0x18fc4a3498786a6 0x18fc4b34a0f929e 0x192c4c94a1d92be 0x19144ab4ab58c7e)))))))) (q (q (q (q (q (q (q (w 0x18fc4eb4b5192be 0xa3c2024c138c5a 0x23cc3844c7d9576 0x320e28385f491e7) (w 0x1524516852f0801 0x23341e78956990b 0x32263718946990f 0x19144a34c8b8dbe)) (q (w 0x15f42f34c8d927e 0x324657382aa991f 0x1b44313868d0e2d 0x32560a485609927) (w 0xdaa64bc3a707f1 0xb4c1aa8c998076 0x326e17c81fe85a7 0x11aa64ec1170a7d))) (q (q (w 0x2e4429f4c9f89ee 0x2d6c2354b91834a 0x328617d868a96b7 0x2c32651c5ad0ac9) (w 0x9b2586c27704fa 0xdac1b6803b05f6 0x3296388870d0daa 0xb4e1aa82d306d9)) (q (w 0x1842653c14d168d 0x32ae3478ca984f6 0xf6415582570f25 0x1c62656c3dd06ee) (w 0x13d42414caf8b62 0x19fc2414cb189da 0x32c42f586b70b72 0x1cdc39a8cad195e)))) (q (q (q (w 0x67c039806b029a 0x4ac3ef4cad834a 0x32d636a870e9967 0x158265bc67f0d61) (w 0x44c0d24cb98da6 0x17b453586b69977 0x68c1bb82ae94d7 0x1ad438985ea86ef)) (q (w 0x32fe19d83f8997b 0x1aca660c9791359 0xaaa661c6710ce6 0x2c6a662c249048e) (w 0x2c6e37c85d30a62 0x331e29981850211 0x332609581c306ae 0xdde3c4876b06ed))) (q (q (w 0x32f6406882f1979 0x5be0b7800b0eb9 0x46c088875d8096 0x1dac0d281a3055e) (w 0x2c2a665c789198a 0x1a12585c25d0cfe 0x1cda40dc7d31036 0x46c0888ccd82ae)) (q (w 0x67a667c1a50346 0x1cda668c14d0222 0x333c669c07300d6 0x16e42414ccf99a2) (w 0x32c42f685eb0b0a 0x28e42f34cd1999e 0x15fc2d88caf19ab 0x19fc34a848299af))))) (q (q (q (q (w 0x20a466cc6b70d6a 0x333c6688cb1100e 0x336e0a6837c99a3 0xabc12e82790e6e) (w 0x334e66d8cd30562 0x3376326864313a1 0x15fc66fc5b10bcd 0x338e14382aa99c3)) (q (w 0x3396085825306e1 0x335c3db873119a1 0x339e37d870c99a3 0xb361da82cd0f5d) (w 0x33621dac6e513a1 0x1ebe6698caf1962 0x337a005c00b0eb1 0x1cdc65887598b02))) (q (q (w 0x1ac0398cad021a 0x337e25a80b899b3 0xabc08681130eb9 0x1e243b581a50346) (w 0x33a601f84248ebb 0x169c675c1410a85 0x67a677c52b19db 0x1e3a678c14d021a)) (q (w 0xf1c1e68377171a 0x1ef41fc83b107ee 0x1dac6788789198a 0x33ce13d8612971b) (w 0x33d61ef85bd0e35 0x120a67bc6df12f5 0x1b7c4d84cf999a6 0x1eac3c48cd299f7)))) (q (q (q (w 0x68c0ab8b4699fb 0x33c46568cd90226 0x1f5c66987a90ed2 0x33f442884f509da) (w 0x1c6266cc7591962 0x216a67ec55d0b5a 0x33bc45e4cff8962 0x340e2d18a509a03)) (q (w 0x216a682c1430a85 0x157c683c5d50ba6 0x20343de8afa9a13 0x1cd2685c5bd0bd6) (w 0x1a3c3074d0d821a 0x10a422289d91a1f 0xac430286b69a23 0x1fc27b846b0c0b))) (q (q (w 0x20f43de83f89a27 0x10442354d158dda 0x31d40324d1780fe 0x346627a85ec98eb) (w 0x68a1edc3db0e31 0x329a68dc06b02a2 0x1fc0d14ca782ae 0x347e1298b529a3b)) (q (w 0x34864568445116d 0x16b42a18b990abd 0x14ac2f685eb0afa 0x348e0a9837c9733) (w 0x262c529c18b14a5 0x15042a18421025e 0x44c6664d258a56 0x33360d28cf10346)))))) (q (q (q (q (q (w 0x150a678ca1f0e31 0xe42124d278216 0x5040ff8547096a 0x2a8e0c58aa29a53) (w 0x262a695c5d50ac5 0x3002696c1850316 0xc1c38b4c01831e 0xc1c38d4d2f860a)) (q (w 0x42c0d24d31860a 0x68c02582ac9a67 0x34d63c4876b00d6 0x13fe27f878d0fc5) (w 0x303a3f1c9db130a 0xa941bf4c0f87c6 0x34de3b587ab0346 0xe0269cc3c70f25))) (q (q (w 0xab269dc3050606 0x48a69ec249048e 0x94c1b9400b8016 0x34fe02686128247) (w 0x350618383030c21 0x350e039811b0349 0x131e26384cd0c1d 0x20f269fc04b1a7d)) (q (w 0x126c20c4d458ed6 0x351e27487d68833 0x1fe4088810d0b15 0x35263eb87ad168e) (w 0x352e1b886d50e19 0x1c626a6c6730e29 0x35143764d4f8796 0x354629585469a8b)))) (q (q (q (w 0xf241f983910409 0x81668d8b470f1e 0x5ba68dc3a707e5 0x1fc2344d53840a) (w 0x17ac26187149aab 0x14ac6754d578b72 0x356607a800a99d7 0x16ec10284c50bd5)) (q (w 0x81639b816f0906 0x6926adc03f0801 0x13e42354d5d80fe 0x358609787da9abf) (w 0x15845148543088e 0x44c1024d638a56 0x264c03f81a501ea 0x24144e581491ac6))) (q (q (w 0x349c0cf420592f6 0x13a43c64d278a56 0x264c13084690eea 0x4035804d1a6a) (w 0x349c0a482051ac6 0x33bc45a85810b12 0x1dac3b987cf1012 0x1bb441e883b0f7a)) (q (w 0x272c1af83290662 0x358a102c57d12f6 0xfca130cd270292 0x44c0ee87351a72) (w 0x9844c9807f034a 0x5340ab8cef116a 0x20f43de876b1a4e 0x272c19483310dda))))) (q (q (q (q (w 0x8142be897b120a 0x34d467281a4840b 0x25e23bac76b00d6 0x268a102c6df040a) (w 0x28a44c94ce58fd2 0x61c0d187db00fe 0x33942958149031e 0x3392693c9a30ed6)) (q (w 0x349c4af8d370292 0x16b437086ed107a 0x1bb441d88090bce 0x7400c87da99cb) (w 0x8146724d278026 0x1cc15842058dbe 0x14ac5264ce584ba 0x6940258d589a6b))) (q (q (w 0x34de66282af0346 0x34e60d28b930561 0x48a6b2c7cf1075 0x48e0d282b10216) (w 0x359e29581410a8d 0x356a64dcc9b06e5 0x339469b4d5b8496 0x35ae0c6838c9ad3)) (q (w 0x48a6b6c5ad0ac5 0x1c62091c76b0f12 0x62c3ed4d6f8b72 0x524139838c9ae3) (w 0x35d600e84029ae7 0x9cc15582eb1755 0x634091838d00e6 0xf544af88d506a6)))) (q (q (q (w 0xf141c783d107ae 0x20f43de878907ee 0xd7c68a86ed074e 0x1b7c48289cb040a) (w 0x2eae411869a840b 0x17ac6bbc4e708f9 0x100440285ad00a6 0x28a42a1855d01f6)) (q (w 0x9846b185410e62 0x18a44bc89070a56 0x210c31d89c9088a 0x68a130c2050c8e) (w 0x5242f38d6393da 0x14ac2ae85610b5a 0x11f428e886e9af3 0x25e46bc806700f2))) (q (q (w 0x312c31482610afa 0x191c31d89c9088a 0x120a102c2051086 0x3d46ac87370eb2) (w 0xca4198879284c3 0x1a7c14a86208a3b 0x8161028cfa9af3 0x7400980190fe5)) (q (w 0x2c042354d7b936e 0x1eca6bec5eb1603 0x2b9c1574d7f99e2 0x1d7469b4d8187ee) (w 0x1054208876b0f12 0x1fc2f68b5b101a 0x9d41e68d809a6f 0x361666a8a549b07))))))) (q (q (q (q (q (q (w 0x157a6c3ca3914a9 0x2ddc6384d899802 0x31c65148357025e 0x31c44c584470ab9) (w 0x14ac514891b0b5a 0x111c0c785609b17 0x15dc21f8cfe9b1b 0x4245ff85430a8a)) (q (w 0x36344c58187025e 0x14ac51483531b12 0x36263de83f299ff 0x29f43e883cb0756) (w 0x22f4214858908d2 0x24642958cef0aca 0x26b26c7c98913be 0xcc46c78d918dca))) (q (q (w 0x1fc4e886490652 0x325c0914d8f933a 0x14ac2b241238f7a 0x11a468b8429135a) (w 0x178c6c781230fa2 0x267403f89d10c92 0x363e2d885b90b5a 0x184a581cb030bd9)) (q (w 0x2764089873704fa 0x168c2c8885b0896 0x42c07a84091aa2 0x2bfc0d181a508ce) (w 0x1ecc3db8ab90e62 0x33bc45e83ab07e6 0x13bc2418a7d0796 0x14ac2b284291606)))) (q (q (q (w 0x19244c489df1232 0xcc4194807f13a2 0xf541d887929b27 0x36561fb83f90796) (w 0x694157804b04c1 0x1edc3988b110346 0x33bc20a88bd1b2a 0x1f4440687d308ce)) (q (w 0x34dc091842909de 0x14e42958d930aca 0x237c0c68d8f1b22 0x16b42dc85b10b7a) (w 0x26244ef891906be 0x267403f89d10c92 0x98610289bb12d2 0x34de1d58d7f07e5))) (q (q (w 0x29f43fb83cb0b16 0x16046804d8f8f1a 0x12742748d8f1b27 0x1dac6998d509b2f) (w 0x17ac6be880d0812 0x246429c8d971aa3 0x2744324898913be 0x1fc19483310afa)) (q (w 0x365e4e88d91133a 0x3394157804b1a91 0x1cc458881a3034a 0x1fdc2c58d950f6e) (w 0x1fc324878d0fa6 0x246429c8d930fef 0x36444e8898913be 0x20342f5849d09d2))))) (q (q (q (q (w 0x27443248d970246 0x2f26c9c99d00fe 0x1cb46a9874d0996 0x2d6c5818415009a) (w 0x3d43b987bd0c92 0x20343b581a3034a 0x29f2581c07f0bce 0x6d43ea4d539a9e)) (q (w 0x169c1b882f903fa 0x184c4ec41b58782 0x1dd40268b0f052a 0xf5c1c6816f04e6) (w 0x278448c891b078a 0x25a41a986491312 0x68c0d280f50292 0x1f523bac07f0ed6))) (q (q (w 0x44c3ba83f303aa 0x1dac0d28ab90f7a 0x6d46c8477580fe 0x13bc6a98775117a) (w 0xcc40858b0309d2 0x287c0d283390652 0x2034400876b0246 0xd4c1308d930bce)) (q (w 0x277c48c82a312d2 0x274432489bb1312 0x6d6102899d00fe 0xeac39887b707e5) (w 0x120c53e8261999a 0x42c5c147758b12 0x8b44d68c9b1a2e 0x1dd445e83c119de)))) (q (q (q (w 0xce4194833110ee 0x26244ef89190546 0x15f403f89d10c92 0x11ac25087f68eeb) (w 0x1dd409187d11a2e 0x26244ef89190bc6 0xf4403f89d10c92 0x16f446f85b10b72)) (q (w 0x1f5c66d872e8eeb 0x105420687ab0ed6 0x19242f68b5b101a 0x33bc6c8472f80fe) (w 0xcc453e8261117a 0x1fc4e889190652 0x9864c489df0906 0x1edc5008b1119a5))) (q (q (w 0x120c13083f70f66 0x16c43ba872f09de 0x26244ef89190b72 0x9861e889d10c92) (w 0x35f46a884111359 0x21443b58cce8e5f 0xca46a984831b1e 0x34044d647758662)) (q (w 0x24643ba857f0b02 0x33e23bac98913be 0x1edc6578a011622 0x48c1fb88510f66) (w 0x1cbc24e84e90eea 0x26244ef89190afa 0xf4403f89d10c92 0x287c52a412384c2)))))) (q (q (q (q (q (w 0x9840918d848e5f 0x8144dd899d036a 0x6d63b281a48247 0xfda130ca1f0e35) (w 0x1bec387477594ae 0x25a467f8d908fef 0x48c10289bb13a2 0xa8c6c58d9094af)) (q (w 0x33366838d249607 0x1edc10181d907e5 0x67c3b087310ee2 0x42c66688df02a6) (w 0x3614295857d0a86 0x14ac6768d03117a 0x295c5818d9107a2 0x8144dd89d10246))) (q (q (w 0x34b468385628247 0x295e6bf83f6840b 0xaba581c627188d 0x1f3423548119022) (w 0x112c3134c478ece 0x333e20a8466999b 0xdf2669c27b0559 0x280c0d14cf99402)) (q (w 0x1c5267fc3df02a6 0x1d4405e4d018d1a 0x10a42b14d17840e 0x1ae635c870a9a4b) (w 0x2632696c44508f9 0x194c37a4d7f8dca 0x362e38f86f29b0b 0x150c2a284b10849)))) (q (q (q (w 0x364e007812f1b1f 0x1eac1fb82a50e55 0x335438c42a58f7a 0x33566c581228e57) (w 0xb5c16e83e90709 0x9b45a94d95849a 0x346a6cbcb2f0782 0x1f7c3988b750f6e)) (q (w 0x5240c781870346 0x2d4c5ba826c9b33 0x367634f86249b37 0x6426cfc1b507ed) (w 0x36862af855d00c2 0x25626d1c52b1b26 0x10242334da58dca 0x50c3e685451b4f))) (q (q (w 0x10a40d184030ece 0x157c2ae81490316 0x366a6d4c52b1b26 0x31464f88c5117fa) (w 0x15042a2857d1781 0x36ae00984249783 0x36b62a185450962 0x1c626d7c3d106f9)) (q (w 0x1eac40c4db18b7a 0x16e42d887d29b67 0x360e1948d829b6b 0x36de2dc85b10fad) (w 0x368a6dcca1f0e2d 0x299c3bf4dbb9b52 0x986130880094cf 0x32525e0c52b1781))))) (q (q (q (q (w 0x194c3774c958852 0x36fe0a18dac9b7b 0x1c6a6e0ccf10f91 0x68c3b5869b10a2) (w 0x15843df8149103e 0x2d226e1c429087a 0x35f42748dc31b82 0x290c2f34dc18c92)) (q (w 0x1c7c1e08aa09b87 0x9ec40886129b8b 0x15c46df48118c62 0x63c22586dd0fba) (w 0x157c2ae866b0c32 0x23dc29586f51b26 0x264a2b8c3531332 0x15c46bf46199afe))) (q (q (w 0xa8c03f899312ae 0x255c2b8898c9b7f 0x245c6d488dc8ae3 0x68c3b387cd16b2) (w 0x15742af84290292 0x193c5b04da98a56 0x371e5c981a296c3 0x9cc0a48dc9855e)) (q (w 0x372e1a9838513e2 0x37366c082730711 0xd4c6e583c51b32 0x36664d589590676) (w 0x1d9c5e087cd1b4d 0x10a40a481a30b7a 0x14ac6d4855d0abe 0xa8c2b88b611b32)))) (q (q (q (w 0x1cc45a083888ae3 0xfdc6c087b704e6 0xd4c6e583c51b4f 0x266c4ab833b0c86) (w 0x32f46e64dcb9326 0x23546658353031a 0x13dc372897b12be 0x332e5b08b710676)) (q (w 0x2dc419d84f7152d 0x332c2de8dcd87ae 0x33546df85711b96 0x356c2a245718246) (w 0x63c3ee8143162a 0x1bd46c9866b184e 0x255c6bf83530a56 0x36fe151807f1326))) (q (q (w 0x13dc5e084091af9 0x37460a18b149b9f 0x309c0c787e11ab6 0xd4c37a866b1782) (w 0x14ac6c98dcf12ce 0x372c5b082a31b32 0x37346654d999b7e 0x16b46df8dcb1b32)) (q (w 0x15c666a81230ae2 0x2e3413d88190c25 0x33bc2258b4f132a 0x1843ee8143159e) (w 0xa8c2ae855f0852 0xcec4b58999132e 0x364c03f89930c86 0x20246564b4f8a56))))))))) (q (q (q (q (q (q (q (q (w 0x287c3988b111052 0x1edc3dc87bb0216 0x17545a58dad0f66 0xdd41518bbb0ba6) (w 0x25ac4cc899711ea 0x264c4cd86430676 0x2a5c6c52b00fe 0x67c2f381d701ee)) (q (w 0x1dc439888090406 0xfdc3d987b70f76 0x16b45c683cf02a6 0x1cc1af898d169e) (w 0xcec4b588f500d6 0x2d2a07bc07f1336 0xdd415183d119a2 0xcec4b5899711ea))) (q (q (w 0x3da0ebc99b0c86 0x3de03f89930dca 0x2b3e0a1844b159d 0x26345cc8cd91ab1) (w 0x33944b5899711ea 0x68c0d281d70c86 0x1cc458888291012 0x1edc3dc87bb04f2)) (q (w 0x190c1e88b4b1b02 0xd7c4c9899b0676 0x75e07b83750546 0x26aa5a5c1991b75) (w 0x245c5a58b4f8dca 0x2d2e5b08375139e 0x6646d182011b51 0x20a46894b8d96c2)))) (q (q (q (w 0x1edc3dc8b1115fe 0xcec4d18b1d1733 0xdde1bb83f69777 0x694235853b1671) (w 0x1eec3988aff1012 0x2eec58e84f70f6e 0x2e345b08b4b0676 0x15c40eb80f706ea)) (q (w 0x9ec5bf453b99aa 0x69402187611b82 0x36b4211810b0fc2 0x23742e985d51b56) (w 0x2f0420483d119fe 0x273c2d68b611b06 0x26ac2958d9313ba 0x75c07b89cf0dca))) (q (q (w 0x2d2e29d8cd50ae2 0x17ac40687bd06ed 0x2d2c27b83778676 0x75c5b0853b0b5a) (w 0x3de66a857101ee 0xdaa0ebc4d30a41 0x17aa290c24f0496 0x158229dc1a513da)) (q (w 0x2c042f2457188a2 0x5040a1801e9603 0x2d2c0c5889e9697 0x111c6ba4b8d8282) (w 0x176c2ae4bbb887e 0x32b6372895e9783 0x277400e80190fc1 0x287c6908cfc9997))))) (q (q (q (q (w 0xfdc3ba87b30d1e 0x229c45d83cf0676 0x116429585bd19da 0x336667c87b299a3) (w 0xa9410181d50339 0x7561ef81530ee6 0x27940ea885114a9 0x75667887610f66)) (q (w 0x17a2152c12f0805 0x16f40ea4cef96c6 0x32c435a41d5879e 0x28a62958a2899fb) (w 0x158a67fcb4f139d 0x17542ae4d13888a 0x10745dd4d21887e 0x15143f485610aee))) (q (q (w 0xd5c09781850212 0x1fd26baca290a56 0x14ac5148d751546 0x11ea6c1c8eb12ca) (w 0x2d2a54cca99084e 0x1c7c3f04b4b825e 0x33c43d983f70676 0x15842d6818507a2)) (q (w 0x2ccc24b4cf18aba 0x2cce2038403049e 0x4bc6ba86790dfd 0x340c599801b06ae) (w 0x28a46908aa319e2 0x1cbc3b04cf18a56 0x187c18e829a9aeb 0x1cc45c44d998c46)))) (q (q (q (w 0x368e13d8a5c9713 0x36ee4e48da98676 0x1802668ccd1113d 0xcc23a46018cf2) (w 0x109c23a467988fa 0x33c66788d829b7f 0x1cbc6c1c7b307ed 0x12345e04dc187a2)) (q (w 0x365463884930806 0x28a429583531b1a 0xf5c2de87749783 0xcec6e6c68f1b97) (w 0x259c4b088c71b9f 0x197c15185e11782 0x3dc09186f50cb2 0x2b2463884029783))) (q (q (w 0x33c4551818d0ac2 0x28a429582a31782 0xde25e0c0f70246 0x23721bcc3cf04f6) (w 0xcec6e041d583aa 0x15742d681d518e3 0x4bc2a241d58a56 0x111c2378b331ba7)) (q (w 0x340c66881d5087e 0x14ac37a865f19da 0x7561ba8cf11452 0x2f02237c27b1b01) (w 0x75607b812303aa 0x1c042ed8b750919 0x36342ae86dd0aea 0x316a5e0cbff06a6)))))) (q (q (q (q (q (w 0x2694668c5bd07ae 0x334445b4cf1919e 0x33c45038117113e 0x5241d38cff0676) (w 0x101460a8b2f16ea 0x18045ff8bc10546 0x1bd432f85e10cb2 0x31440c783531b2a)) (q (w 0x1c045ba4bc18546 0x61c2ac84030dba 0x3654628818f1782 0xd4c32c86010546) (w 0xf040a345598dea 0x1c3a5e0cb1516a6 0xbec00c81470b52 0x9b416a82f716ee))) (q (q (w 0x1b4c29885d51782 0x540068d8d0ac6 0x314c1c4829d00c6 0x6641a98559031a) (w 0x48c37a86590546 0xdb216ac1d501ee 0x1eac56f42f79932 0x197c0ea8cfe8ab3)) (q (w 0x2f0607b81230dea 0x9ec65585591031 0x369437289a50ab3 0x75416a86590c52) (w 0x2f0407b81230dea 0x257c6d189c883ab 0x19645e0833b03aa 0xb5407b81230dea)))) (q (q (q (w 0x7560a4838081ef 0x25420f851108ed 0x2f0656283f685ab 0x1bca64ccdb30701) (w 0x158a07bc12301ee 0x1012668c447031e 0x28e438a4cf18a66 0x109c23b4a398bce)) (q (w 0x365605a81fe99ff 0x368e1a380c701d9 0x48a6eac3e3185d 0x1d746b44dd796f6) (w 0x32f4372876b0f12 0x2e641fb83d107ae 0x33544dc84f70676 0xd7c4c7807f0c92))) (q (q (w 0x3dc4d8897311fa 0x2e6606080e68ebb 0x152266ac6e5133d 0x6540c487051ab6) (w 0x2c54636836d0a5e 0x65637983530dfe 0xfdc30888130f6d 0x27c41c483c504e6)) (q (w 0x42c0ca46ff86a6 0xe9c3728a07133e 0x6240c187f316ea 0x372c46886ff0292) (w 0x26cc300833b0d1e 0x18a432f86591372 0x23fc3ae89b10332 0x3dc1518123136e))))) (q (q (q (q (w 0x48c07b895b0dea 0xbe436d8370832b 0x2c4441487ae8dff 0x1edc3dc8a01143e) (w 0xcec1e883f70f66 0x23f46eb89b90c86 0x3dc4d889b512e6 0x15644d947af832a)) (q (w 0x18a432f86591372 0x48c3ae81950f5e 0x54c46840f781ee 0x65626b86a68247) (w 0x357a3aec7c70879 0x2c43fd47af80f6 0x332407780f10182 0xf3c1be4d5f845a))) (q (q (w 0x10a42ae4d6982a6 0x376625984249baf 0x17aa6edc42908c9 0x13c21c44c7898e) (w 0x54c1e782068873 0x329c140837e9bbb 0xdfe3c9878f0e6a 0x130e26184bf0c1d)) (q (w 0x118c4b544c7898e 0x3b26efc3ff07fa 0xfe26f0c0ef005a 0x16ec2f54de3866a) (w 0x379e404883a9bcb 0x2e26f4c4f90bd5 0x37ae07680ef005a 0x34a6f6c13306d9)))) (q (q (q (w 0x88e1118221063e 0xfaa6f7c7210de5 0x2e21f3c3e705b2 0xbcc01a84b703ee) (w 0x115a01ac0e901de 0x4dc0d940e989b6 0x17c455742f38132 0x12de391870887d7)) (q (w 0x29522f8c5990a91 0x20a435a4aaf8b5a 0x1f2e21787ca9be3 0x293a6f9c39b039d) (w 0x15461c4a4f82f6 0xe2402a81ae9873 0x28de51b85509beb 0x1b140eb4df78bce))) (q (q (w 0x122405c831301d6 0x176c5fe824307d2 0x1741ac838b0426 0x3634602844d00c6) (w 0x75e29585610abe 0x24d2362cde70bd5 0x6ca6fcc92d0c7e 0x27ec4f34dfb8122)) (q (w 0x60455d85609bfb 0x380604684049bff 0x380e2af84db08a9 0x6c2702c5330ac2) (w 0x2141188e0782ee 0x1a44216860e9c13 0x382e27b8b22885b 0x16f4706c68f0e35))))))) (q (q (q (q (q (q (w 0x2d8c2f64e0f87ae 0x18e44974e118d6a 0x15f46fb4e13924a 0x385e01f826c9c2b) (w 0x38660d680530365 0x9b270dc17b0359 0x2ddc1364e1d8842 0x1882710c36f1c3f)) (q (w 0x17aa711c61f15f2 0xf8c5f04e258b6e 0x38a64fd85509c4f 0x38ae0c181890fb1) (w 0x2a22716c52b0ac1 0x1522717c6f30e0a 0x4bc3ec4e1d9c3a 0x31ec4f84e318286))) (q (q (w 0x2fdc3084c7b86a6 0x32762088c9c9c67 0x1cda71ac42f0aa9 0x120c2a8814f02b2) (w 0x10ac54284d09c6f 0x183a268c9fb0d2a 0x27fa542c555147a 0xe1c1c2814904e6)) (q (w 0x38e642286b093ff 0x150271dc4090a81 0x1ec3e54e3d8a56 0x387670e836e8f97) (w 0x1c4271fc7c908d1 0x14643674e418b32 0x39165fb87169c87 0x17f2723c18f1c59)))) (q (q (q (w 0x56c2a94e498a32 0x119403d88629c97 0xff41ff84e70a3e 0x3936373897a90c7) (w 0x393e2a0803d0a85 0x25da728c7210bf1 0x16f46e04e539bde 0x356a72bc33b1cab)) (q (w 0x39661b9836d06ae 0x14fa72dc3cf07ed 0x1cea72ec1170b0e 0x397e725873b8b6a) (w 0x1fc25cac5b51729 0x14642fa4e619156 0x4fc21085489cc7 0x1c8c28f85fa9ccb))) (q (q (w 0x39a628c896a9ccf 0x6aa735c4410c3d 0x39be0988e6d8122 0xfea5eec5cd17b9) (w 0x119a738c01d0026 0x39ce1fe83ff0ca2 0x1bb273ac0a3035d 0x1fc3288e731aca)) (q (w 0x39de2d3870e9ce7 0x39e641989fb1c95 0x1a1c6dfc6791b7d 0x39a2721ce430a32) (w 0x3914307486390c6 0x1b9c49d4e698d1e 0x39f6372897a9cf7 0x4c40ff802d0355))))) (q (q (q (q (w 0x39f673e896e9cff 0x3a062af84db0ac1 0x2b62741c3cf0e55 0x168c5444ad98462) (w 0x3a1e32c86ee9d0b 0xfca726ce4d1275 0x12c42a24e8987a2 0x33641f94e8b8a86)) (q (w 0x3a3e19c83f69d1b 0x183a748c7b313c9 0xffc7344e9397ee 0x1a3c7498bf09cd3) (w 0xf4438b4e9387fe 0x3a5e1e88a0c9d2b 0x157a74ccb4912d5 0x1a2a74dc55d00c2))) (q (q (w 0x11342b14e9d8966 0x3a6a750c18b1d3f 0x18dc7344ea38a56 0x3a960c585649cd3) (w 0x1582753c7210ddd 0x27f47254ea980be 0x1eac6d74eab88ce 0x3abe2d685f49d5b)) (q (w 0x68a758c6870849 0x18a437a4eb380f6 0x39a61e88e689d6b 0x3ade1e8827b1611) (w 0xdb2578c27b15e1 0x30ec2a486db0e0a 0x33dc4c44eb98276 0x3af62958d029d77)))) (q (q (q (w 0x14ac75fc1351525 0x3b0e369870c9d83 0x3a6a762c8330dd9 0x31143884ec78da6) (w 0x3b262e78a52988b 0x39c64c180191ce1 0x2af274fc17f1d3d 0x1b4c3844abd8b92)) (q (w 0x3b2e25484ad0a82 0x36ba766c2330bbd 0x13ec35a4ecf82b6 0x1bcc4c44ed1867e) (w 0x33dc4c4872119ee 0x3b5609483fa9da7 0x377a76bc65b0de9 0x18d430788170f9e))) (q (q (w 0x3b6e57f87b69db3 0x377a76ec33b0d69 0x19044bd4edf93fa 0x3b8e2998a4c9dc3) (w 0x25fc7348a751241 0x3b62734c953181a 0x3b664b583ff0d1e 0x3b9619d8ed71241)) (q (w 0x1f4477287bd1639 0x13dc76c897f1bbe 0x39a4769897712d6 0x5241be495392a6) (w 0x3b4e51d871a9bbf 0x39a44b58ee112a5 0x39a609c8ed492a7 0x298276ac0a3108d)))))) (q (q (q (q (q (w 0x362c4c24ee18e3e 0x2d4078495392a6 0x19845bd4ee58a2e 0x254e4a98eba9dcf) (w 0x158275dc6df1311 0xa8c3364ee982fe 0x3bb6220847c9dd7 0x158c04684d508ed)) (q (w 0x11542ae4eef82fe 0x3bce14982c09de3 0x157a77ac13b1511 0xd6c1c44ef78a62) (w 0x3bee14882c09df3 0x37d277ec08d0361 0x75c0d84df582fa 0x391c75180570bde))) (q (q (w 0x2a441c641d782fa 0x3bfe27385fa8bdf 0x1bd42da86291d25 0x13dc76f854e9d27) (w 0x3a4c4bf865912d6 0xffc37a86290b6a 0x2622749c97b1d76 0x3a4c4c286df1b16)) (q (w 0x75c7344e9392f6 0x15142a08139026a 0x254c37986f50a56 0x3a4c4b98cf71312) (w 0x39a20ebce531cfa 0x1b6c1c34e5380c6 0x3b7e2cc85409d27 0x75e4bd81d71d75)))) (q (q (q (w 0xdba75dc2910711 0xf40d74f018276 0x15c6ff4f038066 0x12242ed4f0580aa) (w 0x39a42978e8a9e0f 0x196414c842507f6 0xffc139861312fe 0xfee31481d712a6)) (q (w 0x1b8c49d813b18d9 0x260e4a9898311e2 0x3a2c26d85911ce1 0x14ac2af85610a86) (w 0x254c1a98e4c9ce3 0x1fb440a83fa9c9b 0xfee37a83ff162e 0x14ac2b08e531ce1))) (q (q (w 0x75c78183fb12e6 0x260c4c48def12ee 0xfec726838887f7 0x2c5473d43fb92a6) (w 0x5cc6ad8e6912f6 0x75c4a983fb02fa 0xce41f741d79cfa 0x260e05181b087f7)) (q (w 0xa1a726ced5035d 0x39cc4434e538ef2 0x25423b4e6983ae 0x4c00e87de9ce3) (w 0x1f7a739c9a90032 0x33c273dc127026e 0x33c62b1855f08a2 0xb0a73ec3170d4d))))) (q (q (q (q (w 0x120a76ac28d068a 0xa0a784c4a50ace 0x3c2e30786130616 0x1bb2216c6350859) (w 0x743ff4f0d8c96 0x3c3e44c80130032 0x2af62c785311579 0x3c46280850d0031)) (q (w 0x2804789c15b06f9 0x27740098cca9e2b 0xec01782ba9997 0x3c660c085629e2f) (w 0x10ea78dc59714a1 0xd5c3d84f1d897e 0x6cc1798847011a 0x3c862da85509e3f))) (q (q (w 0x31b2791c6e511f1 0x2832792c90f048a 0x213c5e74f2790a2 0x28f42aa4f29964a) (w 0x331251ec42f180e 0x184440c87890676 0x245448488e10d1e 0x18a432f86590cca)) (q (w 0x27fa662c2490dea 0x24542178c69078a 0x92432d86611212 0x52479249ff8c52) (w 0x31a60d281a30216 0x1fc15687870ed2 0x92431489ff11c2 0x153a123c353048e)))) (q (q (q (w 0x34f422dc5eb08b6 0x1dac4fd8785101a 0x1fc63487610ece 0xa441c249ff8b6a) (w 0x1c645f883c51212 0x13dc2f58801143e 0x27fc5bd88e1122a 0x91e2da8353048e)) (q (w 0x91e1238cc511e9 0x2dd41b680fb0f61 0x31ec1c28289161e 0xd4c487824513e2) (w 0x76406a83f493ff 0x27fa06ac0bd0382 0x3520e0c5b5164e 0x1eb4241876d0ea2))) (q (q (w 0x179c24e84c50ad2 0xb2400480070bd6 0x80c48688ed0596 0x1ef43b98809040e) (w 0x1e2de8851109e 0x2422004cf17130d 0x241406ac8f5147a 0x23f4332865b0b8a)) (q (w 0x924029818f0586 0x196c06a41d98292 0x70206ac2490cca 0x1bc43908901000e) (w 0x2414003c5c501aa 0x7643d8818711fa 0x3da004c1490012 0x3c7c47a40d5848e)))))))) (q (q (q (q (q (q (q (w 0x3ac42c824309f2 0x139c58a8847006e 0x5cc3d88b23026e 0x240406a887d02fa) (w 0x244708d971bde 0xc6418f8313117e 0xd4c1678c5307c6 0x1c1694009878a)) (q (w 0x52448283c507d2 0x63c47e8189117e 0xd4c1b680fb0f62 0x243c0048b0f16ea) (w 0xe8c63b4007848a 0xa4417087b10c02 0x243c1228263051e 0x37bc48041c186a6))) (q (q (w 0x3c8a0ecc87d01aa 0x241447081d90276 0xdac00383890382 0x24587836d16ea) (w 0x1e1a98245121e 0xc4401b84e701d5 0x211c59182430636 0x2cbc60d8b0f162a)) (q (w 0x22fc3d88b75026e 0x35443e817902e6 0xe1463d87211202 0x91447089f106a6) (w 0x1bcc00389ff121e 0x261788f16800f 0xde03f842f13f1 0x35603c83391b3d)))) (q (q (q (w 0x70607781ed01d5 0x26020ecc1810ac1 0x63c53f41ed8286 0x246436f8904848b) (w 0x31aa003c007048f 0x35140cf42c982aa 0xb4e3df881e8597 0x6921fac5b50e29)) (q (w 0x166477a44c580f2 0x216636d836e8edb 0x3b1243ecdef048d 0x91a45fcadf1402) (w 0x1a3c71948e18de6 0x1572476c249141a 0x14ac6c987b1159e 0x241437288f91d46))) (q (q (w 0x16b42da88fd181a 0x23a448782491612 0x242443e8901000e 0x23a439383d111da) (w 0x1aa4470887d000e 0x1c7c45f89188f63 0x23a412487b1122a 0x91c75a88e1000e)) (q (w 0x91e38e8610800f 0x9261e88b070e2d 0x2cc238ec4291945 0xa346ce47b18b6a) (w 0x188426e845290fb 0x188a45fca4109bb 0x1a2a470c2930892 0x346217fc4b905fe))))) (q (q (q (q (w 0x1b9c47244b98b0a 0x1cec7904007800e 0x2412474c15b11cb 0xd0c5f74007800e) (w 0x1664761883691db 0x23e626a85fe91eb 0xfda47ec1490aa1 0x5d47714901997a)) (q (w 0x1a1c28986ce920b 0x24362ce8c449213 0x2fc2487c52b106d 0x75c443491597ee) (w 0x221e09d8e7a83af 0x3b2a48cc62d0c25 0x218c0eb49818956 0x27e632b8ed490c7))) (q (q (w 0x21f24ffc6711e11 0x164441f487d8cae 0x2b3e31b8caa907f 0x3812583c62b1a1d) (w 0x3ec5c64b27802a 0xc5624783149663 0x32124aac00d12a9 0x19c440d4b8d8276)) (q (w 0x13462e184d09037 0x390a60dcb771c39 0xb3c1a84c458e46 0x1214293434f869e) (w 0x123c2ee43518a52 0x18c465445278bb2 0x17662978d928a53 0x13422eec08f12a9)))) (q (q (q (w 0x191c4e444d189d6 0x28443b49558c76 0x2b2463e4c69926e 0x120a564cbff0ac2) (w 0x3432635c57f0b0a 0x2a3a63bc0070226 0x31f62d381411432 0x7fa619cc331c25)) (q (w 0x165454742ff85fe 0x180436e4a8f8df2 0x328e2598710990b 0x154a508ca111c95) (w 0x32ae2178ca9829e 0x67a662c6610de1 0xe3c1bd4d0d9426 0x3466217860e9a1f))) (q (q (w 0x235269ec15b0341 0xc5c0ca4d938b8a 0x349e4e68d26832b 0x365e34483bf0e21) (w 0x154a6cec14f0aa1 0x50c1524d9f885e 0x73a702c543054b 0x8a611382290456)) (q (w 0x1c39487570241 0x1d5e09b8dfa8243 0x37ee0ba81270359 0x384e09d8e1f1e01) (w 0x38762de85b511a1 0x2ad44e786451335 0x59c2e285509c3f 0x5dc0b8880a9c67)))))) (q (q (q (q (q (w 0x39ee34683249c87 0x3b0e27e84f91335 0x48247cc8f90bf1 0x3b160ad816102d2) (w 0x167e289859f0bf5 0xdb251dca3b17e1 0x33641f84ecb86a6 0x12c0b64ed587a2)) (q (w 0x158a0b6c37d06f6 0x33c2771c05f00c6 0x6c00785cf030a 0x2fd65fa871a9e13) (w 0x39c278fc44517d1 0x22467f4e718842 0x16fc38a4cff801a 0x3c963e3843a9e47))) (q (q (w 0x1c2df85c314f9 0x145428480129e57 0x3cbe36b85469e5b 0x179a798c1550345) (w 0x2d32799c5eb093a 0x1c5f94b4d800e 0x2c360038b0c97e7 0x1ca2585c0071615)) (q (w 0x1c3964729800e 0x1cde00387368e5b 0x1cd25a3c007168d 0x1c3c94735800e) (w 0x1e5600387948f27 0x1cca3c7c0070f1d 0x1c3c54733800e 0x5be003816e8f17)))) (q (q (q (w 0x29f26a9c0071aa5 0x1c28e4a7d800e 0xb3600382cc8a3b 0x2a6a4c0071a91) (w 0x1c6ac400b800e 0x329e0038ca69ab3 0x38da1bfc00706fd 0xf5c1f94007800e)) (q (w 0x3cd609687d89c6f 0x26aa79bc65b1391 0xf5c6d84f398e3e 0x1cd43bd82849b63) (w 0x257c31689609e77 0x1eb63d687f89e7b 0x136c3fcc56f0bb5 0x2d1c40f4f3f8ac2))) (q (q (w 0x2c5c26484310d36 0xcd453e481f93ce 0x5942a8433589fe 0x36266c4885082cb) (w 0x91a6d8c3d71b62 0x2fd27a0c68f0c56 0x13dc35a4f4389ee 0x4c00c880a9e8b)) (q (w 0x120a7a3c9c3003a 0xf1c28e4f498e6e 0x328a7a5c3f307f2 0x9345aa4ca38962) (w 0x73a7a6c62516ab 0x5aa083c1070af2 0x554686416b8e5a 0xa4c2288622839f))))) (q (q (q (q (w 0x48607a81208af3 0x2cb27a7c3070d35 0x2cb61c583870512 0xf3c1be8a5b13c9) (w 0x3d4e2058f489ea3 0x3d5621081390a91 0x189a7abc2910c4d 0x15c2294f5984e6)) (q (w 0x3d7612d82b09eb7 0x3d7e3eb87bf0875 0x6ca752c4511d49 0xdea7b0c1b101f6) (w 0x9ec5c74f6384f6 0x3d963b581a0971f 0x3bc6751852b1de1 0xe1230acd250c29))) (q (q (w 0x349663d8353053a 0xe127b3c42f08c5 0xac4139825b13d6 0x1fc61e49eb855e) (w 0x3c9639b8f24987b 0x124424586df1a4d 0x5842a8448b892a 0x17c02d82289ed3)) (q (w 0x17c60c4f6b802a 0x18402e83a09833 0x37062da8dc09edb 0x3f601e80fd0805) (w 0x384a640cc810dd9 0x122c4f04e1386a6 0x27862148b688917 0x393a5b4c52b1dbd)))) (q (q (q (w 0x3dc62cc8f6f8a56 0xe2a7b9cabb0abd 0xd4c1c24f7582f2 0x3de60c6838a9eef) (w 0x3dee1d483ad0f29 0x3df604b82670581 0x3dc7bfc6e71299 0x9ec56f4f81939a)) (q (w 0x5241c64f838f56 0x1b944d44f85878a 0x3e1e0aa89f69353 0x25927c4ca1f1419) (w 0xf5c1e888db1ef2 0x5ec2b14f79878a 0x3aa60318ea89f17 0xfe27c6c06308a9))) (q (q (w 0x2b347894f8f86c2 0x56c57a83f4959b 0x4ec1b643f58b6a 0x3c4e27b8a3a95eb) (w 0x23bc38d4f918b6a 0x3e564fd8d9e9f27 0x3e5e78587350ef5 0x16d45d6860d1611)) (q (w 0x2eb60ad83d107ea 0x17927ccc5bd1475 0x3de27cdc4f70b6a 0x287c308871b04e6) (w 0x17ac4008f799572 0x16b477889a89f3b 0x273431484911f3a 0x3e444db84f70d1e))))))) (q (q (q (q (q (q (w 0x277437987211386 0x275433289990cc2 0x24ce37a89330cb6 0xfe24d4cd8b13b9) (w 0x34947bf49dd9b86 0xfd43ba8965078a 0x24cc19d82a305b6 0x27544d4868f139a)) (q (w 0x34962da86f50cb2 0x16d46e1c68f1471 0xe2c7b5829c9de3 0xf4446d896502f2) (w 0xe9c62d8c5d078a 0x2264778857d0e1e 0x26dc2eb85b51a4a 0x124416f82db0cf6))) (q (q (w 0xcec1518675092a 0x27544d485e11266 0x3e022ebc6f50cb2 0x325c3874d258a96) (w 0x1ecc40085e70afa 0x1a3c33a867b1ef2 0x26a419d865913aa 0x175c37a86291266)) (q (w 0x8c406982288ceb 0x101460a8c2b07ca 0x5ec529855f0a66 0x19d42d685bd11b6) (w 0x244c2eb8d251132 0x125424882df05b6 0x1bd432c89330546 0x32f43c489ea81a7)))) (q (q (q (w 0x16d44b28a97078a 0x1fc27b833b1b82 0xb6e3dc89008453 0x3da16fc7850f12) (w 0xac412d894d0452 0x1fc31484f705be 0x1bd44e6833b1332 0x8a64d480d31266)) (q (w 0x27c41398b6f1299 0x259446d81790716 0x24cc1e283d107ae 0x124611488991352) (w 0x5ec5e889e10ac5 0x1edc4db88db15fe 0xfdc2d685b50b7a 0x22644e68491152e))) (q (q (w 0x266427b82df0452 0x26a4499833b01a6 0x29f2069c6f50c52 0x270a114c6810cfe) (w 0xfe2069c0d31bde 0x23bc52a41b5836a 0x10bc57b8bf085bf 0x11be1e8846e8923)) (q (w 0x115224acc651419 0x1d4653405d80ba 0x19d60a6819e8baf 0xac233dc59b17b1) (w 0x2efa44cc2570662 0x236e297835b0306 0x240613e84371231 0x17b2069c0d30915))))) (q (q (q (q (w 0x122e277846b0942 0x1d4036872d0f31 0xf2c38b47998682 0x246625f854e9227) (w 0x1cd2499c6950d69 0x25960d2894d80e6 0x1ada4ccc07f08d5 0x56439b49a98676)) (q (w 0x1a5c3c749b7829e 0x1ad417486b09387 0x273661886ec85d3 0x17b24eac32f0f25) (w 0x1e2c3bb49e18b0a 0xf2c3c9478b850a 0x2a5e6da89eb87aa 0x6a257bc72f1065))) (q (q (w 0x287c5f84bbf908e 0x30560b48b4697a3 0x6ba4b6c96d0dd9 0x9e439a4c318272) (w 0x179627b85e49a4b 0x3bc603581590341 0x3dae09e812b0fb5 0x154a7bcc1690e6d)) (q (w 0x3dfe4db8737086e 0x353a560c7231581 0x1c527c0c4830b7e 0x153a7cec54f0992) (w 0x168464d4f9f9e3a 0xc0c1434fa18782 0xac27d1c2ad0562 0x1ac44ed4fa580f2)))) (q (q (q (w 0x3ea630683809f4f 0xd8a7d5c33f0d6d 0x2a9a12fc3ad04be 0xcec6614fad8266) (w 0x315e0698c569f5f 0xac27d8c2990c45 0xd8a014c0230052 0x1c6a7d9c255075a)) (q (w 0x3040324fb58d2e 0x3ee61c787189f6f 0xcae199832b0f1d 0xcce4de85a11169) (w 0xf261e483d30f1d 0x227a186c30d017d 0x9341c24fbb8466 0xecc1b14fbd849e))) (q (q (w 0x2b40ef43b384aa 0x77e0ee83f2815b 0x312170c0d305c1 0x34c41840c581a6) (w 0x1ce606987389063 0xeda1ddc0d30775 0x34c58943b781a6 0x2a6e0698a9a9627)) (q (w 0x31b2587c0d3161d 0x34c0094c6d81a6 0x6606980188027 0x36b200ec0d30039) (w 0x34c6d54dad81a6 0x2eee0698bba9b57 0x3cb2788c0d31e21 0x34c5964f2d81a6)))))) (q (q (q (q (q (w 0x3d360698f4c965b 0x338a069c0d316a9 0x4c41042eb85d6 0x338e0c4838a96ab) (w 0x231a7dfc3cd0f25 0x3e827e0cfad0456 0x643fd4fa1845e 0x2d527e1c013003a)) (q (w 0xdba5aac01d0032 0x1f627e2c24f0496 0x1ac27e3c013003a 0x34fc78544a38946) (w 0xea41d687929a7f 0x3f2e0c187da9f93 0x28c4ba4fcd8312 0x3f3e218855292eb))) (q (q (w 0x2d1443c811f1105 0x251c08e8892823f 0x3f3e0b48fce968b 0x2ac65588fbb1165) (w 0x3eee115823110a9 0x3eec44f823710ad 0xb0a7e8c4fd10af 0x2a327e9c34b0cc6)) (q (w 0xd241704a8d82fa 0x7141704fd5868a 0xeec0ff81fb0166 0xf8c1f082e09faf) (w 0xa2c065806487c3 0x7400c801e9fb3 0x274437401f8026 0x3f761ad8eba9fb7)))) (q (q (q (w 0x3aea7e3c0191f8d 0x19745204ebb86a6 0xa3c6714fdf8ff6 0x3d4e2098f5299c7) (w 0x3f860c181891015 0x3f8e088811b0e6d 0x3f7e2038fdf0fb9 0x3dd27f2caa71169)) (q (w 0x98c1f04f7587c2 0xc4c15d4fe796a6 0x2c3c7f34fe9961e 0x1c8c28385fa9fcf) (w 0x302e605854e9fd7 0x274a24ec49d08c5 0x19cc13982910c22 0x239a7f7c3891fdb))) (q (q (w 0x262a7f8c24b162a 0x188a7f9c1890306 0x3fd632d84dd89ba 0x22727fbc6770c41) (w 0x1ad27fcc8bd022e 0x45c4484ffb96c6 0x56439a4ffd9166 0x227c08b887a9fff)) (q (w 0xda61b48fe8a003 0x3312004c00907c1 0x5f40a34cc58e4a 0x2fc27f4c0fb001a) (w 0x40165929003909e 0x273c0c48d930921 0x1bc26c9c9c90fb6 0x364c803c7210cb6))))) (q (q (q (q (w 0x382c4e74d93998a 0x364c77388d5137a 0x4f409587db0312 0x3daa6c9c1d31fca) (w 0x3f946c98389051e 0x34626c9c35303a6 0x367c34787ed102a 0x273c39086f11e6e)) (q (w 0x3dae0a48e0b998a 0x3f962da85871bed 0x3dac37288b5137a 0x1b8437289d10292) (w 0x283477389ce9ed7 0x10bc3098815109a 0xe241e289c904e6 0x364c7b58ebb13e2))) (q (q (w 0x1b8437289d106a6 0x274453a86e51326 0x1b944a386e10dca 0x3dae0508fd29b27) (w 0x3f4e0b881771315 0xb12804c69f0c41 0x392a805c663068a 0xa2c161473d8e7a)) (q (w 0x147c2ff4e4b868a 0x403e2e8885aa01b 0x1b2a808c5d11fd5 0x10ac71f50138d42) (w 0xf046164e3f89a2 0x25d43318a8a985b 0x19747794a8b8146 0x3d4e0b08f52a02b)))) (q (q (q (w 0x28aa80bc6e10769 0x37b2515c08b02ee 0x40661db82e106aa 0x406e3ed817111a9) (w 0xa34160808b1fe9 0x17fc76685f4a03b 0x1c242428489095a 0x16bc7a9501f91e6)) (q (w 0x279c4f48d9f08c6 0x27224f4cfcf085e 0x2bfc4f48f37203a 0x17b4400880513f6) (w 0x26f44e7858709ee 0x31045878def1dce 0x241c4c9854b06e6 0x20ba7a9cc2d116a))) (q (q (w 0x3bcc4e44fcf8f7a 0x2bfc4f44ef39e6e 0x17b4400880513f6 0x161c77389cf09ee) (w 0x30b445a8def137a 0x4dc3ed808b1de6 0x264c4af8f53024e 0xb0a4f4c9530dca)) (q (w 0x18847fa83170116 0x40646f6828d0db2 0x196c131824b0782 0x3bce7c889c89bdb) (w 0x26f44c9854b1bda 0x37b677389cf1bde 0x161c2da8d871f35 0x22d279bcee7139e)))))))))) (q (q (q (q (q (q (w 0x37bc4de8f371bda 0x20947684ded9326 0x1b946f6895e9e6f 0x29d480b8d9313d2) (w 0x3d943f849e9a02e 0x382e0ad8e0a9bdb 0x3b9c76b8ef3139d 0x257c4498e0b137a)) (q (w 0x405c6c986e51326 0x213450649e993d2 0x382e1e888151b27 0xb82779c08f2029) (w 0xdb41b9835504c6 0x202c02187349ea7 0x3e6e37289bc9ecb 0x1a4e349827f0c21))) (q (q (w 0x27a680b8a7513d1 0x40563fa812b114d 0x2df280bcfcf07ed 0x2e240d149e993d2) (w 0x406603d833f1713 0x68a80ec32f07ed 0x3e543b04c47988e 0x40862b785aa9f2b)) (q (w 0x27a26cfce611b3d 0x5c43f049e98dd2 0x68603681a09cc3 0x11ec23f84d308ad) (w 0x40962178b06a047 0x2cb2813c4311e91 0x39143084b2d87c2 0x40ae6028402a053)))) (q (q (q (w 0x1ad2150c3110541 0x6d2816c4e7064e 0xe32817c07b067e 0x144c2ff503187c6) (w 0x1f9e59f87e6a067 0xaf259fc68f1a31 0x3d2281ac24b049a 0x29027a4c437086a)) (q (w 0x2fdc70650378cee 0x40ee27e86b4a073 0xfc281ec33f07ed 0x291481e43f18e82) (w 0x167442d474189fa 0x114c313503f8b1e 0x3bee32e8efaa083 0x38321e3c3c71f7d))) (q (q (w 0xcfc62a4fbf87ae 0x73e2e281cea087 0x2d0a1f7c9eb07dd 0x411627e833f1ff6) (w 0x67a823cdef137d 0x2d8c2f5504982aa 0x34047114b638d62 0x1e0e3c182b09a03)) (q (w 0x1fba825c4410c45 0x188430f82730852 0x30fe03e8c3e8fdf 0x413637286531391) (w 0x1312827c8291e89 0xe22828cb4313da 0x1542829c29d01f6 0xe9c1b14ded9bda))))) (q (q (q (q (w 0x1ac2768d48a0ab 0x37dc2f584b919c2 0x1fc43b5811b0346 0x16d42a889fb1002) (w 0x415e37289ca9a93 0xb8282cc69d0c49 0x191c483505b874a 0x312c6fc505d91c6)) (q (w 0x23dc0518ab29897 0x2a662148a989567 0x416a6fccff70c45 0xd8a7fbc38d052a) (w 0x18cc4e4479b8f36 0x110482c505b939e 0x3fde1f08ff6a0b3 0x1c4482fc68905c1))) (q (q (w 0x1c3436886fb1af2 0x194c32a899ca0c3 0x2fbe1a38beea0c7 0x1b3234ec69d1cd5) (w 0xf841c6831d0622 0x1a843634e6b85c2 0x1be42ca870e8d8f 0x41962178af08b2b)) (q (w 0x2b7c34682730c49 0x287c58b871b0852 0x35e4170506793f6 0x3832834c6d10df6) (w 0x34027c1cf8310a2 0x17442fa4d018da2 0x20c2836c50120d7 0x5e40d8483187c2)))) (q (q (q (w 0x41c603c8d38a0df 0xf3413a8a6716dd 0x5640358dec94cf 0x41ce03581a29bdb) (w 0x23ca83ac07f0a75 0x41d2256c709095a 0xf1406a507789ee 0x40c614a9030a0f3)) (q (w 0x6a20dac07f0369 0x1c4c35a507b846e 0x41fe0a488e4a0fb 0x42066a688451985) (w 0x13ac2688695182d 0x420e1978fc8982f 0x290e57d8a431c49 0xa4712cb3d193d))) (q (q (w 0x394c1e440298046 0xfe21e4c3cf07a6 0x4c45c343d3948a 0x7462bb81d0970f) (w 0x33c06583232081 0x33e01c8cde8197 0x4162191c35303d9 0x1c8c48445778caa)) (q (w 0x337e3268fae9213 0x1a7233dc22f0cf5 0x18cc630469d8caa 0x5ae0eb816a9ca7) (w 0x3c92090c1d70241 0x193c61f4f2587fe 0x3d4e2908f52987f 0x2b2239ccfc50e71)))))) (q (q (q (q (q (w 0xffc7af4ac986ea 0x8a633882289ebf 0x32a7a4c3ff1e91 0x3f1463640cb8636) (w 0x2ca636a8b288637 0x2c2a71fc4eb1c7d 0x130448c4b0b8ce2 0x24666a68b4c8983)) (q (w 0x150a5a6c3c11501 0x5042d3836d0db6 0x18bc68c4faf8782 0x416603f8d38a083) (w 0x34f2743c7211d0d 0x1b944964d3d80fe 0x421e37289c8a10b 0x2c5c2f584bf1e49))) (q (q (w 0x1dac57988091a86 0x16d4428884b109e 0x422e6068b6ca113 0x3d2427380eb10e5) (w 0x350c58b8f330bd6 0x42243b58af31012 0x2ca4428884b109e 0xbec2ca85370dba)) (q (w 0x18046cd82f905de 0x16c02a85b50a96 0x2d4c4f883c519ae 0x540a3824d161e) (w 0x3418d85390332 0x314c1a98389053a 0x53c4f883c501aa 0x16d46f68d0d0292)))) (q (q (q (w 0x2f444008b9480b7 0x3b8437289cf116a 0x421c58c8fad16da 0x414a02dc05b0b6a) (w 0x366c0a382cf002a 0x51e1a98b7506da 0x9cc76e8a710c21 0x389c62e88d294e3)) (q (w 0x3e6a594c3a7161e 0x2de4845805b1bde 0x335e28d847c80b7 0xf440ad8a031415) (w 0x172c2c785f49a87 0x389e37288b49bdb 0x421c7cd827b0f61 0x2f3443847b19bde))) (q (q (w 0x16d447287410292 0x26fc44a89d711ae 0x30343d84bcd87a2 0x42145b6805b195a) (w 0x1ec61268b0e80b7 0x16d483a84f716e1 0x2c3c68f4f499f36 0x241c46a8dd520b2)) (q (w 0x2dc419d86e506a6 0x1c843788629039e 0x1bc43358d8b1e92 0x362c7a4872108b2) (w 0x280c69e41cf995a 0x73e0e783d102b6 0x23543de8a9117c1 0xcec5ca8a43101a))))) (q (q (w 0x26f44e788b509ee 0x73c58c8fad0dca 0x37bc6568d8b06a6 0x1b9483289bc9407) (w 0x6b2521cb7b209a 0x23943a0814910ae 0x2dc47cd83d10b6a 0x2c6451181d30266)) (w 0x73e0e78a031486 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,56826646987983072070380302455355416580),(4,3874408230946910919270644692721797),(5,207993875794555023565875363844),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,981897982155915292),(20,2292169806059954773563903186214917),(26,66800826099900788803485832),(27,31133418915280303409061913),(45,9187235201279215599636),(46,1035941177416278159),(86,47193029724323313617874886896212115460),(98,4422080338314117699579800034803847),(101,69823804974946434722029711),(103,108313439338637),(105,1040433780048076967),(106,279245718563225617),(116,1035950524204638342),(123,815204864639705113),(126,7342691439533838475398),(131,116010960257179),(143,810733705034899477),(144,15717068780757343856017412),(145,7895918079571503816727),(163,569516498076514531763534659736),(178,1540282755445940231),(181,16321605477540953080250372),(182,767606847874518221258622173202),(183,212945636025492529259076435972),(202,131957436063921),(208,10330505457795518857223),(218,2693494877130267500564),(224,62870636581021727692275848),(228,9224371956933029240979),(231,41376765076741799416706931920858325012),(232,1004404982089474194),(234,1396198901773951014),(235,548888),(236,968389381894627481),(239,1441203012210237461),(241,837758051981418645),(246,959366238378991749),(258,74961333834901890245099640),(273,549707643026093256057979797638),(276,279807395833728110513388732462),(290,968374537145360519),(291,4058752127208505458726),(292,20871757879),(303,1387164214124453908),(304,194071185047614),(309,98967590600869),(310,94569275629700),(311,1013428127752904902),(312,98967590576260),(321,10846928735012546469894),(322,10847144907794660253702),(323,10847144912193109417990),(333,819750800968704134),(334,1035923583082487942),(335,1035927981128999046),(336,1035927981732978822),(338,7859209291242790887558),(356,5838725145),(357,544992731194376212),(358,32038784983802034472189980),(361,3006791),(362,923348437818286213),(365,130579631866318395575762992),(367,51681207705622),(368,102266259734690),(372,13577312605488242360365),(373,402943173672859393384863905456401867415558),(377,905323041642455173),(378,140749636509869),(379,103366241173637),(380,11275640973),(383,72544293924463971663061140),(390,9961593115210722435078),(394,557135889458790364289495687303),(397,100617461874836),(401,959367338091946117),(405,14610330271413866733609),(409,121502746542108),(410,152464114477142015958780081212700852887598),(423,131953274978448),(424,1080987069898621072),(436,472950223430474610530191581320),(443,2292169806060729590862042806558728),(444,3800277003554703794198),(447,421967749342159459622661945971799740268548),(458,1878035133500973082),(464,67102098387169056237207694),(466,75564874335441879278280861),(473,11363433064927097757716),(474,16643981397),(475,851279847053607069),(477,103915527094429),(478,72541747719780215866728457),(481,23690199102),(483,1819512527802261548),(484,32040297639329678275895302),(489,436900846270644272),(493,210013029621791),(496,860288145685758111),(499,12819284126),(501,1126023616867565729),(503,14906410421716219461676),(504,34156139369251541321482288),(506,495449291163623449),(509,1441185969645887505),(512,887298196832829572),(513,896305396087570564),(514,950348591616016516),(515,124804368744580),(524,11953868506667541897220),(525,11953940565911115702276),(530,112163609419908),(531,116561924366468),(534,1612350795918467145),(540,12027664488512367419431),(541,12027736546106405347334),(542,12027736550504854511622),(553,963883583378350214),(554,1035941177416278150),(555,1035945575865442438),(557,106398090171965078204244041),(567,3837386668332997222408),(577,15053020595190753755202),(579,923326993851793540),(581,106397573658627413568462856),(582,932334193106534532),(584,508963389050642505),(585,986377388634980484),(586,508963386902937648),(587,119860593524899),(590,99135754550044025355288644),(593,111225344864159681416372293),(595,129661279064764051601522700),(598,1153058959668248785),(603,1126032413833306332),(604,1585329197751640141),(608,188022327484495),(609,1612345848116158543),(610,1261030437329993745),(611,13209454081026391023695),(616,1860048774350102601),(622,70126220951341722898841734),(639,2271892346101135253292025345753104),(654,1819512527466668073),(656,12617949347),(659,123160269340830),(660,13208364209366676987945),(667,981902380739747986),(669,3579091732646768836616),(684,508963939410173993),(694,1878052727834763290),(696,1040449725516660871),(699,1085494517682479270),(700,8560329705974398263431),(714,129757070459037),(719,77380144799411770892746909),(747,119988581118654520838250505),(748,117111411613843),(750,1040442026922156167),(754,12987016787982040137801),(759,11806740463773598007344),(760,123709353918612),(768,1884387),(770,61150491679154695724429164440912732168),(778,886432171444096440866301599782),(780,14228717640),(826,1261038133911388179),(827,131957435981998),(828,1044949476249747589),(829,8302003224201131188381),(834,1639370194458083372),(837,131957301805228),(841,13208377720715449131055),(845,13503521126143398363182),(846,1085494518957596873),(850,131957436235982),(851,131957436039342),(860,9445858998153324757169),(866,207264452165712),(867,77380144848956864553672879),(895,7785372775352454250637),(910,968389378672681031),(916,1751936540138848260),(917,53332622934078),(918,1769950938648330244),(919,27716730935),(920,3449113),(921,1751958533056086060),(922,1823994134176776196),(923,1842008532686258180),(924,824258248282652820),(925,188572754436151),(926,31435871731111196889497625),(927,34155733401264832295256072),(928,508960090515554321),(929,436900846740570182),(930,3318025),(931,3350793),(933,3318029),(935,3318031),(936,3350799),(937,3481873),(938,3547409),(939,815239503753126021),(940,193520556793885),(942,15053002578593220976646),(943,3350807),(946,2629913),(948,3514649),(949,3547417),(950,1013428127954018457),(951,3547421),(952,3383583),(953,3547423),(954,60479448268848),(956,3252519),(958,3350823),(961,13023869716791220797448),(962,3481897),(964,3547433),(965,262474118076930293647676858374),(966,14352044320389790793794),(967,1783483730447679532),(968,14499618272979467206722),(969,1819512527466643500),(970,1842030525603495980),(972,152458630924802334858062705820768063848457),(973,1265544484197007380),(975,3547445),(976,2548009),(978,3449143),(981,3547447),(982,12876304794493026664514),(983,99135754568056224505602065),(984,103915996954791),(990,3547457),(991,3252551),(993,3318087),(994,3318109),(997,34155954825245761330159633),(998,3481929),(999,3514697),(1001,14942340130748496445506),(1002,1860038329325281306),(1003,14610298737421724516418),(1004,756685010740740136),(1005,80273342496868),(1006,900800198816596040),(1007,954843394345042004),(1008,1080944183911415920),(1009,594245072100710509292062048272),(1010,3416405),(1011,187468410421256),(1012,122060220833942),(1013,210562986991686),(1015,71939646596776401702412310),(1017,963850593599782998),(1018,819735405523927094),(1019,129757137567931),(1020,1008928926910234782),(1021,1035908187637710950),(1022,12950091770787864870978),(1023,684627416702812184),(1028,3514721),(1029,1008886589873487968),(1031,3416421),(1032,31133566412661804285370376),(1033,3449191),(1034,3481959),(1037,32946918338680239438708780),(1039,465524889391372461626040720308648997437444),(1040,810728206269186100),(1044,3481969),(1045,657604719426961424),(1048,8523220015354494574742),(1050,3449209),(1051,123709354033300),(1055,14698586312),(1056,8301994210401719582854),(1057,109959283810345),(1058,3137905),(1059,815249400364433545),(1067,725163654659670032),(1068,116010624778388),(1069,1117012568181407864),(1073,1477313184029876291),(1074,7268841412844082880644),(1086,1085494517078286505),(1091,815235655193903188),(1092,170430141227039),(1100,10920940921525658525704),(1109,238048428613654),(1119,4706091024657542299553403883536518),(1125,711649014467035166),(1133,959367336615452819),(1136,8560329705973458739335),(1138,53332152868886),(1140,53332152868889),(1142,62870599741582824055120008),(1143,210560637919254),(1145,1153058959668248780),(1146,1153045213960700052),(1148,1153045214430617760),(1150,188026622558295),(1152,108203325431501441642864647),(1154,1040449724912705683),(1156,1085495068646285488),(1158,1153045213423829152),(1159,123709488275604),(1161,25636487227),(1162,197369921331294),(1164,14093816931553764818988),(1169,1153053461103419540),(1177,13577312602188096856112),(1182,1080968925809049744),(1190,122406174390860263425384454),(1193,1491011),(1194,126451958226985),(1202,1002816059063685925770140729350),(1206,66527433310268),(1208,7859069664260307075112),(1210,8892344063958369771673),(1212,1736825),(1214,1080990366486618164),(1216,140751784255693),(1217,905316444572688534),(1219,824258248953725061),(1221,1116972980930379896),(1228,99135754491495030840434713),(1236,13577312604388730732585),(1243,15089828501747556081668),(1249,14610330274165867102252),(1254,544992735825420310),(1258,14905478176593219559468),(1262,436900847075950640),(1264,1585320400853270605),(1266,175925887426591),(1267,1540287703718486089),(1268,761166618121920597),(1269,222108462866476),(1270,2892057),(1271,99517413433477),(1272,104465887043734),(1273,210013029589023),(1274,69521167673649411661299865),(1275,3468379737509561810952),(1276,1085494515534733448),(1277,3383639),(1278,2810185),(1279,15053034108739421585474),(1280,3383607),(1281,5050768176381581783351733977948180),(1282,279253415144636436),(1283,270242367599198228),(1284,1071984270166614182),(1285,1261055728110739476),(1286,210014305050686),(1287,1080962874736451636),(1288,1265559328744988697),(1289,154487692648470),(1290,423386195406536712),(1291,51682885484566),(1292,138003474981012),(1293,1153051261744619668),(1294,1080963974248079414),(1295,3383679),(1296,689133764974657566),(1297,5838921759),(1298,1013428127551529110),(1299,10330559503190271901704),(1300,968391031363379333),(1301,1013402835562471559),(1302,990909030104211609),(1303,140754200109225),(1304,4169419057209629024276),(1305,905316444572688532),(1306,9998612718994336612418),(1307,194070111248406),(1308,60479649857628),(1309,508963389252026448),(1310,31133566520765789206003734),(1311,436900847076171846),(1312,8560329705973257527465),(1313,616566985609284363231143845929),(1314,176478126587984),(1315,3579091732649117876255),(1316,1932097572764876880),(1317,1724931989905834064),(1318,1040449725517078678),(1319,1013428127752511641),(1320,990909030104408265),(1321,999917328266420359),(1322,25636356151),(1323,6308741168),(1324,1008872844031746144),(1325,2629943),(1326,3691380774),(1327,57429843203460139597349006),(1328,140754200436937),(1329,689132662241525788),(1330,990909029768831124),(1331,4169419054460850004009),(1332,9445818456959310438560),(1333,7464798319496271834376094674976816),(1334,7379386762146062336052),(1335,1040442026653720711),(1336,50476822428524566930915369),(1337,6715303975492518330420),(1338,16711753897),(1339,9150274193224595308596),(1340,8855126288044705611828),(1341,226505905651792),(1342,262470492037476332793191841836),(1343,824256599686299783),(1344,103366241001619),(1345,117110606307475),(1346,33249297426092078395867158),(1347,7933005284632488460420),(1348,120960709206164),(1349,72846082571931021915398279),(1350,855784545856987271),(1351,140752186679453),(1352,21476401200),(1353,117112082505876),(1354,23689936944),(1355,32040113316021723254480940),(1356,8560244123832280973383),(1357,105015844151461),(1358,3416373),(1359,1153054010523623612),(1360,1153054009516851357),(1361,968389382095757447),(1362,1080947481573662744),(1363,100617461932180),(1364,855784546259771542),(1365,25703202864),(1366,118210789007510),(1367,25637412919),(1368,725163659088871452),(1369,1044928033222500424),(1370,109959283875945),(1371,1013428126947205270),(1372,3383655),(1373,116010759012502),(1374,123709756727450),(1375,1153045214564843725),(1376,1126032413094748317),(1377,9445818460806795600041),(1378,176479200403518),(1379,968358042658701342),(1380,7932991765037983121540),(1381,1040445326731427912),(1382,391847256468676633),(1383,1612350795918270505),(1384,13422362677),(1385,13423247432),(1386,14362001461),(1387,959379434061930644),(1388,7416307274094698725521),(1389,96723511387634440917876796),(1390,1157549363880935602),(1391,20804198438),(1392,27649359932),(1393,4026982438),(1394,2531625),(1395,2629929),(1396,1008928926440472731),(1397,554661822473859659052858130574),(1398,10200981528),(1399,12080840728),(1400,3800466176181476450345),(1401,3449175),(1402,959370086871089305),(1403,25300811831),(1404,136904701436071),(1405,21475229727),(1406,227055460081734),(1407,3449161),(1408,257520848090887012944982867976),(1409,5030626909475928572693020187893799),(1410,31435650401713008532832264),(1411,1612350795918647366),(1412,51681207705638),(1413,18777556473199826381419965279472074758),(1414,2150190453584585897409895756611588),(1415,103915996954786),(1416,3449129),(1417,6678505073388205277318),(1418,100617461989524),(1419,188022998622278),(1420,10201243672),(1421,120410952949917),(1422,21475287088),(1423,124258908332179),(1424,53331683164191),(1425,6510215199),(1426,3514711),(1427,1035946125218201747),(1428,2497940746114583981804211429263576151804796976),(1429,89464680070535919931039782),(1430,6752283043033209102486),(1431,100617461932165),(1432,64987621932496274090868764),(1433,63476206507170135196876932),(1434,23689936956),(1435,436900847075967036),(1436,1585329197751697481),(1437,175929444081695),(1438,2695465),(1439,13208377720715449393225),(1440,153941761531912),(1441,1585329197751713809),(1442,810731502521982997),(1443,1787965337157812228),(1444,99135643779503741924089881),(1445,959366236432547868),(1446,12147990675),(1447,131955623329893),(1448,900819989153259574),(1449,103366375415972),(1450,981897982156111924),(1451,34155733401264832295149588),(1452,99136086609449551411879961),(1453,31435650392705809278074888),(1454,99136086640987943144570948),(1455,99135754459968184181399577),(1456,131948442361897),(1457,34156213174255431157792848),(1458,13023869734385554604100),(1459,34155881083315910609543238),(1460,123709488275652),(1461,75566055071195379098968221),(1462,13422469192),(1463,10920981453922841731110),(1464,16107044949),(1465,21542395942),(1466,103366375415941),(1467,99517749108884),(1468,1474645),(1469,16712081640),(1470,12080291892),(1471,27716411430),(1472,2695449),(1473,180871340654600),(1474,900799097895395409),(1475,66497856775238581711151237),(1476,279249566853939208),(1477,756683907134595081),(1478,66498779207020608142491780),(1479,93695551328666361425813529),(1480,3394583752915957219336),(1481,2433305),(1482,1585320400987529245),(1483,279249566853939220),(1484,53198639737299335484866695),(1485,53332488675398),(1486,6715317457704702353462),(1487,6715326459403781218327),(1488,1261048029516038149),(1489,1261048031395127301),(1490,12987016795678822875185),(1491,12214255669),(1492,12215287862),(1493,15053047628335000698926),(1494,463924093772029977),(1495,226505905651804),(1496,176473294159880),(1497,270242367599198216),(1498,1261037034399662085),(1499,66497856775239681491239059),(1500,180871340670984),(1501,65894390187793823386845316),(1502,963862685744357416),(1503,54710461135144919353180308),(1504,62129319690288),(1505,14227767349),(1506,4868332964281059952614886513688712),(1507,9187528003976283455560),(1508,66499000599473590939918484),(1509,716156463458951304),(1510,4868347825001734125625653367914520),(1511,25636298783),(1512,227056735281246),(1513,8855391971833539076169),(1514,1441214007326769169),(1515,210013231177783),(1516,8302025743298779676831),(1517,120960574455877),(1518,8302025743298712887456),(1519,118211795779732),(1521,34154847844943360432480276),(1522,89464347903039054343880729),(1523,89464679944432381115809817),(1524,123709756727494),(1525,12618036865012607475737),(1526,7822122132367738052740),(1527,72845455265533977341075592),(1528,210014305050718),(1529,2150128559605231334346751075393563),(1530,34156213156235533949059120),(1531,3137895),(1532,136905372795105),(1533,136905372786913),(1534,12819210398),(1535,118210789040275),(1536,9150553435095270719608),(1537,900799093062967305),(1538,109413689344135),(1539,13208332683068834390054),(1540,34156213174255431560249392),(1541,31435539689719520391888904),(1542,16711999689),(1543,71937838568131166416920721),(1544,34156213174255431560069158),(1545,1080990362527146085),(1546,119989097627488584571437060),(1547,4169432582853663203376),(1548,91819959591047),(1549,66498779297103047728365716),(1550,423386197419876374),(1551,9445818456959444705440),(1552,9445746393866908729503),(1553,9445818456958974943392),(1554,1040455769877504071),(1555,70428452356703584127434902),(1556,100617259638807),(1557,87971199107205),(1558,99516809453721),(1559,1040435979809603759),(1560,959350843336884357),(1561,1035937876733272169),(1562,1080990368634101844),(1563,8855401035659521876039),(1564,1044962122310688903),(1565,959382182505652377),(1566,99139185693982980500168729),(1567,12101573059248096878609),(1568,124806717800596),(1569,968391031027835033),(1570,72846340934458086889406640),(1571,31435023117832309941911560),(1572,1013430327111630998),(1573,131952670613609),(1574,1040432131183132807),(1575,8855256897381701705751),(1576,824258248886698134),(1577,100617462079638),(1578,4169428083101185572912),(1579,9261089783251350077590),(1580,963870386419851397),(1581,4169428083101185572905),(1582,4169428079252760559647),(1583,100616455241791),(1584,13577312604388730921008),(1585,131951059410985),(1586,210560637960240),(1587,66497856797758229383905413),(1588,9150490359409638965264),(1589,123314344747336099095494722),(1590,824258248483979412),(1591,1116971880478548009),(1592,62128715653161),(1593,8892371098750474584199),(1594,4016352904779426658705620790739079),(1595,14942159953224739758086),(1596,954848893111279751),(1597,104465887043719),(1598,140751784026269),(1599,824246703410585748),(1600,66527433310256),(1601,9445818456959444811983),(1602,137454390231218),(1603,900819991636017215),(1604,12080586852),(1605,1474681),(1606,900818889641631796),(1607,193528878342238),(1608,11843278096073809510436),(1609,14094443002827449352254),(1610,118211593429015),(1611,21476384816),(1612,1616826354777767958),(1613,66497856869820221669744788),(1614,102762421323924269040902169),(1615,99136086640987943144554504),(1616,131957301805221),(1617,140751247286460),(1618,1153042463503851688),(1619,14647012062339038109700),(1620,1540278906014343187),(1621,12618036865012607426579),(1622,12214509622),(1623,210013231210558),(1624,123314603042287727034376258),(1625,64079746868077093224218708),(1626,129757137567923),(1627,111225344864159682825683021),(1628,138003139313814),(1629,1261023840260128773),(1630,130568157950968302156636208),(1631,175929444237353),(1632,16644735060),(1633,1657386792460812336),(1634,136905372737705),(1635,7932901679850289528979),(1636,968373436358566035),(1637,1080983771162443888),(1638,8781690634858913194150),(1639,99135754586070623149162501),(1640,999917328266616967),(1641,89464348038150891455676424),(1642,117661972078678),(1643,8560302670631597645960),(1644,176475777458198),(1645,1396149973036507155),(1646,136347026006057),(1647,1657391190910001193),(1648,193520556793941),(1649,855784545857036423),(1650,89464348029139843910148101),(1651,140752253845691),(1652,112163609419941),(1653,990910129817165981),(1654,117112082702493),(1655,1661881595122647120),(1656,8523395679379461947524),(1657,13208337187766832390185),(1658,1720435537305067551),(1659,991299),(1660,227053312335894),(1661,14362288214),(1662,67798091991572551582523688412303081520),(1663,64080743203954847623815303),(1664,14094443012725336236126),(1665,117112082899145),(1666,990909030104211589),(1667,9150589481488032718968),(1668,74961333861926786544353400),(1669,53331683049503),(1670,423386195406536724),(1671,1396149423549374502),(1672,886440029462153668466274345064),(1673,1040453574143320214),(1674,66527433293872),(1675,67962582286406772106685809587392741382),(1676,13208364209916567281737),(1677,21476384830),(1678,1261048030589820950),(1680,968389382498754719),(1681,1396149973036556313),(1682,122406174453919455710953476),(1683,119860593524836),(1684,544758000333995134208894566557),(1685,968387732626989206),(1686,8560329699926614810760),(1687,25635987503),(1688,210013029539887),(1689,153941627314184),(1690,1040449725718405270),(1691,51681207738397),(1692,31433842382078812268691464),(1693,1396146124343336982),(1694,84628017435285879810891796),(1695,886453928013460628651850924055),(1696,1612345848115896367),(1697,47832447000596),(1698,18858582120),(1699,980480551227314684194674253890),(1700,18777495616066588676015357297772642325),(1701,9445723861023552995476),(1702,25636462686),(1703,25636356155),(1704,36558131129543863999969552932295352328),(1705,7748142940296344128765738736795692),(1706,99135754491495030974652441),(1707,210030344020047),(1708,207993875794555024665588318212),(1709,108312969494662),(1710,1261048030589820948),(1711,38219666111918883185151430578186289254),(1712,7859128208855432986724),(1713,194065480204296),(1714,3088713),(1715,8117535783463230546077),(1716,170427993546777),(1717,7932955736241568268447),(1718,118210788769887),(1719,210013231112254),(1720,7932816107058785976420),(1721,855784546460033047),(1722,18858360887),(1723,1044945627757215825),(1724,8892375605650314944687),(1725,981902380337037398),(1726,31435650401713008532815880),(1727,116561655144520),(1728,3837202016899514548232),(1729,27649359920),(1730,16712081639),(1731,23690199095),(1732,25703202876),(1733,2040049),(1734,968389382095954055),(1735,959382182773817476),(1736,136353669906533),(1737,233104049233982),(1738,66498484090639526938181777),(1739,1153054010523426989),(1740,70126220951332925597876358),(1741,846777347407708328),(1742,1540282755445891091),(1743,3800421132488084480022),(1744,67103316034419602213765266),(1745,72845455265533977341075596),(1746,116560447184950),(1747,453139855414624048510868332552),(1748,62129319632937),(1749,981897982156275909),(1750,8043739798320541401236),(1751,20804198422),(1752,6510051359),(1753,2941239),(1754,14942340134597927993410),(1755,14610298741271156064322),(1756,27716862014),(1757,1035890043413520425),(1758,140754200436967),(1759,8560244127685135638726),(1760,53332152868912),(1761,508963389252026460),(1762,1121528812125200541),(1763,163279154626568),(1764,31433842382079911780335624),(1765,60479649480735),(1766,508963389251649567),(1767,508963389251592223),(1768,959367338091905157),(1769,959382182505652371),(1771,122060220809287),(1772,130305551278212),(1773,12101960372664677203976),(1774,10551960978765486694414),(1775,170434436251703),(1776,7674638256168252850309),(1777,175925887344657),(1778,1585320400517718047),(1779,3088737),(1780,1585320401457192977),(1781,515044718053547161499015979150),(1782,1153045214363517087),(1783,2040033),(1784,15680241429891131244592),(1785,981888633085845650),(1786,824256598612541575),(1787,436900847076171798),(1788,8855482117502895767718),(1789,968373436425642131),(1790,1860043277261791305),(1791,968382783818088601),(1792,63778253305456582278062212),(1793,69521167673658758919274630),(1794,66498779337645340180627590),(1795,720663361822457991),(1796,87421443252359),(1797,197369921331255),(1798,1720437186975481918),(1799,1720437186975506463),(1800,34156213156237184021954608),(1801,7859137233649155645572),(1802,995348850271772694),(1803,108313439436965),(1804,87971199090823),(1805,968361891486441620),(1806,117658348167263),(1807,131954818097257),(1808,815249400364433540),(1809,1121527164670107874),(1810,89766911538974567040581640),(1811,10469679132),(1812,227055460081686),(1813,6752265023136403062824),(1814,118211795796118),(1815,1121514519010975892),(1816,7859128219301800099880),(1817,188022327271455),(1818,12618036868861838041110),(1819,21475328031),(1820,14130714927699797540944),(1821,120960574963781),(1822,120960709206212),(1823,4169432582853663203336),(1824,1153051262080164028),(1825,8264857501485405077600),(1826,24092983358),(1827,968391031162069127),(1828,9445818456959444656288),(1829,8892375574860163776647),(1830,7416406367030597566612),(1831,120960574963845),(1832,1121520017173348512),(1833,13577348635934797389872),(1834,53330005327903),(1835,508960087898136607),(1836,887312492832915590),(1837,175925551824927),(1838,12544222866020157857817),(1839,436896997308817433),(1840,72541415930626955229036656),(1841,9445818456959444811977),(1842,990909029500035205),(1843,8892344075504718184593),(1844,66525352976425),(1845,348489191426448074502500003894478792548502),(1846,5903647236803349586053),(1847,5903665252851260727429),(1848,7859249834636969386117),(1849,981901280825409620),(1850,905316444102901908),(1851,1126029663510429853),(1852,1697904892972556313),(1853,7010555477762455486575),(1854,131957436039345),(1855,66497856775238581711192197),(1856,118211594543254),(1857,436900847075909663),(1858,118211795853460),(1859,136904701649097),(1860,21475328055),(1861,117112082899092),(1862,34088887443478),(1863,175926021529617),(1864,226503422304287),(1865,116011228913814),(1866,25636487223),(1867,210014305050679),(1868,812149115788747784043698135065),(1869,122060220809351),(1870,131957301747884),(1871,999917328669024391),(1872,999917328669073543),(1873,122060220833927),(1874,8523395679382683246727),(1875,16712007905),(1876,118211594215559),(1877,257517825001475639486164705288),(1878,29058588694),(1879,1153045214430625887),(1880,1085497815747567748),(1881,1261048029516054545),(1882,2039913),(1883,56631157514281),(1884,1157542215377395865),(1885,1040432131384615062),(1886,118211795853513),(1887,117112082505881),(1888,118211795460249),(1889,1080973868241920017),(1890,215421516141055859897210675204),(1891,138003609215111),(1892,1013428127148531847),(1893,103366375415956),(1894,68010305583082145873928345),(1895,170430141227033),(1896,13577312605488242302993),(1897,495449291633590334),(1898,32989040214038),(1899,16711999657),(1900,900782054793936963),(1901,2695489),(1902,13577312605488242360361),(1903,123709354033348),(1904,16712081609),(1905,122060220457095),(1906,72845344589573134576918664),(1907,16712081577),(1908,968389381894381703),(1909,1117020816129196073),(1910,8560329696078257004680),(1911,64987400661665223802036359),(1912,10330568516986596392967),(1913,1040442026183917703),(1914,990910129817165977),(1915,122060489285782),(1916,100616455241875),(1917,8523301086195570999432),(1918,905311496300576903),(1919,9445746397716004733009),(1920,959366238378950809),(1921,108312164221061),(1922,968374535467376775),(1923,1008928925903593630),(1924,1040455223410417811),(1925,886453928013460628651850924038),(1926,206716307120201),(1927,981897982155882520),(1928,1013429776953188487),(1929,508963389252026441),(1930,1860034479021023257),(1931,792726454291046533),(1932,999917328065290393),(1933,1013427028241260745),(1934,12027736547755672788998),(1935,1040455223679312073),(1936,188022998622230),(1937,210014103625815),(1938,30830486416546749686530052),(1939,237502095745086),(1940,23019053087),(1941,262472003526792244406432153644),(1942,1013429776952729733),(1943,1022438075987951764),(1944,1261055726500126728),(1945,193520556818509),(1946,64381498707634834069553192),(1947,15200626083974682845201),(1948,1157562007659872340),(1949,252559716987521837668862312452),(1950,1035927977974374454),(1951,67708074141689837486588054),(1952,4169428086951623770150),(1953,279807698175895012606894129200),(1954,111225344864159682557190192),(1955,1008926177124515936),(1957,14906410421716219519017),(1958,71939646596761015184359593),(1959,13503521126143398363185),(1960,32989040074774),(1961,846776247426293908),(1962,990909029500002437),(1963,8781690634857772146857),(1964,1071983720075411495),(1965,963883583378350217),(1966,89464348029142593159110664),(1967,262474119257666047147497807878),(1968,87971199082632),(1969,1396172513494884393),(1970,1002799137054100239357063610372),(1971,99135754595085519656919108),(1972,1540282755446136851),(1973,1085478022457639057),(1974,67102725612504056029503623),(1975,120960709206149),(1976,123709488275589),(1977,999917327058518166),(1978,6752283041383941660825),(1979,104465887043750),(1980,123615875086332472095555588),(1981,1842030525804879918),(1982,8560104494653659881605),(1983,1012738319093439244299231444996),(1984,1010274528383745101083930279995),(1985,4169428083101185531945),(1986,824256599484260375),(1987,3468379737509964488712),(1988,227056735281214),(1989,999917328065093785),(1990,1035941177416278183),(1991,1441181021038223381),(1992,508963389251969097),(1993,495447640218460182),(1994,1265568125979009046),(1995,59485062437010571816014483202435497988),(1996,508963389251911711),(1997,15033172053),(1998,1720563080452825167),(1999,846849518089057877544653094918),(2000,8301850077071500615828),(2001,6004321182859828938078344638955526),(2002,89464347790445215033270289),(2003,111230030337156604477898832),(2004,93695846661227923003334678),(2005,13577312604388730732561),(2006,100617461932185),(2007,14295670941),(2008,8560329705973257527431),(2009,1387137825308483604),(2010,1720437186371239983),(2011,59847953106111429574983815),(2012,210013029638203),(2013,725166961448943632),(2014,12752183459),(2015,1720437186975481887),(2016,6678446520544795213854),(2017,1035947774888738918),(2018,12148039828),(2019,981897982156013608),(2020,1819512527668027438),(2021,6752224486340569366628),(2022,824246153117728868),(2023,3023169),(2024,48664909452135469047595036),(2025,9150301217023463555192),(2026,1085469776657326242),(2027,544746211536186300568700092561),(2028,59848285192545700758487175),(2029,761192458859872272),(2030,1040432130579153043),(2031,490279570148915054280358805576),(2032,8264965591174996852832),(2033,15089819494548301324294),(2034,436896998315237398),(2035,57732960210176722196512927),(2036,7822243731756700311687),(2037,8892344075504718569632),(2038,13208693008427788361832),(2039,108205613165573941303795816),(2040,100616253898804),(2041,9150409306713055330424),(2042,616563963369094323334083297414),(2043,41543060570417834259477853543242899606),(2044,9150287705672744869909),(2045,13023910283276955811888),(2046,8264843990133075779605),(2047,122406949266701350246432772),(2048,5829873772402676318229),(2049,235303072489566),(2050,188573828309086),(2051,136904701649065),(2052,8892375605650314879142),(2053,8892235963271715520648),(2054,9445818456959310102673),(2055,74961702855362755492569208),(2056,8892344074404334141599),(2057,77380144848943670346776751),(2058,55012803184930330922893340),(2059,24763678768),(2060,4169292957517695074321),(2061,5645383803774993989662),(2062,175929444253743),(2063,77380476908360742349750425),(2064,8265145769249046364316),(2065,70126184003803232857030790),(2066,13208377720165559361609),(2067,17614096576439607659686152916426702852),(2068,495453140528119846),(2069,7342628397935618048132),(2070,13577744987886713684072),(2071,4169292956418183430161),(2072,8523220018653901873302),(2073,9445818456959310471328),(2074,127555161366691),(2075,594283460735034212017019142313),(2076,1616854395545960510),(2077,111225344864159682556985361),(2078,175929444253713),(2079,1117016417478754424),(2080,13208364209366677250121),(2081,4169428083101185572881),(2082,4169459613798484394001),(2083,136904633532512),(2084,1261055726500126740),(2085,8560329705973861654694),(2087,128452537793668148296753200),(2088,34155733495824480477544465),(2090,1387212592636002324),(2091,876629),(2093,1080990362527146084),(2094,92369916469353),(2095,1085497814807855266),(2096,633898146455076184830179205282),(2097,1085495618804056136),(2098,3800466176181677776937),(2099,8377402759258717191172044924370999),(2100,75868987556423628141985954),(2101,9445746396615688183967),(2102,9445746396615621025951),(2103,824246703410585736),(2104,31433842382078812268691473),(2105,1261030437330010119),(2106,29319919473868719998050324),(2107,34155733495842073737371668),(2108,860210070494019601),(2109,5792966772361092276360),(2110,111225344837133135849709616),(2111,83019638169655),(2112,508965588745044016),(2113,14905478176593420918833),(2114,11274985512),(2115,15435874389)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695527,get4 s2695527 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695527 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b9445a8a951729 0x3e6c19d83d1152b 0x280c52181cf16e2 0x280e6dc87b2839f) (w 0x73a521d065210d 0x18f44eb41cf9bde 0x73c8424be18c9e 0x417a02dcb7900b6)) (q (w 0xeec38687110df6 0x27a682b89e8839f 0x27a268fc07b0349 0x2c8c46a49e98c52) (w 0x36144a74dd582f2 0x27a64f486f49e93 0x17147df405b80b6 0x1be42c7901ea09b))) (q (q (w 0xd4c4818b28a0a7 0x415e36a838c9653 0x1a9a807c5cb201d 0x3f6423e862509b2) (w 0x1366224829300ca 0x11f202dc05b0769 0x357449b4fd9811a 0x1a543478f24a0b3)) (q (w 0x42264f583f6a0bf 0x17ba845c2ed0d65 0xb4c34d508d84e6 0x3743a987b8a11f) (w 0x22e46a488a2a123 0x2a9c08b88bb1152 0x3f9443c48a98216 0x3ff40858aa71152)))) (q (q (q (w 0x3b1465648a98292 0x22e608b811b12a6 0x2b3e13d8c99159d 0xc6a64cc0791711) (w 0x1bcc38f8aa71152 0x239465648a98216 0x22a458c835f1172 0x22a602d8b791f36)) (q (w 0x387445cca370bd5 0xcec5944a378a96 0x28dc4959047138a 0x123c22b847709ce) (w 0x385c38086dd0a6e 0x37d40a4817302f2 0xc6c5bb836d108e 0x152c5bc8353162a))) (q (q (w 0x362c02d810b0a72 0x22a43798c0d0c02 0x8dc5ce8df688af 0x27c0d781b30292) (w 0x18dc347904510c2 0x16d448f896112ce 0x11bc30587748a6f 0x2bc4033809f18c6)) (q (w 0x288c0a48bcd035e 0xf442da819911ca 0x217411881ac8c17 0x288c3a081491186) (w 0xf44305893511ca 0x303408585b50a6e 0x19c23745379dc2 0x524567446f835e))))) (q (q (q (q (w 0xf4419d863708de 0x24ac4ae89bf138a 0x42c7708c0d0a6e 0x115e22b88a900b6) (w 0x299c5b78d251f91 0x20045ca8e2688df 0xc6c0a4855113f6 0x5e47d6854b1c3a)) (q (w 0x2de47cd810b0636 0x2db229bc8a900b6 0x42146c28cad1486 0x3340428c748c17) (w 0x1f8462788751f76 0x2c0427b84f91996 0x1c3c2ca857d0b52 0x302c17782fb0852))) (q (q (w 0x104c03b86d504da 0x4841b682f90042 0x74c1e08c2d1502 0x5241af81990216) (w 0x2a52066cb6102d2 0x285c0668b710676 0x32b45b685b507a2 0x14dc7cd90850c16)) (q (w 0x16c454845716f2 0x296c1fb405b876a 0x48671282b0819b 0x1cf202dcdef00b5) (w 0x3e0a177c27b085e 0x1a5c3ba42fb87a2 0x16e02d83b48827 0x115e1a98179177d)))) (q (q (q (w 0x167481f900f183d 0x17e4289900e8a6f 0x14de11985370bfe 0xb0a02dc9e900b5) (w 0xee45878fd50512 0x16c1da45959d96 0x16a65878f5280b7 0x24ba305c8431249)) (q (w 0x22a64aa892d0c5a 0x27a6319863b1269 0x210c30586451259 0x1914328892c8c17) (w 0x28de6f68d26942f 0x290e2c785cb0bf1 0x26fa02dc6e100b5 0xf1438d4a5994b2))) (q (q (w 0x189436c868d071a 0x154421481490c46 0x16d44fd8a1f162e 0x2a561858f3a94cf) (w 0x2b3e449862d1129 0x2c0605189f90b51 0x2ca65878ce705c1 0x2db6483862d1215)) (q (w 0x2dbe322862d1329 0x2dbc4c986391391 0x27e47ad8f4c96df 0x2aca4fcc2d90d3e) (w 0x2dc631489070c8a 0x1c325bccc1320b5 0x170c7924b958da2 0x245c31f8906977f)))))) (q (q (q (q (q (w 0x226c051899a979b 0x304e78e85ea9817 0x307e1f98f85033d 0x1b6453387b30ec2) (w 0x2742627cd79052a 0x332e4a88c758dce 0x1bbc6654ce78e3e 0x26b2692cce70caa)) (q (w 0x19244a34d498dde 0x11843a14ded923a 0x116a22fc5b508be 0x1d843b589fb101a) (w 0x116e2da845f034a 0x41840e783a7189d 0x287c48c41cf8b4e 0x6d43b0833108bf))) (q (q (w 0x41d41d781a509d2 0x1b9c49688b500fe 0x1e1444c891888c3 0x13a43b08767143e) (w 0x251c03f9075034a 0x18240e78461123a 0x352422d85b50d52 0x73e673805b15a6)) (q (w 0x250222dc6ef1339 0x1d0e4d184618dce 0x418412d8a9d20a9 0x166449b89d10ec6) (w 0x26f2627c6ef20b2 0x313e6278ce78dce 0x1d0c62786ef12a1 0x271a22dc45b00b6)))) (q (q (q (w 0x73c22d871f0e46 0x73c3298cca839f 0x1b9c47341cf9a4a 0x73e57781cf120e) (w 0x73e0e78d8512d1 0x254222dc05b0e85 0x104c3c947438dce 0x53c686441393d6)) (q (w 0x299c14c87da989f 0x8b417f812d027e 0x23542be870f116a 0x2bec2f383a7075e) (w 0x1eec4068d0107f2 0x1d843b4876b143e 0x34964e7833b0b6a 0x35261d483ad0825))) (q (q (w 0x27ec4048c13162d 0x35241fc87b30f76 0x1cc39a87370f8e 0x313c69281a51de2) (w 0x273c19d905110de 0x16d4373897b1396 0x3e7a3e3c4590c12 0x420c6a44c138f86)) (q (w 0x304c0ac85509a4b 0x3896373892c9a93 0x2bf23e3cc750f8e 0xfdc3ba87b320be) (w 0x10643034e278b6a 0x1e043c4880f197a 0xa1c34082570556 0x1f0471383d513d6))))) (q (q (q (q (w 0x1cc39a87290ef6 0x24ec4a5860900d6 0xa1e4a7833b0c86 0x3ee45358d490825) (w 0x287c414880d1a02 0x1d9c3b5825713f6 0xa1c0d28d390ec2 0x252c304805b074e)) (q (w 0x16d4627833b0c86 0x3c942a74287929e 0x202467285eb09da 0x1eec0ac89fb1622) (w 0xfe450387b30f6e 0xcec2da8c4f050e 0x253c48e89470c86 0x182422d87c712a2))) (q (q (w 0x264a143c1cf08b2 0x16d437389cf20ee 0x106637389ce8557 0x349422dc9eb07e5) (w 0x97c0ac80750e6a 0x1dac3cf819f034a 0x313c2f5880d0f7a 0x24c4490854b177a)) (q (w 0x249449a825f89ee 0x37c2303c2ab125a 0x9cc31287670d1a 0x13dc5f18429034a) (w 0x37b419d8b5700fe 0x181c4a7891d127e 0x2682143c1cf050e 0x26f2303c9ad1d0e)))) (q (q (q (w 0x1e0637389d11d4e 0x1e044a88ea71289 0x19641554287850e 0x97c49242ab98ea) (w 0x24dc49689350cb2 0x16d483a425f8556 0x247432c893f09ee 0x97e12f8951129e)) (q (w 0x290c47c890d1a4d 0xebc46a88b5045e 0xfdc1fc83d7074e 0x1fc0d287690f76) (w 0x26f44c987210b32 0x106419d86e71346 0x97c63a805b0cb2 0x60c41042ab9c4a))) (q (q (w 0x1b4c82b8e4f0312 0xf5c1d388c50e1a 0x1eec1fb83f9078a 0x2f8c0d282730ed2) (w 0x166449f807f0676 0x24744a286590e42 0xaac4a88941129e 0x73c02d828704be)) (q (w 0x17da0e7cba915de 0x168c7e3425f8a12 0x3fec2f542878b22 0x4b42978a928557) (w 0x1f1e0448fb68f03 0x203e14c84490312 0x1b32486c9ed033d 0xec2a44a438d3e))))))) (q (q (q (q (q (q (w 0x32f66a281a49753 0x73a680c07f0ca2 0x117458b41cf9916 0x352637387da9a8b) (w 0x37b6127824d0711 0x1f1a6f8c419129d 0xfda3e3c2990892 0x3b164f583f32106)) (q (w 0x7fa418cded1061 0x3ba78ec0b1027e 0x3d36064822709aa 0x32c27a9c25b1379) (w 0x16d46fb4f5b8ad2 0x16442d1885a9f07 0x1b9c76b89d09f0b 0xc4c1704f9f839e))) (q (q (w 0x3e7c76b89509f73 0x16d445c41cf839e 0x1be4681885a9f3f 0x8447314fd58da6) (w 0xa4445f421194d2 0x3f9627886b0917f 0x169c2c885a3003d 0x3fee19b89ea803f)) (q (w 0x22ba0e7cc8b039d 0x1882823c5990b42 0x100c5205037a06e 0xb5c81b4a41880e) (w 0x6281bc29104a2 0x27541fb5051889e 0x307c1e283ab0762 0x67c0a487bd071a)))) (q (q (q (w 0xec43c949d58ed6 0x3fec1fc50558756 0x13c42534ffb87e6 0x3f92253c67f081a) (w 0x3f9679184830cfe 0x109282bc9fb1e41 0x1b4c25b505b8952 0x3f2282fc6871a06)) (q (w 0xb1e7628ffb058e 0x304c1634ec58e6a 0x23c26c50758b6a 0x3eda83bc65d0312) (w 0x4b45db5083810e 0x42160ad8e28976f 0xeb41b182e507f1 0x424e20e900e85cb))) (q (q (w 0x3b3a84aca0b039d 0x42543b090979402 0x16d484241cf839e 0x73e0e78aeea10b) (w 0x134c2918f2d0849 0x1b8c4e84f2d8952 0x8d473350958dce 0x42660a48e289ccf)) (q (w 0x43c08c806b1d89 0x3d4e7a982b0a137 0x68a84ec29114cd 0x1d8484d82c71ffe) (w 0x3ffe08781190f66 0x427284fcbcf11bd 0x56476250a18cae 0x409a762c10f0232))))) (q (q (q (q (w 0x409e2358469081a 0x27da851c3ff0a9d 0x207a852c06d0862 0x1c7918caf07aa) (w 0x254240fc5b509d2 0x1b1284ad0951916 0x41ca362cf0d09ee 0x564852507382b2)) (q (w 0x1be42968b6aa14b 0x56c79050a78b4e 0x42ae76b9094a153 0x248a5d7c5b5175d) (w 0x3e3c15850ad8e42 0x1da43c287bb1f1f 0x339a857c1a30ece 0x3d4a858c10b215a))) (q (q (w 0x73a7a9c92b0c9e 0x42546c290952162 0x42be19d90aea163 0x2d844cd86431325) (w 0x3b1427b8a44a167 0x16d44908935124a 0x20343de8ec4a16b 0x13dc6be85eb07fa)) (q (w 0x226285bc19b0b6a 0x193c85b50b99622 0x42cc85c8992a16f 0x3b1439a89eb0f6e) (w 0xcec85b896b1c4e 0x287c6a6810f0232 0x42e60cd81590b6a 0x2024245881f0bd5)))) (q (q (q (w 0x122e2da8d4d0f9e 0x3e8c1b0825508b5 0x353424587bb0f0e 0x1cb43bb87350b6a) (w 0x266c5b08119021e 0x27ec30490b9130a 0x42d40cd8159143e 0x415c2da8a1f1a9a)) (q (w 0x116e1ff8b1686c3 0x426a1b0cc0d06c1 0x207e492899712d6 0x14bc29684970805) (w 0x11042248421083a 0x196423e847f0a86 0x2d8440f899a96c3 0x19c1de857d09ce))) (q (q (w 0x42c0d185e70bd6 0x16d440087610f66 0x25ac762481f86c2 0x934202509b932e) (w 0x1b5c29786231872 0x150c2a4803308e2 0x426a5b0c65916c2 0x1b6c549509b89ee)) (q (w 0x21d41168fd72062 0x426c48b88bb11ba 0x15f42738b611d86 0x5240aa85e70bd6) (w 0xd843d98801103e 0xd862da81150216 0x415c85b8c0d12ad 0x258c4b3891f1ffe)))))) (q (q (q (q (q (w 0x42540e7836112a6 0x3e8a1b0d0b12156 0xd8240fc25b0c92 0x409a1b0d0951b0a) (w 0x96c27382b1167a 0x233c11789a30bf6 0x25bc2d685bf0b8a 0x411c39088af134e)) (q (w 0x181c4c6864f1342 0x16c49389ab0dd6 0x1fc3278c170aa2 0xcec3758607131a) (w 0x43c02d89ab124e 0x2cf64fd81150232 0x268c3bb8b11103d 0x564762872d0f6e))) (q (q (w 0x25bc08781190c12 0x263403f89ab134e 0x16c49386eb0c0e 0xac412d89a2903f) (w 0x193c40f8b3d0efe 0x1bac303898d00fe 0x16c4d589270676 0x207e85b90568c0f)) (q (w 0x27ac58882550551 0x3b1439a8e270f6e 0x9cc82b81590336 0x207c4c6865914ce) (w 0x46419d86071ffe 0x269c4b78959021e 0xaa602d89ab124e 0xd841548d852129)))) (q (q (q (w 0xaa685581cf212a 0x3f2478e8bb71ec9 0x2b3411689c1074e 0x21b41168fd70602) (w 0x43c08c810b2032 0x169c481837512a6 0x38cc46981151166 0xf446d787a9164a)) (q (w 0x135c7a3436182b6 0x152436b841d0fde 0xd844c88b611526 0x234c2a885ad214e) (w 0x36bc3d48b251c66 0x169c0ad810b0cb6 0x3d4a1b0c1151166 0x36bc19d87a70f0a))) (q (q (w 0xd840ad892b00fe 0xd860e790950552 0x27141b08c0d1321 0x73c0859095215a) (w 0xfd45d28dc086c3 0x23941b046078b6a 0x42546c282a902b6 0x1e1423789a286c3)) (q (w 0x36bc19d87a71daa 0x249c4d3837512a6 0x46484a89a1200e 0x73c154815b021e) (w 0x23941b0805b1356 0x42546c282a902b6 0xd866c290ac8553 0x11be2da84f71171))))) (q (q (q (q (w 0x2474015864f1331 0x11bc0ac8ed71ab2 0x13dc2f5880515fe 0x2d52237c5b51276) (w 0x14b420e8e2309ae 0x152432c8b610dae 0x25042d3893f1526 0xd844a288a508de)) (q (w 0x11be085805b1282 0xcec1d883ab0825 0x31dc48e87ef9ff6 0x1ef482b81591dae) (w 0x13dc2f5880d1002 0x11bc2da893b1296 0x16c4a08361128a 0x3ec4202481f8216))) (q (q (w 0x108436b852f08da 0x19642a4854316c2 0x15440ac8c7688db 0xec41d589fb0826) (w 0x15f42f389dd1002 0x29d448e833b08da 0x252c237881f127e 0x25142da88e71276)) (q (w 0x42c02d894106c2 0x4214400860688db 0xd844a2846d1272 0xd86085805b1282) (w 0xfcc236c3cb0a39 0xd847a4446f87f2 0x73e15481cf212a 0xaa603f864f215d)))) (q (q (q (w 0x3e3a1b0c15b173d 0x17aa303c7bd0f12 0x1f444068b590a9a 0x13dc19d82a90c0e) (w 0x2ce2154c64f00fe 0x2d522a6cf0d1bce 0x270a40fc5910b46 0x13c435b86b50d06)) (q (w 0x2d1a195c7d70656 0x197484e416582ca 0x17ac3ac8d468d07 0x12c39f48b99e66) (w 0x1cfe218806f0aaa 0xa6327802b0051 0x419a4e1c1cf15dd 0x2b361e885b51402))) (q (q (w 0xf4a577c58914f9 0x3b7a59ec4f70676 0x30942a74b55884a 0x21743e388c28a9f) (w 0x2d8619d833f124a 0x2e7e19d833f10b9 0x30965cf8c631269 0x1c6a6a3c1731fb9)) (q (w 0x4e4405454f8a9e 0x10a48414e238252 0x136632e84d89c4f 0x22ca60ec1671839) (w 0x100476f4e33875e 0x4c00e8497080a 0x23e441f85130032 0x1c8c2cc8a690bfe)))))))) (q (q (q (q (q (q (q (w 0x2eae3ca8baa91f3 0x2b961588ae506c5 0x251217fc2ff1ced 0x42546f78ec599ce) (w 0x3c7609487e09dab 0x89a7a4c1151a19 0x31c7a6821f15d2 0x2226500888895d3)) (q (w 0x3d4e43b807b1339 0x94424b852d0db9 0x52451e4f65849e 0x3e3e1c2838704e6) (w 0xebc08a879b0349 0x2ee65dc84688f37 0xfea7d1c6d30a81 0x8f446f887707ae))) (q (q (w 0x3cc21fdc8f90a6e 0x3d8a798c99d00fe 0x1b7c4de4a5b94b6 0x3c027d8c9c71ec7) (w 0x3f767098fd7807e 0xd4c7098fd70be1 0x1b7c4834fd78276 0xe041398b029fff)) (q (w 0x3f744b44b0382ce 0x28042fa84db1606 0x216c3d985070d42 0xe9c34383d707f6) (w 0x237c36d86d70a5a 0x28b447a8a1b0be2 0x2ca449b813b0a6e 0xfee2cc8d971236)))) (q (q (q (w 0x1a1c60d8ce906dd 0x20dc50d85f10db6 0x30c07544db8b32 0x3cc2044c3470112) (w 0x14de2e281551426 0x2ae42aa8c29180d 0x100a47ac42f13f6 0x14b42a181291516)) (q (w 0x25d47aa85df04e2 0x7b421242718466 0x28b409d85f10db6 0x393c5aa41ed8b32) (w 0x113c3134a138b32 0x273a14bc6a3052e 0x3ec0a2444f8dbe 0x2c0e177899c9517))) (q (q (w 0x284a3cdc25b0f35 0x141c8354b558da6 0x12b44c08b549837 0x125c2024c298b32) (w 0x266c31b89949fbb 0x18d4497502797c2 0x409e8138935124a 0x3e1a833cd971651)) (q (w 0x18f41774f878b8a 0xb3c1a38dea85df 0x41ae18090549bd7 0x1f4c6cb8b291e96) (w 0x3ccc274857d0b02 0x3d2a84ac5eb0bce 0x16242f64f4ba0aa 0xfda84ec4ef2137))))) (q (q (q (q (w 0x3d2c1e690a78652 0x4ec11884569e97 0x42ae08989b688af 0xc04857d0551a29) (w 0x15f43e990670a3a 0x17ac2f3875909d2 0x287c4048d4f1e66 0x22d437688331076)) (q (w 0x251c50b8c7d0b6a 0x241c4bd8993125a 0x1b8c36f89bd1396 0x6ac2978e00a163) (w 0x100285acf550a86 0x42d42a4817702e2 0x42ac26250b79eaa 0x42e67aa8e12a157))) (q (q (w 0x40c285dc22b216d 0x423c21d50bd8292 0x2c5c306830b0992 0xf440b4871b06f6) (w 0x378a0b4c5b51e42 0x378e27f8a7d0762 0x169c85b508f9aae 0x222474850bf826a)) (q (w 0x27ec50f81689d23 0xa9c58441699402 0x295c0b488330dda 0x423a0b4c5b507a2) (w 0x20242f58f330eb2 0x353c41e883b0f7a 0x299a153c5b5143e 0x1bb431488a9052a)))) (q (q (q (w 0x1892153c301054e 0xa5436b81891c0a 0x22a46bc90310d3e 0xa9c41986ed0c52) (w 0x42e444982c911aa 0x25ec48389cb20ce 0x257c1a98c7d116a 0x1aa422c892d02d2)) (q (w 0x10ea153c6e3128e 0xc3c34d804d05a6 0x28e438c8b9b1bee 0x287c41a86ed0c76) (w 0x349c4008805097a 0x15f42c885a30bce 0x1b7c49685b5054e 0xa9e85884590d52))) (q (q (w 0xb4e63b8c4f12c9 0x3d8a187c3d5214d 0x3c8c3e942a7854e 0xfe47fd86ad0877) (w 0x17ac7998d57089e 0x20ec404883d0f7a 0x16d46a689fb08b6 0x312c3768833143e)) (q (w 0x259636f892c8d5b 0x3ccc3f787590fa5 0xb343bd82ea94cf 0x154402690751826) (w 0x1b145f88a67162e 0x1c6452a83ed089e 0x1ab418785eb1aae 0x202441e87890f7a)))))) (q (q (q (q (q (w 0x27ec22d89651076 0x287c2da8d4f1a9a 0xa9c62586ed1066 0xbae7d1870c854f) (w 0xe121f6c09f08fd 0xa5c00c46ad8532 0x381629088e69827 0x3ccc3ac8d570fa5)) (q (w 0x20cc41d8a1f1012 0x25b4376833113d6 0x34527d1c5b51a2a 0x3d8a326c33b0c9a) (w 0xf1464942a7854e 0x4ec0bc8c6c9a2b 0xfcc19b83c6a0eb 0x32ec003508f87f2))) (q (q (w 0x13d484d40079a8a 0x15440af81649a8b 0x34a437f81fe82bf 0x1bfe3d6858a82cb) (w 0x120c79090ab09fd 0x3ccc2f58d57000e 0x42d2003c5b50eb2 0x2140d447ad91fa)) (q (w 0x1dc20a8c9e9e43 0xbfe2d382fea137 0x3de68518f691ef1 0x2ed265dc0731975) (w 0x10d43074bb580e6 0x287c6ab50a78d22 0x20ec40488332157 0x239c85d893ea163)))) (q (q (q (w 0x276a85ac8c5114a 0x31c6f54cdf99be 0x42e619c8fa49bd7 0x169c0a083c11935) (w 0xc3c3ac8d529937 0xec43de8a1f1012 0x20f4419883b2162 0x3e8e2da86ed1f46)) (q (w 0x251c70984211d71 0x210c0b4895f0dc6 0x272c4b28fa3142e 0x178415386a912f6) (w 0x3eb464448438dbe 0x16d452a8eb992be 0x287c36f8843116a 0x3ae285dc6ed1066))) (q (q (w 0x22d485d8a1702d2 0x1b7c35489651086 0x287c39880069087 0x378c3d987b713f6) (w 0xce452b83cb07aa 0x16d43ac85eb09fe 0x1a6c4db8822800f 0xc3c65d87150aa2)) (q (w 0x1ef43b589fb143e 0x16d4003880d1002 0x1faa003cfa30c76 0x16d42f58d57097e) (w 0x27ec50f8f9c89ff 0x13fe2da84ff1002 0x13fc7d18a17000d 0x94c85c886e800f))))) (q (q (q (q (w 0xf0464d8373045a 0x1e2437189470282 0xb2446a86ed107a 0x210c4498007116a) (w 0x25944e5897b0d52 0x9a43ed44ff8dbe 0xe3481882e10532 0x82c10481c50386)) (q (w 0xdcc1a982f903fa 0x5041e08c9b12be 0x22a450b89c302d2 0x1c45a85a709fe) (w 0x210c44982c911aa 0x25ec48389cb12ca 0xfe2003c6df0d52 0x24640fec3b10662))) (q (q (w 0x287c41a86ed0c76 0x203440088050f7a 0x82e24085b51e66 0x5241a990691fed) (w 0x15444af88d505c6 0xf040b48bcf1232 0x18a44548a170c76 0x20d437186ed128e)) (q (w 0x200440289fb143e 0x120410588b51e66 0x259435485b5000e 0x1c9a003c6df120e) (w 0x1c2f082a70dd6 0x5a639487c0800f 0x3f1a105c1350f59 0x1552153c5110a0a)))) (q (q (q (w 0x16042f342f99a7e 0x8ac85f44818b5e 0x237448b88bb09ff 0x179c2c08cb08d37) (w 0x1a3c79147158bd6 0x257c85089c88e53 0x1f0609c8f1c8f5b 0x1eb23f5caf70dd9)) (q (w 0x1bb44198dfd0dbe 0x16523d6c7eb000e 0x34c419a48438276 0xf6c1eb8afb195e) (w 0x10a417c48a99a9a 0x198c341847d1292 0xa8c49f89390146 0x42ba17ccab913f6))) (q (q (w 0x3f142d48301066a 0x1f4c3bc82f90276 0x6640eb87590fae 0x3ccc8588d4d0d52) (w 0x20ec40485eb09ce 0x1fac3d686e31a9e 0x1bb44198a1f000e 0x229c0a48aa885f3)) (q (w 0x3ebc2d48551078a 0x1bfc85a8caf1f8a 0x1b8c45482f914c6 0x17ac2f38f330afa) (w 0x75c003805b2162 0x27ec41e87bd0332 0x1fac354883b1012 0x20cc50f8d4d0f5a))))))) (q (q (q (q (q (q (w 0x82c44f42f98dda 0x16a2105c8cd1182 0x1b8c48b894f14f2 0x27446e823111da) (w 0x1b1427c88751112 0xbe4419800700b6 0x20ec40485eb09ce 0x3f4410543358dda)) (q (w 0x1a6c4cd420b91ba 0x16a4835908e8d07 0x13b409d87d30d37 0x237446c88c1118a) (w 0x42da3bcc19903ae 0x1eb648b899b14f2 0x24fc04e88ed0b51 0x1fae51988f710ce))) (q (q (w 0x423c82a83cd2039 0x252c454c7d3079b 0x13b427e87eb0276 0x6640eb805b0f5a) (w 0x5dc0d747ad89ce 0x253c53c8f55171a 0x66448b8c0b1336 0x1f4c7e2869a91db)) (q (w 0x13f442f88730276 0x1eb411888ed09da 0x1c02d84810ef2 0x3ccc2f5819903ae) (w 0x1faa34dc5e70afa 0x82c34184fd10ae 0x2224371869b14c6 0x1ef4003805b066a)))) (q (q (q (w 0xbe441989fb107a 0x179c2be85eb09ce 0x82e376883b1012 0xcd617c86c5089d) (w 0x3d545c6817d035d 0x302c4cd894f14f2 0x1a0e0cc891712ce 0x6ba34dc6df1325)) (q (w 0x27ec34d80a311fa 0x1bb400383351066 0xfdc6a090548ef3 0x17741e2894912da) (w 0x252c41087d3151a 0x4e40948a7314da 0x1a0c27687790276 0x6640eb84810dc6))) (q (q (w 0x20cc55c883d0f7a 0x15f410583351e66 0x20ec40485eb0bce 0x16c00386ed05f2) (w 0x152443281ae8903 0x266c45d8f55026a 0x66448b89671816 0x22b404e907a8d07)) (q (w 0x15440a48e7510ce 0x1de43718a628ef3 0x20cc4fd868309fa 0x20242f3857d0bd6) (w 0xcd424086ed1076 0xbe4003805b0416 0x5860b08c148417 0xbe6339904113a5))))) (q (q (q (q (w 0xcd633886731f4d 0x423a240c6df11a9 0x379c3764683a0aa 0x1eb636f895e8ef3) (w 0x3bb2105c5b50415 0x3f2484747eb8a0a 0x351445448738fa6 0x1ac425286fe91db)) (q (w 0x464087873691fb 0x246636f89ca821f 0x20ec40488fd0bd9 0x2f5a47ec8391052) (w 0x285e3768833143e 0x82c531c6df1125 0x29b637189488417 0xe2a50bca170f59))) (q (q (w 0x25b41e28aa90f62 0xa3c3ed47b1874e 0x1af436186df0586 0x1c3438780670e4e) (w 0x4bc1318c57034a 0x3b2c5a985210216 0x178437583230f62 0x285c376883d0ed6)) (q (w 0x179c4e6857d0292 0x1c376883b1012 0x338a105cc8b0416 0x16d4105452187c2) (w 0x1af63718a0e8417 0x99c2da8c1d2035 0x16a40d7900b1c96 0x257c5b7813b0146)))) (q (q (q (w 0x18a40038893120e 0x23a4105862d0c12 0x82c3048f3d1916 0x4ec5598b008f63) (w 0x285e36f89c8939b 0x3f6a4e6c4591399 0x9cc2f582c309f2 0x264c5668b091002)) (q (w 0x295c19386df1126 0x29ce31485b507a2 0x1c53989cd14c5 0x322c50b820b0c52) (w 0x27345a84a738f62 0x1c539888512c2 0x1ec4645820b0c52 0x1ec447487ac8f63))) (q (q (w 0x11240b884028f63 0xc5c1a186250486 0x6bc1468f7d0586 0x28c5198faf0b52) (w 0x23a455243178276 0x2de470f8bcd062e 0x82c31480070bc2 0x82c64587b1143a)) (q (w 0x273632288b48f63 0x290e83383451485 0x1c05188431915 0x2db45b787b10c52) (w 0x338c7e548438416 0x419c1f08aa914e7 0x35842d44a8d9b2e 0x2aa61918289051e)))))) (q (q (q (q (q (w 0x23545548fcd0711 0xb2436f83530646 0x2db44218acf1916 0x210e3d8820b000e) (w 0x90a559c6e31919 0x99451985a71eea 0x290477d81391eaa 0x2acc2ee80a31ed6)) (q (w 0x17844e18d4716e2 0x210c148820b0c52 0x1ae2132c0070f62 0x16541b490690d76) (w 0x14c5fe86250586 0x3aec520818900c2 0xda61488353070a 0xda400b8251117d))) (q (q (w 0x15122eec3230bb2 0x16542d4887d08e2 0xc8c1b4852f025e 0x152c13285dd1ffe) (w 0x1ec4421820b0c52 0x2de41054265800e 0xc5c35e436984ca 0xda431480070bc2)) (q (w 0x9941058bcd1c3e 0xaf41898b0e862f 0x1abc46e42bd96a6 0x38747cf82c914ae) (w 0xf1415e826307c2 0xd4c75d83850292 0x2f3418b89c3154a 0x99410586290a96)))) (q (q (q (w 0x1c3d883690522 0x82e1e8896c800f 0x177a132c0071ec5 0x21042968fd90886) (w 0x146409d8a2d0466 0x1c8c2cc8e6314d2 0x1b7c60d8a36857b 0xda62178b5e862f)) (q (w 0x25b41fc8c7708d9 0x20f43b587bd034a 0x53c0cf446d8dda 0xf2c28e8c770e6a) (w 0x1dac3de896d07f2 0x326a238c6ed107a 0x1cd482a4595845a 0x1c8c09d84da8bbb))) (q (q (w 0x9946458a630d5f 0x2c3439b8f808d73 0xbe444c84150986 0xbe624d8901180e) (w 0x68c20d815902d1 0x126c17c88b51976 0x1fc65583691aaa 0x1e243b58e69085e)) (q (w 0x287c55c89fb107a 0x1bb441d87cf1066 0x1ae450b805b0d36 0x322c3918c7d12ca) (w 0x417a0b4cc3304ca 0xb2424042f98b32 0x1abc17c8a63062e 0x1c8c0b485191916))))) (q (q (q (q (w 0x248a0b4c2650b32 0xbb41fc43178276 0x3b7424f84c11036 0x287c4148f231ca6) (w 0x20cc41c87bd13f6 0x1a3c19d86ed107a 0x126e63b90548837 0x127e23f805708e9)) (q (w 0x106a227c169089d 0x27a422786df12f6 0xe320b4c96502d2 0x5a450b441b8312) (w 0x8cc51188d482d3 0x3a5c4e7444f91f2 0x287c13286df089e 0x113e53186ed1066))) (q (q (w 0x25d2260c1430ffd 0x2e32074ce6301d2 0x4ec1a983231bea 0x1b7c645890712be) (w 0x9c2261c59902d2 0x2b0c2218017057a 0x1464731897501d2 0x23e439185990cc6)) (q (w 0x9942618a6281d3 0x3a45674271889e 0x9941388b7916de 0x1c5a074c1690a96) (w 0x56c1e88e791f52 0x20cc50f883d0f56 0xaf61f18fe684e3 0x113e4318eaf2145)))) (q (q (q (w 0x28da261c075199d 0x166417c851920da 0xc8c54646af8e46 0x23544af8c89120e) (w 0x1c8c16482710dbe 0x5a437682650b32 0xb2446a46b981d2 0x29643168b6f0d5e)) (q (w 0x18b607480070d72 0x1abe0ac84370aa9 0x1ae60cf8c770d05 0x1aee2178cab1f2d) (w 0x4bc13185210fc1 0x25b41d38ecb16a6 0x259c4a788dd0646 0x29cc1c54521922e))) (q (q (w 0x251c1918aa9057a 0x241c46a895f0dc6 0x1bb416482710dbe 0x5a4074862d16f2) (w 0x5a65fb8d1881d3 0x129a074c0e9142d 0x3fec3eb81dd03b6 0x154439a8b470b7e)) (q (w 0x68c011810d00da 0x2efc2a841db833e 0x43442080430aa6 0x67c0d1810b0046) (w 0xaf619e8fa484e3 0xc8e1e583ab12d9 0x2382003c0071da9 0x25b2253c6d70cba))))))))) (q (q (q (q (q (q (q (q (w 0xfc1b88553874e 0xf4451686db0276 0x1af61d3820a8c5b 0x17c43168dd90e1e) (w 0x166451686d30276 0x3f5c3d682651916 0x3b32316c2651916 0x1c8c47c8e630d3a)) (q (w 0x32841b847b18b32 0x2c3a431c70f1087 0x3ffc43ec8411826 0x18b420e87b110c6) (w 0x1b4c36d86d70a5a 0x152c09d8a2d0be2 0x994645859901d2 0xf4478a8a628c5b))) (q (q (w 0x1ec631686ed1066 0x11b623681590345 0x3294470c07f074e 0x247c4b18957114e) (w 0x1bb441e876b110a 0x86c10685fa9203 0xf5c1c6832510f6 0x1afc360896d078a)) (q (w 0x18b453149238e46 0x114c2838ada92eb 0x3cbc1d38dd9001a 0x35e48308625096e) (w 0x1c8c2cc854b20d2 0x2172229c2950d3e 0x40c460781491d66 0x27a614a89251186)))) (q (q (q (w 0x8340d1807f1199 0xf141c683250292 0x1bb441e876b12da 0x22d403f846c942f) (w 0x16b436f8d4d1326 0xe9c4f48a170bf6 0x12dc38686bf0d82 0x20cc50f883d0ed6)) (q (w 0xa5434f87230dda 0xc9c19245fb8592 0x23341f180cb07f2 0xe9c4b28b5f052a) (w 0x10a42048e1706e6 0x1b4436986270a8e 0x25d416484530bf6 0x152c833869f052a))) (q (q (w 0x20ec3e7883d0f7a 0xd4c0748d970dda 0x1c8c63e87b11202 0x322c13285990c5a) (w 0x228447083728197 0x2444471887f11ee 0x20f43b580cb0496 0x1c8c63e862d0dda)) (q (w 0x3292065cc8b04ca 0x99439185990d7a 0x301431244539916 0x419c34f829906a6) (w 0x301468a84b68bf7 0x287c1d389230d5a 0xa641a986ed1066 0x21fc2fd90670d3e))))) (q (q (q (q (w 0xa5c78745fb8e46 0x1c445ca86f90d0e 0x1ffc83385fb0e1a 0x307a2fdc72310fe) (w 0xa541a9810b074e 0x189c82884028d5b 0x1c445ca86f90d0e 0x1a7c14a86ad0e1a)) (q (w 0x340447b46ada0ce 0x24042fd86ad11c6 0x42c097814308a6 0x3a43918c7d0196) (w 0x1dac3de8c8b0b32 0x99431686ed107a 0x31dc5d087348197 0x41541ea901c88a7))) (q (q (w 0x5640a784531ff6 0x13447d088a303b6 0x24b449289351186 0x17ee16489fb1262) (w 0x1bb441e876b08d9 0x1ab636f88b488db 0x20a466f807f08da 0xf041d386ed1072)) (q (w 0x11b465f899a88db 0x1bb441e87bd074e 0xd4c14c89d488db 0x282c0a7891f08a6) (w 0x24d44518043033e 0x1dac4988e31124a 0x32a35ec1410216 0x27ec2cc8723089e)))) (q (q (q (w 0x1bb441d87cf1066 0x12cc38740cb84ca 0x1b6c2368863089f 0x20dc2f885fb0da6) (w 0x1ef441d8c8b0b32 0x32c4ba883d0ed6 0x11b613286ed1066 0xcec14c81890bdd)) (q (w 0x23344cd87dd06a6 0x50c35e8d0112ae 0xb2484b846d0216 0x1ef441980e912ea) (w 0x322c2ec86ed107a 0x3a644bd40cb8196 0x75c1ff83fd1242 0x1bb441d87cf0196))) (q (q (w 0x11b643e88628197 0x1f6a2f7c72309b5 0x19c63985fb8dbe 0x42c0978143034a) (w 0x1bb441e876b0bde 0x32c64580e912ea 0x107423646bd84ca 0x1b4c36d86d70a5a)) (q (w 0x11b62cc88370be2 0x325a20dc2990835 0x245c47188630676 0x11b436986db083a) (w 0x11b62cc88370be2 0x38ac1c68b611521 0x247c461829906a6 0x1b060a18e31126a)))))) (q (q (q (q (q (w 0x2152238d05508e1 0x2d2c453889f0f8e 0x5240a7873508e2 0x6940cf807900e6) (w 0x41240a087bd061e 0x20f43b5810b1de2 0x282c3608cdf0dda 0x20a4236810b2092)) (q (w 0x20f441c87bd0ed6 0x3a435e8a630dda 0x32c22c862d1916 0x419a065ccf704ca) (w 0x290a16ec2dd05b2 0x11b632e87230a32 0x419c521850713f1 0x1a1c0f6887f08e3))) (q (q (w 0x16646cb8657096e 0x21fc594462d8e46 0x1b443699009145a 0xb7406986570c5a) (w 0x18b639185991b2e 0x1c8c6cb865708e1 0x94445f88ea88e3 0x20cc84b8471002e)) (q (w 0x152c32b862d0dda 0x322c132859901d2 0x154c1b646bd8196 0x298c2cc8a2d0db6) (w 0x154e1328c8b07a2 0x154c360c13b14c5 0x1a345fa45539916 0xf5c2e2833f09f6)))) (q (q (q (w 0x18446388610c4e 0x8cc11e895712ce 0x22c70c8df5035e 0x1b5c2118487051a) (w 0x17c47e285a90db6 0x166451681ed0bb2 0x322c13280e914c6 0x1b042a986bd0196)) (q (w 0x425c41941ed9916 0x25b22a9c1ed0dda 0x53c22946c1878a 0x76c7fd81590f63) (w 0x257c4b388a709a2 0x27ec4a9895712c6 0x76c3608f7683b7 0xefc1dc83c101a6))) (q (q (w 0x1ef441d8833074e 0x34e376883d0ed6 0x154c0698ecb0f59 0x1af40658c8b01d2) (w 0x1dac50540d383da 0x3dda268c6ed107a 0x1ec482a45538522 0x229c0ed8043033e)) (q (w 0x254c4ab89630fea 0x76e1e283d50aa6 0x255c4b184530f25 0xec41978ebb12a6) (w 0xfdc0a48159029e 0x1ef40cf832312da 0xc8e376883d0ed6 0x229c44f81891d75))))) (q (q (q (q (w 0x76c29083231696 0x50c0a0904909a2 0x1dac069810b025e 0x20f4419883b0f7a) (w 0x3a435e81ed0dda 0x34e0658c8b06be 0x20dc2538fc51081 0x140473e8a6e83b7)) (q (w 0xa4c047847d0c4a 0x21fc3ff846d0892 0x76c09d812f0286 0x3d920edc65d0b32) (w 0x1074420824d2096 0x17c436986d7094e 0x3aea0f6c65d106e 0x11b446088eb0422))) (q (q (w 0x1362108c5990e46 0x229c138808f0292 0x182447588c70fea 0x7b4085904908b2) (w 0x41dc44f432381d2 0x40dc0a48a4104e2 0x282c10883231d76 0x4bc0a181412092)) (q (w 0x1dac4fd81ed0216 0x76c376883d1066 0x32c06984590cba 0x99407486091916) (w 0x152c31680068197 0x182c70f826501d2 0x191447b40078196 0x6640e78471120e)))) (q (q (q (w 0x152c70f860b000e 0x32c132859901d2 0x189422482a4800f 0x1a7c2f786cd0622) (w 0x312c391851920ce 0x34e314859920ba 0x34c2cc8fff08d9 0x99400380cb1916)) (q (w 0x42c6a1421181d2 0x32c06981db03da 0x3a41328c8b000e 0x98c66b893c83b7) (w 0x3bcc5378449011e 0x76c50e85531482 0x4bc0a18211179a 0x1c64580d303da))) (q (q (w 0x3a413280cb0c52 0x32e37389c8800f 0x31d2069c0071995 0x1bd406940e9800e) (w 0x19b46c5866a83b7 0x2ae435d41db83b6 0x1b403a880113f6 0x7b62178b050bd6)) (q (w 0x564035843713ed 0x120c2c08a3e8423 0x1d82132c113136e 0x9940d282719bfa) (w 0x11b66f78c748647 0x8cc50984850bbd 0x407c2fa85ff0da6 0x11c62cc8c2920a6))))))) (q (q (q (q (q (q (w 0x2b82253c6f3126d 0xe9c7c788f5078a 0x384c1a982f709a3 0x22742da8af112d2) (w 0x129c21789c713a2 0x1366379800703b6 0x13a4277832313ed 0x18c403f85b5160a)) (q (w 0x277c4e88937117a 0x10bc00389c71312 0x1bcc26c81db18fa 0x4ec268836c89b3) (w 0x13461a9800713a2 0x21dc2ca83231179 0x2c1427484ef09f2 0xdc03f88df13ee))) (q (q (w 0x2bc44b484d1113a 0x274449b86310b6a 0x1c7c4e3898913be 0x1c26c842f03b6) (w 0xc8c39384d88647 0xc8e191866b0dea 0x134600386f313b1 0x134226cc4e91aa5)) (q (w 0x19ac37a44d18646 0x2764268871f0a43 0x31b2191c0070646 0x2034085876b1682) (w 0x29f2268c5eb0a76 0x1bcc4ce45538796 0x299a2cac323000e 0x2f4445687b31002)))) (q (q (q (w 0xcec15584ed1f5e 0x1c7c4cd85b50d1e 0x25ac49286310b2a 0x26544c88993132e) (w 0x76c0038323133a 0x76c1fd889c8647 0x1f222cac0070646 0x139c73545df9bfa)) (q (w 0x27dc0a485df1aaa 0x246c6cb82dd0c62 0x1fc7c388df06a6 0x41022efc007085e) (w 0x1ef455c83f70e26 0x2eca2f7c7d10f92 0x1f4c2419055136e 0x17bc1b4840d082a))) (q (q (w 0x16fc73388770672 0x237c2ef85ad0b86 0x1fc58189691f0e 0x166483383010b2a) (w 0x246c4ef89890646 0x76c63e88bd0cda 0x10bc49b89d10c62 0x1056003899d13b2)) (q (w 0x21dc6aa82351dfd 0x1f2c2d685ef11be 0x1fc19d84911f0e 0x105418b89e3113a) (w 0x24dc4ec8631085e 0x1664003899d13a2 0xc8c6f781db0646 0x1f4c4f5871683b7))))) (q (q (q (q (w 0x3c8c27884eb0d02 0x20944268edd0d66 0x1a3c8128ab9102a 0x276481389e30676) (w 0x277c4ce89d1126e 0x76c39087231312 0x17aa0edc0070646 0x226218bc07d0f06)) (q (w 0x2c4458b8d5308ba 0x1edc27489fb143e 0x1d642f58f330f66 0x419c1808d87212a) (w 0x1caa191c5b50c92 0xf4419184158afa 0x22f448d89df1312 0xc8e2da800718fa))) (q (q (w 0x5241eb8e2915c1 0xdb463688df074e 0xd4c48d813b20ea 0x16560aa8a1488bb) (w 0x177e0d190570ec1 0x226482a89eb166d 0x1dac3c4830f05a6 0x15f42f3880d0f7a)) (q (w 0x5240ac903120ce 0x1fc2ca88df0bbe 0x25a41a9845d113a 0x277c4c485b50646) (w 0x24dc4e886491236 0x34c0038c7d117a 0x34e003899d03b6 0x8a40df85810fa9)))) (q (q (q (w 0x1cfc84d89a9168e 0x27ec57f88290f1e 0x201c34b83b10756 0xaac59e8801100a) (w 0x305c2da84f70bd6 0x1d0a169c6490676 0x262416988bd18fa 0x1c4f189d113be)) (q (w 0x24dc4ce89c701a6 0x10c40b540d3800e 0x1f545cd81bb037e 0x34a0b5c5b50b02) (w 0x13e418b40d38e4e 0x5542ef41bf8672 0x8b444e88df00fe 0x2f6c6be4317846e))) (q (q (w 0xc5c43b84f900fa 0x169c0a083c102ca 0x267449b89d10c92 0x117a0b2c5b5000e) (w 0x95c18bc8010856 0x1f40df85eb160a 0xc8e2da864909f2 0x19242f583171609)) (q (w 0x117c40043178b6a 0x10c682a83f28857 0x115c4b4445f861e 0x38a40af8f7911be) (w 0x27ac22f87b313f6 0x22e43ac87d30906 0xc5c27484ef0856 0x21dc2da825d04ae)))))) (q (q (q (q (q (w 0x277c4e889370646 0xca426c415f9312 0x226484e85eb0eb2 0x287c58888090562) (w 0x19243d987b70f76 0x1f4c4f5845e8647 0x13a4277842b0eb2 0x7f418bc5b5062e)) (q (w 0x26240af83230857 0x16d449b89d113be 0x25a483a88de82bf 0x115e48d83d107ae) (w 0x117c39a873b1ed1 0x58445c445f8b6a 0x1ecc3dd8e291012 0x115c22e896908be))) (q (q (w 0x18240af807700de 0x16d449b89df1312 0x287c12e848a80df 0x1ecc3dd832313f6) (w 0x57e03f85b50c92 0x177c0a781618856 0x22f4037889d00fe 0x26240ed860902ca)) (q (w 0x24dc4e8899d13be 0x1aa40748951000e 0x1be00389c701a6 0x257c4b18161114d) (w 0x254c03f814f02b6 0x1c7c6de81da81a7 0x181464f40e980de 0x1f343c284f70676)))) (q (q (q (w 0x1dc15841619052 0x59616988a480ef 0xc8e45a83af1679 0x13dc215cd870bd5) (w 0x1be379806e88bb 0x177a22fcdc112ad 0x21e2069c07f01a6 0x226c449889705a6)) (q (w 0xb4c453448b9116 0x117c6e0895f12c6 0x177a169c9530676 0x34c4cd445f80fe) (w 0x34e4a9848b05a6 0xb4e1e8815b1711 0x1b6c61d8e8b19d1 0x4ec26cc37306da))) (q (q (w 0x1b6c70b8f008b2b 0xefc3828a2d0a92 0x3b542cac13b0b2a 0x22243d945ef80de) (w 0x271419d82d28c0b 0x2dd2305c92b00fe 0x234c7f08295161e 0xf141eb8387070a)) (q (w 0x182c4ae83531b4e 0x17bc4e1889100fe 0x24ac4e286490676 0x76c48189bd1322) (w 0x117c3ff45ef81d2 0x2dd40978e310fba 0x52414a8b0f1626 0xe1c63d8fbd070a))))) (q (q (q (q (w 0x247a22fc9c306a6 0x12cc431460b87a2 0x152436986db1cee 0x169c0a083c119da) (w 0x117c069860a8967 0x117e0ed8609078a 0x34c48f815b0bbd 0x254c24588808c5b)) (q (w 0x247c8428a7a8cdb 0x18b403f83bd177a 0x24921dec54b0cda 0x1c52069c3bd01a6) (w 0x27ec4048d9d0e6e 0x1cc03587b30f76 0x16d419d8da707ee 0x22b4445899b2166))) (q (q (w 0xef64cb896b124a 0xc5a245c1d70915 0x276c4e788bb02be 0xcec198814f130a) (w 0x122c03f8da70bbe 0xcbc2ee415fa166 0x27ec1fb83f31b3a 0x1d440688010f7a)) (q (w 0x13dc26885eb00da 0x24d44518881177a 0x57c498892111c6 0x34c1a9854b077a) (w 0x18244e184b308be 0x41541f740d383b6 0x1a0433f816b0fa6 0x20a484d89a920ae)))) (q (q (q (w 0x201440387bd15fe 0x75c2f5880d1002 0xcec60b84f70b6a 0x19c42b81b282bf) (w 0x1fb43e68161187e 0x13dc2da85511646 0x6bc0338d7c82d7 0x13dc2da816b0292)) (q (w 0x10146ea8f0282d7 0xc5e48386db1bea 0x5ac18b8dc112bd 0x74c6f8840909ee) (w 0x152475f87810966 0x37c20b5c1350b4e 0x5ae259816b0676 0xc5e2da86e70645))) (q (q (w 0x6cc0d680911cc1 0xc8e1188e090f82 0x6fc6d8887511ba 0x273c45d825b075e) (w 0x6fe2da90b3062e 0x251c4a58165129d 0x75c859816b037e 0x389448e41658332)) (q (w 0x17bc069859502ca 0x1654569806f01d2 0x3a403785ef01a6 0x25a2069cdef00df) (w 0x237c0a4815b1062 0x1edc3988f310346 0xe9c1df833b07f2 0x270c44e807f194a)))))))) (q (q (q (q (q (q (w 0x2674037859903b6 0x34c00389e3126e 0x3a6037854b08e2 0x59600383fb1995) (w 0x16b41fc8e6718dd 0x68c3b48a150f76 0x1fc1a990310292 0x350c08584da82d7)) (q (w 0x419c49b816b12d2 0x1c44e85991236 0x32920b5c1651386 0x14dc46f816b074e) (w 0x5944e1889d126e 0x1c06981db133a 0x3a6074806f0b32 0x1c44e82d312d1))) (q (q (w 0x68c85e88de82cb 0xfe43db87310a6e 0x1fc48d83a7161e 0xdca0b5c353133a) (w 0x237c1298ff30286 0x287c3c28bcf0562 0x5240d187610ece 0x2f9a0dfc89d126e)) (q (w 0x1da43c287bb211a 0x1fba18bc33b0ece 0x20bc7f283f70e26 0x1e143c48a1f0f72) (w 0x31dc12982b10efe 0x42c0ac89b706e6 0xc5c82c8cbb0346 0x277c4c4816b037e)))) (q (q (q (w 0x5941a986491c7e 0xcec4ce889d00fe 0x5ae4e18007126e 0x6fc46f83171e61) (w 0x22f464d83c1045e 0xd4c4e8864902d6 0x267444e807f02ca 0x24dc39189e30676)) (q (w 0x1bc06980e9000e 0x2e320b2c1db1386 0x28b436b80331872 0x16b479685f682d7) (w 0x6ac0bb872f1b32 0x222446f823302d6 0x14b44b483f70f66 0x3f5c22b85f10dae))) (q (q (w 0x16640ed813b145a 0x278c19d866f1236 0x34c49b80e90e46 0x3b540378165000e) (w 0xcd2037c06f0bc2 0x272a069c9db09ee 0x1b8c4a540e98dce 0x5ae48c89de82cb)) (q (w 0x30c20dfcf8d0715 0x3dc49841db8132 0x3a6074894a866b 0x5921dec52b0ab9) (w 0x11ea1f7c18113e2 0x39d40518ac9007a 0x18ec31c8931132e 0x185c30884290c52))))) (q (q (q (q (w 0x5921fdc1810ce6 0x9cc0b2c38906a6 0x272a1fdc18107f6 0xa4449886ed0c8e) (w 0x204c1fd89d302ca 0xf1438b884b106a 0x258c0c0867307de 0x265c332893082cb)) (q (w 0x276c66180d30676 0x3fb462f43ef8c52 0x18a432d89d3141a 0xf142d6871a87f7) (w 0x158a22fc38b1ee6 0x28342d689d30c3a 0x272a238c6730e36 0xf144f8894b1656))) (q (q (w 0xcec22f827308e2 0x2ae450f83fb1262 0xfbc41788250f12 0x362c4e086f513b6) (w 0xfbe0c086731bde 0x258c1f7816513bd 0x24646f789de82cb 0x2ae40c68fee87df)) (q (w 0x34c7cc882511b2 0x274c4ed863509ee 0x29d476b8ee7132e 0x5ac4da833506a6) (w 0x5ae19d8dca81a7 0x34e44b80d31381 0xcd619d86371811 0x5941f780d301d1)))) (q (q (q (w 0x187a069c963136a 0x174412f40e98cb2 0x97e1a9838882cb 0x157c2b085d508a9) (w 0xe6c0f281cc87df 0x40e38682090206 0x20fc0e6c5190959 0x3bda0f2c58f0df2)) (q (w 0x17e437c8abd0206 0x7944d641038b1e 0x16c08189ba87f7 0xfee2c785f507f6) (w 0x2dea238c6e51361 0x123c0e685230d7e 0x1be42c787090912 0x8d42fa83fb08f7))) (q (q (w 0x25e21fdc58f0bf2 0x20fc4bc448b800e 0x2af41048ef689b7 0x17e41fd848b133e) (w 0x1b841fd42098b1e 0x163c2fa81e50412 0x1be424488f283cb 0x1a2c28f847a8413)) (q (w 0x26ec386870905fa 0x17d437c84890206 0x40e370805b0b1e 0x78a0e6c6f90399) (w 0x14b441b857b0736 0x12b20f1c58f0df2 0x1c242fa86ef0d7e 0x136c38681e3135a)))))) (q (q (q (w 0x7942c785f90df2 0x163c2fa81cd0206 0x73684b87b28207 0x250a0f1c32107c9) (w 0x1f7a0f2c94100b6 0x157217ec00700b6 0x39ca1cdc5cd087e 0x189a1fdcd7b00b6)) (q (w 0x40a23dc55d0dae 0x1fc6b144898b92 0x15842b985da895b 0x1a5438d44db8ac6) (w 0x18d47b345378b72 0x63c0c384008aa3 0xa0421b873c8ae7 0x16561e88e8c886f))) (q (q (w 0xdea2eeccc313b5 0x1b6c2ae43038606 0x100c202855c8bbf 0x256c02d89588bdf) (w 0x1e5440e86848c2f 0x18b627a8cb68c3b 0x26847c88d8b1355 0x19aa31dc9a51bde)) (q (w 0x84c62846478546 0x221c771828f1832 0xd4c0c0838913e2 0x23ec4cf818118da) (w 0x194c31d8bc68cdb 0x31dc66d0d52 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14295179351),(4,3874408230946910919270644692721797),(5,207993875794555023565875363844),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,121510330744860),(20,34155733401252737667211269),(26,66800826099900788803485832),(27,31133418915280303409061913),(45,712789),(46,1035941177416278159),(55,117111411507287),(59,89464347903039054343864325),(68,72845455382635813050351751),(86,47193029724323313617874886896212115460),(98,4422080338314117699579800034803847),(101,15435874357),(102,20871364656),(103,108313439338637),(105,7181353014),(106,279245718563225617),(116,9187550532427432140998),(123,815204864639705113),(126,7342691439533838475398),(129,140752589668571),(131,116010960257179),(135,15089733919008555704326),(143,810733705034899477),(144,2292169806059954773563903186337800),(145,7895918079571503816727),(163,569516498076514531763534659736),(175,1260136400722567394165816171108739898805559320),(176,1052283189384355031163605426184),(178,8302025738897511932049),(180,14130701413602044862537),(181,508967237542289439),(182,767606847874518221258622173202),(183,212945636025492529259076435972),(202,131957436063921),(208,10330505457795518857223),(218,2693494877130267500564),(223,69520835587228885514117270),(224,62870636581021727692275848),(228,9224371956933029240979),(230,176477455179801),(231,1040430480170344473),(232,1004404982089474194),(234,1396198901773951014),(235,548888),(236,968389381894627481),(237,959377231817392261),(239,1441203012210237461),(241,131404458836150),(242,117661972725812),(246,141574580417182622171313540291119479586841),(254,175924880678941),(258,74961333834901890245099640),(260,140753596285147),(261,66527433293879),(264,3800452665380647936007),(273,549707643026093256057979797638),(276,279807395833728110513388732462),(290,968374537145360519),(291,4058752127208505458726),(292,20871757879),(303,100617462005910),(304,194071185047614),(306,1182071540700682063875114361678087732961927189),(309,98967590600869),(310,94569275629700),(311,1013428127752904902),(312,1265568126448885833),(321,10846928735012546469894),(322,10847144907794660253702),(323,995412629463040040),(331,1040455772629491847),(333,819750800968704134),(334,1035923583082487942),(335,1035927981128999046),(336,1035927981732978822),(338,7859209291242790887558),(339,8043721778971679006760),(340,279803768539683857622758531093),(341,34156213156237184156172336),(350,89464680084040120937947153),(355,1819630178902294581),(356,5838725145),(357,544992731194376212),(358,32038784983802034472189980),(361,391843407372427272),(362,923348437818286213),(365,130579631866318395575762992),(366,1153054010523476149),(367,51681207705622),(368,102266259734690),(370,1441321209106374676),(372,13577312605488242360365),(373,1153042465181696188),(375,3800421132487614603289),(377,905323041642455173),(378,140749636509869),(379,103366241173637),(380,1085491219550281929),(381,508963389050380329),(382,657599221734514775),(383,75566719122439789465542804),(385,1396149973036703791),(390,9961593115210722435078),(391,21475221545),(394,557135889458790364289495687303),(395,695777617002347576090062823449),(397,100617461874836),(401,8855396509522657943664),(405,539068415982747392192498287055545553076265),(409,121502746542108),(410,4169459615997910106153),(423,131953274978448),(424,1080987069898621072),(432,819741999438700567),(436,812120101642940573180854870041),(443,2292169806060729590862042806558728),(444,3800277003554703794198),(447,421967749342159459622661945971799740268548),(458,1878035133500973082),(461,1013428127752904905),(464,67102098387169056237207694),(466,75564874335441879278280861),(473,11363433064927097757716),(474,16643981397),(475,851279847053607069),(477,103915527094429),(478,122060220833990),(481,23690199102),(483,1819512527802261548),(484,32040297639329678275895302),(486,14906410425567597223965),(489,436900846270644272),(493,210013029621791),(496,860288145685758111),(499,12819284126),(501,1126023616867565729),(502,8560226109437798195345),(503,69521167673658756234920070),(504,34156139369251541321482288),(506,495449291163623449),(509,981902380739707084),(512,887298196832829572),(513,896305396087570564),(514,950348591616016516),(515,124804368744580),(521,122105677222671446444474412),(522,121502545199166),(524,16107044917),(525,8523251546600273862791),(530,112163609419908),(531,116561924366468),(533,53332622835767),(534,1612350795918467145),(536,14906410421716353663005),(539,3837386685925652897799),(540,12027664488512367419431),(541,1002846888295692345365068611650),(542,12027736550504854511622),(551,1126020866880610492),(553,1002816059322052934992117514246),(554,1035941177416278150),(555,9150544426796638470207),(557,188022998622275),(558,508960090515644471),(559,14094280846850437333102),(560,116560312967252),(566,15100477493),(567,1819630178432155689),(568,14362001493),(573,8781690632659889864870),(576,10604191774),(577,15053020595190753755202),(579,923326993851793540),(580,140752589643991),(581,991319),(582,932334193106534532),(584,508963389050642505),(585,986377388634980484),(586,508963386902937648),(587,119860593524899),(589,262463237855234218180017823750),(590,99135754550044025355288644),(591,1044949476249731207),(593,111225344864159681416372293),(595,140748763627560),(598,1589810803387867158),(601,131955691004061),(603,1126032413833306332),(604,1585329197751640141),(608,64381978300462753186365464),(609,99135754586070623149301765),(610,1261030437329993745),(611,13209454081026391023695),(616,453140764248968723311400001544),(620,7859213798691984056468),(621,8265109732204750291094),(622,70126220951341722898841734),(639,7859218287996483903641),(654,1819512527466668073),(656,1121528264047263912),(659,123160269340830),(660,13208364209366676987945),(667,1720437186572705854),(669,3579091732646768836616),(678,544997683829112905),(679,945889561695021247652740915262),(680,99136086636478846428848196),(681,262470492037476332793527386156),(684,508963939410173993),(694,1878052727834763290),(696,1040449725516660871),(697,7932987261437885997188),(699,1085494517682479270),(700,8560329705974398263431),(714,4026982422),(719,77380144799411770892746909),(724,815247201408401556),(747,119988581118654520838250505),(748,117111411613843),(750,1657456611449176112),(751,122060220711091),(754,12987016787982040137801),(759,8191322731717166416004),(760,123709353918612),(765,80273342496889),(768,1884387),(770,176477455179807),(771,130870057134768111030018056),(773,100066832932904),(778,886432171444096440866301599782),(779,117661972742198),(780,14228717640),(782,32947139744644019507281964),(790,111225344864159682825822285),(797,616566985941888760394655408212),(803,1080992019110232105),(806,66528037273641),(822,7822243745500729360468),(826,1261038133911388179),(827,131957435981998),(828,1044949476249747589),(829,8302003224201131188381),(833,122113314206249756458860573),(837,131957301805228),(841,13208377720715449131055),(845,13422764104),(846,1085494518957596873),(850,131957436235982),(851,131957436039342),(854,10469974044),(855,12618036868861837647879),(860,435607954930828453738943761955108021256198),(866,544997683829129289),(867,77380144848956864553672879),(895,262471399174598936929398964252),(906,1010265461698437987236542169117),(910,968389378672681031),(916,1720437186975457367),(917,53332622934078),(918,1769950938648330244),(919,27716730935),(920,3449113),(921,1751958533056086060),(922,1823994134176776196),(923,1842008532686258180),(924,824258248282652820),(926,31435871731111196889497625),(928,508960090515554321),(930,3318025),(931,3350793),(933,3318029),(935,3318031),(936,3350799),(937,3481873),(938,3547409),(939,815239503753126021),(940,193520556793885),(942,15053002578593220976646),(943,3350807),(946,2629913),(948,3514649),(949,3547417),(950,1013428127954018457),(951,3547421),(952,3383583),(953,3547423),(954,60479448268848),(956,23690420328),(958,3350823),(960,14295474323),(962,3481897),(964,3547433),(965,262474118076930293647676858374),(966,14352044320389790793794),(967,1783483730447679532),(968,14499618272979467206722),(969,1819512527466643500),(970,1842030525603495980),(972,152458630924802334858062705820768063848457),(973,3726481016211514793992),(975,3547445),(976,2548009),(978,3449143),(981,3547447),(982,12214804534),(983,99135754568056224505602065),(990,3547457),(991,3252551),(992,8855396506223854534768),(993,3318087),(994,3318109),(997,34155954825245761330159633),(998,3481929),(999,3514697),(1001,14942340130748496445506),(1003,14610298737421724516418),(1004,756685010740740136),(1005,80273342496868),(1007,954843394345042004),(1008,1080944183911415920),(1009,594245072100710509292062048272),(1010,3416405),(1011,187468410421256),(1012,122060220833942),(1013,8560329695528098078856),(1017,963850593599782998),(1018,819735405523927094),(1019,129757137567931),(1020,1008928926910234782),(1021,1035908187637710950),(1022,12950091770787864870978),(1023,684627416702812184),(1028,3514721),(1029,1008886589873487968),(1031,8523301086194899755143),(1032,31133566412661804285370376),(1033,3449191),(1034,3481959),(1037,32946918338680239438708780),(1039,995412629463138356),(1040,810728206269186100),(1044,3481969),(1045,657604719426961424),(1050,3449209),(1051,123709354033300),(1055,14698586312),(1056,8301994210401719582854),(1057,72544293852406379034591380),(1058,3137905),(1059,815249400364433545),(1067,725163654659670032),(1068,116010624778388),(1069,1117012568181407864),(1074,7268841412844082880644),(1081,53171412006152339592386521243599675438),(1091,815235655193903188),(1092,227054990057503),(1100,10920940921525658525704),(1108,6490650879657268016648745268994077),(1109,238048428613654),(1116,980554900497293909559706402845),(1125,711649014467035166),(1133,959367336615452819),(1138,53332152868886),(1140,53332152868889),(1142,58492522465415955934092620724577951773),(1143,210560637919254),(1146,1022593787373476292885285101641),(1148,132506252386464),(1150,4203844295831905861346396612486092349222961180),(1154,1040449724912705683),(1156,1085495068646285488),(1158,194065480204308),(1159,123709488275604),(1161,25636487227),(1162,197369921331294),(1177,13577312602188096856112),(1190,122406174390860263425384454),(1193,1491011),(1194,126451958226985),(1202,11275280424),(1206,66527433310268),(1208,7859069664260307075112),(1212,1736825),(1214,1080990366486618164),(1216,140751784255693),(1217,905316444572688534),(1219,824258248953725061),(1221,1116972980930379896),(1228,99135754491495030840434713),(1236,13577312604388730732585),(1243,15089828501747556081668),(1249,127005673848919),(1254,702628069370306588),(1262,436900847075950640),(1264,1585320400853270605),(1266,175925887426591),(1267,1540287703718486089),(1269,222108462866476),(1270,2892057),(1271,99517413433477),(1272,104465887043734),(1273,210013029589023),(1274,69521167673649411661299865),(1275,3468379737509561810952),(1277,3383639),(1278,2810185),(1279,15053034108739421585474),(1280,3383607),(1281,21542846526),(1282,279253415144636436),(1283,270242367599198228),(1284,1071984270166614182),(1285,1261055728110739476),(1286,210014305050686),(1287,1080962874736451636),(1288,1265559328744988697),(1289,1013427028241252552),(1292,138003474981012),(1293,1153051261744619668),(1295,3383679),(1296,689133764974657566),(1297,5838921759),(1298,1013428127551529110),(1299,10330559503190271901704),(1300,968391031363379333),(1301,1013402835562471559),(1302,990909030104211609),(1303,140754200109225),(1304,4169419057209629024276),(1306,9998612718994336612418),(1308,60479649857628),(1309,508963389252026448),(1310,31133566520765789206003734),(1314,176478126587984),(1315,3579091732649117876255),(1316,1932097572764876880),(1317,1724931989905834064),(1318,1040449725517078678),(1319,1013428127752511641),(1320,990909030104408265),(1321,999917328266420359),(1322,25636356151),(1323,6308741168),(1325,1445712109395959849),(1326,3691380774),(1327,57429843203460139597349006),(1328,140754200436937),(1329,10201538584),(1330,990909029768831124),(1331,58492522465415955934110635123087319069),(1332,9445818456959310438560),(1333,7464798319496271834376094674976816),(1334,126455917781094),(1336,50476822428524566930915369),(1338,16711753897),(1339,9150274193224595308596),(1340,8855126288044705611828),(1341,226505905651792),(1342,262470492037476332793191841836),(1343,824256599686299783),(1344,103366241001619),(1345,117110606307475),(1346,33249297426092078395867158),(1347,7933005284632488460420),(1348,120960709206164),(1349,6641530511650326749316),(1351,140752186679453),(1353,117112082505876),(1354,274853518764904977228000968708),(1355,32040113316021723254480940),(1356,8560244123832280973383),(1357,105015844151461),(1358,3416373),(1359,1153054010523623612),(1360,1153054009516851357),(1361,968389382095757447),(1363,100617461932180),(1365,25703202864),(1366,118210789007510),(1367,25637412919),(1368,725163659088871452),(1370,109959283875945),(1371,1013428126947205270),(1372,3383655),(1373,116010759012502),(1375,1153045214564843725),(1376,1126032413094748317),(1378,176479200403518),(1379,968358042658701342),(1381,1040445326731427912),(1384,13422362677),(1386,14362001461),(1387,959379434061930644),(1388,7416307274094698725521),(1390,1157549363880935602),(1391,20804198438),(1393,4026982438),(1394,257509664014224383754369138696),(1395,2629929),(1396,37222724788103240020365959704943403144),(1397,554661822473859659052858130574),(1398,10200981528),(1399,17614238568165740544017971682778382365),(1401,3449175),(1402,959370086871089305),(1404,136904701436071),(1405,21475229727),(1406,227055460081734),(1407,3449161),(1410,31435650401713008532832264),(1411,1612350795918647366),(1413,18777556473199826381419965279472074758),(1414,2150190453584585897409895756611588),(1415,103915996954786),(1416,3449129),(1418,100617461989524),(1420,10201243672),(1421,120410952949917),(1422,21475287088),(1423,124258908332179),(1424,53331683164191),(1425,6510215199),(1426,3514711),(1427,1035946125218201747),(1428,9445723857174792601762),(1429,89464680070535919931039782),(1430,6752283043033209102486),(1431,100617461932165),(1432,64987621932496274090868764),(1433,63476206507170135196876932),(1434,23689936956),(1435,436900847075967036),(1436,1585329197751697481),(1437,175929444081695),(1438,4169401061504159547433),(1439,13208377720715449393225),(1441,1585329197751713809),(1442,810731502521982997),(1443,1787965337157812228),(1444,99135643779503741924089881),(1445,959366236432547868),(1446,12147990675),(1447,131955623329893),(1449,103366375415972),(1450,1130527215823978696),(1451,34155733401264832295149588),(1452,99136086609449551411879961),(1453,31435650392705809278074888),(1454,99136086640987943144570948),(1457,34156213174255431157792848),(1458,13023869734385554604100),(1459,34155881083315910609543238),(1460,123709488275652),(1461,75566055071195379098968221),(1463,126457259958377),(1465,21542395942),(1466,103366375415941),(1467,99517749108884),(1469,16712081640),(1470,12080291892),(1471,27716411430),(1472,2695449),(1473,180871340654600),(1474,900799097895395409),(1475,66497856775238581711151237),(1477,756683907134595081),(1479,93695551328666361425813529),(1480,3394583752915957219336),(1481,2433305),(1483,279249566853939220),(1484,53198639737299335484866695),(1486,6715317457704702353462),(1487,92368641335345),(1489,1261048031395127301),(1490,12987016795678822875185),(1491,12214255669),(1492,990909029164556421),(1493,277332120402588641210264829996),(1494,463924093772029977),(1495,226505905635415),(1496,176473294159880),(1497,270242367599198216),(1498,1261037035473543173),(1499,66498779238544706425299091),(1500,31435023117833409453539336),(1501,65894390187793823386845316),(1502,963862685744357416),(1504,62129319690288),(1505,14227767349),(1506,4868332964281059952614886513688712),(1508,66499000599473590939918484),(1509,716156463458951304),(1512,227056735281246),(1513,8855391971833539076169),(1514,1441214007326769169),(1516,8302025743298779676831),(1518,8302025743298712887456),(1519,118211795779732),(1520,1080990361453142057),(1521,34154847844943360432480276),(1522,89464347903039054343880729),(1523,89464679944432381115809817),(1524,123709756727494),(1525,12618036865012607475737),(1526,7822122132367738052740),(1527,72845455265533977341075592),(1528,210014305050718),(1529,2150128559605231334346751075393563),(1530,34156213156235533949059120),(1531,3137895),(1532,136905372795105),(1533,136905372786913),(1534,12819210398),(1535,118210789040275),(1536,9150553435095270719608),(1537,900799093062967305),(1539,13208332683068834390054),(1542,16711999689),(1543,71937838568131166416920721),(1544,34156213174255431560069158),(1547,4169432582853663203376),(1548,91819959591047),(1552,9445746393866908729503),(1553,9445818456958974943392),(1554,131952670801969),(1555,70428452356703584127434902),(1556,9445813953359213371592),(1557,87971199107205),(1558,99516809453721),(1559,1040435979809603759),(1562,1080990368634101844),(1563,8855401035659521876039),(1564,1044962122310688903),(1565,959382182505652377),(1566,99139185693982980500168729),(1568,124806717800596),(1569,968391031027835033),(1570,72846340934458086889406640),(1571,31435023117832309941911560),(1572,1013430327111630998),(1574,1040432131183132807),(1575,423386195406520339),(1576,824258248886698134),(1577,100617462079638),(1578,4169428083101185572912),(1579,9261089783251350077590),(1580,963870386419851397),(1581,4169428083101185572905),(1582,4169428079252760559647),(1584,13577312604388730921008),(1585,131951059410985),(1586,210560637960240),(1587,66497856797758229383905413),(1588,9150490359409638965264),(1589,123314344747336099095494722),(1590,824258248483979412),(1592,62128715653161),(1594,16643981365),(1595,14942159953224739758086),(1596,954848893111279751),(1597,104465887043719),(1598,140751784026269),(1599,824246703410585748),(1600,66527433310256),(1601,9445818456959444811983),(1602,137454390231218),(1603,900819991636017215),(1605,1474681),(1607,193528878342238),(1608,11843278096073809510436),(1609,14094443002827449352254),(1610,118211593429015),(1612,2287612460463764455441),(1614,102762421323924269040902169),(1615,99136086640987943144554504),(1617,140751247286460),(1619,14647012062339038109700),(1620,1540278906014343187),(1621,12618036865012607426579),(1622,12214509622),(1623,210013231210558),(1624,123314603042287727034376258),(1625,64079746868077093224218708),(1626,129757137567923),(1628,138003139313814),(1629,1261030437598470149),(1630,544992731194359816),(1631,175929444237353),(1632,16644735060),(1634,136905372737705),(1635,7932901679850289528979),(1636,968373436358566035),(1638,8781690634858913194150),(1640,999917328266616967),(1641,89464348038150891455676424),(1642,117661972078678),(1644,176475777458198),(1645,1396149973036507155),(1646,136347026006057),(1648,193520556793941),(1649,855784545857036423),(1650,89464348029139843910148101),(1651,15033172021),(1652,112163609419941),(1653,990910129817165981),(1654,117112082702493),(1655,1661881595122647120),(1656,8523395679379461947524),(1657,13208337187766832390185),(1658,1720435537305067551),(1660,227053312335894),(1661,14362288214),(1662,67798091991572551582523688412303081520),(1663,64080743203954847623815303),(1664,544975689837912084),(1665,117112082899145),(1666,990909030104211589),(1667,9150589481488032718968),(1668,74961333861926786544353400),(1669,53331683049503),(1670,423386195406536724),(1671,1396149423549374502),(1672,886440029462153668466274345064),(1673,1040453574143320214),(1675,67962582286406772106685809587392741382),(1677,21476384830),(1678,1261048030589820950),(1679,1261048029516038161),(1680,968389382498754719),(1681,1396149973036556313),(1682,14905478176595635576885),(1683,119860593524836),(1684,544758000333995134208894566557),(1685,968387732626989206),(1686,8560329699926614810760),(1687,25635987503),(1689,153941627314184),(1690,1040449725718405270),(1691,51681207738397),(1692,31433842382078812268691464),(1693,1396146124343336982),(1694,84628017435285879810891796),(1697,47832447000596),(1698,1585329197751574557),(1700,80273342496821),(1701,9445723861023552995476),(1702,25636462686),(1704,36558131129543863999969552932295352328),(1705,7748142940296344128765738736795692),(1706,99135754491495030974652441),(1708,207993875794555024665588318212),(1709,108312969494662),(1710,1261048030589820948),(1711,38219666111918883185151430578186289254),(1714,3088713),(1715,8117535783463230546077),(1716,170427993546777),(1717,7932955736241568268447),(1718,118210788769887),(1719,210013231112254),(1720,7932816107058785976420),(1721,855784546460033047),(1722,18858360887),(1723,1044945627757215825),(1725,981902380337037398),(1726,31435650401713008532815880),(1727,116561655144520),(1728,3837202016899514548232),(1729,27649359920),(1730,16712081639),(1732,25703202876),(1733,2040049),(1734,968389382095954055),(1735,959382182773817476),(1736,136353669906533),(1737,233104049233982),(1738,66498484090639526938181777),(1739,1153054010523426989),(1740,70126220951332925597876358),(1741,846777347407708328),(1742,1540282755445891091),(1743,3800421132488084480022),(1744,67103316034419602213765266),(1745,72845455265533977341075596),(1746,116560447184950),(1747,453139855414624048510868332552),(1748,62129319632937),(1749,981897982156275909),(1750,8043739798320541401236),(1751,20804198422),(1752,6510051359),(1753,2941239),(1754,14942340134597927993410),(1755,14610298741271156064322),(1756,27716862014),(1757,1035890043413520425),(1759,8560244127685135638726),(1760,53332152868912),(1761,508963389252026460),(1762,1121528812125200541),(1763,163279154626568),(1764,31433842382079911780335624),(1765,60479649480735),(1766,508963389251649567),(1767,508963389251592223),(1768,959367338091905157),(1769,959382182505652371),(1771,122060220809287),(1772,130305551278212),(1773,12101960372664677203976),(1774,10551960978765486694414),(1775,170434436251703),(1776,7674638256168252850309),(1778,1585320400517718047),(1780,1585320401457192977),(1781,596749970605233053198351302801),(1782,12282257558),(1783,2040033),(1785,981888633085845650),(1786,824256598612541575),(1787,436900847076171798),(1788,8855482117502895767718),(1789,968373436425642131),(1790,1860043277261791305),(1791,968382783818088601),(1792,63778253305456582278062212),(1793,69521167673658758919274630),(1794,12617801780),(1795,720663361822457991),(1796,87421443252359),(1797,197369921331255),(1798,1720437186975481918),(1799,1720437186975506463),(1800,34156213156237184021954608),(1802,995348850271772694),(1804,87971199090823),(1805,968361891486441620),(1806,117658348167263),(1807,131954818097257),(1808,815249400364433540),(1809,8265100695865148883040),(1810,11274723368),(1811,51083240913905368058355783),(1812,227055460081686),(1814,118211795796118),(1815,1121514519010975892),(1816,7859128219301800099880),(1817,1008892084880908341),(1818,12618036868861838041110),(1819,21475328031),(1820,14130714927699797540944),(1821,120960574963781),(1822,120960709206212),(1824,1153051262080164028),(1825,8264857501485405077600),(1826,24092983358),(1827,968391031162069127),(1828,9445818456959444656288),(1830,7416406367030597566612),(1831,120960574963845),(1832,1121520017173348512),(1834,53330005327903),(1835,508960087898136607),(1836,887312492832915590),(1837,175925551824927),(1838,12544222866020157857817),(1839,436896997308817433),(1841,9445818456959444811977),(1842,990909029500035205),(1843,8892344075504718176401),(1846,5903647236803349586053),(1847,5903665252851260727429),(1848,7859249834636969386117),(1849,981901280825409620),(1851,1126029663510429853),(1853,7010555477762455486575),(1855,66497856775238581711192197),(1856,118211594543254),(1857,436900847075909663),(1858,118211795853460),(1859,136904701649097),(1860,21475328055),(1861,117112082899092),(1862,34088887443478),(1863,175926021529617),(1864,47832782790687),(1865,116011228913814),(1866,25636487223),(1867,210014305050679),(1869,122060220809351),(1870,131957301747884),(1871,999917328669024391),(1872,999917328669073543),(1873,122060220833927),(1874,8523395679382683246727),(1875,16712007905),(1876,118211594215559),(1877,257517825001475639486164705288),(1878,29058588694),(1880,1085497815747567748),(1882,2039913),(1883,56631157514281),(1885,1040432131384615062),(1886,118211795853513),(1887,117112082505881),(1888,118211795460249),(1889,1080973868241920017),(1890,15033860192),(1891,138003609215111),(1892,1013428127148531847),(1893,103366375415956),(1895,170430141227033),(1896,13577312605488242302993),(1897,495449291633590334),(1899,16711999657),(1900,900782054793936963),(1901,2695489),(1902,13577312605488242360361),(1903,123709354033348),(1904,16712081609),(1906,72845344589573134576918664),(1907,16712081577),(1908,968389381894381703),(1909,1117020816129196073),(1911,64987400661665223802036359),(1914,990910129817165977),(1915,122060489285782),(1916,100616455241875),(1918,905311496300576903),(1920,959366238378950809),(1921,108312164221061),(1922,968374535467376775),(1923,1008928925903593630),(1924,1040455223410417811),(1925,886453928013460628651850924038),(1926,206716307120201),(1927,981897982155882520),(1928,1013429776953188487),(1929,508963389252026441),(1931,792726454291046533),(1932,999917328065290393),(1933,1013427028241260745),(1935,1040455223679312073),(1936,5903647236803349586055),(1938,30830486416546749686530052),(1939,237502095745086),(1940,23019053087),(1941,262472003526792244406432153644),(1945,193520556818509),(1946,64381498707634834069553192),(1947,15200626083974682845201),(1948,1157562007659872340),(1949,252559716987521837668862312452),(1951,67708074141689837486588054),(1952,4169428086951623770150),(1953,279807698175895012606894129200),(1954,111225344864159682557190192),(1955,1008926177124515936),(1956,3468379728163981434902),(1957,14906410421715883859997),(1958,512564606734553706001419346056),(1959,13503521126143398363185),(1960,32989040074774),(1961,9150485859658302169097),(1962,990909029500002437),(1963,8781690634857772146857),(1964,1071983720075411495),(1965,1010193228122421061514877747227),(1966,89464348029142593159110664),(1967,262474119257666047147497807878),(1968,87971199082632),(1969,15033376864),(1974,67102725612504056029503623),(1975,120960709206149),(1976,123709488275589),(1977,999917327058518166),(1981,1842030525804879918),(1983,1012738319093439244299231444996),(1985,53332488675350),(1986,1117014217918627960),(1987,391851652568784904),(1988,227056735281214),(1989,999917328065093785),(1992,508963389251969097),(1993,495447640218460182),(1994,1265568125979009046),(1996,508963389251911711),(1997,15033172053),(2005,13577312604388730732561),(2006,100617461932185),(2007,14295670941),(2008,16644833376),(2009,1387137825308483604),(2010,1720437186371239983),(2011,59847953106111429574983815),(2012,860289795288826018),(2013,725166961448943632),(2014,12752183459),(2015,1720437186975481887),(2016,6678446520544795213854),(2017,1035947774888738918),(2019,981897982156013608),(2020,1819512527668027438),(2023,3023169),(2025,9150301217023463555192),(2026,9261382534821597225080),(2028,8560226109437932413063),(2030,65894242622850078675615876),(2031,490279570148915054280358805576),(2032,8264965591174996852832),(2033,15089819494548301324294),(2036,7822243731756700311687),(2037,8892344075504718569632),(2040,100616253898804),(2041,9150409306713055330424),(2042,616563963369094323334083297414),(2044,9150287705672744869909),(2045,1819630178902294588),(2046,8264843990133075779605),(2047,1335417),(2048,5829873772402676318229),(2049,235303072489566),(2050,188573828309086),(2051,136904701649065),(2054,9445818456959310102673),(2055,9150598493085333971064),(2056,8892344074404334141599),(2057,77380144848943670346776751),(2058,55012803184930330922893340),(2059,24763678768),(2060,4169292957517695074321),(2061,5645383803774993989662),(2062,175929444253743),(2064,8265145769249046364316),(2065,70126184003803232857030790),(2066,13208377720165559361609),(2067,1080990367829262441),(2068,495453140528119846),(2069,7342628397935618048132),(2070,13577744987886713684072),(2071,4169292956418183430161),(2072,8523220018653901873302),(2073,9445818456959310471328),(2074,127555161366691),(2076,1616854395545960510),(2077,111225344864159682556985361),(2078,175929444253713),(2079,1117016417478754424),(2080,13208364209366677250121),(2081,4169428083101185572881),(2082,4169459613798484394001),(2083,123709889871900),(2086,1720437186975424543),(2087,128452537793668148296753200),(2090,1819512527667970077),(2091,227055661408278),(2093,114912388489348),(2097,1085495618804056136),(2098,3800466176181677776937),(2099,9445818454207913902242),(2103,824246703410585736),(2104,31433842382078812268691473),(2105,1261055727171215367),(2108,860210070494019601),(2110,111225344837133135849709616),(2111,83019638169655),(2112,508965588745044016),(2113,59848063818106017361830023),(2114,1860039978256883737),(2115,15435874389),(2116,1819630178432057388),(2117,111225344864159680141066285),(2119,14906410425567597264951),(2120,11843170009681141792776),(2121,614086269791109173350273114232),(2124,227059285344343),(2126,1585320400316342301),(2127,1720511407701557335),(2130,423386198627786759),(2131,13208377720715449393231),(2132,1540284404713578521),(2133,227072774250575),(2134,1121528263711826068),(2137,131954817966121),(2139,544758000001782588701643317396)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695527 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc04606815f1319 0x3eb458789a5115e 0xf5c31d89ab18b6 0x1f7c13389a3124e) (w 0x16d40bc8173119e 0xdb46fa83a718da 0xdd447d89a706de 0x37bc4d083530332)) (q (w 0x57e37a86290cda 0x3ce42da8f411345 0xf141398299134a 0x221c7f48c7b0712) (w 0xd4c379815f0266 0x57e3368def1342 0x118231dc3af1b61 0x2c120afc9a302be))) (q (q (w 0x37f4400466d89f2 0x1aee07d81928d0b 0x99401586e70015 0x1d843e481a506d2) (w 0x13bc0a781591bfa 0x1fc58289f709d2 0x269c4b78ee7124e 0x10bc4d1862f0b6a)) (q (w 0x57c4468f911356 0x13443298bd28057 0x23ec37389410dea 0x3b5c493807f0b6a) (w 0xac0af888d134a 0x2e4c5f2402b9346 0xe140a482730346 0xcec6d383c513e2)))) (q (q (q (w 0x25041a98bfb1356 0x57c446807f0f36 0x2a043ef42658c92 0xe1414a83b705ee) (w 0x134647d835318f6 0xf144d5833b1b4d 0x11841a984d117f6 0x223403f8265115e)) (q (w 0x192401589a102be 0x16fc4f342659346 0x60c4f787de89a3 0xe141c483e10312) (w 0x368a35ec35311f6 0x2d4c0fa83b70a3e 0x94c4d58869162a 0x2f94156833b0672))) (q (q (w 0x57c446807f11f6 0x1e2435e8273045e 0x1af41398c071032 0x42c39c42ad8c92) (w 0xede0d181a50292 0x1eec820871307e5 0x1d843b48ab911ea 0xab40a383a7076e)) (q (w 0x233c373894106a6 0x9944d2842f1f0e 0x22344d182a300fe 0x51e01589a102be) (w 0x99647d8289161d 0x2c5413280090709 0xd4c47d8b7504ce 0x98c1328b528013))))) (q (q (q (q (w 0xd4c47d8b2d0712 0x6240c187de84cb 0x2692004c00904ca 0x233c2e28491200e) (w 0x268466289ab0012 0x11840a389270056 0x3e540cf40099346 0x1c4d0402b822a)) (q (w 0x3dc494414780b6 0x934128862284cb 0x118634787fa855b 0x1af6128824d0c4d) (w 0x241a35fcd491041 0x93c1b788870dca 0x5c35f824b002e 0x1b0643f801b0022))) (q (q (w 0x1372384c33b0fb1 0x1376128824d002e 0x171a24ec4a10939 0x14542fb44a18ffa) (w 0x171e2d68dd68a2b 0x14da39cc4d308a9 0x364a39dc42d17ee 0x21cc702473f87a2)) (q (w 0x17ac1d384a50ace 0x1ef440483f31672 0x1ac45068851109e 0x2444478873f1052) (w 0x18d427b868f07a2 0x1e0e80b8f448e87 0x1e0c197873b0e85 0x1cee31a83d10d1e)))) (q (q (q (w 0xcec5ac8edb07ed 0x24444788a968e87 0x3d143588337094a 0x153436284f70e26) (w 0x192c37688391052 0x5c00d80111316 0x67c2eb81a48e27 0xdc45a9810b202a)) (q (w 0x1f5c7e4905511ce 0x5c008824f0fa6 0x1b0448888f10496 0x1af423045d7874e) (w 0x127447e84290d1a 0x16e42eb85890b0a 0x1dac3e783f7065e 0x20f441d85670f7a))) (q (q (w 0x25b437686c50a9a 0x5c008801b0c96 0x118627b891111e2 0x37b22a6c7090f05) (w 0x6c39d87f5031a 0x16f446080170022 0x442da87f30ff6 0x1f622c2c0170036)) (q (w 0x189c32d84290e86 0x5c008801b0c42 0x175e3608251049a 0x6c314865b0a99) (w 0xab22a6c0170022 0x175c346854d0cee 0x246c16b86a90b0a 0x1a3438d42ad88c2)))))) (q (q (q (q (q (w 0x38343fd454d8bae 0x17ac4008a1f0a9a 0x5c008801b055a 0xab6230891b09ee) (w 0xf5c3fa8d6b1181 0x44127801b07a2 0xab41e2824d002e 0x16cc635800a849f)) (q (w 0xa44db80f502b2 0x2ce42f581dd0552 0x201c1fc81a50346 0xcec0b087b90ece) (w 0x18a43ec87db00fe 0x93c47f84dd1fea 0x5c008801b1216 0x24444788251049a))) (q (q (w 0x1c4c36084f708b2 0x1fca005cf91055a 0x6c008800b049e 0xf6438b400b802e) (w 0x447ff898a8053 0x183a07ac0170036 0xd32127c6110872 0x94616090350142)) (q (w 0x238a154c8e30cca 0x3702156c0f714ea 0x1bd407a434d8676 0x1fd40858ff08873) (w 0xcec12e82d31a72 0xab43ed835f00e6 0x6c07a800b11ee 0x1aa415480170022)))) (q (q (q (w 0xb5c126824b05a2 0xaa607a800b11ee 0x93412582d104a1 0xcec69c425185ae) (w 0x6c15486be855b 0x20aa154c0170022 0xc9c19f82bf0142 0x92c00b80110036)) (q (w 0x3341be424d849a 0x238c332824c819b 0x3d400588f70676 0x10e215fc0cd049b) (w 0x3d400588f70cb2 0x32bc3478cfc81eb 0x20a439b891111e2 0x1ee40a68157143e))) (q (q (w 0xf441fb82bf0f66 0x1fec12682a911e2 0x5c008801b01ea 0x3d450687fa8553) (w 0x9341fb87b3143e 0x3d600b80110036 0x1fd407a83c51f79 0x5c008801b0552)) (q (w 0x18a412840f58d82 0x1aa400588f701ea 0x1f6432189068017 0x5c008801b0016) (w 0x37bc481400b81ea 0x17ec4c5400b8016 0x4400d80170016 0x17242c685f88017))))) (q (q (q (q (w 0x93619f83f881eb 0x125a128c59b19d5 0x1fea154c5970b1a 0x2ada15fc2730c4e) (w 0x2c2f742d182f6 0x1014201856085a7 0x18fc69342d78016 0x121c24684930dda)) (q (w 0x176c2f744398016 0x2c24684930bc2 0x11846f78f4688c3 0x2c243848d0926) (w 0x11840c6856088c3 0x118600584050806 0x2dfc706868d057d 0x2c20184070eea))) (q (q (w 0xf441fb87b3143e 0x15362d685ee857f 0x1fd4005833b057e 0xf4406642bf88c2) (w 0x16163d2837c819b 0x187a2a6c00b0a99 0x383434687fb0cb6 0x2c20184070e36)) (q (w 0x15840a485848baf 0x1f642a685d71096 0x11843fa83d1057e 0xafe00584050806) (w 0x10e615f84391315 0x173c38d8ba51e8d 0x54c46585650b5a 0x20241fb837d0292)))) (q (q (q (w 0x20ec3de87ab143e 0xf4421c883d1066 0x121c24684030926 0x3d5a21cc00b080a) (w 0x383438d87fb0d1a 0x11860058403080e 0x3c3437686331fbd 0x1f64230884b106a)) (q (w 0x2c2018a570676 0x232c0c682d688c3 0x262c2a6846107ae 0xafe21c87f5057e) (w 0x10043708b690fbd 0x37bc42d42d78016 0x15840bd85db05ae 0xafc78784050806))) (q (q (w 0x2c249848d090e 0xb5e4778e0c857f 0x1a9a15fc2bf05a5 0xb4e311861f063a) (w 0x1f5c18ec7bf049d 0x11862cd85408873 0x15361a98add0de5 0x1dac40685b50bcd)) (q (w 0x3d1c2a687f51416 0x3b7c085857d0ffe 0x216c2a285411876 0x100420382fd07f6) (w 0x124c15f8d7b080a 0x20840058487091a 0x173474d42fd9a92 0x121e2e48e9a87f7))))))) (q (q (q (q (q (q (w 0x1ae2246c05b1359 0x113a249c7bd0ed6 0x1512227c6d10962 0x4dc3f945d78272) (w 0x5f43f94621824e 0x2143f9462382e6 0x25c3f946338122 0x11046df465b8116)) (q (w 0x33a42a246778cb2 0x1afe1b986bd9d16 0x1a0e0a684530d05 0x2ea2362cdc70561) (w 0x174c77b4709807e 0xcec32787828e27 0xfc01d85448e37 0x1fc669403b8a56))) (q (q (w 0x1b402581a28e77 0x9be225826e8e87 0x374a3d2c5972065 0x172477b47b18a5e) (w 0x141c39285f48f8f 0x18e031847c8f93 0x2bac57483111f6d 0x4bc2a147d58182)) (q (w 0x36d43c947dd8a5e 0x1b944a047df861e 0x1ff60ba85608fdf 0x4a292c4d50a49) (w 0x19da3ffcbbb087e 0x3a4169848509ae 0xb4e53a891c81d3 0x283c4a889470c86)))) (q (q (q (w 0xcec15546778d52 0x12b625685ea903b 0x14a2415c1310355 0x8f480645299c8a) (w 0x1fbe3f789469063 0x75242ac1751041 0x10a43bf85631402 0x1dfe0bf885483ab)) (q (w 0x80a42ac3c30bd1 0xf447a0486397e6 0x21f61e8852890e7 0x5ec46248878d1e) (w 0x22867e786b2912f 0x25f40b582d3127d 0x303449f8ee1129e 0x28344a448bf927e))) (q (q (w 0xfdc3d98a1f181a 0x3b844a7833b07a2 0x1efc6db8bf091c3 0x3b7427a84ed049e) (w 0x1ee455c8a1f1052 0x16c4a5893b0f66 0x24fc770894f0cee 0x10a4556838c91d7)) (q (w 0x23c6308860f04e6 0x13d417687df17e1 0x2ae44128edd0d66 0xf144a5893b11e2) (w 0xfe433b8bc10796 0x794770894f0676 0x212c40988f085db 0x2f041e288eb05da))))) (q (q (q (q (w 0xcec33b894912fa 0x238449c818d129e 0x22fc462893f1dc2 0x3a2176c53903ca) (w 0x19642228a4d0dae 0x238449c818d05da 0x24fc29c81e51dc2 0x10e2074c8bf118a)) (q (w 0x1e3a176c4b9098e 0x36e4400431d863a 0x24fc07482d28873 0xb4e50183f681d3) (w 0x251225cc33b07ae 0x3a607486599bde 0x10a42738e7110bd 0x16d4542881d208a))) (q (q (w 0x6240c1894305fa 0x18dc49f8149031a 0x174c3ff85608cef 0x6342958ebd0fd2) (w 0x1f7e39787b28d67 0x21344f584ed0875 0x205433f86810d6a 0x3d043088c11104a)) (q (w 0x10ee34785b517a2 0xf5c1c586771189 0x383233bc68f078a 0x10ec13986771556) (w 0x18dc17d8939128e 0x24744a5893b0676 0x16d449f8c0d1292 0x3a44a08def128a)))) (q (q (q (w 0x1acc6e588c48877 0x19de48e833b11ce 0x251c33b887d1271 0x253c4be843b1286) (w 0x30344a289491dc2 0x250449f891d1bde 0x1eac69140e981d2 0x10ee1e88cf510a2)) (q (w 0x3a649f8a7501d1 0x25247c88ee7129d 0x116403780e91dae 0x7962a581e501d2) (w 0xcbc03684931019 0x3345dc8b39114a 0x393c49c857d0b4e 0x6142148403031a))) (q (q (w 0x1fa42ae88c50292 0x3b4c2d685bd1d36 0x14ac4a5893b11ce 0x3a427b81e51286) (w 0x16f444b87e8819b 0x393c3bf44938b5a 0x17a4214857d0ac2 0x213c4098809160e)) (q (w 0x251c2498e0d1096 0x25f429580cd1106 0x253c27b86350c12 0x7944a180e91dce) (w 0x63467183ee819b 0xf441eb8939118a 0x116429580cd078a 0x18240f2894301d2)))))) (q (q (q (q (q (w 0x3b5c4a440cd8fde 0x6142f740cd819a 0x251a1f7ccf10316 0x1fc3f38587193a) (w 0x47c066891d01d2 0x2ee208fc8a50332 0x1fa42ae81490852 0x325458245ef8a56)) (q (w 0x13dc2f785ad095a 0x3a403f894f0c9e 0x250c066891d0a56 0x340a245ef83ca) (w 0x2c9c22a8dad0cef 0x1f9e29585611d02 0xbc0c682410069 0x2f7c2a089391516))) (q (q (w 0x102413d84df10be 0x119c309845509f2 0x10a403087391aaa 0x18a4295807f0bc2) (w 0x1d8455c894916f6 0x52468e87670f9a 0x17bc6c2883f0fce 0x250407484590332)) (q (w 0x250c066891d023e 0x323c727406183ca 0x184e0f289430a56 0x16b43098a8b1b1d) (w 0x1dac40680610aba 0x20fc3f381491a3a 0x250429585ef1b0a 0x3a422c8199023e)))) (q (q (q (w 0x33448e81e51286 0x393c1eb841480c3 0x14ac0bd877f118a 0x250c03088830926) (w 0x362c290411f83ca 0x393c094882108a2 0x1584740881f1512 0x3a422c852b023e)) (q (w 0x250c0308883019a 0x220a030c7ef03ca 0x2df44a085ef1d82 0x362c03081e51286) (w 0x6343f440618cb2 0x3a66328718819b 0x157c08fc5750db9 0x17b207fc0fb01fe))) (q (q (w 0x34cc2a341e5921a 0x124e0c68564882b 0x151e03a806d168d 0x175a2bac7790bd9) (w 0x1844a845d78a56 0x9c0d240619916 0x3bda013c07101ae 0x13f42f440d782f6)) (q (w 0x184e2de85ea8bdf 0xbb232cc0991c01 0x108423b42ed99c2 0x1de62428f068e73) (w 0x1dfe1ad81870711 0x157c21485ad1609 0x23bc74a47e78ac2 0x3ec20147ef87a2))))) (q (q (q (q (w 0x20761de8ea30fd2 0x1092395c5bd0e55 0x20860c5881f8ef2 0x2daa0e5c1cb198d) (w 0x5433b485f8b26 0x150407e857a8cef 0x1bb4756883c81fb 0x220e6db88b890fb)) (q (w 0x14ac727881d1511 0x22962748de4912f 0x1a9a45fc3d11d1d 0x15cc69a46a78642) (w 0x2fdc58348c58842 0xbc47dc48e19f7e 0x239e15d82f1872e 0x3d62328c6510dd9))) (q (q (w 0xcec76e82af0d1a 0x52c0a88b4691d7 0x1f8617e87e091e3 0x6d2005c00b122d) (w 0xc5c0d241b58676 0x23ce2e28774862f 0x1f8247ac17d1899 0x2bea47bc12b027a)) (q (w 0x1fc18b48fb9762 0x223402d888e862f 0x249c02d892891fb 0x189c353838c9203) (w 0x189e37489aa871b 0x1a9e4d6805b1375 0x1302485c3591535 0x143c23f44c1825e)))) (q (q (q (w 0x41cc5a3450f883a 0x5dc790490d9976 0x245e0e282249223 0x332311c1810c45) (w 0x174c06b40cd8b9e 0x72e1ae81ca81af 0x2e1a260c13b0981 0x14c42434919846e)) (q (w 0x1ff629987fc890f 0x187242fc52d10bd 0x18f41b4461d8ce2 0x247631a8b3e86d3) (w 0x1cea491c6731755 0xce4838473b8c7a 0x24ee19c8c989273 0x582181c3dd0605))) (q (q (w 0x193c19541618c92 0xf7600987e08657 0x100c20281d90fe9 0x16f41ef8ed283b3) (w 0x24f602d89a28feb 0x55c7f1493f9362 0x27824a0c1a50346 0x3f8c33a494389de)) (q (w 0x250403a806d0e6e 0x16841e081fe8ceb 0xe3e1c7837c83ff 0x3a5239bc7231c81) (w 0x26924a0c3d11b12 0x29b24a2c05b000e 0x1e3a4a3c9a504a2 0x17342fb494b8a8e)))))))) (q (q (q (q (q (q (q (w 0x32c4a4494f8a12 0x27644a8c72118fa 0x26cc02d89a5128a 0x254484389a4928b) (w 0x2514370894692a3 0x23ca4a2c95113b2 0x197c5fc48f387ae 0x17e425585fc928f)) (q (w 0x83e10783e68957 0x20622fec3d11b3d 0x3a52455c3d11156 0xcfc58e495190a2) (w 0x25f63248f5c92eb 0x23aa4dbc3a71d19 0x26441548eb9052 0x275634785289057))) (q (q (w 0x11d623a84b11b7d 0x12c65f387a10701 0x42aa3d0c63718c1 0x27863b0876b101a) (w 0x28b24f3c3391b01 0x40aa4f4c52d0b1a 0x27be1a98137024e 0x3bf2488c2311221)) (q (w 0x53416549f782fe 0x1ef47a5873518ee 0x1bb441e876b1976 0xd0429b88ec8597) (w 0x31dc3cb8cbd00e2 0xc0c82a87330e6a 0x287c4048b1d195e 0x55c0a687bd0f56)))) (q (q (q (w 0x20cc41d83ab0762 0x1bb4105887d107a 0x21f40ab82cb07a2 0x2cca165c37512a6) (w 0x324c565801d0032 0x127438686d30df2 0x32c439385750afa 0x126421e8f4f0d52)) (q (w 0x1df43c887c31046 0xa1401087770ef6 0x244c6b782731e76 0x1bac2f082cd1a1e) (w 0x42a441d87cf074e 0x20cc50f8caf13f6 0x21f40ab86e305ce 0x2c74181837512a6))) (q (q (w 0xf443d58cdb0f7a 0xb2c10586ed107a 0x420c43848ed8c12 0x3d3c7e1833f089a) (w 0x1fec3c888230932 0xa1401087770efa 0x244c6b782731e76 0x33241668b1b1a1e)) (q (w 0x235c4a488b7125e 0x32bc4fd90a91366 0x5241738833143e 0x21f40ab86e302a6) (w 0x2c74181837512a6 0xf443d58cdb0f7a 0xb2c10586ed107a 0x169c6b3420b91da))))) (q (q (q (q (w 0x1b6c4218e76850b 0xf042a18ad70da6 0x11f23fdc1410b4e 0x3f8c3ae48238886) (w 0x210e0338c9e8ebb 0x15221edc5ad07b5 0xf5c39544238846 0x1eec40490aa8e57)) (q (w 0x14bc6c7487d8f66 0x19d633a848291db 0x17aa4a4c5cd1e31 0x55c0d049f989d2) (w 0x17626f805c8343 0x2e226fc4970ffd 0x40b423e4a03895e 0x2c1c13984290586))) (q (q (w 0x1cfc40a88290c22 0x14a449480a30cca 0x14a6315868f07a2 0x6a239fc6df1375) (w 0x8ac06c886b0c66 0xeac45880af0266 0x3cc00180f9072a 0x16f470e816d017e)) (q (w 0x8a44898a550d56 0xdf413c82750292 0x28043da868115be 0x3dc44787b90ea6) (w 0x1d243c8875b0e9a 0x26d44b98caf0f1a 0xfdc3d98a1f0a6e 0xe33f83d10676)))) (q (q (q (w 0x1aac21e860308c5 0x287c38c8717099a 0x190c3db8aff0f66 0x1a044da878f0f7e) (w 0x1b7c4dd8e87131e 0x1dc5a340af9366 0x1f5c250815d1616 0x19fc3218973136a)) (q (w 0x1c442d088b080ef 0x15ac1ca83a70756 0x244c52a869500ee 0x1c84743898f015e) (w 0x2b7c1be827904ea 0x19f44ea89b30bc2 0x1ecc50f8a010f6a 0x1edc36f89bb1622))) (q (q (w 0x1de1e8833b07ee 0xc057c6e700c1 0x15d2001c077135e 0xfec00c407789ee) (w 0x3d7c65440f3890e 0xf641ca4005800a 0xf662db84ac872b 0x1c1fdc6e11345)) (q (w 0x12863918abe887b 0x133610081772035 0x70c17087d50fb5 0x8b44838a5f038a) (w 0x42229bc0b3099a 0xb843ed852d0732 0x32406380c11a4e 0xb821ccc907043e)))))) (q (q (q (q (q (w 0x31c693885f073a 0x2cc48380c90436 0x6243ed421b816a 0x41fc4af439d91b6) (w 0x7d41cc856b873a 0x7a411680b30162 0x17446934575816a 0x6143ed45cb8b96)) (q (w 0x15d44d885d18316 0x86c11285cb137a 0x2d4059822d0732 0x86e0f481f50162) (w 0xe662ea85d31a4d 0x27240428bad1125 0x349c26a829701de 0x1b5c296852f080a))) (q (q (w 0x26f41cc89b10a86 0xa5e06389070b96 0xa5c1108149136d 0xe5c4af83e5018e) (w 0x86c1e283e105e2 0x241c0fa81e903f2 0x2c405a80b3045a 0x38607084e483d3)) (q (w 0x113418c832100ca 0x71c0c58019044e 0x8b45db81fb0fb6 0xe6406381e90162) (w 0x174411041f5816a 0x8b41cc81f503d6 0x7d606380b1016a 0x88210dc8e912bd)))) (q (q (q (w 0x166c0f589bd0ad6 0xfd41938e7a83d7 0xc5407742979b82 0xa5c4de43158a12) (w 0x17c449895f062a 0x854266839d00a6 0x7ac5db87db0032 0x2c40f4822d018e)) (q (w 0x38202fc1c7016a 0x134c07740e180ae 0xc8418980e100ca 0x6402f82270632) (w 0x2edc0fd87db038e 0x2c405a822d03d6 0x7d44d880c703d2 0x224c14b895e80bf))) (q (q (w 0xc443ea8537073a 0x31c058822d0626 0x2f220f5c9bd1362 0x303c10d42158b26) (w 0x21406f80551126 0x37c0f580ee81bf 0x26f40fa89b1018e 0x349c26a84e10b96)) (q (w 0x2d411681e9042a 0x2b646c740df80be 0x257c4748893099a 0x37c3ed88db0a5e) (w 0x26c402f85cb137a 0x17e05880b503ea 0x23a44d881cb1ae1 0xf84266895f1126))))) (q (q (q (q (w 0x71448389170442 0x363c29787da81bf 0x224c0d58ad9010a 0xf8410e895f11d2) (w 0x15ac10f41cb920e 0x37c1cc89b10396 0x7140fd859b137a 0x2cc483805f05c2)) (q (w 0x85469380c90162 0x17e05a822d03d2 0x26f44d888e512bd 0x172c1cc8149073a) (w 0x2d41168225043e 0x4b43ed80c103ce 0x26c206fc0b100be 0xe644de81c59b82))) (q (q (w 0x1a344a841cb8b96 0x349c1be84e50f56 0x8847b6885f0292 0xc4c17083a30396) (w 0x2d4116832701c6 0x4b43ed80c103ce 0x257c1e280b100be 0x2cc48380df07c2)) (q (w 0x1094296846081c7 0x26f4284851b1a4e 0x7043d48b252152 0x62c029837d1362) (w 0x2d411682210292 0x30409a889303ce 0x2c402f812d0fb6 0x37c1f0895f078a)))) (q (q (q (w 0x38e07180b3120e 0x26f40e0c8e91361 0x257c07185cb0732 0x4d444980df07c2) (w 0x2d4059890700be 0xe644d8893d00bf 0x7e41d240df816a 0x1f6c37e81c906ba)) (q (w 0x31c0608d2705c2 0x2d405989070192 0x26f2071c0df0162 0x257c4d8831511ca) (w 0x1f6c0c4818b00a6 0x70c17081491a4e 0x89448b8227038e 0x2cc116890701c6))) (q (q (w 0x38e06f80b1016a 0x13340c581c11125 0x134c2848065137a 0xc6418980e101de) (w 0xf844af82e103c6 0x16c4d840e1920e 0xe840e4c18b0383 0x241c1f080e105b2)) (q (w 0x71c0e4822081c3 0x2d411680e11a4e 0x37c02f89a30162 0x702070c0b301c6) (w 0x1f6c0e18221030a 0x17c4d1822d01c2 0x15ea02fc0df0162 0xe8c1cf810903ee))))))) (q (q (q (q (q (q (w 0x349c17087db0a6a 0x32406380c1042e 0x37c071805f0432 0x241c05980b50162) (w 0x2c659a8b3880bf 0x1f42059c6e91345 0x15c43f040b58eaa 0x3862cb842281bf)) (q (w 0x3c02071c17f0ae1 0x234703410986a6 0x71e0b887e08387 0x72671081270fc1) (w 0x72e09f812d0fc1 0x26aa0f1cca71b6d 0x7a600381e780b6 0x1f820f5c59714c9))) (q (q (w 0x7d61798dfb13ee 0xb7a0fbce5917bd 0x7e60a983df0b7a 0xd6c482853313e9) (w 0x27dc4c18c2b0fc2 0x61c3f042158302 0x17342724217831e 0x14c1c54219887e)) (q (w 0x1f1c3ff405580aa 0x398a10dc18717fe 0xe6c24b82a90b92 0x1c24202421d8a56) (w 0x1bfa10fc5430fba 0x10f44d842219e66 0xc3c7e4846e844b 0xa5e0af888c844f)))) (q (q (q (w 0x2632154c05b135d 0x36d416340098012 0x45454988a685b3 0x1448642df8216) (w 0x16244fd87310fae 0x1ecc3db887d0b02 0x162da83f913ba 0x182188cd9d1219)) (q (w 0x38bc35f83158c76 0x231c09c8ec1114e 0x5fc0ba817b03b2 0x14ac606895d0016) (w 0x7621aeccad12b2 0x7662958d8f0252 0x15c40ec8f030bad 0xd740ecc52b181a))) (q (q (w 0xd7665689590016 0x3b5c1ae806f12b5 0xd766568959181a 0x15c21ccc06f12b1) (w 0xb7c0d2439d8316 0x3dc0b080610ece 0x257c1cc895b0a56 0x3b5c48f807f12ce)) (q (w 0x30344ab835d110a 0x37bc4ae8cad12b2 0x188c62682fc85bf 0xd761a98137024e) (w 0x22c21cccb19052d 0x57a1cfc8af00b6 0x6044dc8c0d00de 0x23d40e481370636))))) (q (q (q (q (w 0x273c372889b06a6 0x24d407b89c48747 0x303403743a38746 0xe8c02d89ab074b) (w 0x37e10b80de8747 0xb7c005818103b1 0x1e0472780de83b3 0xd6c61343e58b4e)) (q (w 0x2ba1fac21701be 0xb7c76b89cf0746 0x270c56a43a39bde 0x169c544442380c2) (w 0x112c2ea8564889b 0xf9629583e488c3 0x24b4237c6e5124d 0x181c0b082da892f))) (q (q (w 0x190c19d84f700fe 0x2ce37380b285b7 0x2ee2266c6e71169 0x1f9c0a484ad0b8e) (w 0x138627b84ad80fe 0x634030863b1185 0xa1c3828e8116a6 0x228c1fa803b1c9e)) (q (w 0x14ac1f286f30dea 0xa5a272c92d08de 0x3b5c27245358dca 0x2be43bf44e585be) (w 0xa6455d45378ffa 0x23aa2b2c0df05fa 0x17a440688070f12 0x4c40208b8500ce)))) (q (q (q (w 0x15f42d581f1046e 0xe5c135868b0e1e 0xfa45fe8c510ef2 0x1b6c29885ad070e) (w 0x158465c85630c36 0x42cc14a8af90dea 0x15946158f03181a 0xe9c6d841f18a6e)) (q (w 0x2ff42b7868b0e1e 0x1b5422587790bb6 0xe246ff838b1ee6 0xb7c76b81d903e2) (w 0x139410083a31bde 0xfd43fc8e4e83e3 0x14ac37a87e91d02 0xb7c0f8839904d7))) (q (q (w 0x2c520f8c2011bde 0xc5443c43978982 0x14d401d83e5072e 0x6040c782171126) (w 0x14d20f8c2df03e2 0x63418d8c4d0982 0xc561a9889310f6 0xc540c0835d0635)) (q (w 0x1f442b43158a96 0x7643748296872f 0xe8c0f8831500c2 0xc5405741d985be) (w 0x76416f83a31126 0x14cc1fa41d983e2 0xeec53541f18aca 0x22bc4038295105e)))))) (q (q (q (q (q (w 0x5843698abb0f12 0x184256897d0f36 0x3dc19d84f700fe 0x2c100826b131a) (w 0xa5660690b30a96 0x692135c26b119d 0x584030876705b6 0xb6e2a5807f01ee)) (q (w 0x393c74085a30025 0x7c416d898d0a56 0x1820f8cc0d0dea 0x1c4c0f842db81ee) (w 0x13820f8c29504d6 0x7c44d189930a56 0xc5a0f8cc0d2166 0x13dc5a284ad0db6))) (q (q (w 0x6642a5899301ee 0xa5607b80ae84d7 0x37bc16f81f104d6 0x42cc0ec854b0746) (w 0x1b120f8c4e5181a 0x96c135c07f0676 0x374218ac6430292 0x152c07b43bb8076)) (q (w 0x138631d88ac87d3 0xf964c688cd07ca 0xc544d1852b0959 0xfa403083e509ee) (w 0x7c40c681d90746 0x139460690b305be 0x95402783c8862b 0x9ac5ab8b971b92)))) (q (q (q (w 0x1fc37388d50676 0xa544c9411d823a 0x95408e82da84ab 0x34c1d18609062a) (w 0x6340a481d90a96 0x303485982df03e2 0x5541ec411d89ca 0x4740cc842283b3)) (q (w 0x1bc14b41f186be 0x1bc4d8425580b6 0x4740f882970dce 0x7020f8ced705be) (w 0x303408e81f10dce 0x24041d289288383 0x1bcc382821e83e3 0xd7447a810915ea))) (q (q (w 0xe941a980f7111e 0x291a135c1f10016 0x5e427b88d11c3a 0xdb418d898f074e) (w 0xcec447835d181a 0x95214ac35301ee 0x7c414a8199181a 0x16002839e84ab)) (q (w 0xd4c1b68aa7074e 0xc5602d896f134e 0x269c1d383c10009 0x295a002c05b12de) (w 0x1cc035873513d6 0x2d4c17182531a72 0x42c62780051b36 0x190c19d85b5062a))))) (q (q (q (q (w 0x16c4d189a712de 0x9541cc860908b2 0x160f8826b052a 0xa54002805b0011) (w 0x70403081f104d6 0xe8c16f8ed7023a 0xd4c47a81c8800b 0x16c1d289a080d7)) (q (w 0xeec1fa411d935e 0x2e5a0e0c52b0dea 0x6041e288911ffa 0x314c617833b0292) (w 0x2c5ba8b2f161e 0x7060e089a106a6 0x1ac08583171121 0x24ac0e082171c42))) (q (q (w 0x474606899106a6 0x3b5c16f83a31d8a 0x267a002c0051bde 0x361400240098012) (w 0x1ae374898c800b 0x476457813d1965 0x423c7e483c72039 0xa8c03741c18e6a)) (q (w 0x71e0e381ac8393 0xbf20f8c33f07a5 0x9562268781027e 0x52450f8aaf0fd1) (w 0x16b40a48f9284d7 0xa561e8855d0ac2 0x268216fc17f0fc1 0x37bc44842a98552)))) (q (q (q (w 0x16c03788ce862b 0x1bc02d89a0862f 0x4ec38286be86bb 0xe663798ef50a56) (w 0xe641cfc6e51341 0x184606835d135e 0xc5476b89bd0dce 0x166461485fe862b)) (q (w 0xb7e16f8cf08733 0x100218acdef0629 0x38f4727812901c6 0x12ea1d1c52b1512) (w 0xd440098033005a 0x39bc22581ab0e06 0xb7c2b181311cfe 0x7de0fb806086a3))) (q (q (w 0xb7e16f817519e1 0x233a1d2c17b1a55 0x17541de43bb8dca 0xf262be8854878f) (w 0x38f444b8e4f103d 0x142de83df0792 0x14ac43f83150bc2 0xdb403043c990f6)) (q (w 0x38243ab81c687a7 0x386415f41c78462 0xafe6fd81330eae 0xf6602d806f1345) (w 0x112c1d28d0b11a9 0xcec27b83d91362 0x24b44c98d85139e 0xf9644983151dae))))))))) (q (q (q (q (q (q (q (q (w 0x1bcc007822b06a1 0x15f42c382df116a 0x20242f585ed0b5a 0x1b042f083f70f76) (w 0x342c46a817b07a2 0x273c19d899309ee 0xc54002892d1b0a 0x3b5c1ec89b11126)) (q (w 0x268c2d183a2801f 0x349c1ec89b1001e 0xf9444986c11dae 0x395446a400f981a) (w 0x3c18a800501ae 0x224c6c289cf0676 0xcec0e28ed7125a 0x3b5c4968d85139e))) (q (q (w 0x377a007c315000a 0x1ecc5008005079e 0x1b6c2b880a481af 0x6bc1b682370062) (w 0x2961e08c2d035a 0xf3c1fb80d7015e 0x71600780051dae 0xc409083970365)) (q (w 0x2946168ac704a6 0x2bc0e98ed7062a 0x3b5c0e288c3119a 0x11c5b34121801e) (w 0x8448c80810afa 0x6ac0bf81750fb2 0x31aa023c23700ce 0x11c6be8b5b0b76)))) (q (q (q (w 0xea47e487950e8a 0x11e27b8931074e 0x35c57f88430355 0x18402383f30f6e) (w 0x249c46182bf079e 0xcfc19d8237124a 0x4845cf8337065e 0x3b5c18a837512a6)) (q (w 0x249a023c00f000a 0x1bfa06bc9250822 0x22942f685eb0ace 0x48627b8411081a) (w 0x2caa0e2c5bd0629 0xafc041806104f2 0x2e1465882370e8e 0xdd44a985eb0e82))) (q (q (w 0x1eec40487b71622 0x182041c33b07ee 0x2e1412d8237057e 0x15fc04185eb0562) (w 0x263420b81c50bce 0x20a440485dd0242 0x1edc3dc87bb1622 0xdd44a983cf07ee)) (q (w 0x74c6c28005062a 0x3b5c00780d70676 0x233c20888cc8107 0x11e00780470106) (w 0x11c85986411249 0x11e6c2800f1dae 0x26ac041c6e5001d 0x11e6c2804701af))))) (q (q (q (q (w 0x29403086e7001d 0x11e76b804702f6 0x5b2052cd8501ad 0xe543af81b9037a) (w 0x19fc11484830756 0x287c4148caf1352 0x1ecc3da87b91402 0x1c6c1fb86970d2a)) (q (w 0xf4437289a7115e 0x152c002837512a6 0x3c320831509ee 0x11bc02380a50676) (w 0x2e1206bc00f1dae 0x16b417e85e90122 0x1b6c1ab855f0ae2 0xdf40a481af108e))) (q (q (w 0x1ecc3dd8a011012 0x1b9c03083d107ee 0x249419d800f000a 0x22b42c380a51dae) (w 0x35c4c68315008e 0xc9c0758c24808f 0xf4439787b307ee 0xef42d684d509c6)) (q (w 0x16446d580330896 0xe8c7428d8f0072 0x1b04023852b17be 0xce6c280051dae) (w 0x2d3c29580e30f81 0x31c40198d85001e 0x4dc0574039800a 0x1b0401c85ad05be)))) (q (q (q (w 0x11bc6c2800f0066 0x1f8201cc00f1dae 0x14ac09c812901c6 0xce6c280330072) (w 0x335201cc13b015d 0x24040028c710b6a 0xc540078ed70066 0x2460078039008f)) (q (w 0xe404881e71371 0xe60198d85001e 0x361402d80471355 0x24402389b88123) (w 0x1362023c0331b0a 0xc1f88061074e 0x13dc19d83d10dce 0x24a44c789b92166))) (q (q (w 0xcc01c804700de 0x1476b83151b0a 0x20c4464003801e 0x1b94446400f8006) (w 0x225c2d68c708067 0x223c44080050d82 0x3c0378d851136 0xf2201cc0031dae)) (q (w 0x168c787844b078e 0x13dc44780390b22 0x3c0378d851136 0xc44583151dae) (w 0x73458e4003981a 0xe60ad8122801f 0x2eba023c0131fb9 0xfa426e4083a10a)))))) (q (q (q (q (q (w 0x1f643f084030ca6 0x24676b80031016 0x26f403f86491d55 0x2964958991135e) (w 0x10240528e5f04c9 0x34140a1852b0a92 0xc00284290122 0x2162048c7dd1dae)) (q (w 0x2be68281430e12 0x101c3f086531b31 0x141ba8091015e 0x3432048c7dd1dae) (w 0xd744d740d78b6a 0x486037826481c7 0xef41ce881f1c79 0xa091c00d0a56))) (q (q (w 0x38820b6ced70242 0x5b407141bd8db6 0x38e04881231dae 0x1420481210149) (w 0x11442148ed70006 0x34f2052c09101c6 0x24ac4c889af1422 0x2942a4810b02da)) (q (w 0x10a476b8003000a 0x37bc04880e308a2 0x672048c061181a 0xf72052cc031aea) (w 0x9944d740e38032 0x182c5cf8b968243 0xd408580a5126a 0x64400680531b1e)))) (q (q (q (w 0x135427185d50482 0x3a041de81490b5a 0x484071852b0896 0x176403785910b46) (w 0x3b5c00185990332 0x2446c2800506ea 0xef201ac061181a 0x169c01a40a58b5a)) (q (w 0x3e6c4d040358122 0x11bc07b839e8123 0x24b2091c54b00c2 0x48a07bc9bd01ee) (w 0x3b5c2a580f7006a 0x1d9a07bc00300c2 0x26ac4d181a302c2 0x48e0ad807f00b6))) (q (q (w 0x48c0b0c05b1319 0x3dc09089010122 0x18476b8003000a 0x352a07bc035181a) (w 0x9d41d3849b208e 0x37245d9825304f2 0xdd44a9810b0d8a 0x12090c9a702b6)) (q (w 0x1d8450080031d9e 0xcec39081211a7a 0xd403f805b1356 0x18a400280610006) (w 0xd4606861901ee 0x3b74264875c8243 0x1cc44148469034a 0x1edc3dc827915fe))))) (q (q (q (q (w 0xdd44a983f71b02 0x26c2091c33b00fe 0x74071416d99aa 0x119c3ae81a481c7) (w 0x1edc13c8aff0e62 0x48c58e8d8109d6 0xf4403f837512a6 0x14f40d241238676)) (q (w 0x2c7409187b70e62 0x182437289cf0676 0x14001861900fe 0x8d42ce85148247) (w 0x1f1c46785ad1ce6 0xdf40a4815314aa 0x2c743d98a01143e 0xcec00283d10006))) (q (q (w 0x228458e41c59356 0x1c84587870b0cfa 0x9cc23d868d0d46 0x1b4c2b181490962) (w 0x714137844b0b9a 0x141e8800b0006 0x2fa0e2c9ab0676 0x29540a984cf0e9a)) (q (w 0x33941be80db0e5a 0x287c588875319b6 0x1ee413c82751402 0x25d46c087b30f6e) (w 0xcec0e2886909f6 0xf4409189ab1346 0x254c30c807f02da 0x18a400283750006)))) (q (q (q (w 0x18401a8c0d0242 0x3b5c01a849701ee 0x2fe34a8ed2806b 0xd4377872101ed) (w 0x3b0c43a40359b0a 0x11e00c804681b7 0x3de2d785811bed 0x4863b081df033d)) (q (w 0x17ac3ac85b91151 0x254c3d988011a8a 0x55c229412386ea 0x9842f3416da0aa) (w 0x7363748034838b 0x1f5a0f3c6e70069 0x38a12dcb47081a 0x184a130c5910b46))) (q (q (w 0x230c2de83df0786 0x26f2132c4f7095a 0x281213ac6f30e42 0xd408a812304d6) (w 0x13dc001800507a2 0x15c40a48a048247 0x22d422682550216 0x36144e789cb0246)) (q (w 0xd7c0e789b10a56 0xc13a8199006a 0x264a001c00507a2 0x79c4d18003181a) (w 0x14340714003839a 0xd61d38940800b 0x48e46a85cf1361 0x157a081c7210205))))))) (q (q (q (q (q (q (w 0x208a0e6c533030a 0x2faa0e7c0e31e22 0x2494001892f1e52 0x9ae210902283cf) (w 0x150a13cc5a71cc9 0x3f637c859101fa 0x1e547698f5b0389 0x1dcc71b82030722)) (q (w 0x214419783370f7a 0xf5c2de8e0f1b96 0x1fbc48f41c58d1e 0x24840e288c3031a) (w 0x1c8449581491262 0x24bc38f89350d1e 0x1f620e2c6f30006 0x164410442b19c9e))) (q (q (w 0xafe34787f48413 0xe9217bc2f700c1 0x6142b14315887e 0xd7621f8eee86a3) (w 0xa9a1b6c13f1e69 0xa9e7278e710ade 0xa9c1eb8b9f0ee9 0x14ac0c682171186)) (q (w 0x1aa41de85ad1c5a 0x24dc001892f0d1e 0x182c16b42a792ca 0x16b40a482a7123e) (w 0xc1de892f1c5a 0xa9e2148965126e 0x182128c25100c1 0x17343e441418282)))) (q (q (q (w 0xe4628984a085af 0x182099c13300c1 0x8c4736439793e2 0xea627b8b648747) (w 0x1821e3c5d51f8d 0x6f4516435786ae 0x1820dec061015e 0x41f41fb43c996ea)) (q (w 0x20e4414883d0f7a 0xf7608a82e4879f 0x182134c26900c1 0xdac030426384c6) (w 0xdbe1b7806086d7 0x18209dc13b00c1 0xdcc030437186e2 0x5161af814486e7))) (q (q (w 0x18209ec13d00c1 0x49c030412b8256 0x4be0978060824f 0x18209bc13700c1) (w 0x99c03041438286 0xd4e1a9806084cf 0x1821b2c36500c1 0xd54030436786ce)) (q (w 0xee61dc806086ab 0x1821e0c3c100c1 0x28b403043bf877e 0xf965a9806087bf) (w 0x1821f4cb2f00c1 0x310c03043f1962a 0xbd617a806087eb 0x182201cb7700c1))))) (q (q (q (q (w 0xc6c0304407961e 0x105e62980608637 0x182211cc4100c1 0x3324030446999da) (w 0x11ee4c3806088df 0x182250cd2900c1 0x176403044ad9b8a 0x12ee71880608963)) (q (w 0x182264cb4b00c1 0x314403044cf98f6 0x13766af806089b3 0x182179c2f300c1) (w 0x396403044e39662 0x14563b6806089cb 0x18229ace4d00c1 0x3bd403045379452))) (q (q (w 0x15966cb80608a7b 0x1822b3cecb00c1 0x37ec030456b951e 0x15c63ab80608adf) (w 0x1822bacc7d00c1 0x315c03042a5854a 0x15fe7d680608af7 0x1822cbcac100c1)) (q (w 0x3f04030459b9d76 0x16be61680608b57 0x1822ddcfaf00c1 0x2ca403045c7969a) (w 0x16a62d480608b97 0x18216ec2dd00c1 0xedc03045d1a0ce 0x115e22b8060876f)))) (q (q (q (w 0x1822ebc35f1515 0x2bd403044b38966 0x176e3ee80608bb3 0x1822eec6bf00c1) (w 0x2a0c03045e98f62 0x15362a680608c07 0x182260c4c100c1 0xd7c33b460b91ee)) (q (w 0x184e4f4806086bf 0x1820ffc1ff00c1 0xa14030425f84be 0x186e42c8060850b) (w 0x182329c7fb00c1 0x424030467793de 0x7d60fa80608213 0x182310c62100c1))) (q (q (w 0x87c030411d823a 0x71e0e38060843f 0x2692030c0af00c1 0x1882057c9ad0006) (w 0x1aae0d681b1011a 0x1fca127c68f049d 0x327a35fc1890306 0xcbc52e46c59706)) (q (w 0x103c36246f984fe 0xdfc53e811900ea 0x280450f8cdb0052 0x3b4c2d885b90c6a) (w 0x27fa08cc68f09ee 0xfcc59c86b11ef6 0x4643d98801104a 0x1e0c76983370b72)))))) (q (q (q (q (q (w 0xf4434786350df2 0xad414e411989ee 0xdfe0d883891832 0x103e003805b119d) (w 0x2342362c6e7127d 0x1237cc8cf00b6 0xcfc07440058a02 0x16d45e846fd87ae)) (q (w 0x1c666ae899c8e17 0x1edc4fd87310621 0x7f44f543118f66 0x1f4c3eb831107e6) (w 0x1c6e2c485810b6a 0x41cc5a38c77189d 0x32ec1e589eb0f1e 0x27841f981fd061e))) (q (q (w 0x1c6e2da871b10fa 0x20343ac8f331aa5 0x1d843b589e1143e 0x313a396c30f03fa) (w 0x1cb44864741821a 0x1d044c489df0622 0x287c7f9909e8623 0x6c78d821a8e5b)) (q (w 0x14ac528421b8a56 0x1d262958f1a8e8f 0x1c8c5b4821d0801 0x14ac6c68f6f0fc2) (w 0x262a10dc7470436 0x23bc74b421d8dbe 0x1f1c26f85608e8f 0x6461cd80f30322)))) (q (q (q (w 0x111c5128c490031 0x86c295819089bf 0x1f1c00e474d8e92 0x3ee3a480fb144a) (w 0x3b243a485371665 0x173c1de852b0736 0xe6c72781448737 0x3ee29580fb0e9a)) (q (w 0x1504200817f09bd 0x6647aa81290d82 0x22721cdc7490a56 0x146433d440194c6) (w 0x4b407981910fc2 0x14ac1cd80fb1cca 0x14ac2a187490436 0x16743ff40f38b32))) (q (q (w 0x8bc2cf40fb8b1e 0x1c8c37989ac8437 0x137e09b83728737 0x167e0b385b71479) (w 0x6422dbc6390dd9 0x2da20c8c6db06ae 0x3cc39b8f711d62 0xe3636b838c8c73)) (q (w 0x15c233dc7250de5 0x4943194571847a 0x17fa319c1ad0362 0x6aa39bcc23207e) (w 0x12823a4c08d02fe 0x169c32982ff0da6 0x26ea17fc3c10282 0x4e43f9474d9bde))))) (q (q (q (q (w 0x8c47048f610366 0xcfc3c14753813a 0x8dc0a486328eaf 0x18ec42888b11d5a) (w 0x21ac3a988d11c1e 0xf443a689af0eae 0x3b9c4dc86350d1e 0x18ce4dd80031366)) (q (w 0x135c29684850189 0x30c1928d8f0d4a 0xd0c0cb8c590516 0x196c0d782cf0ea6) (w 0x137a062c13b0962 0x288413380610e0a 0x83c06282430402 0x16a432d81b3035e))) (q (q (w 0x16ec09d86f30962 0xc47f84590c66 0x267c77383750e9a 0x26c2062c9bb08e2) (w 0x26e4062898f0a52 0x26ec00189b31dce 0x18843118a7e818b 0xc6a0cbc353026e)) (q (w 0x2b540cb847b0c46 0x2fd20cbc0c512b6 0x18dc34784fd067a 0x9ec5b988be867b) (w 0xc4d981971252 0x362c4dd44719376 0x65c0b58928890b 0x26ec00189b30d1e)))) (q (q (q (w 0x12144dc874d135e 0x13f43478a7082d7 0x1bd44dc83890c52 0x26bc6c5817906a6) (w 0x21ac0cb89290e9a 0x26cc0b588d10462 0x256a26bc9bb0006 0x8c443584d708e2)) (q (w 0x5ae56a816b11a2 0xfcc18781fd0aa5 0x135e20383e488e3 0x256a242c4851371) (w 0x5243118a2106f2 0x26cc4c786ab05e6 0x26ec56a816b0006 0x65c49484850676))) (q (q (w 0x1214354852082d7 0x26ec001816b08b2 0x4cc1e9416b832e 0xd5c1e941978782) (w 0x12162c08aee86f3 0x1a3c2da8cef0d69 0xd8401c895a89bf 0xd863b584c48073)) (q (w 0x1316297852d008d 0x101a290c2c911bd 0x1ada294c7050d8e 0x10d457e45539036) (w 0x96415645b38b66 0x8d42fb42ad80e6 0xf1e2e983c68c43 0x188e3768d650f5d)))))))) (q (q (q (q (q (q (w 0xf1c07180fd0ab9 0x3b846818d211546 0x259449b852b11c6 0x61414382b081fb) (w 0xef42b085d50316 0xc9c07541858a56 0x20947688f4510ba 0x18bc3478b071572)) (q (w 0x24d2158c003125e 0x12a449682b11b16 0x11542a08057096a 0x17541e3892b050e) (w 0x10a4492852b0b9e 0x24dc001818500ba 0x157a02ec0fd12ca 0x24dc295805d038a))) (q (q (w 0x362c49b405d92ca 0x18ec45140fd92ca 0x3efa0c2c36d0976 0x24d427b81c59496) (w 0x61454480fd0afa 0x24dc001892f0b7a 0x249402e88c312ca 0x1f642eb8b2681fb)) (q (w 0x3dc41b684bb12e2 0x24dc2958003106e 0x3f4495418592ca 0x238449640fd830a) (w 0x24ac15385bd030b 0x3f477080f3126a 0x259449b8003125e 0x61207ec05d1186)))) (q (q (q (w 0x24bc7708935054e 0x16b402e88c30006 0x259449b80fd1d36 0x99444041858a56) (w 0x1584723817f123e 0x238475384291256 0x24d4813892d0cd6 0x1744618003125e)) (q (w 0x24dc07e8e9b0b5a 0x614492852b12ca 0x1764b289371b16 0x283207ec13b0379) (w 0x2e0468f41859b12 0x150c204810b08ca 0x2e2c262842f0a82 0x144c492888110ba))) (q (q (w 0x398c119823509ce 0x24bc3e485f90bea 0x1c9402e89290006 0x24920dec965126e) (w 0x2e7c440885d0f96 0x24d41198235000a 0x40c0de85f90bea 0xc49787210b32)) (q (w 0x259449b805d1252 0x10bc5c58bb8837b 0x3f1c49290270a12 0x17d42738981000a) (w 0xc49787210206 0x24a40aa8965126e 0x40e0de88c300ba 0x40c3928e6303cd))))) (q (q (q (q (w 0x259449b805d1252 0x1bf2081c1bd1186 0x1bcc39289350b8a 0x8e442e88a3075e) (w 0x40c440823d01fa 0x259449b805d1252 0x24dc72881bd1186 0x1ba07ec59912ca)) (q (w 0xcbc20941039dc2 0x3fec1d883ab20aa 0x20042f584ed0fa6 0x16242c08bd10f66) (w 0x24c408189351b86 0x24a4001892f1242 0x40e4b2893700ba 0x3f4495805d177a))) (q (q (w 0x79e4b284a6837b 0x249449686e70ca5 0x79c38f89351f22 0x1744948003125e) (w 0x3f449581bd1146 0x228a02ec965126e 0x16b471285bb0206 0x37bc495405d80ba)) (q (w 0x1764b2893700ba 0x115207ec3d51f69 0x1ad2081cbe9090e 0x13bc23141bd865e) (w 0x1c8c73141e78816 0xc247810284cb 0xdec025837c8207 0x178c0de8a7c850f)))) (q (q (q (w 0xf0438841bd8b72 0x17424b42a78e46 0xac62ce8a9e80bb 0x26ea068c0d10649) (w 0xa2192c99d1c6a 0x16c1cd436d943e 0xef62e4885a8737 0xf1e49f86df0d4d)) (q (w 0x1c44e44139bde 0x1c3436983df111e 0x104e6f784130b32 0x2c74697806d0935) (w 0x214450581a307e6 0x28043d587690f66 0x56c1ba89530f52 0xf4422ac37d07a2))) (q (q (w 0x1c0ad89df117a 0x1cfc4d844638aea 0x104c6f78463090f 0xf1a209cdef078e) (w 0xf7a1e3c4130e42 0x22f2231c5d90db6 0x21dc11a82ff08aa 0xf44511901911be)) (q (w 0x22744ef89e302b6 0x16642318487000e 0x104c3918721078e 0xf1e6f7889c85ff) (w 0xf1c0ad83a70b29 0x1cfa1e3c2ff0916 0xf1e1e389b11bde 0xf1c4d886df0189)))))) (q (q (q (q (q (w 0x176c5158404818b 0x37bc1ef806111be 0x37bc35344058b32 0xbfc1d38e91080a) (w 0x3141e381990d82 0xbfe36f8224818b 0x8cc47c40c5818a 0x1b8c23680c4878f)) (q (w 0x328c5aa40c5818a 0xbae2cc82eb0e1a 0x26aa202c5c511c1 0xe6c1ec80af110e) (w 0x11643a6805b00de 0x31617f80c500ba 0xc6a17fc15b0bf9 0x4ec384854910ca))) (q (q (w 0x31d453b439b8212 0x4ec1a9853487b3 0x115648a8b068827 0x1be04e809f00dd) (w 0x18a4324857900b9 0x2ed439a8226813f 0x118e4738384844f 0x123e2a5800711f9)) (q (w 0x279a24bc2731e81 0x2e744ac44a780fa 0x136026816e8953 0x26bc0b7cad505b5) (w 0x1bac0b5888f1bde 0x1d465388828977 0x20240d2819f213a 0x3b9c02e45098ed2)))) (q (q (q (w 0x17225dc4bb0a27 0x1bac0b5888f02de 0x183482787668af3 0x1fc5ab8be3034a) (w 0x26ba2fcc33b0c6e 0x223a2bcc5791bde 0x10e459c416f82de 0x37bc51789af131e)) (q (w 0x26cc25d89b90d1e 0x10e62be85790006 0x1ac433e8d1b0e21 0x214442687bd1052) (w 0x10e44d784f70e2e 0x12ec4dc868f1bde 0x18a41e280031366 0x15e43788665131e))) (q (q (w 0xa2415984d68bfb 0xace3788353070a 0xacc4ad868f0069 0xc4d988ff0bfa) (w 0xd62bc84bb1372 0x19f426bce390e2d 0x13dc34784390e22 0x263c31a8def135e)) (q (w 0xc4d98579145e 0xf4401a84bb1372 0x23fc2fe82b312b6 0xf2435f40358af2) (w 0xf5c4ad88d1072e 0x1aea159c3c507a2 0x133c1cb87e10306 0x15a459c824e8307))))) (q (q (q (q (w 0x1ddc3bd87910f86 0x81c18484cb0506 0xe2431681490406 0x1dcc40988291012) (w 0x21344278273009e 0x23847a088511096 0xf844688e1d1c1e 0x26c4131862b0306)) (q (w 0xd4c1f283c90ace 0x23fc4b989b512b6 0x26cc4dc868f0546 0xacc375816b0006) (w 0x26cc3a389b8809f 0x26bc02782b30006 0xd425d85790e42 0x2c1c713886a849f))) (q (q (w 0xf263de881312ea 0x22c44cf850905d9 0x420c3f0860b0c06 0x21ac13984291e2e) (w 0x25d43088b07064e 0x1ef44098809163a 0x26d4428884b109e 0x18ac085868f12e6)) (q (w 0xacc34787171372 0x26cc375816b111e 0xf22176c9b90006 0xbf4428884b0516) (w 0xf4c1338357141a 0x26c417685a906e6 0xdd412781490072 0x26cc47f82b3009e)))) (q (q (w 0x1bac0b5888f0006 0x26bc2bc84bb1372 0x61201cc0350e42 0x280c073404f87a2) (w 0x64c435805301de 0xf14178831f2086 0xe1470e8241020a 0xa2420b86bf0dba)) (w 0xd94300804f12b6 0x5ac00189b311fe 0x39e1d389af0dd6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2040039),(2,1080987620258488521),(3,14295179351),(4,9187442435589269807188),(5,1966243),(7,47832447189017),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,121510330744860),(19,84634842762101855451463685),(20,210014103363639),(21,31133049917337438513209366),(25,116558433919000),(26,1153058408166506548),(27,31133418915280303409061913),(28,1121513967576596532),(29,118211795525765),(35,981900731069595794),(38,212947147625596995554257289220),(39,62129319673911),(42,104465886683271),(45,712789),(46,1376296),(47,716158662146629732),(48,120960574332980),(49,8560226109435851899015),(53,116561654906933),(55,959350843001348183),(59,4464621029776719315017),(65,436899747228737561),(68,72845455382635813050351751),(72,15034122336),(79,69823804979414295523401801),(82,118211795796063),(86,47193029724323313617874886896212115460),(87,116556286443604),(88,4169401060404647936060),(89,1736757),(90,2695441),(95,4169401061504629465150),(98,123709420019767),(101,15435874357),(102,1013428127954034847),(103,108313439338637),(104,4827723574395753611402740665286790),(105,7181353014),(106,279245718563225617),(107,436896994288648212),(109,8855337954478413062225),(111,72544072541029185182908548),(112,1013427027905249413),(113,131956026753228),(115,187094956695561311054811566611351726725374500611473460),(116,51681207746608),(121,123709488275657),(122,9445746396066402181280),(123,436899197472710678),(125,8302030246897937604770),(126,210014304976943),(127,8338914727846705537171),(129,1121520016971981000),(131,116010960257179),(132,959367336950964276),(135,15089733919008555704326),(140,2292174759634386110750379284537369),(142,7822090597270244720668),(143,1017936126030790834),(144,124531165755382831260049430),(145,1013432518416449566),(147,84122639949876),(149,86321663205428),(151,117107988783156),(153,86321931657268),(155,84122639835188),(157,117108257234996),(158,86321663090740),(160,117108525670452),(161,117107988668468),(162,5756068780064155664437),(163,123153423269975),(175,1121512867729973332),(176,116561655029832),(178,8302025738897511932049),(180,14130701413602044862537),(181,117658012811350),(182,381133864703174556804201245064295560175634),(183,963853889651261481),(193,594275903398918904926748835892),(200,4564074536701151770123606389096500),(202,131957436063921),(203,97867072217140),(208,10330505474288394600455),(218,4169292956419257212948),(222,33615797800456339924660109842572520272788038565932),(223,69520835587228885514117270),(224,53171412006145085188815011189371224068),(225,905311496703254663),(226,34155954870293305429196831),(227,8855153311843909509172),(228,117111410843689),(229,1080981019094589574),(230,122060220391571),(231,594281344856536910495453610119),(232,1004404982089474194),(234,89770933429067899971493926),(235,548888),(236,29319661219451688064376857),(237,959377231817392261),(239,1441203012210237461),(241,2150175607069490846926199471661060),(242,3579082725447514112020),(243,99135754568062822179741766),(244,131949516423255),(245,1013427027905683604),(246,141574580417182622171313540291119479586841),(248,4169401061504629309457),(250,8855405539812126695476),(251,7933059321779763331124),(252,53330005188633),(254,175924880678941),(255,8301755495431273545780),(258,74961333834901890245099640),(260,140753596276949),(261,299613529878664002022301564953),(263,105015575584919),(264,3800452665380647936007),(266,8855405539813670256793),(267,1080982120351064196),(268,71939388270291888180371598),(269,77380144799411770892738717),(270,1116972980930379877),(271,66498779134963013769019444),(272,58488181990143066294456934038170517532),(273,549707643026093256057979797638),(274,14362288228),(275,6491064351629503777335788628492294),(276,279807395833728110513388732462),(290,968374537145360519),(291,4058752127208505458726),(292,20871757879),(294,175929444237329),(296,1013428127953821748),(298,968391028410204273),(301,17614319690372887953074616392818409476),(303,100616455241780),(304,131956228137166),(305,95119098552372),(306,1085491220154384585),(307,92919806599220),(308,95118829854772),(309,574473699359210129509103747205),(310,94569275629700),(311,1040455223410835663),(312,1265568126448885833),(314,16710926432),(316,117111478526085),(321,10846928735012546469894),(322,968391031027638324),(323,170428463505415),(330,968389381894029367),(331,1121512867729408024),(333,819750800968704134),(334,1035923583082487942),(335,1035927981128999046),(336,1035927981732978822),(338,7859209280796557885492),(339,8892393616749886677044),(340,123159665344608),(341,34156213156237184156172336),(342,34155991565593927689076741),(344,1153054010859167932),(350,89464680084040120937947153),(351,4169428084751660933151),(355,1819630178902294581),(356,5838725145),(357,36573917221513850211508249),(358,32038784983802034472189980),(360,1013428126947205273),(361,7382482992),(362,923348437818286213),(363,9187564039927376830671),(364,792315781208194134231807967285),(365,436896446344929305),(366,1153054010523476020),(367,72544072572557129944342660),(368,102266259734690),(370,1441321209106374676),(372,13577312605488242360365),(373,1153045213960798396),(375,3800421132487614603289),(376,105016045478050),(377,905311496300437556),(378,140749368041524),(379,103366039478324),(380,1085491219550281929),(381,508963389050380329),(382,80273342496881),(383,463918595274367001),(385,170427993694255),(390,9961593115210722435078),(391,21475221545),(392,8052730667180552387098780100698137),(394,968387732828315801),(395,900812295054745630),(397,100615381483572),(398,487302628465918862921066335602695125450796),(401,8855396509522657943664),(402,846825948168123464490605592598),(405,65804249997893968256935446047940362281),(409,121502746542108),(410,4169459615997910106153),(414,34155954870293303415611409),(422,508960090045734953),(423,131953274978448),(424,999917328065093779),(425,12282388532),(426,12550823988),(427,12013690932),(430,7933032307332046069895),(431,702645114753835061),(432,1950081180317679633),(435,103915862532148),(436,99135717629532080812924953),(437,103366039732276),(438,227056533594167),(439,97867541938228),(440,846774597487591476),(441,103365100077108),(443,2292169806060729590862042806558728),(444,103364026327092),(447,576949578293925116660155621526),(454,4868350296952988682477744485089430),(455,1396149423549374486),(456,132506252460237),(458,1878034033922203674),(459,104465886789684),(460,9445813953359213297824),(461,8117526759769019457588),(462,1040449725516734599),(463,123159530217568),(464,67102098387169056237207694),(465,5866753748655930482821),(466,968387732626989209),(468,106691873013579375486484548),(473,11363433064927097757716),(474,16643981397),(475,10331000927423821979656),(476,12685107252),(477,116558836572190),(478,74961702855361106359713912),(479,12684992564),(480,12684861492),(481,23690199102),(483,1085491219549905049),(486,14906410425567597223965),(487,13909353995515875426352),(489,103366039601204),(492,1116976830227611732),(493,210021686665247),(494,11807303344999421419545),(495,990909030103982132),(496,860288145685758111),(498,103366375276596),(499,12819284126),(500,100615851122740),(501,1126023616867565729),(502,8560226109437798195345),(503,8523395679379462021252),(504,100616321007668),(506,968391031027605556),(509,14228070500),(512,16644243480),(513,97868145918004),(514,4169428086951154073631),(515,103915527094324),(519,86869539479582),(521,7859218299540953284660),(522,84632924899798656936517640),(523,100617059221556),(524,16107044917),(525,8523251546600273862791),(529,124805576818740),(530,112163609419908),(531,116561924366468),(533,53332622835767),(534,1612350795918467145),(536,14906410421716353663005),(539,3837386685925652897799),(541,495449289015943193),(542,8120991831),(550,118211795460244),(551,124808328683708),(553,1002816059322052934992117514246),(554,508963389520461894),(555,9150544411401260621876),(557,188022998622275),(558,508960090515644471),(559,14094280846850437333102),(560,8523364151436311257238),(561,467996649773923203044710039688),(564,117112082505780),(566,15100477493),(567,968361341596360756),(568,6490633543660572011995913737543709),(570,8560284662281073664198),(573,824251650474549300),(576,10604191774),(577,15053020595190753755202),(578,2150175606465101724096830399414301),(579,16644751446),(580,140752589643991),(581,991319),(582,136353669906519),(583,83571004596248),(584,508963389050642505),(585,8191322758108935544991),(586,508963386902937648),(587,6161721484008510701630),(589,262463237855234218180017823750),(590,12101532537847171063878),(591,1044949476249731207),(592,544758000333995134207485255732),(593,111225344864159681416372293),(595,3837251564191997018129),(596,7822239228153448603702),(597,1153045214564819104),(598,1121528812125003828),(600,117111411335220),(601,131955690807348),(603,1126032413833306332),(604,62129789280287),(605,136905372647510),(608,959348643239198744),(609,99135754586070623149301765),(610,117112150016204),(611,13209454081026391023695),(612,959348643239198748),(614,10469416988),(615,104465886666804),(616,1540287703517159497),(619,4169459615997977296958),(620,824251101389963316),(621,8265109732204750291094),(622,38219666111917371400678599988664385588),(623,279805884750272101417141010480),(624,7379400244356836663327),(625,64987621797387179248566300),(626,887312490618208308),(639,7859218287996483903641),(644,8701416192574039760048982419775508),(647,8892375595753301155976),(649,16712081448),(650,1013428127953788980),(654,1819512527466668073),(656,1116979577060253721),(658,8855446084306689687696),(659,123160269340830),(660,4888645092304447207052646332776500),(666,7416392842487618764852),(667,968391031362986036),(669,3579091732646768836616),(670,990910129816936500),(675,14647043593583743614985),(678,9187496483733271666740),(679,945889561695021247652740915262),(680,99136086636478846428848196),(681,500914421562680094146205760263289991200812),(684,508963939410173993),(690,1153054010523361332),(693,140752186482740),(694,1878052727834763290),(695,968361891083739188),(696,1013394038529761332),(697,7932987261437885997188),(698,140751783829556),(699,1085494517682479270),(700,136903560331350),(701,9261089778302876565556),(703,100615851286580),(706,231451358846998),(714,4026982422),(715,1126032413094551604),(717,1040432130579152948),(719,255046177048793809618980880415),(725,5940558740992236617758),(727,90170490822708),(729,1860043277463117903),(731,206716307038281),(733,14295474228),(739,10537295924),(741,9445723853326367604788),(744,9445818454207444041780),(747,5756068781163868618805),(748,959370086669557812),(749,120960574447668),(750,7859258841285797249076),(751,122060220711091),(754,12987016787982040137801),(756,117111142899764),(759,12987016787982040137745),(760,123709353918612),(764,34155954870281757134102548),(765,80273342496889),(768,1884387),(769,117110606028852),(770,176477455179807),(771,130870057134768111030018056),(773,1080950232232017972),(777,1013430326977044532),(778,886432171444096440866301599782),(779,117661972742198),(780,14228717640),(781,116009483796532),(782,4021840609816753848364),(784,8302034753246813479057),(785,36573843402999164714557457),(787,131955623329845),(790,111225344864159682825822285),(796,1085491219684565180),(797,53329870970909),(803,1080992019110232105),(806,66528037273641),(808,206716306792489),(809,1080981022047445044),(812,7785431311701242953865),(822,31435650401709160040374280),(826,46525130010744942251767835077227503641),(827,7342628389138921070644),(828,1044949476249747589),(829,16712081633),(833,3568500366793346710363912726053465708610904070),(834,1589827299619561545),(837,131957301805228),(841,13208377720715449131055),(845,13422764104),(846,1085494518957596873),(850,131957436235982),(851,136353804877944),(854,10469974044),(855,12618036868861837647879),(857,7933059328928937951391),(860,435607954930828453738943761955108021256198),(861,7895918115861831000198),(862,959382182773956756),(866,14363033653),(892,117661972545566),(895,262471399174598936929398964252),(901,1860048775423991895),(905,120410952949910),(906,1010265461698437987236542169117),(908,84633957858870501090467860),(909,2150175606465433765491256347303961),(910,968389378672681031),(916,1720437186975457367),(917,6510313503),(918,124830741284512776022065239),(919,27716730935),(920,3449113),(921,1751958533056086060),(922,1823994134176776196),(923,633900262407274879412805566584),(924,7859249834636969312389),(925,89464311009554755215458329),(926,31435871731111196889497625),(927,136353803968598),(928,423386195674996755),(929,1261048030455603207),(930,3318025),(932,7933005263191407755399),(933,3318029),(935,3318031),(936,3350799),(938,3547409),(939,34156213156237182746738705),(940,193520556793885),(942,2069018730951779147328130038013958),(946,2629913),(948,3514649),(949,3547417),(951,3547421),(952,3383583),(953,3547423),(954,60479448268848),(956,123160269267102),(958,3350823),(959,118209782268051),(960,14295474323),(961,34156213156237182746738736),(962,3481897),(965,262474118076930293647676858374),(967,1783483730447679532),(969,1819512527466643500),(972,152458630924802334858062705820768063848457),(975,3547445),(976,13577312604388663361577),(978,9445818456958840709280),(981,3547447),(982,12214804534),(983,99135754568056224505602065),(990,3547457),(994,3318109),(995,123709756727446),(998,3481929),(999,3514697),(1001,14942340130748496445506),(1003,14610298737421724516418),(1005,80273342496868),(1007,21542715447),(1008,131951194325124),(1009,594245072100710509292062048272),(1010,3416405),(1012,122060220833942),(1013,8560329695528098078856),(1019,129757137567931),(1023,8043748802220925706402),(1028,3514721),(1029,1008886589873487968),(1031,8523301086194899755143),(1032,31133566412661804285370376),(1033,3449191),(1034,3481959),(1038,8191322759755786788996),(1040,554664543147294658663908696196),(1044,3481969),(1045,7416311779893550694533),(1048,9445818456959310045329),(1050,3449209),(1051,123709354033300),(1055,14698586312),(1056,8301994210401719582854),(1058,3137905),(1067,725163654659670032),(1073,3189150858733464753756798055739965689200615446),(1081,4169428086951623712806),(1086,21542740047),(1089,980554900497293899664101752861),(1091,508963389520142377),(1092,227054990057503),(1099,999920077985456290),(1100,10920940921525658525704),(1109,24092532758),(1116,980554900497293909559706402845),(1122,69823399142073764716929186),(1125,711649014467035166),(1136,4169428086951623835679),(1138,53332152868886),(1140,53332152868889),(1142,959376681726009476),(1144,14647012049144898576388),(1145,60478978392095),(1149,216189826221916168),(1156,1085495068646285488),(1157,860288146155643045),(1158,983009019209995691254937231378),(1159,123709488275604),(1160,716156463324733575),(1161,25636487227),(1164,8117414155484079988869),(1166,1612350795918532681),(1169,33854018585804027250196524),(1177,13577312602188096856112),(1180,3837107434709196111889),(1181,279245718563242001),(1183,14363033700),(1184,7382466615),(1185,1585320400853246025),(1186,126458937974886),(1187,136905372737737),(1188,8302003220901925413017),(1189,2150116177182228783602249391816713),(1190,122406174390860263425384454),(1191,8302025743298712567953),(1193,1491011),(1194,126451958226985),(1206,66527433310268),(1210,175929444196369),(1212,1736825),(1221,1116972980930379896),(1228,99135754491495030840434713),(1254,702628069370306588),(1262,436900847075950640),(1264,18858385487),(1266,175925887426591),(1269,222108462866476),(1270,2892057),(1273,210013029589023),(1276,1585320401457242185),(1277,3383639),(1278,2810185),(1280,3383607),(1283,270242367599198228),(1284,1071984270166614182),(1285,1261055728110739476),(1286,210014305050686),(1289,1013427028241252552),(1292,138003474981012),(1293,1153051261744619668),(1295,3383679),(1297,5838921759),(1298,1013428127551529110),(1299,10330559503190271901704),(1304,4169419057209629024276),(1306,9998612718994336612418),(1308,60479649857628),(1309,508963389252026448),(1310,31133566520765789206003734),(1314,176478126587984),(1316,1932097572764876880),(1319,1013428127752511641),(1321,999917328266420359),(1322,25636356151),(1325,1445712109395959849),(1328,140754200436937),(1329,10201538584),(1331,58492522465415955934110635123087319069),(1332,9445818456959310438560),(1338,16711753897),(1340,8855126288044705611828),(1341,226505905651792),(1342,262470492037476332793191841836),(1346,33249297426092078395867158),(1347,7933005284632488460420),(1348,120960709206164),(1353,117112082505876),(1354,274853518764904977228000968708),(1355,32040113316021723254480940),(1356,8560244123832280973383),(1358,3416373),(1360,1153054009516851357),(1361,968389382095757447),(1368,725163659088871452),(1370,109959283875945),(1372,3383655),(1373,116010759012502),(1378,176479200403518),(1379,968358042658701342),(1384,13422362677),(1386,14362001461),(1393,4026982438),(1394,257509664014224383754369138696),(1395,2629929),(1398,10200981528),(1401,3449175),(1407,3449161),(1410,31435650401713008532832264),(1411,1612350795918647366),(1414,2150190453584585897409895756611588),(1416,3449129),(1421,120410952949917),(1422,21475287088),(1423,124258908332179),(1424,53331683164191),(1425,6510215199),(1427,1035946125218201747),(1435,436900847075967036),(1436,1585329197751697481),(1437,175929444081695),(1438,4169401061504159547433),(1441,1585329197751713809),(1443,1787965337157812228),(1444,99135643779503741924089881),(1447,131955623329893),(1453,31435650392705809278074888),(1454,99136086640987943144570948),(1457,34156213174255431157792848),(1460,123709488275652),(1463,126457259958377),(1474,900799097895395409),(1479,93695551328666361425813529),(1480,3394583752915957219336),(1483,279249566853939220),(1484,53198639737299335484866695),(1489,1261048031395127301),(1491,12214255669),(1494,463924093772029977),(1504,62129319690288),(1505,14227767349),(1506,4868332964281059952614886513688712),(1509,716156463458951304),(1512,227056735281246),(1514,1441214007326769169),(1516,8302025743298779676831),(1518,8302025743298712887456),(1520,1080990361453142057),(1521,34154847844943360432480276),(1522,89464347903039054343880729),(1523,89464679944432381115809817),(1524,123709756727494),(1526,7822122132367738052740),(1527,72845455265533977341075592),(1528,210014305050718),(1530,34156213156235533949059120),(1532,136905372795105),(1534,12819210398),(1535,118210789040275),(1536,9150553435095270719608),(1539,13208332683068834390054),(1547,4169432582853663203376),(1548,91819959591047),(1552,9445746393866908729503),(1553,9445818456958974943392),(1557,87971199107205),(1562,1080990368634101844),(1563,8855401035659521876039),(1564,1044962122310688903),(1566,99139185693982980500168729),(1570,72846340934458086889406640),(1571,31435023117832309941911560),(1575,423386195406520339),(1578,4169428083101185572912),(1581,4169428083101185572905),(1582,4169428079252760559647),(1585,131951059410985),(1587,66497856797758229383905413),(1588,9150490359409638965264),(1592,62128715653161),(1594,16643981365),(1595,14942159953224739758086),(1596,954848893111279751),(1599,824246703410585748),(1600,66527433310256),(1601,9445818456959444811983),(1602,137454390231218),(1603,900819991636017215),(1608,11843278096073809510436),(1619,14647012062339038109700),(1621,12618036865012607426579),(1623,210013231210558),(1624,123314603042287727034376258),(1626,129757137567923),(1628,138003139313814),(1630,544992731194359816),(1631,175929444237353),(1632,16644735060),(1638,8781690634858913194150),(1640,999917328266616967),(1644,176475777458198),(1645,1396149973036507155),(1646,136347026006057),(1648,193520556793941),(1650,89464348029139843910148101),(1651,15033172021),(1656,8523395679379461947524),(1657,13208337187766832390185),(1660,227053312335894),(1661,14362288214),(1663,64080743203954847623815303),(1664,544975689837912084),(1667,9150589481488032718968),(1668,74961333861926786544353400),(1669,53331683049503),(1671,1396149423549374502),(1672,886440029462153668466274345064),(1673,1040453574143320214),(1675,67962582286406772106685809587392741382),(1680,968389382498754719),(1682,14905478176595635576885),(1686,8560329699926614810760),(1687,25635987503),(1689,153941627314184),(1691,51681207738397),(1693,1396146124343336982),(1697,47832447000596),(1700,80273342496821),(1702,25636462686),(1704,36558131129543863999969552932295352328),(1708,207993875794555024665588318212),(1709,108312969494662),(1716,170427993546777),(1717,7932955736241568268447),(1718,118210788769887),(1719,210013231112254),(1721,855784546460033047),(1723,1044945627757215825),(1727,116561655144520),(1728,3837202016899514548232),(1729,27649359920),(1733,2040049),(1734,968389382095954055),(1735,959382182773817476),(1736,136353669906533),(1738,66498484090639526938181777),(1742,1540282755445891091),(1744,67103316034419602213765266),(1746,116560447184950),(1748,62129319632937),(1750,8043739798320541401236),(1751,20804198422),(1752,6510051359),(1753,2941239),(1754,14942340134597927993410),(1757,1035890043413520425),(1760,53332152868912),(1761,508963389252026460),(1766,508963389251649567),(1767,508963389251592223),(1772,130305551278212),(1773,12101960372664677203976),(1774,10551960978765486694414),(1776,7674638256168252850309),(1780,1585320401457192977),(1781,596749970605233053198351302801),(1783,2040033),(1785,981888633085845650),(1786,824256598612541575),(1788,8855482117502895767718),(1790,1860043277261791305),(1793,69521167673658758919274630),(1796,87421443252359),(1797,197369921331255),(1798,1720437186975481918),(1799,1720437186975506463),(1800,34156213156237184021954608),(1802,995348850271772694),(1804,87971199090823),(1805,968361891486441620),(1806,117658348167263),(1807,131954818097257),(1809,8265100695865148883040),(1812,227055460081686),(1814,118211795796118),(1817,1008892084880908341),(1819,21475328031),(1821,120960574963781),(1822,120960709206212),(1824,1153051262080164028),(1825,8264857501485405077600),(1827,968391031162069127),(1828,9445818456959444656288),(1831,120960574963845),(1835,508960087898136607),(1837,175925551824927),(1838,12544222866020157857817),(1841,9445818456959444811977),(1843,8892344075504718176401),(1847,5903665252851260727429),(1851,1126029663510429853),(1853,7010555477762455486575),(1856,118211594543254),(1857,436900847075909663),(1860,21475328055),(1861,117112082899092),(1862,34088887443478),(1863,175926021529617),(1865,116011228913814),(1866,25636487223),(1870,131957301747884),(1871,999917328669024391),(1872,999917328669073543),(1873,122060220833927),(1874,8523395679382683246727),(1875,16712007905),(1876,118211594215559),(1878,29058588694),(1882,2039913),(1883,56631157514281),(1886,118211795853513),(1887,117112082505881),(1889,1080973868241920017),(1891,138003609215111),(1892,1013428127148531847),(1896,13577312605488242302993),(1897,495449291633590334),(1900,900782054793936963),(1902,13577312605488242360361),(1904,16712081609),(1906,72845344589573134576918664),(1907,16712081577),(1908,968389381894381703),(1909,1117020816129196073),(1915,122060489285782),(1916,100616455241875),(1921,108312164221061),(1922,968374535467376775),(1924,1040455223410417811),(1925,886453928013460628651850924038),(1926,206716307120201),(1929,508963389252026441),(1932,999917328065290393),(1935,1040455223679312073),(1938,30830486416546749686530052),(1939,237502095745086),(1941,262472003526792244406432153644),(1945,193520556818509),(1947,15200626083974682845201),(1948,1157562007659872340),(1949,252559716987521837668862312452),(1951,67708074141689837486588054),(1952,4169428086951623770150),(1953,279807698175895012606894129200),(1956,3468379728163981434902),(1957,14906410421715883859997),(1958,512564606734553706001419346056),(1960,32989040074774),(1961,9150485859658302169097),(1962,990909029500002437),(1969,15033376864),(1976,123709488275589),(1983,1012738319093439244299231444996),(1985,53332488675350),(1986,1117014217918627960),(1987,391851652568784904),(1988,227056735281214),(1989,999917328065093785),(1992,508963389251969097),(1996,508963389251911711),(2005,13577312604388730732561),(2008,16644833376),(2009,1387137825308483604),(2011,59847953106111429574983815),(2013,725166961448943632),(2023,3023169),(2025,9150301217023463555192),(2026,9261382534821597225080),(2028,8560226109437932413063),(2032,8264965591174996852832),(2037,8892344075504718569632),(2041,9150409306713055330424),(2044,9150287705672744869909),(2045,1819630178902294588),(2048,5829873772402676318229),(2049,235303072489566),(2050,188573828309086),(2055,9150598493085333971064),(2056,8892344074404334141599),(2057,77380144848943670346776751),(2064,8265145769249046364316),(2066,13208377720165559361609),(2068,495453140528119846),(2069,7342628397935618048132),(2071,4169292956418183430161),(2072,8523220018653901873302),(2076,1616854395545960510),(2077,111225344864159682556985361),(2078,175929444253713),(2081,4169428083101185572881),(2082,4169459613798484394001),(2086,1720437186975424543),(2090,1819512527667970077),(2091,227055661408278),(2093,114912388489348),(2097,1085495618804056136),(2098,3800466176181677776937),(2103,824246703410585736),(2108,860210070494019601),(2112,508965588745044016),(2116,1819630178432057388),(2117,111225344864159680141066285),(2120,11843170009681141792776),(2121,614086269791109173350273114232),(2124,227059285344343),(2126,1585320400316342301),(2130,423386198627786759),(2131,13208377720715449393231),(2134,1121528263711826068),(2139,544758000001782588701643317396)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695527 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a3c1f8894112b5 0x39a082c0031366 0x14c35d40e784ce 0x60c20b846307c2) (w 0x26ca0c2c3670512 0xe41d38003009e 0x118a127c4bb1372 0x256c1448185005e)) (q (w 0x39c0828367049e 0x1c041df84070782 0xd43908039074e 0x26e4375816b11fe) (w 0xe656a85790976 0x172073c4fb1f55 0x1b6c1e94105858a 0x49c1ab836e830b))) (q (q (w 0x36e5c280da849f 0x22b2159c9cd1159 0x33ca162c98d0b0e 0x49c1bc42ed9b66) (w 0xd9e0c0841686cb 0xde60ba817f1315 0x156c3bc852508ed 0x15c0c285608793)) (q (w 0x1f820c2c17f035e 0x10e670c81b30062 0x17214bc2971359 0x5d4593408b8116) (w 0xb0402e44bb8006 0xa9615283708583 0x14967c28fd50e19 0x118a2b3c6451361)))) (q (q (q (w 0xbdc01784070512 0x118e133835308f6 0x227223dc6e1119d 0xf841cb45698dbe) (w 0x16a62dd847a8af3 0x25e22fecf891065 0x1a24153460d819a 0x37bc46f42a78b42)) (q (w 0x3cc46745a98b52 0x3c34308c6e1119a 0x85c7b8847a8c67 0xcec2cd805c88f7) (w 0xf147c483f711ae 0x20cc354847b072e 0x237c319883d0f7a 0x18fc46a447b9bde))) (q (q (w 0x118c10b859a8c67 0x19162a582db00ba 0x85c1cb83c51f11 0x196e35488c108c6) (w 0xbdc1e28217072d 0x193419d83a707ee 0x191446b865b00ba 0x1bb441e88330f7a)) (q (w 0x1aa446083530c66 0x19162a582da8c67 0xbf453a8217164d 0x191402e824508c6) (w 0xd4c31988df0006 0x11ec46986a91182 0x67c0ee871a842f 0x2f440a48dc30ec2))))) (q (q (q (q (w 0x233453a805d09b2 0x234c44f8f911c3a 0xc6f788d70b76 0x234437c840f11be) (w 0x77646488d9042e 0xc5c16d8def11a5 0x85e7708ee700ba 0x42c800890f119d)) (q (w 0xbf4680861085fb 0x103c46881990b52 0x237410b88df00ba 0xb6c46942fd83ba) (w 0x85c46f840f05fa 0xbf602e81dd11ba 0x98c3008b1f05c1 0x105c2cd840707ca))) (q (q (w 0x118c46581870a66 0x103c46882fd048a 0x77446e821711be 0xac20eec3531182) (w 0x1c30b42178e46 0x1b844b4424592b6 0xbf611b8e6e8563 0x1f843ed8d8b0439)) (q (w 0x246c6c587e0843b 0x29d402e43178bf6 0x118e331805c881f 0x12023c01d008d) (w 0x6c18b40058a32 0x476264811c8037 0x429a18bc5d51d41 0x140410c447b8c56)))) (q (q (q (w 0x59611a81648433 0xb7a10fc24b043d 0x3cc622400b8016 0xb7e00184568497) (w 0x1d7207fc10101fd 0x13f40f8410187fe 0x115e383852883e3 0x17225cc68f0971)) (q (w 0xd2402e44c98cc2 0x98e131805c8693 0x17226cc66500b9 0x197402e45018cae) (w 0xd2e1a5805c8a53 0x1721a2c34500b9 0xadc02e43438686 0x27604e805c856f))) (q (q (w 0x172050c0a100b9 0x25c02e40a38146 0x24e049805c812f 0x172043c08700b9) (w 0x99c02e408f811e 0xad615a805c84cf 0x172144c28900b9 0xa3402e428b8516)) (q (w 0xa4e149805c851b 0x172148c29100b9 0xae402e409b8136 0xa3e147805c8573) (w 0x17215dc2bb00b9 0xa8c14f405d8586 0xa6e151829a853f 0x9b214ec2a30539)))))) (q (q (q (q (q (w 0xa8c1a7426d8546 0xd3e151866e8587 0x29a2cdc2a30cd1 0xf2429340a78546) (w 0xf261a985d88547 0x3a0a293c5191a59 0x1a6430745a98b7a 0xd241a282e08bf7)) (q (w 0x18465e888248c1f 0x11f2135c00d04d5 0x872319c0a308c6 0x25c04582b51df2) (w 0xef62e683bc856b 0x872024c0490179 0x4e00e80190026 0x12ac6118e490206))) (q (q (w 0x14407640198e4a 0x1b642a7401d81e2 0x5241c58389078a 0x287c4fd82911c52) (w 0x3b6045821c80a3 0x6fa078c1250439 0x4962958e2d1d02 0x3c20dfc09d0361)) (q (w 0x6040d881ad1e0a 0x17a440540f19856 0x47c3ff44ab8a6e 0x202c716860106b6) (w 0x10742b988c50abe 0x14ac6c689030842 0x5f40b9821c823f 0x5dc0b8821c8a9f)))) (q (q (q (w 0x5de668829c82e3 0x4922b9c13f1039 0x37d410e45e98302 0x1892297c6db0a5e) (w 0x422322c4490526 0x274121464d84ce 0x38b204ec1af035a 0x47c25546579c06)) (q (w 0x29621480a4823f 0x117c2d682730c29 0x1a3c55c8a1f17e2 0x12ae71181b288bf) (w 0x18561eb8e8f10d9 0x12ae70482310955 0x101232dc32700b9 0x99c1b94405885e))) (q (q (w 0x14bc35e465d826e 0x872330c13b0212 0xfc2331d02b1c8e 0x2c1a01dc1430076) (w 0x1fa421485ad2072 0xf146c146659c5a 0x18a40c6839708be 0x363408f46698dea)) (q (w 0x4fc10e411f8a56 0x195a335c44d0f02 0x15c71646578a56 0xc6414e405780a6) (w 0x61c3bf866f870e 0x19bc1c446ab86b6 0x264405817306b6 0x1bd21adc003011a))))) (q (q (q (q (w 0x25c4058173056a 0x2f54436466f8116 0x3c9c46987bd0956 0xe2c1d783c5080a) (w 0x4ec09a828f1166 0xc4df81af1c46 0x13244e289bd0cde 0x12ae02d89a10dea)) (q (w 0x12ac0bc840511a5 0x26f437a84c9138a 0x2472202c003137e 0x2644202895d1c16) (w 0x2712202c003137e 0x6ca202c4050a26 0xa8416044ab812e 0x242c02e42a1820a))) (q (q (w 0xb82264c38b0712 0xd24082466f8512 0x101620784048693 0x101432f88871389) (w 0x1ade00189bf137a 0x139c4d084290e71 0xf5c5fa805b11c2 0x202c469868f0b8a)) (q (w 0x25740be817302f2 0x18a400189bf0d6e 0x197c4e2833b137a 0x28c20bec4050dea) (w 0xaa420981351c66 0xc4df888712ba 0x5f40d7810b138a 0x152c37a865f137a)))) (q (q (q (w 0xd5c29a417d880a 0x390c4de86e7024e 0x257410e8a2311a6 0x5f4046835b0132) (w 0x1c7c323408d880a 0x23404cc6f30dea 0x271a046c003080a 0x872046c08d028e)) (q (w 0x22c04b82b9049e 0x98c7f0857882fb 0x101a15cc90304ce 0xae47f083e5082e) (w 0x50c1f8435b9206 0x171446982b906b6 0x271400189bf0922 0xaa420789910a26))) (q (q (w 0xb02154cce70a96 0x96457242b98992 0x27ac24a425980e6 0x1ed4113435b8676) (w 0x3ecc3ce8a9d0ed2 0x18dc12c873506b6 0x5c00d42278676 0x163c00940118022)) (q (w 0x173464140178b3a 0x3d43d280128037 0x25c6a440f59846 0xad40d842598116) (w 0xd6e13183e4856b 0x5ce0b981270635 0x1016147818f04bd 0x26ba1adc3bf06b5))))))) (q (q (q (q (q (q (w 0x1b6c1b843bf811a 0x125606480128827 0x2f62264c33f2075 0x98c1a44579800a) (w 0xe0c17882ba84c7 0xbc61df88908577 0x1721a4c35506d5 0xe0e2808345051a)) (q (w 0xb521dfc59b08fd 0x8dc6ca42d58ab6 0x4f4633837088ff 0xd541ab81d08ab7) (w 0xd5e0bd83a283a3 0x7da2c7c181072d 0x14f409d8705030a 0x167603d879883ef))) (q (q (w 0x21e04380930fc1 0x1ae2049c5910025 0x4e410e46838d06 0x14ac09d8e8a8273) (w 0x118c051850e8d6f 0x3b9424a80ee8a1f 0x3a540694495845a 0x142c00946b98ce6)) (q (w 0x12561a58ee5092a 0xe8235dc18d10f5 0xd6433743198632 0xb8e1c3838b05c6) (w 0x2fa1acced912fd 0x60435d40bf8b72 0x40f47e784c8870f 0x1ef43cf82e48743)))) (q (q (q (w 0x1256116849485cb 0x16e427486991da5 0x203440c84c689d3 0x3d4c27c8d50898f) (w 0x248a337c99d10ee 0x1ef41634307860e 0x1bfc2c584c70f8a 0x1a662898c748b17)) (q (w 0x28ea35dc4d90ddd 0x162e27b858b0b62 0x124a35ec4f709ad 0xf444ac818d1d26) (w 0x127421486bd078a 0x16f441388cf15fe 0x12945b186b10b5a 0x13dc4b789a70b16))) (q (q (w 0x26ac05781d3131a 0x31d434c8003186a 0x124e63a840f0dd2 0xea627b83a90bd5) (w 0xea44ca84551325 0x1de40c585610852 0x16b429580030bc2 0x103c1d4c4250812)) (q (w 0x38f4727866b0832 0x1a64249852b112e 0x3ad4008857d18ea 0x3e4056449398ea) (w 0xb1c0cf84530e96 0x1ef43b5876f05ca 0x14ec406806d00ea 0xebc08a902f0bd6))))) (q (q (q (q (w 0x18ac4e8406d89ee 0x13c25440ad93b2 0xebc4d580af052e 0x31d43748513115e) (w 0xba40de42978926 0x1ee450f88291226 0x13dc03682d90f66 0x18d42c08589058a)) (q (w 0x26ac14b840f058a 0x22bc05789a712de 0x124c28986e9186a 0x229a0decc750006) (w 0x19941e283d10bd2 0x22d42078d4902fe 0xa5e00188b70252 0x3af4009860101fd))) (q (q (w 0xd7c0a286571d02 0x22ea07fc52b0bae 0x1f7c7444145852e 0x5145d38297875e) (w 0x1de40d882130bd2 0x9646a4842502fe 0x144c07f8129081e 0x38f45448e4f0b5a)) (q (w 0xc0de852b112e 0x17842be849318ea 0xb8c4f541458022 0x35220dec011078a) (w 0x229c463812d1546 0x174c009412d8a56 0x22dc09a8894858b 0x224c09a88b485b3)))) (q (q (q (w 0xcec27b8d0a85c7 0x20a47d9855285d3 0xcec3da87b9153a 0x1d24415821c86bf) (w 0x20a43488edc8927 0xd7e31b87b906be 0x31d424ec0030195 0x42c5448bc2894b)) (q (w 0x17e44c945538afa 0x4b2171c6e705c6 0x36a46e682e31b1a 0x72c20c852b0676) (w 0x74c2958a891c9e 0x1bd2096cbc30afa 0x111c0e5c0030c8e 0x4a46a4817f1c5a))) (q (q (w 0x15f42958e4f1512 0x14ac5448e4f01fe 0x29f2171c57d0006 0x178c07e89130766) (w 0xd7c50f8a9d09da 0xfe451887b30f6a 0xcec2c48581075e 0x25bc4d58c35115e)) (q (w 0x154c09682e3134e 0x129463a8003028a 0x3c60c080f081fb 0x31d46c586e901f9) (w 0x2a2472780fe81fb 0x26fa07fc0030a56 0x1b9c13a412d928a 0x1e8207ec0fd028b)))))) (q (q (q (q (q (w 0x21245f842758c22 0x8dc3d9861485c7 0x604078845f1562 0x18dc0e98da912ba) (w 0xc00a86aa81e3 0x1c8c0f780f4802b 0x4a1afc90f0c72 0x173c117821b1fd6)) (q (w 0x6c009421b8e46 0x6e39183910912 0x31d20dfc23d037d 0x1a3c26b40fd81fa) (w 0x151c65381a28767 0x21dc7a9866c888f 0x1a4c18e44a5933a 0x16942c98012863b))) (q (q (w 0x53403a81c089af 0x79417281a50342 0x20343b587bd09ee 0x3e44a540759672) (w 0x7940d283050726 0xfcc1ee81e107f2 0x2a5a07cc3af022a 0xf741f985e7213a)) (q (w 0x1dac54e87bb101a 0x5361d787630ed2 0x4a0d0c7130025 0xb820e0ca250f8e) (w 0x4420341e18022 0xb96008884085c3 0x33c2182c0110ffd 0x442bd43938022)))) (q (q (q (w 0xf8600883e087bb 0x13fa1fcc0110b95 0x4485b44078022 0x154e00885d089ff) (w 0x19621f7c01107dd 0x4444b45618022 0x162e00886768af7 0x3ea2c9c0110d65)) (q (w 0x4422b40fb8022 0x16960088a8688af 0xe6a152c0110549 0x442b9439b8022) (w 0x172e00886628ae7 0x183a15dc0110575 0x1e40ce40118022 0x2424182824a8ba3))) (q (q (w 0x11d2125c7230912 0x117c412447581f6 0x13e1d7804e8ba7 0x1a3c22f88250991) (w 0x1a3c2e986b48baf 0x7162de81c48ba7 0x2d1a2f1c6e70c39 0x3e620aec16302ba)) (q (w 0x26ac4c688cf09ee 0x34bc1574163934a 0x18a415c42af84ee 0x7941d489610292) (w 0x150402b8ea900ea 0x9540858573027e 0x22dc2958a930b4e 0x1dac4bf87bd01f2))))) (q (q (q (q (w 0x20343cf876f09ee 0xc4e989d71672 0x1d600186e9134a 0x10a41308e3b16b9) (w 0x52457f8e2d1d02 0x13dc59c81e5100a 0x46445340f98a56 0x4644ac413f92a6)) (q (w 0x4fe4a9813f089a 0x19c406983d10765 0x3e631a80f88573 0x7944ac814908bd) (w 0x25bc59c81191002 0x18d415c80fd01f2 0x227a07cc54b09ee 0x7c74081c5031a))) (q (q (w 0x7e2958a89089a 0x2ce40c6845f1001 0x45409f801f02c6 0xae400180f90216) (w 0x31d403a84f70c6a 0x1064374854b01fa 0x7e63a81cb15da 0x19ac4c9818b0cc9)) (q (w 0xf4402788cd115a 0xc4ca868f0876 0x49203acc751336 0x3e60018665078a) (w 0x63412a84e11199 0x26544c980f9031e 0x1d44ab40f98006 0x1ac63a899b01f2)))) (q (q (q (w 0x2c1a00fc01f1116 0x199421481491156 0x1a3c29583d1052a 0x31d400f814480d7) (w 0x1d637289a4803f 0x3e600186e91349 0x22d208cca492005 0x462035c04f00d6)) (q (w 0x231a08cc7e90b5a 0x5ec0c081c500d6 0x127420c84f70232 0x7c07e852b1d7e) (w 0x4c444f406b98ea 0x6cc0d8817b158e 0xf4402783a110ae 0x3e40e28ba70d1e))) (q (q (w 0x13e27b84bb04b2 0x3f402786e902bd 0x31d400f86f50c52 0x7e673806b0c4e) (w 0x7a027c15f12b1 0x7e5688c751bde 0x32fa035c6e9009d 0x7a07cc45f0f66)) (q (w 0x3a2200fcc750396 0x18ec46e40fd875e 0x98407f41199176 0x14ac5518d2104aa) (w 0x4962078c7481ff 0x36a40654131803e 0x2352065c0030832 0x1ba437389a301fe)))))))) (q (q (q (q (q (q (q (w 0x4fe24e833b1b9a 0x36342c9866b0231 0x4fc313801f0a56 0x7c09880cb174e) (w 0x12e446940cb98ea 0xc07980ff137e 0x7c09880cb0166 0x3cc31340b398ea)) (q (w 0x32c00f80b3138a 0x32e6d48ba68167 0x3eea07cc63701f1 0x3e207fc17b0bae) (w 0x32c10a80ff075e 0x103c24e863702f6 0x3fe6e688c68197 0x6046e685d710ad))) (q (q (w 0x60410a80f9075e 0x18dc19d80cb01fe 0x32e207849d1b52 0x36a44ae80f300d5) (w 0x2cc065840f093a 0x22ca035cc75003e 0x3e41d78def01e2 0x103c065806b0302)) (q (w 0x31d400f80b3093a 0x7e63a8d8b0832 0x1ae46b863b116d 0x2ce2da843508a9) (w 0x1f3c41284a30aa1 0x32e27888171572 0x237c2cc851b0c41 0x16b42da85c5138e)))) (q (q (q (w 0x16cc2768a7a81e3 0x151c34288b881f3 0x4542da8271034a 0x3d4a015c02b029e) (w 0x99207fc067092a 0x3f208cc6a70b32 0x16d414b40fd948a 0x4a609481388263)) (q (w 0x4e623e819500b9 0x22b209fc5990d4d 0x51645d88b71f22 0x21c44368f9110cd) (w 0x222a0afc86b10ea 0x25820b1c89b1f22 0xa5c4b189570056 0x22120cac5b512a6))) (q (q (w 0x6560a281950262 0x26fc0f2c2ff12b9 0xe40ca82f11322 0x65663a8003003e) (w 0x6f20b1c1631129 0x16240a68b3708a6 0x274c4eb8b3d00da 0x1b61d7800312fe)) (q (w 0x3e444c289db0055 0x5640a7814900da 0x3dfa015c5b51e92 0xd8c0d28715004a) (w 0x2f4454e87611002 0x4541d782e3200a 0x266c2da8f49029e 0xac4b58997132a))))) (q (q (q (q (w 0x9600181630006 0xae1d781b50551 0xc0a280250329 0x9663a801f0072) (w 0x22cc08a802b0329 0x9417889c51322 0x9663a801f0072 0x1ac11881f102bd)) (q (w 0x5141d785b51f22 0x7c0b5808d0006 0x37a2015cc75004a 0x2374118815f0d0a) (w 0x18ec2da802b13ae 0x940b5808d028a 0xae63a8003003e 0x8c40af8eb52089))) (q (q (w 0x26544cd88cd0d1e 0x5142da863b0056 0x5ac63a8003011a 0xad2015c01f004a) (w 0x258437a8179167a 0x3e4427b806b01fa 0x5ac2da8c750006 0x2c12035c3af003e)) (q (w 0xc8c314806701b6 0x4c44b386f520de 0x275c61b89ab11ba 0xc2da863b00d6) (w 0x7c0b5805b18ea 0x5ac63a8003028a 0x4c40b5406b803e 0xf1462d406d803e)))) (q (q (q (w 0x41bc09482b500aa 0x255c37a8c7f02f2 0x16d431d88cd00da 0x1ac4ca899b131a) (w 0x5ac0a283af00b6 0x23463a8003003e 0x7c015802502d6 0x31d400f8038804b)) (q (w 0x16d45f889c88057 0x1b9c65f87b3143e 0x106420783af0006 0x96015802518ea) (w 0x89c69282ad0e69 0x18dc06b8c4f02b2 0x94266402b8b6a 0x53c0ac8226804b))) (q (q (w 0x25dc154833b140e 0x257400189bf1382 0x26bc08a83af1a86 0x22cc63a801f05e2) (w 0x223a012c025138a 0x11b4012406b82d6 0x1b626c8ea6804b 0xb1c6ce8ba30e69)) (q (w 0x20043de876b13f6 0x16d485285eb101a 0xc4e9897f09ee 0x36e207899481af) (w 0x235a06bc00301ae 0x265411584f71646 0x1e0412c840f0366 0x26fc06b889505b2)))))) (q (q (q (q (q (w 0x2b4206bc1d30006 0xaa40f240fd9f22 0xe406b80fd1322 0x3f663a8025003e) (w 0x3f208ac5050025 0x211482640fd824a 0x18a4466815f0992 0x1bd411582370d1e)) (q (w 0x1e0409a82590366 0xe406b80031116 0x3f41788c75004a 0x35c7c8840f003e) (w 0xbc463a80250072 0x178a06bc01f01fa 0xf2c65f87a1075a 0x1ecc41284f507aa))) (q (q (w 0x16d482b82ab0eea 0x127431b833b0d1e 0x32c4428872881fb 0xac0cd810f0c0e) (w 0x16d434782ab02b2 0x116a015c33b0c6e 0x16d4840802b200a 0x127407e86370676)) (q (w 0x35c63a801f0072 0x8ac63f402b99ce 0x239446b896101fb 0x2582087c00305d2) (w 0xc13c852f1b82 0x8ac0d641259d7e 0xba408788d70292 0x225416c8125132a)))) (q (q (q (w 0xcec0e98c750006 0x43e012801f05e2 0x255c466813501f9 0x101c57640fd9116) (w 0x7c1788dcd01fa 0x4960128da90676 0x231c09a852f1d7d 0x3f413c812510f6)) (q (w 0xcec0128da91b9a 0xe406b810f05e2 0xae015801f18ea 0xe401584590391) (w 0xae00f80d718ea 0x1b1206bc2210bcd 0xac36240fd803e 0xe6200fc419003e))) (q (q (w 0x1c8435d82eb03de 0x19f413a402ba15a 0x17fc2d681ef1c82 0x191c10480050bea) (w 0x4b42d0833b1d4e 0x42b439080030bc2 0x31d4012801f0056 0x87200fc0fd0832)) (q (w 0x1522012c09b011e 0x1edc0858aff187a 0xae27d824d205e 0x2642027c04f1119) (w 0x1c7c6f7809b94c2 0x116c4fe836881fb 0x5a46a6410f87fa 0x145c00941258ce6))))) (q (q (q (q (w 0x2a141398e7a8253 0x7a098c42f147a 0x13a00fcc751b16 0x4d600189a520ca) (w 0x222a0a6c8ed0439 0x3b84445414f881e 0xdd44a9850882b3 0x58e143878a82bf)) (q (w 0x422a00fc6e3003d 0x2c6c10d416985ce 0x68c026846682f3 0x1b3c37d8010809b) (w 0x3dc46ec905b096e 0x159c3918b690b32 0x4a0cac62908b2 0x166400d419b8b92))) (q (q (w 0x6f68088012836b 0x1d646da89f90fa5 0x168c04941c9a13a 0x4b609688b68127) (w 0x1dac0cf80451979 0x34b2022c6ed107a 0x6342b141e5800a 0x42c2be8a8883df)) (q (w 0x35aa0f8c19f0bce 0x144408a421587c2 0x5860b0898e822b 0x86e1178b1b0af1) (w 0x2562110c5d50589 0x872113c95b01e6 0xd4410e424d830e 0x108418285d5062e)))) (q (q (q (w 0x2a242a285910126 0x6340e042558a56 0x9666d488948383 0x3c7c051852903c9) (w 0x5ec18a81a083cb 0x32606480168343 0xe9212acebd04a9 0x21410e42718896)) (q (w 0x72482a8470810b 0x9e60c0831a84eb 0x1bca143cc911cb5 0x39da0fbc01f03ee) (w 0x82a14ac01f0782 0x5b2105c3d1141a 0x2c74181837d19b6 0x20f43de87ab0ed6))) (q (q (w 0x5b61e886ed12da 0x22ea14bc3d10bf9 0x178439385750416 0x20cc50f86b90dd6) (w 0xaae00f80070dda 0x7c39385751165 0xe7414b88b6855b 0x94408e88bb113e)) (q (w 0x35a415582ad121e 0x1eac50f86b902da 0x14e4376883d1066 0x254c29580070dd6) (w 0x3fea08ec01f06ea 0xcbc0e48297a0aa 0x17ac2ba83cf114e 0x254c2f084f70e4e))))))) (q (q (q (q (q (q (w 0x202441e87bd12ce 0x11a2155c01f1076 0x7c0a083c10826 0x169c50c8294855b) (w 0x2674289899a856b 0x1d6484e8274858b 0x1eec40684c7055e 0x1da43b58a1f0f0a)) (q (w 0x9d631e87610ece 0xabe00f81410569 0x26544c88bad12ad 0x51413a83b6856b) (w 0x4944b388dd0b76 0x12441778037021e 0x1fc0018be108b2 0xdda01bc01f0b6a))) (q (q (w 0x13dc03f800317c2 0x17ac4f683b6821f 0x76446b810f12c2 0x16d401b89d709ee) (w 0xde00f807f0006 0x43e31284e71bb5 0x22b44c88251131d 0x4ec13c4125803e)) (q (w 0x3cc08f4145803e 0x25c150411f803e 0xd240f041d9843a 0xb0417a828b05c2) (w 0x41600f808b020a 0x1974160828d05c1 0x41410e81d9012e 0x124a082c01f049e)))) (q (q (q (w 0x5ec09985ab08de 0x7247a541d9803e 0x9d63fb81e0849f 0x93e3de8809049d) (w 0x3ba213cc57d0e55 0x19d2150c21d0b4a 0x3ce437b42c799c2 0x20244a182c685b3)) (q (w 0xb1e3db87bb0e62 0x7c2d781330871 0xba602d803885c7 0x9a217ac01f0781) (w 0x7c1b54269803e 0xc5600f836e85ff 0xdc2191c01f07a5 0x7c1b94349803e))) (q (q (w 0x50600f814086a3 0x4ba093c01f024d 0x7c09b412f803e 0x50e00f8142826f) (w 0xd521a9c01f06a5 0x7c1dc4355803e 0xdae00f83de86c7 0xf921b7c01f14f1)) (q (w 0x7c1cb4371803e 0xdde00f83e886e7 0xfd21cbc01f07e1 0x7c2014399803e) (w 0xb8600f82e0873b 0x108a1d0c01f082d 0x7c23743a5803e 0xeb600f84a08753))))) (q (q (q (q (w 0x12c21d7c01f0959 0x7c16643b9803e 0xf0600f8d58859b 0x133a16dc01f05b5) (w 0x7c26e43cf803e 0xbce00f82f287a7 0x138a17bc01f05ed 0x7c27243df803e)) (q (w 0xfa600f853487cb 0x14f21f8c01f0a6d 0x7c2b243f5803e 0x100e00f856a87fb) (w 0x15d2203c01f0add 0x7c1ee4413803e 0x105e00f857e87bb 0xc6a20cc01f0b2d))) (q (q (w 0x7c2d7431b803e 0x10d600f85c68847 0xb721fcc01f07f1 0x7c2a942dd803e) (w 0xede00f83b68877 0x94216fc01f05bd 0x7c2594251803e 0x113600f85d88897)) (q (w 0x177222dc01f0bb5 0x7c301445f803e 0x11a600f854c88cf 0x7fa236c01f0981) (w 0x7c12f41ff803e 0xa1600f828484bf 0x194a237c01f0c35 0x7c2c54471803e)))) (q (q (q (w 0x42600f810888fb 0x87a0fac01f03e9 0x7c2dd421f803e 0x127600f8514892b) (w 0x4aa250c01f0c25 0x7c0e3412b803e 0x4ce00f8132838f 0x18209dc01f0275)) (q (w 0x7c3054061803e 0x4f600f813c8947 0x15c20c8c01f0321 0x7c0cb44ad803e) (w 0x115e00f8456832f 0x7720c1c01f0305 0x7c15241dd803e 0xd9600f8364854b))) (q (q (w 0xa9a01ac01f0069 0x7c0c242a7803e 0x99e00f8266830b 0x19821cdc01f0735) (w 0x7c1b344b1803e 0x5f600f817c86cf 0x5ca1e4c01f0791 0x7c1ad4173803e)) (q (w 0x98e00f826286b7 0x1012259c01f0cd1 0x7c01d4405803e 0x12de00f864c8077) (w 0x1ada25dc01f0ab5 0x7c2c744c1803e 0x7e00f81d0898f 0x4cc0d582fd0109)))))) (q (q (q (q (q (w 0x87409381ac810b 0x49e0e182f302e2 0x246423f819b0015 0x8720cdc94f0266) (w 0x168410d413d827a 0x12b41bc81be8357 0x37bc4ce41bf90ee 0x13ec8488e8e8387)) (q (w 0x21da03ec33b00fa 0x7fc054807d0336 0x8e409985a105ea 0xe5203ec0030d52) (w 0x5746d740a98372 0x1704005832b0042 0x28043548a550b5a 0x1ee441487b3143e))) (q (q (w 0x2e19d83d107ee 0x193c27586951db9 0x66e1d580a882bb 0x17042c181bb0ad9) (w 0x74627589328373 0x86e4ae8def0561 0x4a2158c3c51781 0x1aa075c0eb0a16)) (q (w 0x1b7c4b4412999f6 0x1b7c46f42f392be 0x9e41fa42fd91aa 0x4a13cc40105fa) (w 0x9e4094432b8d3a 0x1b7c4d642799f62 0x9e613c8cc0872b 0x120423fc1f90f59)))) (q (q (q (w 0x1cbc3b081f0895b 0xf440a985bd0786 0x7c6256896911be 0xf0e4ad81f911a1) (w 0x7c44ac81f9119d 0x7c67d882790786 0x7e61f88a530439 0x5ec78181a11b1d)) (q (w 0x14ac09d83990982 0x6a213cca630343 0x4cc115826701da 0x6a60bd84230752) (w 0x1fa213cc27912f1 0x2274260817b1a0e 0x10213cc279135a 0x5c405b82670842))) (q (q (w 0x6bc131822b0462 0x28c231850f024e 0x9e409440418276 0x4bc11081f8816f) (w 0x21ba0fcc2551d7a 0x88636f89930c46 0x18947528d5b0549 0x8843148b6f1412)) (q (w 0xa413985ad0d1a 0xb9c1668d0f14aa 0x2c741f98d2f0d72 0x20cc3de87ab143e) (w 0x7e41e8852b107a 0x30e403240298812 0x87405d844f08a2 0x118401080270026))))) (q (q (q (q (w 0x5240ab82731e76 0x1d547568cdb06f6 0x18a41e887ab0ed6 0xd22013c32d0dda) (w 0x187c75286d91ab6 0x3a5421485ad0d1a 0x203442884651bd2 0x13e4204852b0fa2)) (q (w 0x1ef40138b1c80cb 0x16dc27c807b00ca 0x264c437862916de 0x8b401486df0dda) (w 0xbd458d8285075a 0x74c0a083a90b4e 0x9e0fc852b05b6 0x287c35c82cb0d59))) (q (q (w 0x692014c6ed1066 0x1e5c24d834100e2 0x1e3c3998157194e 0x1ae417383ab06fa) (w 0x287c58e83f31a5e 0x20cc3de87ab0ed6 0xdea038c3d1107a 0x1ee1e8830302c6)) (q (w 0x9244288d6f060d 0xb9c1d5807b0f56 0x272c1e88b1d07e6 0x12c54a407b8dbe) (w 0xdec1be8e950226 0x280450f815f19b6 0x264c03d87b30f76 0xacc30486df1396)))) (q (q (q (w 0x7e4013802916de 0x254c3d682db07a2 0x109401083c0804f 0x55c3b58499034a) (w 0x2d6c62387d10dfe 0x13e43d785b10b72 0x102411688770cde 0x2c6c14283ad01fe)) (q (w 0x277c29581d30b4e 0x46534029933a 0x16743c784530346 0x1dac66d8d2f20aa) (w 0xeac58e82e70f56 0x4152000c3d107e6 0x2034025c1c91a5e 0xf441f98b1d0002))) (q (q (w 0x179c0f18d3a80f7 0x427408981df20aa 0x2ee404815f0392 0x1ec428884f0f56) (w 0x278c4ef8029117a 0xe9c58e81f9133a 0x27a014c3d107e6 0x84009821d089e)) (q (w 0x5240ab8f3b08c2 0x1eac7568cdb1a1e 0x21dc19682cd00ca 0xa141d680ff045a) (w 0x5041d485a71636 0xb9c4ef852b03a6 0x18bc4ec8629074e 0xf440fc899d13a2))))))))) (q (q (q (q (q (q (q (q (w 0x405d884e8043 0xf441f98b1d0f56 0x2034428804a8003 0xa401088bd0002) (w 0x278c4ef8b1d07e6 0x61e881f9133a 0x427408984471105 0x1192010c80902be)) (q (w 0x52427c8de90e3a 0x102411681a310ee 0x2c6c14283ad01fe 0x8445e85a705ea) (w 0x2bfc398880919b6 0x1ecc3db87bb1402 0xf440fc899d0002 0x9c4b489df13c6))) (q (q (w 0x2dc16d89530a56 0x62438cc103e2 0x9e17a85a70759 0x298a000c0011f61) (w 0xbdc10e4029828a 0x36c4240404b88ce 0xb6c202804b074e 0x1964bc83530052)) (q (w 0x27e09781430439 0xa416d84050636 0x1960328979031a 0x2de0a182670629) (w 0x300410e812f0635 0x227416d8405016e 0xd4c03289ad028a 0xb8402540018002)))) (q (q (q (w 0xf841c58289051e 0x121a025c35306b6 0x61c18d40018002 0x101405b821d025e) (w 0x47d8406586a6 0x255c7a888cc8003 0xf9410e83a707e2 0x2740a4817f02ea)) (q (w 0x2ee0d083990276 0xf9410e81f30955 0x135c740817f02ea 0xe641fa813b0a56) (w 0x387c03b80bb01ff 0x5fc0ba821d07e2 0x15f40d080ff013a 0x1de354813b07ea))) (q (q (w 0xfd42958f3f0fd1 0x336472d40bb94c6 0xfc44668957190e 0x5240bf8175043a) (w 0x1dc19d81a10176 0x179205dc00114c6 0x1f3c4048b5d014a 0x337405d86511076)) (q (w 0xe6403b857d0812 0x1de0008a6307ea 0x11fc24081f90d35 0x1ae410582aa814b) (w 0x3c343258833143e 0x1aa403b82db014a 0x1a8c66640778002 0xb841308667051a))))) (q (q (q (q (w 0xf941f88105074a 0x5fc0ba83791ab6 0x1c9c07f81a1013a 0xfd41cc813b0d52) (w 0x5ec684409d913a 0x130404e8e5711be 0x2764b4852b113a 0xe3c10384cb0639)) (q (w 0x22ac42887ab0ee6 0x2b43478e0d11c2 0xf444e889df13b2 0x14a43f58524814b) (w 0xb6c4ce8c69014a 0x2c7419b897510ee 0x1cbc3d989e5074e 0x237c4b481530b7a))) (q (q (w 0x29427b8b20814b 0x2964b483d111be 0x1d8419782810d05 0x3e245e090290f66) (w 0x72205dc3d10d1e 0x3fe1e6868313da 0x28043988cdb0041 0x863d987b70f76)) (q (w 0x3fc40281570b09 0x2c741e6832f0392 0x22f207fc3d10042 0x7e44ce80ff0826) (w 0x25a44ef809d014a 0x254c354872700ee 0x3ec42438cc10002 0x19416d80288003)))) (q (q (q (w 0xb6c44e40299ec6 0x1940a28029138e 0x62438cc10002 0x5ec1d481330925) (w 0x364034830c8053 0x1b84000406981ba 0xa6115802880ef 0x600080770769)) (q (w 0xd9c689817704bd 0xc6c23e856280ef 0x10d41bb821c813b 0x3661338350814b) (w 0x119c23680dd843a 0x8740a180d88227 0x37625180dc81b3 0x9b206cc46701b1))) (q (q (w 0x12d400e412f807e 0x516006842520b6 0x932095c12b0279 0x4ac1cb831b04ce) (w 0xf841b9413d880a 0x22d407f89ce82af 0x224c4e5895f1326 0x3774466415f92a6)) (q (w 0x62c2dc84cb0ee6 0x3a5406c831d10a2 0xe9c1d883ab160e 0x19940a485951156) (w 0x265445683d10d1e 0x222c4ab8997058a 0x1bd431486eb0006 0x12540fb840f02be)))))) (q (q (q (q (q (w 0x11b20b1c0390a26 0x393c71e857b1042 0x21ea0bac52b1512 0x24c0e280d9062e) (w 0x13dc0ba857d0e0a 0xc44a889b0cca 0x103c0fb86f30a26 0x1424427807a82eb)) (q (w 0x19944ed88bb0042 0x27c21287790316 0x393c71e857b0216 0xf44207852b1512) (w 0x236407f88dc80f7 0x117c18b8e8107be 0x1c1404985a901b2 0x1bcc29585130afa))) (q (q (w 0x3fc45b4177881e 0x5dc03d89d313ae 0x144c00183d102ea 0x1c1406c407b892a) (w 0x5d63798ea30af6 0x1ec4b38f1312c1 0x254c289800302c6 0x401c81750b5a)) (q (w 0x12540fb840f02be 0x401c851300ca 0x57e099818480f7 0x17c043822d1731) (w 0x1e0c46a886f064e 0x3741e882bf0eae 0x10d409e82f512be 0xc4e486350d1e)))) (q (q (q (w 0x273c207899309ee 0x8c040405f8a26 0x3974235853f0866 0x1e4c20581e70e8a) (w 0x20a448986b10c3a 0x201c3f28a1f15fe 0xcdc4018801100a 0x38442f6833f065e)) (q (w 0x13dc02f88b50b0e 0x273c4c9868f0c6a 0xc4e589a31392 0x35fc011c513081e) (w 0x401c840f00f6 0x1bfc33f83b280bf 0x2002040c6e50c56 0x2c459c82cd06da))) (q (q (w 0x3b4c19b85b10102 0x13dc27487830572 0x1a3c814827f00be 0x74c1e88b4f0c56) (w 0x1ec011813d12a6 0x369400080390a26 0x401c813d0046 0xc647db408180f6)) (q (w 0x2f1426984d51e9a 0x21c11680c107a6 0x2c740c58871064e 0x2c8416388d712ea) (w 0x26941e884f7017e 0x258444a899513ae 0x254c001808113a6 0x144c06e815f027a))))) (q (q (q (q (w 0xe420782f5086a 0x2f2a040c07b0002 0x66c467408782f6 0x21a4216808714fa) (w 0x212c19f83371026 0x38347a1827f1092 0xf44347862b10e6 0x21a2058c5890b02)) (q (w 0x1a3c0438f891e6e 0x16f405881c4810f 0x18ac4578087119e 0x75c37283d109ee) (w 0x21c372804e810f 0x144c5a786f502fa 0x17c27b82b90066 0x8c2898b4f0c56))) (q (q (w 0x204000803900f6 0x1ec011800300ea 0x55a02fc0010072 0x35fa043c35b031a) (w 0x21c4ac40b1881e 0xd6445788cf01fe 0x1b94001840f09ee 0x13dc32082b91f32)) (q (w 0x144c0118b4f0162 0xc02f80750072 0x401c807b0046 0x7dc04840238102) (w 0x26f4225839e80bf 0x2ec4ae40758a26 0x26fc4e0897700ca 0x103c4c886410006)))) (q (q (q (w 0x224428989bd138a 0xe7c02f80751166 0x401c8023137a 0x3b8416d889a8047) (w 0x17e000802303ee 0x17c16d81f71115 0x172a02fc0230002 0x26201dc3530076)) (q (w 0x401180758006 0xe0202fc05f08b2 0x15740a4842905da 0xa1a03dc27b0abe) (w 0x259c1298c6304f6 0x105c21188dd046e 0x18c444d802903ea 0x3b844e789d705b6))) (q (q (w 0xa601180010006 0x136a040cee11135 0x8742d281a71d3e 0x1ec36d82f70646) (w 0x9a4345407b86ca 0x4dc17b8351196a 0xd742988046810f 0x21c10e84270542)) (q (w 0xd9403d87792042 0x18a402f8ae3074e 0xf4416d889b03ea 0x1bd432f89d704f6) (w 0x11e01180010006 0x8c46318a5b07ed 0xc4eb83d1008e 0x197c16d889b03ea))))))) (q (q (q (q (q (q (w 0x401180290dea 0x11e5fe826c8053 0x1ee09b821306e2 0xd9c1f4807705c2) (w 0x259c1a98181098e 0xb6c44d81f50052 0x401186f50cbe 0x21e0c0831a8053)) (q (w 0xa602f80290c31 0x17e099822b1c35 0xa7204cc45900e9 0x97c18d83a118f2) (w 0x26401440b1870e 0x2712014c0010046 0xa601480011b16 0x157421f86a501a1))) (q (q (w 0xb0c0f081af0546 0xf9411b82690062 0x1b6c1aa829f043a 0xf9c0fa8423086a) (w 0x191c17a8323030a 0x96437a813300be 0x4011800306ea 0x218204cc0290d52)) (q (w 0x16f41eb8237067a 0x21c46381f512c2 0x1bd4099805f0c8e 0xca02fc6a90006) (w 0x224c44280150076 0x8c000809900be 0xce01182db0052 0x16942398137035d)))) (q (q (q (w 0x16b40bd8f8b039a 0x156472b8c7111ae 0x96437a86290c8e 0x33fa02fc6a90006) (w 0x84c43784e70ef2 0x175c2e9829d08fa 0xd9c043807704be 0x257c19d8181098e)) (q (w 0x1bd432381f50c6e 0x7dc011805f0006 0x26600080290d52 0xeac13b81b914f9) (w 0x212425f84f50762 0x23840e28c551e82 0x231c2de83d71c1e 0x2ee19d88a70952))) (q (q (w 0x97c1e285ad092d 0x1de0c084c700ee 0x17bc21485ad1f15 0x20b455c8809160e) (w 0x8c443084c9104a 0x1a3c31b80d30176 0x13c04c80770952 0x1bd432381f503ee)) (q (w 0x75c01986a90006 0x4011802900be 0xec6e780b080ef 0xc03b8885002a) (w 0x8c014805f0066 0x1ec1bf40158002 0xd9c043809d05c2 0x1bd41a98181098e))))) (q (q (q (q (w 0x17c00a889512c2 0xa400080230006 0x234a00ac02305b6 0x221c4ae84b90966) (w 0x26f401480230676 0x40018015137e 0x5ac0b789ae802b 0x43758023002a)) (q (w 0x5621e89d08003 0x872011c48f1139 0xdac22d84c50886 0xa62878f550c66) (w 0xa0424187731a2d 0x13e43f88a850616 0x10bc317859f09d2 0x139c014899d064a))) (q (q (w 0x15f42c085891646 0xdd44a985b50a96 0x59c1e888bd13be 0x59c7c1800111be) (w 0x1c24a801511be 0xb8408940338002 0x1bc118891117de 0x17ac6f484e710ee)) (q (w 0x1044ce8dfd1002 0x16d409d80070066 0xe54003889d0002 0xce000801500b6) (w 0xcc01dc1e913c5 0xce0008bad0002 0xb840f083550899 0x106280838304c6)))) (q (q (q (w 0x21dc4ce84f90855 0x2764020806f0146 0x401985b5000e 0x16c6608007113a) (w 0x23a4000803b0002 0xe8417040338002 0x12dc01dc3c90a9e 0x122c44e89ad12d2)) (q (w 0x106019800100b6 0x1c3c04786c300b9 0x118c170843b01b2 0x23c38180d880bf) (w 0xc8402e86c90d9a 0x1de231805f068a 0x33c252834b0039 0x1504217862f043a))) (q (q (w 0x2aec03b899d0772 0x2dc24a89d10716 0xf741a9854b0d4e 0xb8406c401d86b6) (w 0x7203bc289051e 0x2c8c7c184e70afa 0x12c46f824102aa 0x1dc24a81990b6a)) (q (w 0x76000854b0d4e 0x17e0f086fb00bd 0xd1402e845b0049 0x3c2a02fc46300be) (w 0x64c3bd88150086 0x10bc31781c90fda 0x17c4ce83250772 0x3fcc40085e70afa)))))) (q (q (q (q (q (w 0x16d400e81490e5a 0x27444ef89890332 0x22f41a980b706b6 0x152c3538077092a) (w 0x3ba00ec9690002 0x21dc02c80530696 0x26741dc8de90326 0x17ac2be84e700be)) (q (w 0x20040a48f830482 0xe14028838907c2 0x125403b801d13b2 0x25a4353835b06a6) (w 0x16d42a5848b13c6 0x402081990066 0x1641078130803b 0xadc17081af0292))) (q (q (w 0x10e4045899b0c52 0x87420786f5089a 0x116c03086db08de 0xc4eb89cf06d6) (w 0x6bc051899a8067 0x3e0c40081491bfa 0xdbc019857d0bce 0x16d428989d71136)) (q (w 0x152c00e82e90006 0x482019c3750002 0xad445b89d30042 0x2eb404183d10e5e) (w 0xc2da871f14c2 0x40ad837512a6 0x2eb44eb4021892a 0xc00080330042)))) (q (q (q (w 0x144c4d54021803a 0x7417480210067 0x12c2010c0010a96 0x226c4b384b7081e) (w 0x81a020c04f0a26 0x1dcc024c7510092 0x13bc18587f10906 0x2a142aa80f71d86)) (q (w 0x7b427488dd147a 0x18bc1e283e10292 0x266c61b83850712 0x103c03b835b1176) (w 0x275c4b3844b06a6 0x144c4c289db139e 0x8402080030b6a 0x400e854b05d2))) (q (q (w 0x42a582e90066 0x16c446401d803a 0xce47480008043 0xa6c1a482cf04d9) (w 0x9b2020cfd908ae 0x1074195404f8d12 0xdac2a486d70a5a 0x1b6433c804080a7)) (q (w 0x15dc220869d0a06 0x276483180530126 0x1061ba84591d6e 0xab42a48689025d) (w 0x13a029c5a7055e 0x1b6c14a83490976 0xbd42d380270da6 0x93c42740278456))))) (q (q (q (q (w 0x9c45e8a5510a2 0x288c46f8041133a 0xf644f189df0b6a 0x9e000800700b6) (w 0x3d54020c1491c29 0x1040d7404f83b6 0x9b401f80310a92 0x25a41a98109073a)) (q (w 0x1c44e83d9004e 0x16c00e85b503ae 0x24343eb40278002 0x106799805b01ae) (w 0xcc41d8871b13b9 0xf2c3c740598b6a 0x32bc020407b87aa 0x21f450f87311012))) (q (q (w 0xc3c3d987b70f76 0x16d43a08d370f1e 0x16403d804180b2 0x277c4c485b50622) (w 0x22f40a0805280f7 0x14e000800700f6 0x9c029800713c5 0x24fa013c01d0002)) (q (w 0x152c02d8027072a 0xe7413640278002 0x150c36d846f00a7 0x4ec04040839eaa) (w 0x22e38280828103 0x3adc4b3852f08d1 0x20c0278ee113ae 0x13e00186010b6a)))) (q (q (q (w 0x20402781591135 0x74000807508b2 0x1c14030404f804e 0xe5c1ce832304da) (w 0x1f8a03ac6f306a6 0x203429d8caf1e66 0x1dac4f08073143e 0x3544868b470ec2)) (q (w 0x50c0c183c50082 0x1d044b380750216 0x112c45d8bad0422 0x3b844c289db13ae) (w 0xc2da854b08b2 0xdc4cd40738332 0x402780731b16 0xb6201bc027003a))) (q (q (w 0x152c17489ab0cbe 0x4d41778958809f 0x2bc02781610012 0xdc375854b05d2) (w 0x26000801d004e 0x28d200ec24512d1 0x81c10180bd0376 0x132443b81c711be)) (q (w 0x204c414847b0c5a 0x2144425884d0ee6 0x3d04706828104fe 0x1aa42da862b0d1e) (w 0x277c1e8837512a6 0xfb420e80e2804f 0x3f4c12181150fd6 0x2764294810504ce)))))))) (q (q (q (q (q (q (w 0x6cc0d78149004e 0x541ba899d0146 0x1c9c10480230276 0x125445e80090d52) (w 0x16d422e8001000e 0xcc63880010012 0x330400480010b6a 0x8a00ac00100b6)) (q (w 0x741a980b70076 0x9e000854b002a 0x1aba01bc22513a1 0x3834141884b15e6) (w 0xc0414b403b9e82 0x179c3e9857d07f2 0x13d43d988010eb2 0x16d451d8bd10166))) (q (q (w 0x31a4077404f86b6 0xc4c27b831f133a 0x21dc2be84e707f2 0x2d0c2f385eb0482) (w 0x1441c2880107c2 0x277c45e804f13b2 0x104c03b835b1312 0x16d40138199000e)) (q (w 0xd4c00486a90e4e 0x152c00a801d006e 0x9ac4ce40278002 0x152c3048f910b36) (w 0xb7c074404f8d52 0x9b4018804f13b2 0x424003839d074e 0x16d4011813b0792)))) (q (q (q (w 0x22f2027c33b06a6 0x13c003841300f6 0x243548727004e 0x42a58015003a) (w 0x1e000805b1982 0x103a00ac3fb13a1 0xc4e4899305f6 0x9e00180da803b)) (q (w 0x16d44e48f910039 0x524024401d8006 0x71c0d78715119a 0x265c456886702fa) (w 0x112c09d840f0dea 0x2846bb40498d52 0x222c42984d91da6 0x204c58384290092))) (q (q (w 0x214442588010ee6 0x2cc385904504fe 0x18ac34788731c1a 0x254c00085b51f22) (w 0x1261e8800906ea 0x17ac0d790991001 0x9c37a84f702fa 0x16d402488950276)) (q (w 0x7400480030002 0xcc00380090002 0x241a68000803b 0x3e444c9401d803a) (w 0x9e00189c9081e 0x255c024c4b70961 0x2582027c14f081e 0x11647c888950092))))) (q (q (q (q (w 0x22a024c003009e 0x72c1e486f30276 0x218a027c95f1126 0x21441d882770ee6) (w 0xf5c7078c5d1e82 0x71c0d788c70292 0x13d427e886100de 0x15f404984df097a)) (q (w 0xcec7c889570106 0x1d44b18961114e 0x112c00185b50276 0x11a028c6430d52) (w 0xe9c1c483710312 0xf147a08c5b04e6 0x1d40a1809f0306 0x144442889506a6))) (q (q (w 0x75c00185b50a96 0x11e3548049009e 0xec3b98309040d 0x38340ee877d10a2) (w 0xf840a487151e82 0xe141c48801078a 0xd4c03b835b17a2 0x103c4ab8997115a)) (q (w 0xffc7c886a90896 0x9e2da802708aa 0x13dc1f08b2303b9 0x1dc1ad8995070a) (w 0xc4b0840f06a6 0x1c00e8047004e 0x60a013c0010012 0x1d43ba8143078a)))) (q (q (q (w 0x664354895f0676 0x1642428a388077 0xf3c04f40498b6a 0xf2c02488a700ea) (w 0x42043ba83c507aa 0x1aa422585b50676 0x3e401d845507fe 0x16d42a586370d1e)) (q (w 0xfdc3b2890c8077 0x50c0c183c50082 0x22dc19d80750e82 0xec4b089d312fe) (w 0x66400185b50a96 0x9c02386a90896 0x1c0048001003a 0x99c54c8b06803b))) (q (q (w 0x9cc42582c11026 0x844398e0d0146 0x268c2da83d10066 0x2bc7c8816109b2) (w 0x2400386eb05d2 0x8600e80010a96 0x172013c2e104e9 0x3a7401382890686)) (q (w 0x2842f384790afa 0x139c21488691002 0x28ec22a904517a2 0x1364010895906b6) (w 0x1aa40018c350b6a 0x3e440b089a30c56 0x1c37582e9015e 0x74000854b0012)))))) (q (q (q (q (q (w 0x299c0b482cc8043 0x20941ea83cb197e 0x2f443ba87b31002 0x18ac010833b01f2) (w 0x269c4b780af186a 0x16d42a582e91346 0xc00486a90002 0x1e00e80070dd6)) (q (w 0x1d8413f849b1415 0x33e439e8e8d086e 0x260ad842f0c5e 0xbc44de83d10136) (w 0x26fc2a589c112ee 0x1c7c20988b30006 0x1c0008147138e 0x130c13e825a803b))) (q (q (w 0x134460385fb06d2 0x27ec55c87cd1956 0x234c1db87610ece 0x192403f842f1f0e) (w 0x744ae82a901fa 0x25dc2a582f1137a 0x271c00189bf1382 0x27140038001028e)) (q (w 0x9432d401d800e 0x126c26c8467172e 0x2644139827f074e 0x2481484370b2a) (w 0xbc4443815b07a2 0x1a3c2a589c112ee 0xc4df89bd0c56 0x74354844b1166)))) (q (q (q (w 0x1c0008147138e 0x50c15881828013 0xaa419d86a9011a 0xc4df800912ba) (w 0x42a58147138e 0xaa403a8007003a 0x51c4e3800912ba 0x1c04880070002)) (q (w 0x1e24e89788003 0x11d473140098002 0x6d4391851908c6 0xccc0bc88b4803b) (w 0x25347a540218bc2 0x45c0228cbd00e2 0x48c0da89a30042 0x224c6b48cdb11aa))) (q (q (w 0x20f43de87ab0012 0xf444e5897b0dda 0x264e789b10002 0x442e6801705b9) (w 0x2dbc008c24b003a 0x1c8c004862912aa 0x18244d889cf0002 0x246f789d08013)) (q (w 0x1c4e840098002 0x6540b6401d8006 0x22d44c9810b1a02 0x25ec20980f3121e) (w 0x44d887231396 0x274400e889312f2 0x400489c90006 0x5a004c9b1139e))))) (q (q (w 0x21c21d847d1292 0x76000872306ce 0x243c4c9810b1a01 0x257c2f0811f00ca) (w 0x26c400e889312f2 0x273c000800912be 0x2433d89d08013 0xda004c9cf0002)) (w 0x4004854b1bde 0x13 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,224),(1,2040039),(2,123709689569481),(3,123709487784057),(4,917604),(5,2576028738689616574064547746201500915910123551),(7,47832447189017),(8,77380144830938618223206440),(9,14631420108),(10,16644735076),(11,15101305038),(12,9187564039927511048352),(13,1085491220154384599),(15,122607560278171),(17,136349643104280),(20,72845898158554923308097576),(21,4462657509416094720941868980576273),(26,140754200215638),(27,16644751460),(28,16711860310),(37,959367336615395368),(38,29963905811183059431264723578822685079682607546372),(41,801731453314433065),(42,104465886683271),(43,118211795296391),(45,712789),(47,72845898158551073071349800),(48,14765695109),(49,8560226109435851899015),(50,118211795673128),(52,45199228305374108293393177624015151116),(53,117655797940248),(54,136904298799144),(62,38386022452811940332320390036578615337),(66,5903665252851260735633),(67,118209782161556),(68,72845455382635813050351751),(71,110510113611816),(75,84121834528808),(79,14295408774),(82,12282208390),(83,7379382251952721133609),(84,15384854805890692538397),(86,1117019159479066729),(87,116556286443604),(90,2695441),(91,117109934825512),(98,123709420019767),(100,1013431422864728207),(101,888875104420059277859792461897),(102,1013428127954034847),(105,7181353014),(111,72544072541029185182908548),(112,1013427027905249413),(115,13577312604388730675217),(117,72845824204910803681378440),(118,689131016531509288),(120,74961260034385656849096791),(121,123709488275657),(122,9445818456958974992544),(125,1013431426623283399),(128,252565763055637102942576877574),(129,1121520016971981000),(131,116010960257179),(135,6653219679582668614819682835791880),(140,74962293160182513147650168),(142,4868310683473058090224885308915737),(146,7859213748108073173020),(147,110511657312409),(148,14362001432),(149,10537312390),(150,126450683084828),(153,10537345173),(155,10268876933),(156,594283460734899088633894076456),(157,14295441557),(159,1117016417478819960),(162,7379584935378174484615),(166,959376681725902980),(174,1657386790581510185),(176,117661972889672),(178,1013430876330254481),(184,87421443301508),(185,12282175635),(188,8892344074404871004317),(200,557138004968402315688916795544),(203,11946664089),(205,1878033483897757725),(212,968361341596409896),(213,1013428127148531869),(218,1085491220154343637),(220,1878051078097068061),(222,72846082657526355554730143),(223,74961702819298218707582992),(224,8302003219252859297951),(225,123708480880712),(230,122060220391571),(231,594281344856536910495453610119),(232,13577312602188029698096),(234,89770933429067899971493926),(235,548888),(236,64987179111562612062994462),(238,100615917387801),(242,8523409190180961329192),(245,1013427027905683604),(247,999917328065290399),(250,1080982121559097497),(254,175924880678941),(255,1013397887625887884),(258,74961333834901890245099640),(266,7932924208294994952351),(267,132506252320956),(268,8781663607213298098318),(269,100062001274934),(270,9798992004),(271,990909027084042374),(273,549707643026093256057979797638),(275,8301940156755729874998),(276,279807395833728110513388732462),(291,4058752127208505458726),(293,8892375602351042011312),(296,123709488275613),(303,12282282134),(306,1085491220154384585),(307,11074052136),(310,94569074032681),(311,1040455223410835663),(312,1040449725315408025),(324,100617059360808),(325,96218475716648),(326,127005338427432),(328,127005875298344),(329,127004801294376),(339,132506252058781),(349,57733181580107307199561768),(350,89464680084040120937947153),(356,5838725145),(360,1013428126947205273),(361,7382482992),(362,67405547466815706261233797),(363,9187564039927376830671),(368,1548462),(369,1080951882036486290),(370,1013427027636813958),(373,1153045213960798396),(377,16644489270),(378,1548445),(379,12617924741),(380,1085491219550281929),(382,16644292638),(383,12617924772),(386,981902929958609095),(394,11946721428),(401,12617924756),(410,4169459615997910106153),(418,132503030849576),(420,103366039732372),(421,132503030603816),(423,1117024664621219881),(425,1499315),(427,7932816108158431928453),(429,12282339368),(431,1085491219684565149),(432,1950081180317679633),(433,1548475),(435,118209782341785),(437,120960574963865),(444,9150553418602596302968),(454,4868350296952988682477744485089430),(456,132506252460237),(457,1040453574142902404),(461,120960574742681),(464,12282355862),(465,5866753748655930482821),(468,118208171581587),(471,136905372573853),(474,16643981397),(476,14295826579),(477,116558836572190),(478,9150598493086072537208),(479,614090803521164627243407835177),(483,1085491219549905049),(492,1116976830227611732),(493,210021686665247),(494,138000991617174),(501,1126023616867565729),(503,1040453574142976132),(510,140753663393965),(512,16644243480),(513,17181663389),(514,118209782013992),(515,118208238657683),(521,17181614237),(522,84632924899798656936517640),(524,137455128551581),(525,8523251546600273862791),(536,14906410421716353663005),(538,1286291),(540,8855180337290299998354),(541,140753663393966),(550,117110606282905),(553,1002816059322052934992117514246),(557,14765695123),(561,132506789158952),(567,14161313940),(568,131955691167901),(574,109413689139349),(580,140752589643991),(582,136353669906519),(584,508963389050642505),(589,262463237855234218180017823750),(590,123709488275609),(591,1044949476249731207),(592,123709756711065),(595,3837251564191997018129),(604,62129319518239),(605,8117414167029421940869),(610,117112150016204),(639,66498779297091501581082772),(654,1819512527466668073),(656,1116979577060253721),(659,72846340961486832418758792),(660,128108608430120),(684,508963939410173993),(688,950370032562618505),(692,136349643218968),(714,4026982422),(717,1117024664621465641),(744,10330361342607443001361),(751,122060220711091),(760,123709353918612),(770,176477455179807),(774,1013428125940572281),(779,117661972742198),(796,1085491219684565180),(802,8781695141206379520040),(829,16712081633),(841,13208377720715449131055),(845,13422764104),(851,136353804877944),(860,25636462678),(908,84633957858870501090467860),(919,27716730935),(920,3449113),(922,1823994134176776196),(923,633900262407274879412805566584),(925,89464311009554755215458329),(927,136353803968598),(928,423386195674996755),(929,1261048030455603207),(935,3318031),(948,3514649),(952,3383583),(954,60479448268848),(959,118209782268051),(962,3481897),(967,1783483730447679532),(982,12214804534),(990,3547457),(998,3481929),(999,3514697),(1001,14942340130748496445506),(1031,8523301086194899755143),(1032,31133566412661804285370376),(1034,3481959),(1044,3481969),(1048,9445818456959310045329),(1050,3449209),(1051,123709354033300),(1055,14698586312),(1092,227054990057503),(1100,10920940921525658525704),(1109,24092532758),(1144,14647012049144898576388),(1145,60478978392095),(1149,216189826221916168),(1156,1085495068646285488),(1159,123709488275604),(1161,25636487227),(1180,3837107434709196111889),(1181,279245718563242001),(1187,136905372737737),(1193,1491011),(1210,175929444196369),(1212,1736825),(1228,99135754491495030840434713),(1269,222108462866476),(1273,210013029589023),(1277,3383639),(1289,1013427028241252552),(1293,1153051261744619668),(1295,3383679),(1298,1013428127551529110),(1299,10330559503190271901704),(1319,1013428127752511641),(1332,9445818456959310438560),(1360,1153054009516851357),(1370,109959283875945),(1372,3383655),(1378,176479200403518),(1395,2629929),(1407,3449161),(1414,2150190453584585897409895756611588),(1416,3449129),(1422,21475287088),(1437,175929444081695),(1443,1787965337157812228),(1444,99135643779503741924089881),(1460,123709488275652),(1479,93695551328666361425813529),(1480,3394583752915957219336),(1483,279249566853939220),(1518,8302025743298712887456),(1521,34154847844943360432480276),(1522,89464347903039054343880729),(1523,89464679944432381115809817),(1524,123709756727494),(1526,7822122132367738052740),(1527,72845455265533977341075592),(1532,136905372795105),(1535,118210789040275),(1536,9150553435095270719608),(1547,4169432582853663203376),(1548,91819959591047),(1552,9445746393866908729503),(1557,87971199107205),(1595,14942159953224739758086),(1600,66527433310256),(1602,137454390231218),(1628,138003139313814),(1631,175929444237353),(1646,136347026006057),(1650,89464348029139843910148101),(1657,13208337187766832390185),(1661,14362288214),(1672,886440029462153668466274345064),(1689,153941627314184),(1709,108312969494662),(1717,7932955736241568268447),(1718,118210788769887),(1721,855784546460033047),(1728,3837202016899514548232),(1733,2040049),(1734,968389382095954055),(1736,136353669906533),(1744,67103316034419602213765266),(1750,8043739798320541401236),(1757,1035890043413520425),(1772,130305551278212),(1776,7674638256168252850309),(1781,596749970605233053198351302801),(1783,2040033),(1785,981888633085845650),(1788,8855482117502895767718),(1812,227055460081686),(1819,21475328031),(1831,120960574963845),(1837,175925551824927),(1841,9445818456959444811977),(1843,8892344075504718176401),(1863,175926021529617),(1874,8523395679382683246727),(1891,138003609215111),(1892,1013428127148531847),(1896,13577312605488242302993),(1902,13577312605488242360361),(1909,1117020816129196073),(1915,122060489285782),(1924,1040455223410417811),(1926,206716307120201),(1932,999917328065290393),(1938,30830486416546749686530052),(1941,262472003526792244406432153644),(1961,9150485859658302169097),(1976,123709488275589),(2041,9150409306713055330424),(2044,9150287705672744869909),(2055,9150598493085333971064),(2057,77380144848943670346776751),(2066,13208377720165559361609),(2072,8523220018653901873302),(2081,4169428083101185572881),(2108,860210070494019601),(2116,1819630178432057388),(2121,614086269791109173350273114232),(2130,423386198627786759)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695527 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x5c200ec5ad13e5 0x860d681b3012e 0xb8c00d801f03f5 0x65c09984350472) (w 0x6e2d081a905ea 0x101c0d88c2b01d9 0x5e200fc23302f6 0x1b7c00440258b42)) (q (w 0x1c1c2839012804f 0xce1708723002e 0x424e867b1b21 0x240008def13c6) (w 0xebc16b80128077 0x4e4a381030b42 0xce17083470065 0x2272020c1d51021))) (q (q (w 0x1ac01d889b1b16 0xee46d0403b804e 0xe440e040458a56 0xf741488c84808f) (w 0x87429981870efe 0xd4c202835b05ee 0x85414482e08093 0xd4c1ad81dd0092)) (q (w 0x463918010809f 0x1c8c2d084030379 0x16604f82e480a3 0x27c727858d1b59) (w 0x173c75283ef04de 0x118c008405d8a56 0x30c02b80ea8023 0x12d404f823f068a)))) (q (q (q (w 0x3d4509883f05c2 0x94431c8b69121e 0x364400887230a56 0x1be6f781990402) (w 0x8d473380c901dd 0x19c7a9851f0696 0x1c62e780111bde 0x237c2e781b51b21)) (q (w 0x992039cdef00de 0x168417a8aa1077a 0x2fb42b140758e46 0x644182832305ee) (w 0x12240798217077a 0x1de4a380750e46 0x1b2c13d868d048d 0xef432a868713b2))) (q (q (w 0xd1c132824b0b5a 0x8fc03b82e10066 0x251c28c873700ea 0x1de00083750e46) (w 0x1b5417b826d05fd 0x1ee17a82a70832 0x15c061834701d5 0xb8425a809f047e)) (q (w 0x2da448780f51426 0x1c8c244852b0c72 0x126c054851c80af 0xca4219810d0e6a) (w 0x2f94679819d04ba 0x1e1440a87690e76 0x1fc3d187a70f52 0x26344578b8f04f6))))) (q (q (q (q (w 0xdd44a980af134e 0x15c372815307a2 0x1cc03d820100ee 0x1de000819907a2) (w 0x83417086a10431 0x81451285df05ee 0x398c1c8801701f6 0x146446f8c210b9e)) (q (w 0xeea040c723128e 0x2f92041c19900ae 0x8d443483390082 0x263400c827b00fe) (w 0x1b942e789ad015e 0x20404185cf036a 0xf44039807b00ee 0x4013803b0012))) (q (q (w 0x5c1d0843a8033 0xd2200bc723144a 0xc1423b803f007a 0x1c8c2448519042e) (w 0x99416a83bc807f 0x300404a803f0066 0x1cdc03a823f002e 0xd4c39189470a32)) (q (w 0x5c2e78046802f 0x364200bc94712d2 0x22009c35f0026 0x15c019c6f31b22) (w 0x5c39180090026 0xca009c0010332 0x1c8c00985cf036a 0x9c01d80190002)))) (q (q (q (w 0x5e01a89ba8027 0x8fc4ec80e50a4d 0x1d439b86310402 0x146400880810496) (w 0x463148bf90e46 0x1a7c146810f0d99 0x15f43e6843b068a 0x10440d28b910ece)) (q (w 0x9403889ad1ff2 0x1bc4ec88df00ba 0x444ce86490c5e 0x18a45fc87230332) (w 0x1c8c00b80130002 0x9c01d80090002 0x360418587748023 0x23c439a878f0a3a))) (q (q (w 0x278a009c3d702a2 0x4400080271bde 0x5e1bc83928023 0x66119813b0041) (w 0x1846ec85190051 0x1c8c09f85f11436 0x22742a580010276 0x2401380111b22)) (q (w 0xbd455080508043 0xa2c02f40258e46 0x1c8c1fe843b00b2 0xce7f9804a8053) (w 0x1ecc3b084530861 0xf5c7148741214a 0xcc46f85c502aa 0x3144b48353016e)))))) (q (q (q (q (q (w 0xc0445e8029133a 0x4fc353843b0826 0x277c2a580010e46 0x4401080271312) (w 0x9611780248043 0xf5c747860512d1 0x20c446f88770736 0x1c8c09f86a7078e)) (q (w 0x44010854b0002 0x222014c027113a 0x184807823f0172 0xbe402c811914d2) (w 0xff4209899d0a32 0x4fc35380c50876 0x6642a580010e46 0x44014802712d2))) (q (q (w 0xee0298314806b 0xa401385210021 0xbe48078118807f 0x401f80110a96) (w 0x35cc49d4041804e 0x11e1f18353094e 0x2424053841b1dd5 0x31c6f58bef1bc2)) (q (w 0xd4c28f8235068e 0x24e2025c3e3004a 0x27ac5a38c7704ba 0x7f2028c3cb0f1e) (w 0x142029c89915ce 0x19240088741214a 0x2d403440518012 0x13cc20680ab1332)))) (q (q (q (w 0x1d3c02885c31e56 0x11c1e5805313d6 0x22f402588770672 0x4fc21d80250602) (w 0x277c008854b0e46 0xfc10081991312 0x2432480350002 0x9c020899d00fe)) (q (w 0x9c24680210052 0x26000867b0022 0x584008c0c50c2d 0x2401389e28043) (w 0x1aa004c0011bde 0x3cc09440258dbe 0x86c11340278002 0x22014c0010bc2))) (q (q (w 0x1b7c45e40358ab2 0x274437280ae807f 0x3374014803512f2 0x21dc19f82d28053) (w 0x1ac44e81f5047a 0xf5c35480010dbe 0x10600a80090d1e 0x26c444981e51391)) (q (w 0x79436f89d8808f 0x402380250002 0x10400080470ad2 0x9600480270052) (w 0x178424e80c50249 0x70c03e806a804f 0x9c00a86df117a 0x42f08035025a))))) (q (q (q (q (w 0xa60048cdd07ae 0x256c24e821b12b1 0x9400085e10052 0x6c45a40298802) (w 0x444c740419362 0x4400d803e8023 0x460008041004e 0x444ad801b114d)) (q (w 0x9400084010052 0x6e062898e8023 0xcfc41787bd1cb5 0x70c0df80279da2) (w 0x4004868f0dbe 0x39c0cd82288053 0x1ed43dc81b91052 0x9c72d86970d2a))) (q (q (w 0x70c0df8009067e 0x75c01486df015e 0x400d849d002a 0x18fc32081c2804f) (w 0x2424e8015004e 0xbcc20080010036 0x70c0ae800a802b 0x424e897913b2)) (q (w 0xd43dc882903ae 0xfdc3da819b19ba 0x6c00483d70676 0x1ae417984010002) (w 0xcec1fb87b3143e 0xf5c0128011002a 0x4617e800b8012 0x400ac233024d)))) (q (q (q (w 0x223c0d58878804b 0x41a012c001004a 0xc40ff834906c6 0x6c411186db005a) (w 0x1144527813706ae 0xd4096827107de 0x7c0bd82d119ba 0x173c00485e10466)) (q (w 0x9400d84010002 0x148a012c0110002 0x2145ee81ff095e 0x168409983a90bee) (w 0x764119817b05a2 0x256c44288a70b9e 0x243548001004a 0x13fa005c0110016))) (q (q (w 0x9611985990276 0x100400080150021 0x4003801a802b 0x88c6f98348800f) (w 0x3bdc1d180310db6 0x114409b81b1149e 0x276400b82711e12 0xb4466e8035000e)) (q (w 0x24119801f02f6 0x400d85cf03a6 0x2c00880150802 0xfac60c400785e6) (w 0x11f410e8f191972 0x5cc12f82e1026e 0x40c08367010e 0x1ac0038cfb0017))))))) (q (q (q (q (q (q (w 0x37bc20080070016 0x3cc4bc40078002 0x4744bc400b8002 0x257c0058ab51326) (w 0x1c36f80090d52 0x2419d8c808017 0x2c0048cdd07a2 0x3cc6c8400b8f5a)) (q (w 0x4600589d10002 0x51438785f31d8d 0x2da404f8dd905d6 0x364448785991ee2) (w 0xfcc58e83a7064e 0x2744000897510ee 0x564b4800907a2 0x25a41e88009158a))) (q (q (w 0x2c0088014802f 0x11400e88de802b 0x25a40cc800100ba 0x543d98a1f1b22) (w 0x1c008801713b2 0x26b2005c00b13a2 0xe9c71b4011876a 0x25e200ac049009e)) (q (w 0x107c1df401780ca 0x158c286821d088a 0x1aa40e08ec9039a 0x63400085cf0012) (w 0x2cec30681dc8037 0x1c0048001002e 0x3cc34d40178016 0x1edc41a8f0d12f2)))) (q (q (q (w 0x5e0048001002e 0x874018802f0691 0xd4c764801b039a 0x13200dc0010b9e) (w 0x46c08887690f9e 0x2f9c2088be30f0e 0x9cc00d899d00fe 0xf140668d6b135a)) (q (w 0x32fc1fb88df074e 0x5466e833b1676 0xd4c1ba80070012 0x5c4c489d10016) (w 0x19c15d40158002 0x5246008a2704ce 0x22f414483a1070a 0x12405289ad05c2))) (q (q (w 0x6e1a9840500ca 0x363414c8a250719 0xd4c00486a9031e 0xaf443b401d8002) (w 0x12ec1a4823b04a6 0x337400085a10256 0x35b4009401f8012 0x1e42e881490296)) (q (w 0x7e17a801e8027 0x52400983db0ac5 0x339415e85d104ae 0xc52009c0090676) (w 0x25423b8d5b007a 0x8745f4800506a6 0x160008bff003a 0x3fe4002801310ed))))) (q (q (q (q (w 0x276400e821d003e 0x34c1a981990972 0x2c4450f898906ea 0x34445ff80f3135a) (w 0x33743d98ab913a2 0x543db87310036 0x2c00b8009000e 0x173c0f740058002)) (q (w 0x2ae4688800511be 0x1cc400d8cdd0f66 0x5c00080150f6e 0x1600480070016) (w 0x14ac1dc8f7101bd 0x4e00486a90002 0x10443a181011691 0x276400989ad0e32))) (q (q (w 0x26b2009c99d13a2 0x2c3406681a50222 0x1a3c25c891311be 0x2f9c0e888990026) (w 0x3394002899d00fe 0x20a400d8cdd0676 0x287c57f8b110e62 0x543d987b70f72)) (q (w 0x400b89d11312 0xdd406980070012 0xd405740058016 0x2003c6e512b2) (w 0x36ec4af400b9bde 0x2c00240138012 0x26c401c873e800b 0x1b7c01b4005800a)))) (q (q (q (w 0x5637580050a96 0x544e880030025 0x21dc82189d88007 0x73c1d3823d0a52) (w 0x1642e2844d0872 0x237c36d846f0ac2 0xdac4ce81eb08b6 0x3141ec84a10032)) (q (w 0x37bc4b4889d07a2 0x142a580090d52 0x42cc8539002a 0x1cbc07888768027) (w 0x67c5cb8761067e 0x254c45586930936 0x22f40ad83d113be 0x10c00486a908e2))) (q (q (w 0x25a4062899d00b2 0x400a80050a96 0x544b4815b0b2a 0x4e43224017800a) (w 0x1aa429482930892 0x5a00cc08f0012 0x16400c89d9015a 0x37bc4b480c5133a)) (q (w 0x152c00480010026 0x396a009c015000a 0x9446f88890f66 0x25a444e80c50386) (w 0x400a80050a96 0x37bc00480130676 0x3c4b440178002 0x400a80051bde)))))) (q (q (q (q (q (w 0x5c00480130676 0x3c00a8010801f 0x403680208023 0x3c00880050a96) (w 0xc32180068023 0x54004800f0022 0x12003c39b0007 0x2dc01988df0592)) (q (w 0x1c011800306a6 0x16c4d680010b32 0x127a007c005002a 0x166c02c85f72126) (w 0x276425c81dd0d52 0x8c0018009001e 0x26b40008599000e 0x46002801500b6))) (q (q (w 0x3b7443b8361105d 0x276434784e70a36 0x1c011800919ba 0xd4c01d810b0b32) (w 0x26b402c800d0006 0x400a800500b6 0x1540314013801e 0x8d443b90790716)) (q (w 0xec08580130022 0x166c25c81dd0312 0xc1a986a913b2 0x3c2cc80070046) (w 0x26b402c800d0012 0x400a800500b6 0x6dc79285568023 0x27ec588820319ca)))) (q (q (q (w 0x1a543d987b70ee2 0xf5c0aa88f31676 0x2419d80050b8a 0x94c69983488027) (w 0x1edc5888731057a 0x21dc17083f700f2 0x106c4079031078a 0x182400981dd0312)) (q (w 0x16445e80430022 0xd4c354845908e2 0x1c011800313a2 0x1402d89ad0b32) (w 0x337400080150676 0x4222008c009001e 0xcd43e987bd0d02 0x10bc2df88190196))) (q (q (w 0x277c3478491204a 0x267460b89d11312 0x44007833b19ba 0x4e00280150012) (w 0x5e002815511f5 0x1c3c3988dd90829 0xfdc36886d70f6e 0x40c41e282e11bf2)) (q (w 0x340c482990836 0x16641a980090d52 0x21da006c0030002 0x13141d381650056) (w 0x87c41b80e10692 0x27c66e8353029a 0xc00b81dd001a 0x267403f801313b2))))) (q (w 0xcec00886a9069e 0x1c011800f0012 0x16c4d680010b32 0x58015000a) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h16 h28 h32 h44 h58 h63 h64 h92 h108 h114 h123 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695527 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,(R u1 Z3 1),(R u1 Z3 1)⟩,Z724,(R u101 (R u65 Z1692 65) 101),(R Z2537 u114 114)⟩,⟨⟨Z162,Z3922,Z162,Z162⟩,Z956,(R u37 Z1873 37),Z2766⟩,⟨⟨(R u65 Z441 65),Z3999,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1129,Z2042,(R u126 Z3188 126)⟩,⟨⟨Z548,Z4090,Z548,Z548⟩,(R (R Z1366 u28 28) u59 59),Z2333,Z3509⟩⟩,⟨⟨⟨Z35,Z3823,Z35,Z35⟩,Z772,Z1753,(R Z2642 u123 123)⟩,⟨⟨Z186,Z3942,Z186,Z186⟩,Z988,(R u37 Z1910 37),Z2842⟩,⟨⟨Z480,Z4020,Z480,Z480⟩,(R u85 Z1170 85),Z2058,(R u126 Z3302 126)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4115,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u85 Z1487 85),(R u126 Z2371 126),Z3572⟩⟩,⟨⟨⟨Z87,Z3868,Z87,Z87⟩,(R Z826 u96 96),Z1797,Z2659⟩,⟨⟨Z331,Z3962,Z331,Z331⟩,(R Z1039 u92 92),(R u37 Z1960 37),Z2898⟩,⟨⟨Z504,Z4039,Z504,Z504⟩,Z1205,(R (R Z2164 u108 108) u122 122),Z3339⟩,⟨⟨(R Z643 u5 5),Z4135,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u126 Z1545 126),(R u63 Z2398 63),Z3632⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3902,(R u65 Z129 65),(R u65 Z129 65)⟩,Z908,Z1837,Z2691⟩,⟨⟨Z392,Z3981,Z392,Z392⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1998 101),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z528,Z4058,Z528,Z528⟩,Z1305,(R (R Z2220 u108 108) u123 123),Z3432⟩,⟨⟨(R Z694 u16 16),Z4157,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1591,Z2435,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R u1 Z15 1),(R u1 Z15 1)⟩,Z751,Z1712,Z2594⟩,⟨⟨Z174,Z3927,Z174,Z174⟩,Z967,(R u101 Z1891 101),(R u126 Z2794 126)⟩,⟨⟨Z455,Z4003,Z455,Z455⟩,(R u21 Z1141 21),Z2046,(R u126 (R Z3205 u122 122) 126)⟩,⟨⟨Z555,Z4097,Z555,Z555⟩,(R (R Z1391 u92 92) u123 123),Z2344,Z3515⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,(R u1 Z43 1),(R u1 Z43 1)⟩,Z776,Z1765,Z2647⟩,⟨⟨Z247,Z3947,Z247,Z247⟩,(R Z1010 u28 28),(R u101 Z1932 101),Z2859⟩,⟨⟨Z489,Z4024,Z489,Z489⟩,(R u32 Z1187 32),Z2063,Z3317⟩,⟨⟨(R Z612 u92 92),Z4119,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u32 Z1501 32),(R u126 Z2375 126),Z3578⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3882,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 (R u1 Z842 1) 21),Z1801,Z2663⟩,⟨⟨Z335,Z3967,Z335,Z335⟩,(R u21 Z1049 21),(R u37 Z1970 37),Z2908⟩,⟨⟨Z512,Z4043,Z512,Z512⟩,Z1221,(R (R Z2169 u108 108) u122 122),Z3372⟩,⟨⟨Z651,(R Z4141 u114 114),Z651,Z651⟩,(R u32 Z1556 32),Z2409,Z3652⟩⟩,⟨⟨⟨Z146,Z3907,Z146,Z146⟩,Z926,(R Z1843 u44 44),(R Z2695 u114 114)⟩,⟨⟨Z401,Z3985,Z401,Z401⟩,(R u21 Z1080 21),Z2016,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z532,Z4062,Z532,Z532⟩,Z1331,(R u37 Z2285 37),Z3437⟩,⟨Z705,(R (R Z1603 u96 96) u127 127),(R (R Z2459 u16 16) u64 64),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3784,(R u65 Z22 65),(R u65 Z22 65)⟩,Z757,Z1726,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z178,Z3931,Z178,Z178⟩,Z971,(R u101 Z1896 101),Z2812⟩,⟨⟨Z463,Z4007,Z463,Z463⟩,(R u85 Z1156 85),Z2050,(R u126 (R Z3210 u122 122) 126)⟩,⟨⟨Z559,Z4105,Z559,Z559⟩,(R u21 Z1455 21),(R u126 Z2361 126),Z3522⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,Z808,Z1774,Z2651⟩,⟨⟨Z284,Z3951,Z284,Z284⟩,(R Z1015 u28 28),(R u101 Z1936 101),(R Z2880 u64 64)⟩,⟨⟨Z496,Z4028,Z496,Z496⟩,(R u32 Z1193 32),(R u121 Z2102 121),Z3322⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R Z4125 u114 114),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,(R u32 Z1514 32),(R u63 Z2385 63),Z3613⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3886,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 (R u65 Z875 65) 85),Z1811,Z2667⟩,⟨⟨(R Z348 u69 69),Z3971,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1061 85),Z1983,(R u121 Z2939 121)⟩,⟨⟨Z517,Z4047,Z517,Z517⟩,(R Z1234 u96 96),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3390⟩,⟨⟨(R Z670 u69 69),(R Z4145 u114 114),(R Z670 u69 69),(R Z670 u69 69)⟩,(R u63 (R u32 Z1560 32) 63),Z2417,Z3660⟩⟩,⟨⟨⟨Z152,Z3911,Z152,Z152⟩,(R Z934 u114 114),Z1848,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z405,Z3991,Z405,Z405⟩,(R u85 Z1104 85),Z2023,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z539,Z4082,Z539,Z539⟩,(R Z1339 u122 122),(R u101 Z2310 101),Z3460⟩,⟨Z712,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2465,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3792,(R u65 Z27 65),(R u65 Z27 65)⟩,Z767,Z1734,Z2623⟩,⟨⟨Z182,Z3935,Z182,Z182⟩,Z982,Z1905,(R u63 Z2823 63)⟩,⟨⟨Z473,Z4011,Z473,Z473⟩,(R u85 Z1166 85),Z2054,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z565,Z4109,Z565,Z565⟩,(R u85 Z1478 85),(R u126 Z2367 126),Z3546⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3862,(R u65 Z68 65),(R u65 Z68 65)⟩,Z816,Z1787,Z2655⟩,⟨⟨(R Z298 u69 69),Z3955,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1031,(R u101 Z1941 101),Z2889⟩,⟨⟨Z500,Z4034,Z500,Z500⟩,(R u32 Z1199 32),Z2117,Z3328⟩,⟨⟨Z621,Z4129,Z621,Z621⟩,(R u126 Z1533 126),(R u63 Z2390 63),Z3617⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3898,(R u65 Z125 65),(R u65 Z125 65)⟩,Z897,Z1818,Z2681⟩,⟨⟨(R Z377 u16 16),Z3975,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u85 Z1066 85),(R u101 Z1988 101),(R u121 Z2943 121)⟩,⟨⟨Z521,Z4054,Z521,Z521⟩,(R u121 Z1274 121),Z2211,Z3417⟩,⟨⟨Z681,Z4151,Z681,Z681⟩,(R u63 Z1566 63),(R Z2431 u127 127),Z3666⟩⟩,⟨⟨⟨Z158,Z3918,Z158,Z158⟩,Z944,Z1867,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u1 Z417 1),Z3995,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1108 85),Z2029,(R u126 (R u121 Z3137 121) 126)⟩,⟨⟨Z544,Z4086,Z544,Z544⟩,(R (R Z1362 u25 25) u28 28),(R u101 Z2320 101),Z3501⟩,⟨Z717,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R Z2484 u108 108),Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z747 u16 16),(R u101 (R u65 Z1698 65) 101),(R u58 Z2558 58)⟩,⟨⟨Z163,Z3923,Z163,Z163⟩,Z957,(R u37 (R Z1888 u5 5) 37),Z2769⟩,⟨⟨(R u65 Z443 65),Z4000,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1130 21),Z2043,(R u126 Z3199 126)⟩,⟨⟨Z550,Z4092,Z550,Z550⟩,Z1384,Z2336,Z3510⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,(R u1 Z37 1),(R u1 Z37 1)⟩,Z773,Z1756,(R Z2644 u123 123)⟩,⟨⟨Z187,Z3943,Z187,Z187⟩,Z989,(R u37 Z1911 37),Z2851⟩,⟨⟨Z484,Z4021,Z484,Z484⟩,(R u85 Z1171 85),Z2060,(R u126 Z3304 126)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R Z4116 u114 114),(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,(R u85 Z1488 85),(R u126 Z2372 126),Z3574⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,(R Z827 u96 96),Z1798,Z2660⟩,⟨⟨Z332,Z3963,Z332,Z332⟩,(R Z1040 u92 92),(R u37 Z1961 37),Z2900⟩,⟨⟨Z505,Z4040,Z505,Z505⟩,Z1214,(R (R Z2166 u108 108) u122 122),Z3341⟩,⟨⟨Z645,Z4136,Z645,Z645⟩,(R u126 Z1546 126),(R u63 Z2399 63),Z3645⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3904,(R u65 Z130 65),(R u65 Z130 65)⟩,Z920,(R Z1839 u44 44),Z2692⟩,⟨⟨Z395,Z3982,Z395,Z395⟩,Z1076,(R u101 Z1999 101),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z529,Z4059,Z529,Z529⟩,(R (R Z1309 u25 25) u28 28),(R (R Z2221 u108 108) u123 123),Z3433⟩,⟨⟨Z698,Z4162,Z698,Z698⟩,Z1596,Z2437,Z3689⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3763,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z753,Z1723,Z2600⟩,⟨⟨Z175,Z3928,Z175,Z175⟩,Z968,(R u101 Z1892 101),(R Z2802 u114 114)⟩,⟨⟨Z459,Z4004,Z459,Z459⟩,(R u21 Z1142 21),Z2047,(R u126 (R Z3206 u122 122) 126)⟩,⟨⟨Z556,Z4098,Z556,Z556⟩,(R (R Z1392 u92 92) u123 123),(R Z2354 u62 62),Z3517⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,Z804,Z1770,Z2648⟩,⟨⟨Z262,Z3948,Z262,Z262⟩,(R Z1011 u28 28),(R u101 Z1933 101),Z2862⟩,⟨⟨Z491,Z4025,Z491,Z491⟩,Z1189,(R u121 Z2093 121),Z3318⟩,⟨⟨(R Z613 u108 108),Z4120,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u32 Z1503 32),Z2377,Z3579⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3883,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 (R u65 Z862 65) 85),Z1808,Z2664⟩,⟨⟨Z343,Z3968,Z343,Z343⟩,(R u21 Z1053 21),(R u37 Z1971 37),Z2909⟩,⟨⟨Z513,Z4044,Z513,Z513⟩,Z1227,Z2170,Z3378⟩,⟨⟨Z656,(R Z4142 u114 114),Z656,Z656⟩,(R u63 (R u32 Z1557 32) 63),Z2412,Z3654⟩⟩,⟨⟨⟨Z149,Z3908,Z149,Z149⟩,(R Z931 u114 114),(R Z1844 u44 44),(R Z2696 u114 114)⟩,⟨⟨Z402,Z3986,Z402,Z402⟩,(R u21 Z1081 21),Z2017,Z3052⟩,⟨⟨Z533,Z4079,Z533,Z533⟩,(R (R Z1336 u92 92) u122 122),(R u37 Z2291 37),Z3439⟩,⟨Z706,(R (R Z1604 u96 96) u127 127),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3787,(R u65 Z23 65),(R u65 Z23 65)⟩,Z760,Z1727,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z179,(R Z3932 u114 114),Z179,Z179⟩,Z972,(R u101 Z1898 101),Z2813⟩,⟨⟨Z470,Z4008,Z470,Z470⟩,(R u85 Z1157 85),Z2051,(R u63 Z3231 63)⟩,⟨⟨Z560,(R Z4106 u114 114),Z560,Z560⟩,(R u21 Z1461 21),Z2362,Z3524⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,Z810,Z1775,Z2652⟩,⟨⟨Z287,Z3952,Z287,Z287⟩,Z1019,(R u101 Z1937 101),(R Z2881 u64 64)⟩,⟨⟨Z497,Z4029,Z497,Z497⟩,Z1195,(R u121 Z2106 121),Z3323⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4126,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,Z1517,Z2387,Z3614⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3895,(R u65 Z116 65),(R u65 Z116 65)⟩,Z883,Z1813,Z2678⟩,⟨⟨(R Z349 u69 69),Z3972,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1062 85),(R u101 Z1985 101),(R u121 Z2940 121)⟩,⟨⟨Z518,Z4051,Z518,Z518⟩,(R u121 Z1265 121),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3395⟩,⟨⟨Z671,Z4148,Z671,Z671⟩,(R u32 Z1561 32),Z2421,Z3661⟩⟩,⟨⟨⟨Z155,Z3912,Z155,Z155⟩,Z936,Z1854,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z406,Z3992,Z406,Z406⟩,(R u85 Z1105 85),Z2024,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z541,Z4083,Z541,Z541⟩,(R (R Z1340 u92 92) u122 122),(R u101 Z2313 101),Z3467⟩,⟨Z713,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2471,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3816,(R u65 Z31 65),(R u65 Z31 65)⟩,Z768,Z1737,Z2624⟩,⟨⟨Z183,Z3936,Z183,Z183⟩,Z983,(R u37 Z1906 37),Z2829⟩,⟨⟨Z474,Z4012,Z474,Z474⟩,(R u85 Z1167 85),Z2055,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z567,Z4110,Z567,Z567⟩,(R u85 Z1481 85),Z2368,Z3564⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3863,(R u65 Z69 65),(R u65 Z69 65)⟩,Z818,Z1788,Z2656⟩,⟨⟨Z300,Z3957,Z300,Z300⟩,(R Z1036 u92 92),Z1957,Z2894⟩,⟨⟨Z501,Z4036,Z501,Z501⟩,(R u32 Z1200 32),Z2135,Z3333⟩,⟨⟨Z622,Z4130,Z622,Z622⟩,(R u126 Z1536 126),Z2391,Z3618⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3899,(R u65 Z126 65),(R u65 Z126 65)⟩,Z898,Z1824,Z2682⟩,⟨⟨(R Z378 u16 16),Z3976,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u85 Z1068 85),(R u101 Z1995 101),(R u121 Z2944 121)⟩,⟨⟨Z522,Z4055,Z522,Z522⟩,(R u121 Z1277 121),Z2214,Z3424⟩,⟨⟨Z688,Z4154,Z688,Z688⟩,(R u63 Z1569 63),(R Z2432 u127 127),Z3668⟩⟩,⟨⟨⟨Z159,Z3919,Z159,Z159⟩,Z945,(R Z1868 u108 108),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z434 65),Z3996,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1109 85),Z2030,(R u126 (R u121 Z3138 121) 126)⟩,⟨⟨Z545,(R Z4087 u114 114),Z545,Z545⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2325,Z3505⟩,⟨Z720,Z1659,Z2485,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3760,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z748 u16 16),(R u101 (R u65 Z1703 65) 101),Z2560⟩,⟨⟨Z172,Z3924,Z172,Z172⟩,Z959,(R u101 Z1889 101),(R Z2778 u62 62)⟩,⟨⟨(R u65 Z447 65),(R Z4001 u114 114),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1131 21),Z2044,(R u126 Z3200 126)⟩,⟨⟨Z551,Z4095,Z551,Z551⟩,(R (R Z1389 u92 92) u123 123),Z2340,Z3512⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3826,(R u1 Z38 1),(R u1 Z38 1)⟩,Z774,(R Z1761 u114 114),(R Z2645 u123 123)⟩,⟨⟨Z190,Z3944,Z190,Z190⟩,Z995,(R u37 Z1913 37),(R Z2853 u127 127)⟩,⟨⟨Z486,Z4022,Z486,Z486⟩,Z1180,Z2061,Z3307⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4117,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,Z1496,Z2373,Z3575⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3880,(R u1 Z90 1),(R u1 Z90 1)⟩,Z830,Z1799,Z2661⟩,⟨⟨Z333,Z3964,Z333,Z333⟩,(R Z1041 u92 92),(R u37 Z1962 37),Z2902⟩,⟨⟨Z506,Z4041,Z506,Z506⟩,Z1215,(R (R Z2167 u108 108) u122 122),Z3357⟩,⟨⟨Z647,Z4137,Z647,Z647⟩,Z1553,(R u63 Z2401 63),Z3649⟩⟩,⟨⟨⟨Z139,Z3905,Z139,Z139⟩,Z921,(R Z1840 u44 44),Z2693⟩,⟨⟨Z396,Z3983,Z396,Z396⟩,(R u21 Z1077 21),Z2009,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z530,Z4060,Z530,Z530⟩,Z1319,(R Z2222 u123 123),Z3434⟩,⟨Z700,(R (R Z1601 u96 96) u127 127),(R (R Z2456 u44 44) u64 64),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3764,(R u65 Z19 65),(R u65 Z19 65)⟩,Z755,Z1724,Z2613⟩,⟨⟨Z176,Z3929,Z176,Z176⟩,Z969,(R u101 Z1894 101),Z2806⟩,⟨⟨Z460,Z4005,Z460,Z460⟩,(R u21 Z1143 21),Z2048,(R u126 (R Z3207 u122 122) 126)⟩,⟨⟨Z557,Z4103,Z557,Z557⟩,(R Z1393 u123 123),Z2356,Z3519⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3831,(R u65 Z62 65),(R u65 Z62 65)⟩,Z805,Z1771,Z2649⟩,⟨⟨(R Z270 u5 5),Z3949,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1013 u28 28),(R u101 Z1934 101),Z2869⟩,⟨⟨Z492,(R Z4026 u114 114),Z492,Z492⟩,(R u32 Z1190 32),(R u121 Z2096 121),Z3319⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4121,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,(R u32 Z1511 32),Z2382,Z3591⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3884,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 (R u65 Z868 65) 85),Z1809,Z2665⟩,⟨⟨Z344,Z3969,Z344,Z344⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1972 37),Z2910⟩,⟨⟨Z515,Z4045,Z515,Z515⟩,(R Z1232 u96 96),Z2188,Z3384⟩,⟨⟨(R Z665 u69 69),(R Z4143 u114 114),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u32 Z1558 32),Z2413,Z3656⟩⟩,⟨⟨⟨Z150,Z3909,Z150,Z150⟩,(R Z932 u114 114),Z1845,(R Z2697 u114 114)⟩,⟨⟨Z403,Z3989,Z403,Z403⟩,(R u21 Z1085 21),Z2019,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z534,Z4080,Z534,Z534⟩,(R (R Z1337 u92 92) u122 122),(R (R Z2299 u41 41) u61 61),Z3446⟩,⟨Z708,(R u32 Z1608 32),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3789,(R u65 Z25 65),(R u65 Z25 65)⟩,Z762,Z1728,(R Z2619 u59 59)⟩,⟨⟨Z180,Z3933,Z180,Z180⟩,Z980,(R u101 Z1901 101),(R u63 Z2814 63)⟩,⟨⟨Z471,Z4009,Z471,Z471⟩,(R u85 Z1158 85),Z2052,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z561,Z4107,Z561,Z561⟩,(R (R Z1470 u25 25) u61 61),(R u126 Z2365 126),Z3525⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,(R u65 Z66 65),(R u65 Z66 65)⟩,Z812,Z1782,Z2653⟩,⟨⟨Z288,(R Z3953 u114 114),Z288,Z288⟩,Z1025,(R u101 Z1938 101),(R Z2884 u64 64)⟩,⟨⟨Z498,Z4030,Z498,Z498⟩,(R u32 Z1196 32),(R u121 Z2109 121),Z3325⟩,⟨⟨Z618,Z4127,Z618,Z618⟩,(R Z1525 u62 62),(R u63 Z2388 63),Z3615⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3896,(R u65 Z117 65),(R u65 Z117 65)⟩,Z894,Z1814,Z2679⟩,⟨⟨Z363,(R Z3973 u114 114),Z363,Z363⟩,(R u85 Z1064 85),(R u101 Z1986 101),(R u121 Z2941 121)⟩,⟨⟨Z519,Z4052,Z519,Z519⟩,(R u121 Z1268 121),(R (R Z2195 u44 44) u59 59),Z3399⟩,⟨⟨Z677,Z4149,Z677,Z677⟩,(R u63 (R u32 Z1562 32) 63),Z2426,Z3663⟩⟩,⟨⟨⟨Z156,Z3914,Z156,Z156⟩,Z941,(R Z1865 u108 108),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u1 Z408 1),Z3993,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1106 85),Z2025,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z542,Z4084,Z542,Z542⟩,Z1341,(R u101 Z2316 101),Z3488⟩,⟨Z714,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z2482 u108 108),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3817,(R u65 Z32 65),(R u65 Z32 65)⟩,Z769,Z1749,Z2630⟩,⟨⟨Z184,Z3937,Z184,Z184⟩,Z985,(R u37 Z1907 37),Z2838⟩,⟨⟨Z475,Z4017,Z475,Z475⟩,(R u85 Z1168 85),Z2056,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4111,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,(R u85 Z1482 85),(R u126 Z2369 126),Z3569⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,(R u65 Z70 65),(R u65 Z70 65)⟩,Z821,Z1791,Z2657⟩,⟨⟨(R Z323 u5 5),Z3958,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1037 u92 92),Z1958,Z2896⟩,⟨⟨Z502,Z4037,Z502,Z502⟩,Z1201,(R u58 Z2137 58),Z3335⟩,⟨⟨Z624,(R Z4133 u114 114),Z624,Z624⟩,Z1543,(R u63 Z2392 63),Z3619⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3900,(R u65 Z127 65),(R u65 Z127 65)⟩,Z899,Z1825,Z2683⟩,⟨⟨(R Z379 u16 16),Z3977,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u85 Z1069 85),(R u101 Z1996 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z524,Z4056,Z524,Z524⟩,(R u121 Z1280 121),(R (R Z2217 u108 108) u123 123),Z3427⟩,⟨⟨Z690,Z4155,Z690,Z690⟩,(R u63 Z1571 63),(R Z2433 u127 127),Z3670⟩⟩,⟨⟨⟨Z160,Z3920,Z160,Z160⟩,Z946,(R Z1869 u108 108),Z2753⟩,⟨⟨(R u65 Z437 65),Z3997,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1111 85),Z2031,(R u121 Z3150 121)⟩,⟨⟨Z546,(R Z4088 u114 114),Z546,Z546⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2329,Z3506⟩,⟨Z722,(R u37 (R u1 Z1666 1) 37),(R Z2486 u108 108),Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3761,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z749 u16 16),(R u101 (R u65 Z1704 65) 101),(R Z2564 u49 49)⟩,⟨⟨Z173,Z3926,Z173,Z173⟩,Z962,(R u101 Z1890 101),(R u126 Z2793 126)⟩,⟨⟨(R u65 Z450 65),(R Z4002 u114 114),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1133 21),Z2045,(R u126 Z3204 126)⟩,⟨⟨Z554,Z4096,Z554,Z554⟩,(R (R Z1390 u92 92) u123 123),Z2342,Z3514⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3828,(R u1 Z40 1),(R u1 Z40 1)⟩,Z775,(R Z1763 u114 114),(R Z2646 u123 123)⟩,⟨⟨Z191,Z3945,Z191,Z191⟩,Z996,Z1931,(R Z2856 u127 127)⟩,⟨⟨Z488,Z4023,Z488,Z488⟩,Z1182,Z2062,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z592,Z4118,Z592,Z592⟩,Z1500,(R u126 Z2374 126),Z3577⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 (R u1 Z836 1) 21),Z1800,Z2662⟩,⟨⟨Z334,Z3965,Z334,Z334⟩,(R u21 Z1044 21),(R u37 Z1969 37),Z2906⟩,⟨⟨Z507,(R Z4042 u114 114),Z507,Z507⟩,Z1218,(R Z2168 u122 122),Z3359⟩,⟨⟨Z648,Z4138,Z648,Z648⟩,(R u32 Z1554 32),Z2404,Z3651⟩⟩,⟨⟨⟨Z141,Z3906,Z141,Z141⟩,Z923,(R Z1842 u44 44),(R Z2694 u114 114)⟩,⟨⟨Z400,Z3984,Z400,Z400⟩,(R u21 Z1078 21),Z2011,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z531,Z4061,Z531,Z531⟩,Z1320,(R u37 Z2278 37),Z3436⟩,⟨Z702,(R (R Z1602 u96 96) u127 127),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R u65 Z21 65),(R u65 Z21 65)⟩,Z756,Z1725,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z177,Z3930,Z177,Z177⟩,Z970,(R u101 Z1895 101),(R u63 Z2811 63)⟩,⟨⟨Z462,Z4006,Z462,Z462⟩,(R u21 Z1144 21),Z2049,(R u126 (R Z3209 u122 122) 126)⟩,⟨⟨Z558,Z4104,Z558,Z558⟩,(R u21 Z1449 21),(R u126 Z2358 126),Z3521⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3832,(R u65 Z63 65),(R u65 Z63 65)⟩,Z807,Z1773,Z2650⟩,⟨⟨(R Z272 u5 5),Z3950,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1014 u28 28),(R u101 Z1935 101),Z2878⟩,⟨⟨Z495,Z4027,Z495,Z495⟩,(R u32 Z1191 32),(R u121 Z2100 121),Z3321⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4124,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,(R u32 Z1512 32),Z2383,Z3602⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 (R u65 Z873 65) 85),Z1810,Z2666⟩,⟨⟨Z346,Z3970,Z346,Z346⟩,(R u85 Z1060 85),(R u37 Z1973 37),Z2911⟩,⟨⟨Z516,Z4046,Z516,Z516⟩,(R Z1233 u96 96),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3388⟩,⟨⟨(R Z669 u69 69),(R Z4144 u114 114),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u32 Z1559 32),Z2415,Z3658⟩⟩,⟨⟨⟨Z151,(R Z3910 u114 114),Z151,Z151⟩,(R Z933 u114 114),Z1847,(R Z2699 u114 114)⟩,⟨⟨Z404,Z3990,Z404,Z404⟩,(R u85 Z1103 85),Z2022,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z538,Z4081,Z538,Z538⟩,(R (R Z1338 u92 92) u122 122),(R u101 Z2304 101),Z3458⟩,⟨Z709,(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2464,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3791,(R u65 Z26 65),(R u65 Z26 65)⟩,Z764,Z1732,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z181,Z3934,Z181,Z181⟩,Z981,(R u101 (R Z1904 u69 69) 101),(R u63 Z2815 63)⟩,⟨⟨Z472,Z4010,Z472,Z472⟩,(R u85 Z1159 85),Z2053,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z564,Z4108,Z564,Z564⟩,(R u85 Z1475 85),Z2366,Z3545⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,Z814,Z1785,Z2654⟩,⟨⟨(R Z297 u69 69),Z3954,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1028,(R u101 Z1940 101),(R Z2885 u64 64)⟩,⟨⟨Z499,Z4031,Z499,Z499⟩,(R u32 Z1197 32),Z2112,Z3327⟩,⟨⟨Z619,Z4128,Z619,Z619⟩,Z1532,Z2389,Z3616⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3897,(R u65 Z118 65),(R u65 Z118 65)⟩,Z896,Z1817,Z2680⟩,⟨⟨(R Z375 u16 16),Z3974,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u85 Z1065 85),(R u101 Z1987 101),(R u121 Z2942 121)⟩,⟨⟨Z520,Z4053,Z520,Z520⟩,(R u121 Z1271 121),(R (R Z2196 u41 41) u59 59),Z3412⟩,⟨⟨Z678,Z4150,Z678,Z678⟩,(R u63 (R u32 Z1563 32) 63),(R Z2429 u127 127),Z3665⟩⟩,⟨⟨⟨Z157,Z3915,Z157,Z157⟩,Z943,(R Z1866 u108 108),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u1 Z411 1),Z3994,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1107 85),Z2028,(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨Z543,Z4085,Z543,Z543⟩,Z1358,(R u101 Z2317 101),Z3500⟩,⟨Z715,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R Z2483 u108 108),Z3742⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3821,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z771,Z1751,(R Z2641 u123 123)⟩,⟨⟨Z185,Z3940,Z185,Z185⟩,Z986,(R u37 Z1908 37),Z2839⟩,⟨⟨Z478,Z4018,Z478,Z478⟩,(R u85 Z1169 85),Z2057,(R u126 Z3301 126)⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4114,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,(R u85 Z1484 85),Z2370,Z3570⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z824 u96 96),Z1796,Z2658⟩,⟨⟨(R Z326 u5 5),Z3961,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1038,(R u37 Z1959 37),Z2897⟩,⟨⟨Z503,Z4038,Z503,Z503⟩,(R u32 Z1202 32),(R (R Z2139 u41 41) u44 44),Z3337⟩,⟨⟨Z625,Z4134,Z625,Z625⟩,(R u126 Z1544 126),(R u63 Z2394 63),Z3620⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3901,(R u65 Z128 65),(R u65 Z128 65)⟩,Z901,Z1828,Z2690⟩,⟨⟨Z391,Z3978,Z391,Z391⟩,(R u85 Z1073 85),(R u101 Z1997 101),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z525,(R Z4057 u114 114),Z525,Z525⟩,Z1288,(R (R Z2219 u108 108) u123 123),Z3430⟩,⟨⟨(R Z692 u16 16),Z4156,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u63 Z1572 63),(R Z2434 u127 127),Z3677⟩⟩,⟨⟨⟨Z161,Z3921,Z161,Z161⟩,Z954,(R Z1870 u108 108),Z2765⟩,⟨⟨(R u65 Z440 65),Z3998,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1112 85),Z2034,(R u126 Z3187 126)⟩,⟨⟨Z547,Z4089,Z547,Z547⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2330,Z3508⟩,⟨Z723,(R u37 (R u1 Z1672 1) 37),(R Z2487 u108 108),Z3756⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
