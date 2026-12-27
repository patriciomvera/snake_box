import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s2720568 : Store4 := (node (node (node (node (node (lf 57349) (lf 7449468943) (lf 1712333) (lf 9445881521099734106334)) (node (lf 26940249612297) (lf 1098981675319459988) (lf 53332690051153) (lf 3326271)) (node (lf 6509830161) (lf 69823350956079) (lf 15638241449) (lf 11275624488)) (node (lf 8486285992611741450374) (lf 56630687883271) (lf 2007267) (lf 138550679928886))) (node (node (lf 1089541) (lf 35737416605713) (lf 52232641372183) (lf 3260675)) (node (lf 3556941843) (lf 1107989974220062870) (lf 57731139018789) (lf 3293515)) (node (lf 1859747) (lf 140200551866551) (lf 13429788191944845393964) (lf 15301640227)) (node (lf 97318121808009) (lf 1044949476048404616) (lf 974951) (lf 1597526))) (node (node (lf 4764803079) (lf 11879653521) (lf 14967070875) (lf 3277083)) (node (lf 1237127) (lf 9224227824150620029082) (lf 57731273252903) (lf 3195245)) (node (lf 99517145063557) (lf 35738289045536) (lf 17114718439) (lf 13087604776)) (node (lf 1433773) (lf 6241787981) (lf 8523833435) (lf 15435874388))) (node (node (lf 11342520455) (lf 1482805) (lf 6241820749) (lf 3244331)) (node (lf 6241394709) (lf 8389107765) (lf 9076870068535266164902) (lf 3309947)) (node (lf 56627600613383) (lf 680003) (lf 1071986469257216176) (lf 12080382004)) (node (lf 3984766962290204639244) (lf 7449862223) (lf 68726725247036) (lf 16912449632)))) (node (node (node (lf 155655) (lf 12819226791) (lf 6107603027) (lf 9445881518900173848766)) (node (lf 7674638247921714299016) (lf 30239992635415) (lf 436900847076114464) (lf 3227973)) (node (lf 1319057) (lf 11732696719620923932718) (lf 909419) (lf 12215148598)) (node (lf 22542605918217) (lf 15503777927) (lf 2023651) (lf 12885590080))) (node (node (lf 4630618117) (lf 106114751783081) (lf 531472590289027094) (lf 3350935)) (node (lf 5704425477) (lf 8254890043) (lf 468429893160960036) (lf 3342673)) (node (lf 29139809902597) (lf 17114325175) (lf 16980484301) (lf 876579)) (node (lf 8560081976655523119240) (lf 745551) (lf 8523800663) (lf 15436636262))) (node (node (lf 10134560903) (lf 3691421747) (lf 53332555817045) (lf 3227941)) (node (lf 12282159239) (lf 68723839311931) (lf 61029808136231) (lf 3162479)) (node (lf 125906229502117) (lf 141300197744817) (lf 17114718383) (lf 125355600674856)) (node (lf 1532079) (lf 5167947789) (lf 16980599003) (lf 17046683732))) (node (node (lf 11342585993) (lf 32988906012708) (lf 53332690034775) (lf 3178801)) (node (lf 6241624085) (lf 139100906021045) (lf 57731273498665) (lf 92368640737296)) (node (lf 88859811084653856798556166) (lf 1728707) (lf 1007735) (lf 15772057652)) (node (lf 12684992677) (lf 14027448519) (lf 9445872513899808129212) (lf 15772450916)))) (node (node (node (lf 1335429) (lf 16040583343) (lf 14698569875) (lf 17249067201)) (node (lf 3422724115) (lf 531458844581576726) (lf 1859683) (lf 3211591)) (node (lf 1335331) (lf 140200686117051) (lf 1958123) (lf 1597475)) (node (lf 57727649128485) (lf 13356277897) (lf 1859763) (lf 126456722931776))) (node (node (lf 10000343173) (lf 11879702673) (lf 6241869907) (lf 3211535)) (node (lf 12147925125) (lf 8254873627) (lf 9003074085041039229124) (lf 3342687)) (node (lf 55528357404677) (lf 35738356260913) (lf 139104127590573) (lf 16912449571)) (node (lf 385069) (lf 1679555) (lf 7986667575) (lf 1925315))) (node (node (lf 13355901063) (lf 3691405331) (lf 6241869909) (lf 3162407)) (node (lf 14698373275) (lf 35738221977645) (lf 4353927054535982366758) (lf 3309935)) (node (lf 8412490009117514285188) (lf 1153027620231151792) (lf 16040960177) (lf 138549740404776)) (node (lf 1053944579064430754) (lf 13758931085) (lf 16846119099) (lf 876630))) (node (node (lf 112161729937549) (lf 32988905898004) (lf 69825498701903) (lf 3277107)) (node (lf 855771900466610318) (lf 139100905971885) (lf 15638257893) (lf 9664380944)) (node (lf 127005338443943) (lf 55531042021381) (lf 1007699) (lf 13087719478)) (node (lf 15906349229) (lf 13893165199) (lf 69827243663423) (lf 15772467302)))) (node (node (node (lf 1597575) (lf 26941189333009) (lf 50583239802900) (lf 3187075)) (node (lf 14161207443) (lf 855784546461073558) (lf 1876069) (lf 3342663)) (node (lf 811043) (lf 12953575599) (lf 68726792429645) (lf 704547)) (node (lf 468400752277356552) (lf 15637995657) (lf 16980549813) (lf 139650862661696))) (node (node (lf 11074183301) (lf 12953460909) (lf 8255135771) (lf 3277079)) (node (lf 1252030384766599174) (lf 12685107355) (lf 9003074083391570215076) (lf 3309923)) (node (lf 88255274414894044026257412) (lf 292768064666468384) (lf 69826438291535) (lf 98967321215016)) (node (lf 483375) (lf 1794243) (lf 2056315) (lf 17047249022))) (node (node (lf 1188959098322862084) (lf 12148170899) (lf 68725987057741) (lf 3309863)) (node (lf 1812111373) (lf 68723839311917) (lf 9076870068535266394310) (lf 3187075)) (node (lf 25841275035655) (lf 1153027620096835744) (lf 17248886961) (lf 12080144436)) (node (lf 7315267629) (lf 7449747535) (lf 68727664902236) (lf 15301640288))) (node (node (lf 11745239183) (lf 1098981675319574692) (lf 12913288357382577635406) (lf 3211583)) (node (lf 999903581619536014) (lf 35738356244535) (lf 15638257833) (lf 15771762704)) (node (lf 100617059360903) (lf 15369543813) (lf 679987) (lf 125356540198966)) (node (lf 7449485359) (lf 53331750395921) (lf 572024230805094462) (lf 16913358972))))) (node (node (node (node (lf 155653) (lf 11879702695) (lf 1712273) (lf 9445881521099734106302)) (node (lf 2951623176328392572936) (lf 1499191) (lf 53332690051105) (lf 3350935)) (node (lf 6510092321) (lf 69823216705591) (lf 1908905) (lf 12080021539)) (node (lf 8486322024707295297670) (lf 12027664488512300269574) (lf 2007251) (lf 139650191573046))) (node (node (lf 1409359877) (lf 35737416572945) (lf 531476438915366982) (lf 3293443)) (node (lf 5704425491) (lf 9076653868811560468630) (lf 59930162274341) (lf 3342667)) (node (lf 1351717) (lf 17114325179) (lf 16980484325) (lf 15302156388)) (node (lf 128104984289445) (lf 647245) (lf 974935) (lf 786499))) (node (node (lf 2617434119) (lf 12953460881) (lf 14698569883) (lf 3211553)) (node (lf 1499287) (lf 1548349) (lf 61029808365639) (lf 3244397)) (node (lf 125906229469349) (lf 35738154827808) (lf 16040911055) (lf 11274977320)) (node (lf 1532077) (lf 7315529805) (lf 8523833403) (lf 876628))) (node (node (lf 11342520453) (lf 33538661834773) (lf 8389369941) (lf 3260715)) (node (lf 6241624097) (lf 8389107757) (lf 9076870067985174806694) (lf 3342715)) (node (lf 56628540203047) (lf 811075) (lf 1153052362329948336) (lf 125356405981236)) (node (lf 11879686309) (lf 6375989263) (lf 9445872513900345131228) (lf 17046683744)))) (node (node (node (lf 286727) (lf 11745419407) (lf 5704933395) (lf 9408965512754617893054)) (node (lf 7674638256168252850312) (lf 34638307581975) (lf 53332622934048) (lf 3293509)) (node (lf 1581217) (lf 11732696719070832541742) (lf 876643) (lf 12885426211)) (node (lf 57727112241189) (lf 1035941177349128326) (lf 2023603) (lf 12885606464))) (node (node (lf 2483200005) (lf 11879702697) (lf 531476438915268630) (lf 3178761)) (node (lf 5704687637) (lf 4228341811) (lf 486444291670442020) (lf 3211615)) (node (lf 55528894308389) (lf 17114325167) (lf 16980484269) (lf 1925155)) (node (lf 1044928033423917192) (lf 876623) (lf 8523800631) (lf 876611))) (node (node (lf 11208302727) (lf 3959857203) (lf 68725987057755) (lf 3260709)) (node (lf 1319061) (lf 4094124085) (lf 4353927054535982596166) (lf 3211631)) (node (lf 125905692565637) (lf 106115557105825) (lf 140203773452495) (lf 126455112319016)) (node (lf 1925295) (lf 7315628109) (lf 16980598971) (lf 786518))) (node (node (lf 1187977) (lf 32988906012692) (lf 69825498701915) (lf 3211569)) (node (lf 414364153214615564) (lf 106115557138605) (lf 7047274537) (lf 98965710602256)) (node (lf 88859811120685952352403462) (lf 1859779) (lf 974931) (lf 138550545711156)) (node (lf 11611185293) (lf 14966989007) (lf 9335178535360133824700) (lf 138553766936676)))) (node (node (node (lf 1597573) (lf 8781505959783715618958) (lf 119860928987282) (lf 17249050817)) (node (lf 3422740499) (lf 531454995955236886) (lf 6913040483) (lf 3227975)) (node (lf 303139) (lf 106115691372719) (lf 1925347) (lf 1335363)) (node (lf 468400752277372964) (lf 1712327) (lf 1728691) (lf 12885778496))) (node (node (lf 11074084997) (lf 106114751766697) (lf 8255152219) (lf 3244303)) (node (lf 1237015) (lf 4501284810151336230938) (lf 9003074085041039229092) (lf 3162467)) (node (lf 55528894275589) (lf 35738356260897) (lf 139104127393965) (lf 16912769148)) (node (lf 368675) (lf 1925325) (lf 17114783975) (lf 16912449603))) (node (node (lf 13356032135) (lf 92484965266054652776169490) (lf 53332555767885) (lf 3211559)) (node (lf 119859250946194) (lf 4362575925) (lf 4353927053985891008550) (lf 3342703)) (node (lf 8412526040113556504708) (lf 1153027620231151776) (lf 17248936113) (lf 139649252048936)) (node (lf 1417261) (lf 15906611405) (lf 2072701) (lf 1925206))) (node (node (lf 112161729912964) (lf 99517816152213) (lf 69825364451415) (lf 3309875)) (node (lf 999887088542466190) (lf 1135012671898730668) (lf 15638257893) (lf 9664462864)) (node (lf 100616656707719) (lf 11953868503918561476612) (lf 1007667) (lf 12214501430)) (node (lf 1433647) (lf 16040845519) (lf 69827243532351) (lf 138553901154406)))) (node (node (node (lf 1335443) (lf 35737416622097) (lf 46734747664404) (lf 3195139)) (node (lf 14161240211) (lf 1107989974220161190) (lf 59930162520133) (lf 3162443)) (node (lf 1351843) (lf 140200686117039) (lf 68726792429613) (lf 1335382)) (node (lf 97318121824421) (lf 1712325) (lf 16443547829) (lf 688195))) (node (node (lf 13221798021) (lf 11879686289) (lf 4501428942933745877018) (lf 3293463)) (node (lf 1252047976952643590) (lf 16845873339) (lf 9003074085041038983332) (lf 3342691)) (node (lf 99517413531813) (lf 35738289143856) (lf 69826438291503) (lf 100066832859176)) (node (lf 876591) (lf 1925339) (lf 8523849851) (lf 704596))) (node (node (lf 9731907719) (lf 12550856883) (lf 6510321741) (lf 3326247)) (node (lf 4093861909) (lf 8389140541) (lf 9076870068535266394278) (lf 3195259)) (node (lf 56628003282983) (lf 1597507) (lf 17248690353) (lf 13087703092)) (node (lf 4094009381) (lf 6375989319) (lf 68727664902204) (lf 15435874400))) (node (node (lf 11745222791) (lf 1098981675319574676) (lf 17114587355) (lf 3244351)) (node (lf 999903581216882830) (lf 69823350956091) (lf 15638257833) (lf 138548129792016)) (node (lf 127005875364007) (lf 1630279) (lf 549504032302579762) (lf 126456051843126)) (node (lf 4228243495) (lf 1513262256791076940) (lf 572024230804963390) (lf 17046683755))))) (node (node (node (node (lf 286725) (lf 12819243183) (lf 1728595) (lf 9445881521099733975230)) (node (lf 2951695233922430500872) (lf 34638307680295) (lf 53332689952801) (lf 3178821)) (node (lf 53330676293649) (lf 69823216672815) (lf 1925227) (lf 12080930868)) (node (lf 1384489) (lf 12027736546106338197510) (lf 2007219) (lf 12885450816))) (node (node (lf 2483101701) (lf 11215841098488869093392) (lf 423386199232135190) (lf 3318163)) (node (lf 46732801122323) (lf 4228358203) (lf 486445941139456068) (lf 3178833)) (node (lf 29140078370853) (lf 12819292335) (lf 15906676941) (lf 15435874339)) (node (lf 792726454291169416) (lf 745549) (lf 974903) (lf 1597536))) (node (node (lf 4764917767) (lf 7084346957107568115856) (lf 16846119067) (lf 3178789)) (node (lf 12282159239) (lf 35738222026805) (lf 61029808365607) (lf 3309933)) (node (lf 125905424130181) (lf 106115691421873) (lf 16040911023) (lf 11274993704)) (node (lf 1925293) (lf 6241755205) (lf 114248139091603012690067514) (lf 1925204))) (node (node (lf 1122437) (lf 29140480991253) (lf 14832845004) (lf 3309867)) (node (lf 4093812749) (lf 106115557187765) (lf 1908841) (lf 9663963152)) (node (lf 56628540137479) (lf 1614019) (lf 1153052362061512880) (lf 126455917625396)) (node (lf 12685025453) (lf 7449731087) (lf 9445872513900345131196) (lf 126459138850916)))) (node (node (node (lf 9518817198302440767492) (lf 16040452263) (lf 6107619411) (lf 17249067261)) (node (lf 7674638256168252833928) (lf 279253416822489110) (lf 53332622835744) (lf 3342661)) (node (lf 12953329809) (lf 106115691405495) (lf 1007723) (lf 12886237248)) (node (lf 26940786663433) (lf 14027382981) (lf 2056419) (lf 12885688384))) (node (node (lf 4630683653) (lf 106114751783057) (lf 1794139) (lf 3211529)) (node (lf 46732801122309) (lf 4228341787) (lf 486445941139210276) (lf 3277151)) (node (lf 55528088969221) (lf 9371810785588751548590) (lf 15906480301) (lf 1335403)) (node (lf 1044931881915957384) (lf 876635) (lf 7986798679) (lf 1925187))) (node (node (lf 11208351879) (lf 3557187603) (lf 6510321755) (lf 3309861)) (node (lf 87970997764232) (lf 68723570860085) (lf 4353927054535982596134) (lf 3244399)) (node (lf 125906229436549) (lf 141300197728433) (lf 140203773452463) (lf 11275165736)) (node (lf 1532067) (lf 14832771277) (lf 17114816731) (lf 15301640278))) (node (node (lf 1384585) (lf 29140413874196) (lf 53332690001999) (lf 3309873)) (node (lf 14966595735) (lf 139101174472885) (lf 7047258153) (lf 13087408144)) (node (lf 100617059377319) (lf 1613893) (lf 974899) (lf 139650057355316)) (node (lf 15906218149) (lf 16040730831) (lf 9445872510601273245884) (lf 139653278580836)))) (node (node (node (lf 1204359) (lf 1450033) (lf 51132995510293) (lf 141304291885248)) (node (lf 10134659219) (lf 531458844581478422) (lf 106993846205060452603936802) (lf 3260743)) (node (lf 319523) (lf 12953575607) (lf 2056427) (lf 688163)) (node (lf 468396903785332744) (lf 1908935) (lf 9224480056518695862450) (lf 15772155968))) (node (node (lf 11074117765) (lf 11879686313) (lf 6376087635) (lf 3211543)) (node (lf 47832446984211) (lf 12819341499) (lf 8707908163813707907236) (lf 3195235)) (node (lf 88253503491431971867082756) (lf 35738356162593) (lf 9298226494919463764140) (lf 17046683683)) (node (lf 483373) (lf 1695939) (lf 17114783927) (lf 16913031292))) (node (node (lf 7305658333200028598407) (lf 12282405043) (lf 68725987057749) (lf 3227943)) (node (lf 2214813717) (lf 68723839311925) (lf 131407277777063) (lf 3252619)) (node (lf 1368103) (lf 9445602264933595480224) (lf 17248919761) (lf 100067638165556)) (node (lf 3288703013) (lf 5436465223) (lf 68727732019293) (lf 16912449622))) (node (node (lf 1216014783430647814) (lf 103915996881045) (lf 69825364418639) (lf 3326259)) (node (lf 999903581619568790) (lf 1135011022429913260) (lf 128108608659625) (lf 125353990062096)) (node (lf 127005875314855) (lf 11953940561512599404548) (lf 811091) (lf 12214517814)) (node (lf 3288719399) (lf 1712209) (lf 69826438225983) (lf 139653412798566)))) (node (node (node (lf 1597587) (lf 35737416605737) (lf 50583239688212) (lf 3227907)) (node (lf 7748434236364146507923) (lf 1107989974220161174) (lf 55531981545509) (lf 3195211)) (node (lf 1368227) (lf 17114341567) (lf 68726792233005) (lf 786467)) (node (lf 97318121824393) (lf 14027366537) (lf 2023543) (lf 1597524))) (node (node (lf 7231862348606289805445) (lf 106114751733905) (lf 14967087323) (lf 3326231)) (node (lf 1237139) (lf 12819325083) (lf 1892455) (lf 3342697)) (node (lf 95119098552453) (lf 35738289143840) (lf 13503516619794991923246) (lf 105564391079976)) (node (lf 876603) (lf 1053962173398220994) (lf 8389615707) (lf 786516))) (node (node (lf 11342520455) (lf 12282388627) (lf 8389402717) (lf 3162411)) (node (lf 6241345557) (lf 4094074925) (lf 8781695141208057757862) (lf 3219847)) (node (lf 30239321546759) (lf 565315) (lf 1153052362330144976) (lf 12080283700)) (node (lf 7315234853) (lf 7449731143) (lf 68727664771132) (lf 876640))) (node (node (lf 927837190414786694) (lf 1098977826827436180) (lf 17114587343) (lf 3277119)) (node (lf 1318945) (lf 35738356211759) (lf 1908965) (lf 139647641436176)) (node (lf 127005875298439) (lf 56630687948871) (lf 2023669) (lf 12214689846)) (node (lf 7449468967) (lf 1513254010252525584) (lf 572024230268092478) (lf 17047576702))))) (node (node (node (node (lf 548869) (lf 16040468655) (lf 5839167571) (lf 9445881521099197104318)) (node (lf 2951695242168969052172) (lf 34638307680279) (lf 53332622934096) (lf 3195205)) (node (lf 1297089473536073744) (lf 11732417495893935570990) (lf 893035) (lf 12214255651)) (node (lf 26940786663461) (lf 15503843527) (lf 2056439) (lf 13087801408))) (node (node (lf 4630585349) (lf 11215908654132681342992) (lf 531476438915366934) (lf 3326211)) (node (lf 3556941829) (lf 4094124083) (lf 486445941139456036) (lf 3293521)) (node (lf 55528357437477) (lf 140200551833775) (lf 15906676909) (lf 15436374118)) (node (lf 1044931881915957412) (lf 876621) (lf 8523800679) (lf 15302418532))) (node (node (lf 4765048839) (lf 1466419) (lf 1810525) (lf 3195173)) (node (lf 12282159251) (lf 4362575931) (lf 56631493189671) (lf 3342701)) (node (lf 99517413499013) (lf 106115691323553) (lf 17114718415) (lf 11275075624)) (node (lf 1433763) (lf 7315497029) (lf 17114833147) (lf 16912449620))) (node (node (lf 11342520453) (lf 33538661720085) (lf 1826911) (lf 3326251)) (node (lf 6241296397) (lf 139101174472891) (lf 7047274597) (lf 10939924496)) (node (lf 88858040197222780681601030) (lf 1630403) (lf 1153051262549885104) (lf 12080472116)) (node (lf 15906250925) (lf 4058707078566841466894) (lf 9445872513900345000124) (lf 15301697636)))) (node (node (node (lf 1106053) (lf 12819226767) (lf 5839151123) (lf 141304359002305)) (node (lf 1543675923) (lf 531458844581576742) (lf 53332488618016) (lf 3162439)) (node (lf 12953329809) (lf 12953575611) (lf 1941739) (lf 548899)) (node (lf 57727649128487) (lf 1630405) (lf 2056371) (lf 125357211287616))) (node (node (lf 4630814725) (lf 12953460911) (lf 6376104027) (lf 3326217)) (node (lf 12147925139) (lf 8254906427) (lf 130307497435301) (lf 3318163)) (node (lf 55528894341157) (lf 1581121) (lf 139104127590605) (lf 1925283)) (node (lf 1044931881915941000) (lf 12175328519692063703106) (lf 7986798647) (lf 1597547))) (node (node (lf 11208417415) (lf 3959873587) (lf 68725718605909) (lf 3326245)) (node (lf 1270064576834265106) (lf 8389107771) (lf 4353900032388126785574) (lf 3285391)) (node (lf 6641602578041397330052) (lf 869299194305052832) (lf 16040960209) (lf 15771959336)) (node (lf 1925307) (lf 15906513101) (lf 17114816699) (lf 15435874390))) (node (node (lf 95117487743109) (lf 270245118056103956) (lf 69825498701911) (lf 3227955)) (node (lf 12819030159) (lf 139101174472877) (lf 1621353597059760168) (lf 9664364560)) (node (lf 96218610196615) (lf 55531042086981) (lf 1007715) (lf 105565330604086)) (node (lf 12684992653) (lf 14966972615) (lf 2089087) (lf 15435915366)))) (node (node (node (lf 1335431) (lf 35737416622121) (lf 50583239802948) (lf 3162371)) (node (lf 14161191059) (lf 4353710854812276670486) (lf 15504023779) (lf 3293511)) (node (lf 417827) (lf 140200686117047) (lf 1941613) (lf 1335380)) (node (lf 468400752277372936) (lf 1630345) (lf 16980549861) (lf 138551351017536))) (node (node (lf 13221601413) (lf 106114751766673) (lf 8255168603) (lf 3227927)) (node (lf 47832446984199) (lf 12685107379) (lf 9003056068993060733092) (lf 3228003)) (node (lf 88255274378863047984037892) (lf 35738221944865) (lf 1957999) (lf 17046986878)) (node (lf 385059) (lf 1925327) (lf 16577781943) (lf 17046683715))) (node (node (lf 1122313) (lf 12550840499) (lf 6510321749) (lf 3260711)) (node (lf 4093911067) (lf 4362575917) (lf 135805189808295) (lf 3162491)) (node (lf 30239724216359) (lf 1153027620231053472) (lf 17248919729) (lf 105565196386356)) (node (lf 4094042157) (lf 6376005711) (lf 68726792364093) (lf 17046683734))) (node (node (lf 9731956871) (lf 846776247694688404) (lf 12913288357932669026382) (lf 3162431)) (node (lf 999903581619568782) (lf 1564735) (lf 1908967) (lf 126453501706256)) (node (lf 127004935774343) (lf 15369609413) (lf 811059) (lf 12214599734)) (node (lf 4228259887) (lf 53331750412305) (lf 572024230805094494) (lf 16912449643)))) (node (node (node (lf 873787397950718084) (lf 26941055115281) (lf 52232641470487) (lf 3252619)) (node (lf 1220629) (lf 1107986125593821334) (lf 59930430971973) (lf 3244363)) (node (lf 1466531) (lf 12819325111) (lf 13429720636300764741676) (lf 1335392)) (node (lf 128104984289447) (lf 1908873) (lf 1040503) (lf 704579))) (node (node (lf 1543577607) (lf 12953460905) (lf 16846135515) (lf 3244315)) (node (lf 12282159251) (lf 16845889723) (lf 61029942616135) (lf 3178861)) (node (lf 125905692598437) (lf 292768064666468384) (lf 13503584176538449985582) (lf 11274838056)) (node (lf 10994736881380318609442) (lf 5436448837) (lf 8389615675) (lf 15301640276))) (node (node (lf 1122439) (lf 12550824083) (lf 68725718556749) (lf 3195179)) (node (lf 4093911061) (lf 68723570810925) (lf 9076843046387410583718) (lf 3277179)) (node (lf 56628540153895) (lf 581699) (lf 1153052362330144944) (lf 12080300084)) (node (lf 7315365933) (lf 5302181903) (lf 563017030879117372) (lf 1925216))) (node (node (lf 1187857) (lf 9002857884217955877012) (lf 139652943790286) (lf 3309887)) (node (lf 4362346513) (lf 69823350956087) (lf 15638241449) (lf 11274616867)) (node (lf 6715398561535624495238) (lf 56630151012359) (lf 2056437) (lf 15772074038)) (node (lf 7449600047) (lf 1712335) (lf 572022031244836926) (lf 139654889193596))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x108a2e2c50d0b89 0xa82400c37d08da 0xa0214cc2990b16 0xa7213bc2770b0a) (w 0x16ec2fd42a184aa 0x201620384269007 0x201e2ec8571082d 0xc46188831b03a1)) (q (w 0x20262b585710bf5 0x1092405c4fb0741 0x17a2212c42b0ad6 0x12ea215c5ed0afe) (w 0xa3a25ac4b50b02 0x4dc0df830502ae 0x186430f86450cc2 0x16ac00686170c3a))) (q (q (w 0x162c2c884da8977 0x17a62b982908ad7 0x17b62b68579084d 0x1062406c2490521) (w 0x16ec2ee480f880e 0x2f4060801e9023 0x97412d80d29027 0x195e3678656902b)) (q (w 0x205e3b585230ec5 0x20663e385230f7d 0xc3e187831903a1 0x179a40dc4930995) (w 0x1a7240ec5c70c1e 0xebc318881f8dba 0x1e003800100ea 0x2072410c5c70bcd)))) (q (q (q (w 0x742411c2ed0b32 0xca414c48258656 0x16d4194829c904f 0x20ae29184b09053) (w 0xac621c82b1019d 0x9b221cc5bb0bed 0x15c42fb482d8492 0x1232418c423105f)) (q (w 0x115c20e483388de 0x20de2e385e4906b 0x4ec0a187e903a1 0xbfc2fd48398236) (w 0x20f627387d89077 0x2e241fc59f0bf1 0x162c13d48418c6a 0x211631a80ba9087))) (q (q (w 0x10aa423c23303a1 0x189431d48498a46 0x18ee2cf85fa8c4b 0xebc33286af0d41) (w 0x15240e8484b837e 0x20c2427c511109b 0xd421f2c3df07ca 0x15242af4831847e)) (q (w 0x166417685e690a3 0x42c18e835690a7 0x6fc314866690ab 0x215e2da829c8ccf) (w 0x106a42cc1730531 0xc441a8485b880e 0x12a242ec2ed0276 0x172c0e8485f8aee))))) (q (q (q (q (w 0x18de36a863690c3 0x2e431ec6290c79 0x21960f181d090c7 0xa62433c2ff0681) (w 0xc840e8486982da 0x21b624984a890d7 0x21be08d811d0355 0x17ea438c5170855)) (q (w 0x42c06648738b82 0x21de281886e90eb 0xa7a43cc2350359 0x19940df487b8b6a) (w 0x13ec0bb81ac8ccb 0x21fe11a81ae90fb 0x2206119813b035d 0x204a441c23f06ad))) (q (q (w 0x204a442c71b0f42 0x157a409c79d0e2e 0x221e28181af03da 0x2226281823f0359) (w 0x222e22e82e10bb9 0xa3a21fc43f0b29 0x11fa446c5ab05fe 0x17442ca44418882)) (q (w 0x223e17082688ba3 0x22461d7881f0d95 0x48c0c948938a7a 0x225e2e38600912b) (w 0x198444cc6d50c39 0xbc40e8489b801a 0x226434f489d85d2 0x177244cc3af001a)))) (q (q (q (w 0x924134489f85b6 0x228e36a869e9143 0x22962d4846f0845 0x12c2453c105091d) (w 0xb0c13d452f8a5e 0x22ae124828e9153 0x18a431348ad8b56 0x105c2ba84a48c4f)) (q (w 0xc7c0f481d08c53 0x954150827d04f6 0x22c612d8594915f 0x742459c12b0325) (w 0x16a421148b584b6 0x16ec2ec48b7880e 0x22b617f88ac9173 0x115c45dc0ab0831))) (q (q (w 0x22fe2d88422917b 0x22fa460c2c306a9 0x14b41de48bf880e 0xd9c2b2855f07d2) (w 0x14b62e781d087d3 0x123a461c2d50685 0x187400648c587ea 0x80c1a8461d8c3e)) (q (w 0x15e420c461f8412 0xf3c29a48c784da 0x177229ac55f0aca 0xb542ee48c98586) (w 0x233633386d29197 0xa72467c3c70bb1 0x234608e817b116a 0x9e2469c09f0839)))))) (q (q (q (q (q (w 0x5c40e848d584aa 0x226e44d81be91af 0xb5446cc57304d5 0x19840df48cb9196) (w 0x236e2bb828e8cc3 0x237620c85710bb1 0x74234fc69f075d 0x15c42ee48df85ca)) (q (w 0x9ea471c41711c3 0x14c425948e583d2 0x23a62b985fa91cf 0x185e30c86170019) (w 0x106230cc315069d 0x115c24548eb88ae 0x23be18b860291db 0x14b245bc46f116d))) (q (q (w 0x11ec305452d8a2a 0x171c30148f18b9a 0xa542b6828c91e7 0x14f417d88cc851b) (w 0xa562fb85fb03fe 0x182a466c2490525 0x15cc2ee48f58652 0x182a47cc26b11ef)) (q (w 0x115c40748fb8646 0x33247fc0ab11fb 0x16ac41d49018166 0x240e055826a9077) (w 0x11e41d7881f0d55 0x207e2e788fa88f3 0x10a247dc20b00f9 0x88c1a149058166)))) (q (q (q (w 0xa5e2d88296920f 0x237a484c5710845 0x26420948df85d6 0x9b42bb84a69217) (w 0x243e231880e921b 0xf3c2af49118156 0x242c2ca43cf8aca 0x14541dd85130f62)) (q (w 0xd4c11688de9217 0x14c4188491386ae 0x171c17685e506a6 0x163c0f182788a63) (w 0x22a48ac1e70bca 0x118c20c491780f2 0x246e2a681d09233 0x247617687f911bd))) (q (q (w 0x133248fc09f04f5 0x1b7434349218926 0x16ec23185dc8d0f 0x95c0a882789247) (w 0x14c14f49258386 0x14ec425405180a2 0x15d426749278a72 0x24ae24b84da9253)) (q (w 0xc3a496c22f06ad 0x24be1a983590472 0x47410180c50301 0x138a498c29b053a) (w 0xa6a499c53706f6 0x135618b860309aa 0xc3c49ac20306ad 0xc3a49bc2eb11be))))) (q (q (q (q (w 0x24e61a98359046e 0x8b403cc0790425 0xbac46f8937061e 0x2cc14e42139272) (w 0x179c2c7827a926f 0x105c20d8447013e 0xc4c11c81d09277 0x24f61a98359061a)) (q (w 0x10a249fc17b0535 0x167c40149299252 0x16d418b829a9283 0xc401982769287) (w 0x251629185e48063 0x21924a3c5e50ff1 0xa0412b8865840a 0x2012140c35904f6))) (q (q (w 0xd3448b49498b46 0x16042c88278922f 0x16042c8827c9297 0x189e313800c929b) (w 0x237a4a7c5b309b5 0x5f414f4951845e 0xd5c18988de92a7 0x1dc045495586b2)) (q (w 0x21ae193886a92af 0x25662cd814d04f9 0xa7a4adc5370c05 0x257612a82a10412) (w 0x257e2c385cb03a2 0xa824b0c5b7127d 0xb0c49149638b6e 0x259e223880e92cb)))) (q (q (q (w 0x248a472c8e504f9 0x21ac150496985b6 0x25b624984ce92d7 0x25aa457c95d115d) (w 0x16d4150496b8b6a 0x14b4301496f862e 0xbbc17381d092e3 0x25d6055891892e7)) (q (w 0x7060e081c905e9 0xa620e4c58f0c05 0x15242964977862a 0x1a224bcc6090c0a) (w 0x1a261ba83af1146 0x228e12a80c31051 0x150440f882512f1 0x254449e48258b66))) (q (q (w 0x8e41ac495192aa 0x163425c495585d6 0xc8c302497b8bc6 0x17924bec52d03a2) (w 0x9ec140858f0a1e 0x1822140c2ed06a6 0x542303c6070b0e 0x23ea01ac03503d6)) (q (w 0x46c01a4609809a 0xe2e1b3838a806b 0x5fa1b4c3690825 0x4740c1417f823a) (w 0x60608e81808307 0x53a0a8c11b02a1 0x46c0a9414f8236 0x104e08d886482a7))))))) (q (q (q (q (q (q (w 0x147a290c5070a41 0x4540b3451f8a0e 0x5ae08a816a82cf 0x94a0b4c11502d1) (w 0xd741ba4253822e 0xe0e1af838286eb 0x4d21c2c35f0709 0x142429f41358226)) (q (w 0xdce1ae83728a7f 0x125229ec5090a79 0x44c09b44958a16 0x4e60898138826f) (w 0x239a432c06110f9 0x16b4400487d8b2e 0x239e2cb897a9003 0x221a47dc2f11229))) (q (q (w 0x16dc4684887846a 0xfa60e283e891a3 0x24e20e6c1cd1249 0x11d41f24915821a) (w 0x13562da84d487cb 0x84a492c509124d 0x46c42e4213821a 0x14c62cb853090bb)) (q (w 0x12ea493c5991275 0x188c00644bb8226 0x186e30d800c8c47 0x6fa006c6210019) (w 0x197c0df46218cba 0x6fe33181be8cbb 0x94a32fc66f04a5 0x19cc12946638ce2)))) (q (q (q (w 0x94e33a82528cdf 0xeba338c69b075d 0x1a841d746738d3a 0xebe35183ae8ceb) (w 0x125234dc6b70929 0x1ad424a469d8d76 0x1a8e35c84948d43 0x171224ac6b30929)) (q (w 0x1b8c2e246b38dbe 0x1ade36d85c48d6b 0x171235cc6e10b89 0x1b6433b45c58dae) (w 0x194636c86508cef 0x1b22347c6d90d1d 0x1b6431046bb8db2 0x19c636c86708c43))) (q (q (w 0x171224ac6d90929 0x1b7432345c58db2 0x1b0636e86c08c8f 0x197230dc6dd0c35) (w 0x1b74339465d8dba 0x1a8636e86a08ce7 0x192235bc6dd0d6d 0x1b5432a46498daa)) (q (w 0x1a4e36a86928cab 0x1a6a32fc6d50cbd 0x1b3c325469b8daa 0x1a5636786948c97) (w 0x6fa006c6cf0019 0x1abc34541bf8d9e 0x1a5e35786968d17 0x188a353c6af0d4d))))) (q (q (q (q (w 0x1abc33a46238d5e 0x1a0634186808ceb 0x196a327c6830c9d 0x1a0c317465b8d06) (w 0x94e34182528c5f 0x7a341c7b1003d 0xd9400f43b5876a 0x1abe388801e86cb)) (q (w 0x7a364c7af003d 0xd9c00f435b86b6 0xdae1b5801e86cf 0x7a1d8c3b1003d) (w 0x1d0400f43b98772 0x1b563d3801e8d9f 0x7a36bc79d003d 0x1ed400f46d98f0e))) (q (q (w 0x1b763dc801e8db7 0x7a36fc7a1003d 0x1ea400f46e18ee2 0x1c463d2801e8dc7) (w 0x7a3a0c75b003d 0x741de401f8dda 0x4e00983bc803b 0x1a0a00cc0190779)) (q (w 0x44435743bd8e5e 0x1abe39686c88d07 0xdaa1adc71306b5 0x46434e436b8242) (w 0x1a8e08c86a28d3b 0x1a8224ac1190929 0x46434d46a18232 0x1b2638086ce8d37)))) (q (q (q (w 0x1b5a367c7230da9 0x1c3436c46d58e2e 0x1b6639986da8daf 0x1b7a36dc7370db9) (w 0x1c2437046dd8e36 0x1b8639386e28dbf 0x1d02371c71f0e21 0x1b9c00f46ed8e0a)) (q (w 0x1b9e2cc88fa803f 0xf92384c8d10531 0x183c29843e58b52 0x1c46095890c8a63) (w 0x12e62f085170971 0x1c4e095885f04d1 0x9f4472803302a1 0x1cbe16983428067))) (q (q (w 0x1d060ba85b709bd 0x21940d581e302a5 0x9aa0a9c17709f6 0x21ac42b475b8492) (w 0x1e1e055841a8ee3 0x141c0ec83c71095 0x157a3cec4a70952 0x1e9627c87a18a82)) (q (w 0x104a3d3c14104f9 0x6b40d5829b0642 0x16d42a084f90ad6 0x2fc376432182ea) (w 0x149c0b8852c8f53 0x15043d2860309b6 0x1ebe27f84970b66 0x9a23d8c17509b5)))))) (q (q (q (q (q (w 0xc4c1ab47b58256 0x217e01c82788f73 0x7440e6c1cd04ae 0xd641a986e7040a) (w 0x102444c46e78502 0x48c25448998816 0x105c04f857504ee 0x79c43048d1883a)) (q (w 0x1812430c42b0bce 0x166437348fb8b8e 0x7b40a846e785da 0x163c13c827b0072) (w 0x9ea0f6c42b0bce 0x7420e6c257039a 0xd3a116c237045a 0x11ac439423785ee))) (q (q (w 0x24362e0843a90e7 0x64a49cc15f1241 0x123a49dc1150226 0xf1c20e497b88ae) (w 0x2606128829092ff 0x105a4c1c49b0af5 0x11ac24549858892 0x64a4c4c449130f)) (q (w 0xc743c1498b82d6 0x11344c3498d862a 0x263e0f18150930f 0xd0a039c3d100e5) (w 0xf4c2f343d185ae 0x6400e86d69323 0x15cc14749938026 0x265e0ae8292932b)))) (q (q (q (w 0xd5202dc05b12ad 0x129c3904957863a 0x123a4ccc1130232 0x176c3fb499b88aa) (w 0xd5a4cec5070a1a 0x6fc33e499f862a 0x17624d0c2a50612 0x93c2bd49a38a1a)) (q (w 0x269e2df85dc934b 0x7e42fc49a9859e 0xd7420b49ab83ee 0x14242fc49ad86c2) (w 0x1afc29049af8a1a 0x7644d8c5070ce2 0x7d44ca89aa9367 0x18444ab499583ee))) (q (q (w 0x89c310866892af 0xff433886a48cd3 0x26d6181828e8d4b 0x26d24dbc1d90a41) (w 0x189c34649b5849e 0xdce1ae802d06e6 0x1e24dcc25504f5 0x183444b4079864a)) (q (w 0xca447d49bb8a82 0x1444106889c937b 0xbac4bc49bf823a 0x2706308831706a2) (w 0xa324e1c577099d 0x15ea4e2c1f703ea 0x7dc14749c7854e 0x268e28389a29393))))) (q (q (q (q (w 0x6524e5c4930af5 0x17824e6c1150226 0xdbc31449cf83ae 0xb244d349d18a32) (w 0x275602284ce93a7 0x275e0fc81f51241 0x129a4ecc2ed04fd 0xdbc44c49db8926)) (q (w 0x27764d68419083a 0x277e1ed83e10995 0x27862cc82ed1371 0xa3a4eac04313a9) (w 0xabc18449e385ee 0x279e2a0856493cb 0x23524f4c4930949 0x12b24f5c59905da))) (q (q (w 0x1b1a256c3c50796 0x26de28389b70cce 0x27b628685090bed 0x27be17d85c30c75) (w 0x1fdc3c988230ff5 0x1834309879893e3 0x1e5c30887fe93e7 0xf2c25249f393e6)) (q (w 0x27de2a0860693eb 0x27e62d0849313a9 0x25b24fdc4030741 0xb1c19e496d8b42) (w 0x12341ec85f693fb 0xec1b249ff88e2 0x280e01581949403 0x4c00e80190d9d)))) (q (q (q (w 0x281e1e383ae940b 0x182a4e7c1d9139d 0x16844904a098a82 0xbb4399891c9417) (w 0x280608d8a00923b 0x18a24c9c7951325 0x1292314c3bf0786 0x17e2506c5070a16)) (q (w 0x14ac41b4a0f8b86 0x2082508c59905e2 0x201a410c5990c1a 0x147a509c3bf0786) (w 0x28560ef86750d8a 0x122a50bc6d30a79 0x16f42ee4a1988aa 0x13dc2a084da9437))) (q (q (w 0x85c10e8664943b 0x28861808340943f 0x288e2a2817b09b5 0x2842512c5a51271) (w 0x8e44bc4a278c1a 0x18442da83171382 0x4c00c86dc9453 0xd42515c7d3003a)) (q (w 0x169c29e4a2d862a 0xc2a517c5fb0bfa 0x21ac3024a318cfa 0x28462e3860d1422) (w 0x1b2c17d85c3145d 0x10ea517c6731096 0x102420b40db81b6 0x17fc2b485fc9467)))))))) (q (q (q (q (q (q (q (w 0x184418889788ad3 0x8bc18889708bfb 0x133a2ffc6110472 0x124c274893907ba) (w 0xf3a49cc15f0b5e 0x17fc4b8c4f70a82 0x179251ac6110a82 0x127c2ec4a378b96)) (q (w 0x15142704a39882e 0x227429585e49477 0x645004a3d83a2 0x290622e848a947f) (w 0x290e238846b0ce9 0x17e24c2c4091309 0x14dc2b44a458b56 0x244c10888de948f))) (q (q (w 0x84e08689150426 0x114c489c3f9091d 0x8e411781d0922b 0x145430087fc9493) (w 0x47c08d82789497 0x292e2888a4a949b 0x1e02527ca4906a1 0x8340bf4a5188aa)) (q (w 0x9ea529c4df09b2 0x57c0c9485f90be 0x295e2a4860294ab 0x29662a4832b0c05) (w 0x293a49fc325127d 0x45c1494a4f839a 0x26b43cd4a5b822a 0x8d411581d094bb)))) (q (q (q (w 0x123252fc561103e 0x150452f49df93be 0xdd434586c494bf 0x77c0168a618a3e) (w 0xdbc4034a638832 0x58c14748078a32 0x299e2d782fd14cb 0x132a534c1650525)) (q (w 0x277c535c3d907aa 0x297e27c8a5e93bf 0x136209ac1dd0269 0x1332536c54109ee) (w 0x16e42b7860b0a6e 0x176a537c5a10bba 0xbb413d4a7185aa 0x3431c80b894e7))) (q (q (w 0x29de08188ec94eb 0xa0253cc2ff0679 0x259c2f542818b32 0x29ee29185e292cf) (w 0xb9c4b98a490f71 0x16dc4a947b9927a 0x16cc2a085fe927b 0x254e15c80d28bff)) (q (w 0x23ca53ec5250acd 0x184c3dc4a7f8c1e 0x255418883528f73 0x28e62dd8a389503) (w 0xe82541c94d096d 0x1a141ba4a8587ea 0x27c4074a878c2e 0x82c2db81809513))))) (q (q (q (q (w 0x2a361ee83849517 0x2042547c5c30bf5 0x5242594a918586 0x11544084a938a4e) (w 0x2a5e22e8a90952b 0x200a54cc4970965 0x16b440248038b52 0x15340e489429537)) (q (w 0xf941f341c982f6 0x434116834e87cb 0x8b606980fa821b 0xd0a1f3c2030301) (w 0x20fa54ec2d9139e 0x10d420c483f8b76 0x45c1474435885e 0x118c20b4a9f822a))) (q (q (w 0x9242d282909543 0x2a96124857a9547 0x29da553c1030915 0x15243034aa988de) (w 0xd741b0841a9557 0x2ac42d4aad8156 0x2ac6170875a955f 0x29763cd845714b9)) (q (w 0x1e8a559c2d304d5 0x16cc5044a5d94ba 0x241648280f89413 0x152c55ac38709b1) (w 0x50c13b454b8b66 0x16cc2a08600956f 0x2aee081833c9573 0x10a255ec2a91349)))) (q (q (q (w 0x297a55fc36106be 0x66c26d4a5f8b66 0x2b0e0558ab29583 0x8fc42a4ac58492) (w 0x11f43034ac78c22 0x16e42bd45478a8e 0x2b2e2e38a589593 0x2b3608480690199)) (q (w 0x12ca567c5bb1075 0x11bc5674ad18a46 0x17a62d285e8959f 0x34e2e5844501a5) (w 0xd02222c30f069d 0x165c53d4ad381fe 0x2b560a1827c94f7 0xd0a56bc5cb1491))) (q (q (w 0x148c51b4ad981fe 0x2b6e24b84b6946f 0xcea4a2c5971289 0xfb43034add85fe) (w 0x27c55843eb87d6 0x92417f82909563 0x2b8616a826895bf 0xfb62b383ed0abd)) (q (w 0x12d2565c60d1595 0x40c4334ae38246 0x2b9622a841690cf 0xa7a481c2491205) (w 0xb4c2f04ae784ba 0x2bae0ba81aa95d3 0x2afa576c2d30675 0x18342f14abf8b46)))))) (q (q (q (q (q (w 0x2bbe2cb85c70a46 0x133a578c5b511e9 0xc5c14c4af382aa 0x2bde0ba829e95eb) (w 0x9f257cc4470bd5 0x2bf612a8afb8b36 0x166c0a180af04f9 0x2c06157833a95ff)) (q (w 0x2bf2581c2af0679 0x19c0d54b058286 0x17b4149406789f6 0x4c00e86d4960f) (w 0x1b52584c7c50032 0x226a585c0af0162 0x299c14982f9011e 0x95c13c4b0d851e))) (q (q (w 0xdf445b4b0f8286 0x8a611488469623 0x211e0b8822b0359 0x10a2589c5b70535) (w 0x16cc26c4b15880e 0xf2c21783ae962f 0x22c62db88b09633 0x2c6e2a085b309c1)) (q (w 0x2c7618183051095 0x6aa01dc03b029d 0x227413a81af0406 0x133c0fe8166963f) (w 0x125c3a04b218996 0x29405686269647 0x2c9e22a88e2964b 0x7c4594c2b503a1)))) (q (q (q (w 0x2c62595c5e70bc6 0x9ac2ed802b0c4e 0xa62596c2690bba 0x16ec4454b2f8186) (w 0x2cc616f85dc9117 0x29d2599c06b0199 0x9c4124824d005e 0x2c8a53ac41504d6)) (q (w 0x265c09b4b2389ea 0x19843118649016e 0x7742f04b358cca 0x10a259bc2df04d2) (w 0x2ce605b8293008e 0x1a0a59dc3d50709 0x19d435c4b3d84b2 0x1bfc5828720967f))) (q (q (w 0x1a0a5a0c4eb09ce 0x25625a1c27b012a 0x101c38c4b458162 0x167c08c85bb0af6) (w 0x29025a3c715022e 0x1aec3154b498206 0x88c1ee80590a7e 0x24ec0ca84cd099e)) (q (w 0x45427b87250b42 0x464089800b000a 0x1aee5a384e5036e 0x1aee35d85030dfd) (w 0x1c725a1c85f1685 0x254423380fd0916 0x80c23189c10c22 0x16d4395811111be))))) (q (q (q (q (w 0x1c2c12a89430e2a 0x25465a387350d76 0x250c30f84d50301 0x25445a1857f0c22) (w 0x25bc12a8943009e 0x2d1c39a86bb0e16 0x237c308835092a3 0x250c4a8816d033e)) (q (w 0x1cd435d870b062e 0x9543958111168e 0x1484360862c8d77 0x266425483c700b2) (w 0x65411184fd0e42 0x2c00281151276 0x1aec0d981190226 0x6ce27285030dfe))) (q (q (w 0x27c22b880f0e31 0x1cc40d9870b13c2 0x6ce38e87150d76 0x1a0a316c5b7127d) (w 0x104a35dc0c5017e 0xa640d681ab063e 0x2c4341817300ba 0x1b060d9872b015e)) (q (w 0x3f41fa88330e39 0xdec03680cd0742 0x45425484cf06da 0x16740d981190226) (w 0x2d0438c85b50e6a 0x2c1439085b70e4a 0x2c43d346c18d82 0x9542be86c10d76)))) (q (q (q (w 0x6bc0f28b288d83 0x4440a0806304ee 0x1b40d747a78e56 0xad417981e51067) (w 0x9f413b859911be 0x25740d9872b0222 0x1b0412a80c30542 0x22bc2c1809c85e7)) (q (w 0xbcc09d81d1057a 0x1cac08887a70d06 0x5cc150895d0366 0x1b0412a80c3053e) (w 0x2bc0588682813b 0xa7c0b9809d057b 0x27612a86c10186 0xa62179c3150e15))) (q (q (w 0x1c522c1c16d064a 0x1b064f087311246 0x9ec16185b50e6a 0x1b923d3c2550afa) (w 0x854111853700f2 0x1e9c385893b099a 0x27437f8119022a 0x16dc3928b410b3a)) (q (w 0xe84257803480f3 0x1b9420180890ac2 0x133c111805706f6 0x44c08a893b032a) (w 0x1c2a01ac6ff0232 0x2740d980350d82 0x82c1018b410586 0x9f413d859d041a))))))) (q (q (q (q (q (q (w 0x16d439a82550afa 0xd603c85b70e4a 0xd601a80c312b9 0x18b203cc17b1255) (w 0xdec02a408984aa 0x83c0ca84cf00ae 0x2c435d86830532 0x4640898115015e)) (q (w 0x1c9427585a1006a 0x22604e86ff0112 0xd404481790579 0x22634986cc806b) (w 0x1c620bcc5bb0e69 0x101c38a420b8b46 0x1cd42dd820f8af6 0x12be08c81170a82))) (q (q (w 0x46408b85b9041d 0x23d439a420f8416 0x15ec21185bb08ce 0xdec1078595080a) (w 0x46408b84af09b2 0x1c9424b820b0b6e 0x1c842cd871909d6 0x6cc04e86ff09da)) (q (w 0x2be420b420b84aa 0x1c542e58407041f 0x12c40a4836d03a2 0x1cc444e85230966) (w 0x1cac08887190416 0x125c0d9859b006a 0x13ac39284ed0e42 0x1a92105c09d0dfe)))) (q (q (q (w 0x10742478409077e 0x1c7422b81030832 0xf7418a870b0446 0x1c942d084cf099a) (w 0x27c15e817d0e2a 0x24ec394870f0232 0x27437f820b022a 0x10161508255053e)) (q (w 0xb6c13d85990e61 0x43c385833d0586 0x88c17944af81fa 0x101406684af0dca) (w 0x24ec12a82a105ee 0x44c08a819500ae 0xbce04e86ff0416 0x243c1a886130e61))) (q (q (w 0x26e404f8715062a 0xd4395811111be 0x27437f893b042a 0xbcc10587190afa) (w 0x18542918720806b 0x15942b0851713b6 0x1c2c11186e50806 0x1c942668537006a)) (q (w 0xbcc2ce85b50b6e 0x24ec10a81b30232 0x1bfc1058113022a 0x109a01ac0c3013a) (w 0x454446409d905e 0x223439a41b3822e 0x252c0368b1e8417 0x44429184b3129a))))) (q (q (q (q (w 0x1c840a185990e56 0x82e105870a85e7 0xd4a202c14910f9 0x16cc47944af8216) (w 0x18bc02c46838a82 0x24ec29f82230da6 0x1334267837d032a 0x2c002811509d6)) (q (w 0x160db81190226 0x100c24681050dc9 0x148c4cc400b87ea 0x140c005855d0a2e) (w 0x133426785370842 0xbca005c119022a 0x1bfc00584e509ce 0xa4c38e8719000a))) (q (q (w 0x45401a87070b4a 0x8fc527400b822e 0x4441768351128a 0x1c2a179c5990e56) (w 0x171c17b82f30016 0x1c1c2d28a9f0e6a 0xbdc54f400b806a 0x2c39286830d77)) (q (w 0xd438385a50e6a 0xbcc56b83508017 0x1aec176872b0222 0xbce01a87070b4a) (w 0x2c17981b30e15 0x69a005c0350e0e 0x183410542f38276 0x1c1c08b81150c26)))) (q (q (q (w 0x15ea005c00b006a 0x46408b820b880e 0x16ec23785f68d77 0x1b3622a880e8d83) (w 0x182a3d3c09f0e2a 0x45c233841f1592 0xd438385a50232 0x2c5208730883f)) (q (w 0x15042698724905f 0x20bc210841f0a6e 0x45c08a82930232 0x2a7c17b81b30e6a) (w 0x40c01a87070b4a 0x16cc0028724883f 0x16940d98735083e 0x23b2002c0350e0e))) (q (q (w 0x139c26787150842 0x1b940a181050e42 0x2cc08c8acd04fa 0x15f408a81170526) (w 0x107c2d987250b16 0x1437f81b30e6a 0x1e9c01a87070b4a 0x1c52002c00b0e62)) (q (w 0x1cc40d9c09f121e 0x16cc302441f8016 0x16002871c89a7 0x1c62372c4eb0999) (w 0xc459e4005800a 0x5dc0b888df04f2 0x1cac08881a7035e 0x28ea38ec0050e16)))))) (q (q (q (q (q (w 0x6cc066473582e2 0x2cc4e6810b00ae 0xd438385a514b6 0x14385800b0e62) (w 0x1bfc27687190dfe 0x211a0d9c4970e42 0xc3c1a788df00da 0x4ec39581110216)) (q (w 0x14385823f0e3a 0x6ce0d9858109f2 0x42c03682bd0199 0x45443282930166) (w 0xd438385a5022e 0xaf6002870b047e 0x294c35d85b302f1 0x3341cb805f0e2a))) (q (q (w 0xa4c059810b083e 0x2c3988117022a 0x1c2c01a87070b4a 0x13dc0d98719000a) (w 0x150429a4179857a 0x42c22241b38c22 0x166c1728b0e857b 0x50c2808832888b)) (q (w 0x1438584450452 0x21d2088c72b0222 0x2cc002870b083e 0x296c4e680570e32) (w 0x13ac01a87070b4a 0x5e439281110dfe 0x237c188892c800b 0x14fa088ca8112aa)))) (q (q (q (w 0x6dc2dd85bd1122 0x266428c87290e1e 0x13341ee800b0e62 0x1c1c2d28119099e) (w 0x1439084e7006a 0x1608a81790e4a 0x1c6400286bb0e29 0x1601a87070b4a)) (q (w 0x9b2005c3171105 0xd608981170156 0x21c2089c2d304d1 0xd438141158586) (w 0x30c0664005800a 0x45e03680cc806b 0x1c5208cc54912e5 0x11bc2454005800a))) (q (q (w 0xf542b888a482f3 0x16dc03c41b793fe 0x107e273896c80f3 0x122a29ac5a51155) (w 0x27c41646bb81be 0x1c0e055882c8dff 0x1a6a351c3630d45 0xd8c34e469b86c6)) (q (w 0x12561b184948d3b 0x1a0a1b1c3630d41 0x139c50546838c1a 0x1c1e27389f88d43) (w 0x211a385c597146d 0x141c58c470f89f2 0x1c662cd8b0e8e2b 0x276a38ec4f90e69))))) (q (q (q (q (w 0x117c403472189ce 0x1ca6307885c8e4b 0x28420a9c00f02a5 0x16cc51a472b8b6a) (w 0x1cd62d589948e63 0x4420f6c59903d9 0x16dc0e441118c22 0x1e9e2d18b148393)) (q (w 0x28f2403c5b11671 0x16c4583482f8b32 0x2762d4809c9067 0x137626e858909c1) (w 0x2892270c25915fd 0x16a4360484789d2 0x54e03081528d83 0x2742398c3b30e61))) (q (q (w 0xf04314485d88be 0x72619381c88c53 0x1f92193c45f1425 0x1bda438c4eb09da) (w 0x20b237ac6f509ce 0x114c1d748918256 0x4ac25448af8892 0x7451f492b8926)) (q (w 0x24ae273892a9277 0xa9404789d51135 0x64c136826903ee 0x16bc12488ab0526) (w 0x9a244dc00502be 0x92444d819303ae 0x8c136489b82be 0x65452e82491136)))) (q (q (q (w 0x4ac249815f09d2 0x24fe099826c9137 0xa4a4a8c005150d 0x1a9c362495582be) (w 0x25762da89bc8d8b 0x25b615282a7051d 0x7e40fb88db0999 0x171c30784d291b7)) (q (w 0x26563f48a0489a7 0x266629582f10855 0x1dac3c088a30ffd 0x1740b981aa937b) (w 0x273627687529383 0x274633986ab08ed 0x25441d7844f082d 0xa4a4fcc0050c4e))) (q (q (w 0x105a4ffc0b504a2 0x4e2502c45f119e 0x191409c4a0b83aa 0x284e080848e9423) (w 0x28962d185a50ee9 0x1b8a51ac54d0c15 0x2f43714a37817e 0x144448d4a3b8182)) (q (w 0x4c00e801e9237 0x2ea51ec6f90032 0x2ee148828f0086 0x28fe2e084730bed) (w 0xe122f4c5e90bf1 0x11d44254a418d32 0x122a527c00508e6 0xa521e0c48d0782))))))))) (q (q (q (q (q (q (q (q (w 0x144924295800a 0x1e76002879c924b 0x3230bc0050c2d 0x1430d400d800a) (w 0x226600288988c37 0x1872313c0050c4d 0x14311461d800a 0x199600286648c47)) (q (w 0x1982333c0050ccd 0x143104661800a 0x1976002865c8c43 0x27720dfc005037d) (w 0x1451749dd800a 0x212e002884a945f 0x19a250fc005143d 0x141b94669800a))) (q (q (w 0x26de00289b686e7 0x2c324d0c0051341 0x1458e4a5b800a 0x29d60028a749503) (w 0x2c92543c0051659 0x1459a4a9f800a 0x15b62b688e8800b 0x23a602e81730359)) (q (w 0x2b26311865902d1 0x212a56bc6230cc9 0xf0457cc6a50442 0x2a7c1d74aff891a) (w 0x2c3630b862a960f 0x2c3e09b86230c99 0x2cfa58ac4750ad1 0x27762bd89dd0866)))) (q (q (q (w 0x1b8a58cc46f0ad1 0x1f7c00e80130032 0x14a4200855c963b 0x2c9631383ae963f) (w 0xcf41a182f9143d 0x2cb629185669653 0x179421585c908c9 0x2ce6095826c966b)) (q (w 0x212a08cc11914fd 0x17842df85bd0a32 0x16843fa4b3d8bba 0x47446b4b3f8b3e) (w 0x9ac0158b0e91af 0x186c4204b0f84d2 0x28c60df8a309083 0x1a7a5a0c12f04d1))) (q (q (w 0x21ca5a1c46d08d2 0x7e429e4b478b52 0x1dc40b688b49697 0x2ac47c48b58532) (w 0x16dc57b4b4d88c6 0x2d3e0ba84e295ef 0x1d3a5a8c80f0fa5 0x2d562768b53847e)) (q (w 0x17925abc31d0ff9 0x2d6628785150b2e 0x1fe25adc4550831 0x143c22384550856) (w 0x2d7e237880296bb 0x2d8617b831d0ffa 0xe4c258857d09b1 0x2d543f4855d0736))))) (q (q (q (q (w 0x144c287851109ca 0x4ac25a87e88727 0x5541c781930246 0x143c28884db09b2) (w 0x2d843ef438f8a26 0x15f42f2839b8ff2 0x143c28a87d3071e 0xa5a1c7c74f09ee)) (q (w 0x1dfc06682490166 0x27c0aa8175033a 0x15f43e28b5109b6 0x145421585e5088e) (w 0x144c27d87d30a1e 0xc543bf42978a22 0x1f4c14b839a96a3 0xd1c17b8215071e))) (q (q (w 0xa5e1a48393068a 0x3321c7c5b70f61 0x22ac05981890dfe 0xe4e02b82490522) (w 0x2b021cdc4f109b5 0x1bfe28985110346 0x144426d805309b1 0x14427147b18a26)) (q (w 0x2b06289851102fa 0x166404f89190ff1 0x15e4091827904ee 0x67c3a7828f0326) (w 0x13943b4821502aa 0x138a5b1c77f0b4a 0x2b045b18b65872a 0xbdc28985110f62)))) (q (q (q (w 0x25c1de4ac18f8a 0x145442f827b0b2a 0x27c4874b638a26 0x2da613b87d316cf) (w 0x14445b2cb6509b5 0x66c5b44b6b8a26 0x72c1418b6b02fe 0x2d8c2cc87f90f8a)) (q (w 0xa5c3b483451582 0x27c48c4ac196a2 0x1a7c349838496a3 0x1f4c5b387f896c7) (w 0x2b042be85e504f6 0xd141a4850f0a2a 0x2b063e282970ed2 0x2da60e286ff02a1))) (q (q (w 0x12645b48b6704ed 0x15ec502869f0d36 0x1eb4282840708e6 0x17e41f0800f097a) (w 0x28ac4a085bb0b4a 0xbdc1dd83b70766 0x91c3e28b570efe 0x1fe414b876904aa)) (q (w 0x14541a285850bca 0x2b042c5850f0692 0x1bfc0bf8b6496d3 0x2da41de80b104ee) (w 0x2b042c5825904aa 0x72c28882970ed2 0x292a14bc3450a26 0x2c744a4846708de)))))) (q (q (q (q (q (w 0x1bfe1dd83b70766 0x217e2be858b10bd 0x28ac42f86ff0f89 0xc405880cd0166) (w 0x292e1dd83b70766 0x143c28a85990bc9 0x2d9e5b387c49583 0x15ec2fc84c5051d)) (q (w 0x16b417b8b570b76 0x1dfc13d8247080e 0xa5c3f88b671372 0xd2456087f90fa6) (w 0x57c14744c5868a 0x131626287c496d3 0x54437f81a11201 0x166c3e28b6704ee))) (q (q (w 0x7143e984c50afa 0x2b043fc83471496 0x65a1a3c349068a 0x9245b444c582be) (w 0x22ea525c5a10dff 0xe045834b69880e 0xdbc5ab88b7168e 0x2d6420b8801132a)) (q (w 0x14145b0880f0ff2 0x2d7420382f70f5a 0xeec1d983b7163a 0x2d5e05b8b24960f) (w 0xecc5158b070f89 0xd141a483bb076e 0xd1c3b482970fe2 0xd162758b52852f)))) (q (q (q (w 0xedc58e810112f5 0xfd43e283bb0766 0x28f428785110aba 0xecc1dd83b70486) (w 0x29543bf434789fa 0x107404f89b912f7 0x48c01d87c508aa 0x1fe425884b306da)) (q (w 0x184c2ac834d163a 0x143c0e28215068e 0xeec1db874f0a26 0x12c21a3c3450766) (w 0x11bc5154a3d89fa 0xfd458e8455090e 0xecc28884fd0aba 0x295628783bb076e))) (q (q (w 0x57c583c29b0efd 0x29543fe4b5382aa 0x295628885150c06 0x99c25a836d0839) (w 0x20445a981930246 0x156458e87fd08aa 0x1f143fc8a550c22 0x16142cd85970ed2)) (q (w 0x8541a283470afa 0x143c1dd83b70766 0xd163f4874f052e 0x9e413e8b671239) (w 0x64c091812b0ed2 0x57c1a3c1cb042a 0x162c2da87d30efe 0x1d3c27486030afa))))) (q (q (q (q (w 0xd1428a8511052e 0xeec5154a558c22 0x2a125a9c3b3076e 0x93c1054a8586f6) (w 0x187433087c50b86 0x2484267853b0702 0x64c096812713fe 0x124c3d6850502be)) (q (w 0x1fe2105c5a709d2 0x9544f5827d16ce 0x247449187c496b3 0x2d640a8885f0586) (w 0x1dfc12a89310afa 0x72c0e282150416 0xd1424c84bd052e 0x2d4c52a87fd0e9e))) (q (q (w 0x64c0aa8b2e82a3 0x4ac2748297042a 0x5443b4874f068a 0x5443b4812b12f6) (w 0x1d3c1a284e9042a 0x205414e4151847e 0xd162d986028417 0x20562c5857d04f9)) (q (w 0x2b0242fc6271481 0x25ee3fc81cb123a 0x136c3f4857d0965 0x6640aa81230256) (w 0x144c2878511032e 0x12cc01d84b09483 0x144c28781c50077 0xa2c237842494ab)))) (q (q (q (w 0xedc1d98393163a 0x168c11f874f0776 0x26541a3837b0fa6 0x1dfc3fe810b14aa) (w 0x13742be85b70b66 0x1f4c13084db0ad6 0xedc1dd85131482 0x8fc3a785110766)) (q (w 0xd1e10a81510fe2 0xef40bf80bf0539 0x15f42c283790f62 0x4ac3f484b3096a) (w 0xd1c0aa81930246 0xa5c28781cb042a 0x5443f8823f0e9e 0x24dc3d343478a26))) (q (q (w 0x13643d8837b02fe 0x29542be858509b6 0xd1c5aa87e90f8a 0xa5c0e5823f0fa6) (w 0x144c0a887f104c2 0x2943e243478a22 0x54427b87f08727 0x17cc2bd4347868e)) (q (w 0x265605a8426926f 0xa82520c5b314fd 0xa5c53fc5b70186 0xd1c3b481510fe2) (w 0xdec45f87c49583 0x182c58b8b5388ce 0x144c28885150b66 0x119c4824b558efe))))))) (q (q (q (q (q (q (w 0x18243e288bf080e 0x1ec41bd817f047a 0x42c0e584db09b2 0x14441db85130b4a) (w 0x5443f88ac10efe 0x1341164905852e 0x254a116c015009e 0x205413c80f7015e)) (q (w 0x5fc11e819b0c12 0xedc0e781cb045a 0xd1c3b482970776 0x162c2be810b1582) (w 0x8f645b87c481ef 0x3dc26e837b163a 0x14441d983b70776 0x1fc45608b550ffa))) (q (q (w 0x11fc482829702a2 0x144426d85b30fa6 0x1fc428983bb076e 0x24143e940f782a2) (w 0x5443f880f709ae 0xd143fe40f7872a 0xb0c491891c872b 0x111c2f587f889af)) (q (w 0x9ec04f8419121e 0x1ff43e9840709ae 0x14542be858b0b66 0x17aa40ac50f0396) (w 0x14543fc859908ca 0xece28783bb0766 0x1da41d98b670fa5 0x135c1ca43b3868e)))) (q (q (q (w 0x72c28a83b3069a 0x14441a38769052e 0xa5e3e281510fe2 0xa5c066834b04ed) (w 0x13943a781930246 0x67c0bf804f0096 0x205427184d902aa 0x14441a38ac10ed2)) (q (w 0x1fc410a85130396 0x3de3e280f702a2 0x1ff41bd823d0fa5 0x23d211ec7df02a3) (w 0xa5e288851508ce 0x108c1a3c4070f89 0x8f414b87d30b46 0x144426d87b102fe))) (q (q (w 0x8f61bd81cb0a26 0x1f7c11e85b302a1 0x5fc23f822c82a3 0x137458b85b7065a) (w 0xedc0e7851109b2 0x3dc0e585130776 0xb6c3fc415182a2 0x54627b8150845b)) (q (w 0x187422884610d3d 0x3dc0818794847b 0x1fa441c84b2865b 0x144c28781cf0396) (w 0x144c288838e8697 0xe560818340871f 0x1ff41c788670efd 0x1e543ef821509ee))))) (q (q (q (q (w 0xa3a1d9c15101ee 0xbdc1ca44d78ada 0xecc2d9860b0f63 0x85428885150fbe) (w 0x2bb21d9c0f70f2a 0x205607b8795042a 0xbfc3fe85b30c15 0x20e6288851505ee)) (q (w 0x135a433c4f902a1 0x2d3a47ac7fd05fe 0x241628985110b6e 0x219e288886709b9) (w 0x136458b859d11e9 0x1dfc4338155033e 0x1e542898511120a 0xecc233815101ee))) (q (q (w 0xecc5a987d28b3b 0x167427b838f0efe 0xb445a0415182a2 0x90407f86f8871f) (w 0x1e5410a82ff0682 0x90437c43b381ee 0x1e5410a8ad28b3b 0x2cba2cec59d01ee)) (q (w 0x1dfc2ce886785ee 0x259c3fc43b38766 0x9ec04f82db0f8a 0x1676161850f0a2a) (w 0xe8247ac0f70f2a 0x48c254836d0ab6 0x119c03686070356 0x1444214842706f6)))) (q (q (q (w 0x1fc424984e70b42 0xd2c17b834702a2 0x15f41d987fd0fa6 0x106422b87de868f) (w 0x2cc03680cd013e 0x3f43e28407068e 0x162c10a88f50686 0x15f407b87950fa6)) (q (w 0x16762ce833a868f 0x1f4c2c58215068e 0xd1e07b87950afa 0x1acc23b84831679) (w 0x109c2bd837d086e 0x59430e840f0852 0x124c2d087ad0526 0x197435581bf0cc2))) (q (q (w 0xa2c52d46b38a0a 0x4bc09986b3016e 0xd0c134826b05f2 0x8543d685050676) (w 0x1fc41248a670b42 0x4be07b879502a2 0x1ace07b879505a6 0x1fa425981230225)) (q (w 0xd1c3b482490d66 0x1ff42da87d30efe 0x144c287857d0766 0x2c1a089c0f70f2a) (w 0x48c13482470492 0x1f145a687f8868f 0xbdc1a384b30b2e 0x144c28782d30676)))))) (q (q (q (q (q (w 0x3dc3ca8113042a 0x3dc1698794868f 0x1be41fa88a68767 0x143c28882410aba) (w 0x1dfa482c0f70f2a 0x1e5417f8953965e 0x254a4b3c2f701ee 0xbdc4b383b3025e)) (q (w 0xd1c3f487d3102a 0xd1e0818342825f 0x1f7c07b8795042a 0x254e12a829a902b) (w 0xd2e3f4859b0695 0x107c4b3c4210519 0x1e542cc822c94b7 0xa7a116c76901ee))) (q (q (w 0x6aa485c2551216 0x12343ef4ac18246 0xccc3fe860b08ce 0x144428a82f705fe) (w 0x33413981aa95a7 0xd0414880fd0166 0x91c07b8795042a 0x1684485877f11ea)) (q (w 0x205411681510fe2 0x44c09787690fa6 0xdec206842284e7 0x182c1d0867508ce) (w 0x19943fe83f514d6 0xbdc17c82ff15a6 0xdb41e381df04e6 0x145456084a9094e)))) (q (q (q (w 0x124c3d685050a22 0x1dfc47a824714ce 0x139c40a822d1216 0x5443f885a10696) (w 0x1e54089812f0ed2 0xef2089c7d301ee 0x964089803100c2 0x205411682c311ea)) (q (w 0x18609787690fa6 0x44e0ed81df094d 0x169c0af89c31119 0x8b63138698825f) (w 0x9ce3ef8aa90f89 0x20563e980f70f2a 0x662422c61b1089 0x2c3402c48f58252))) (q (q (w 0xe0405b89289217 0x1f4c4ff890b1253 0x1fc42d0807f0f5a 0x2d2203fc02502a2) (w 0xca430589c388ce 0x65c03f877f0b6a 0x1fe410a85150326 0x143c201855d0c1a)) (q (w 0x1fc43a784eb0a22 0x20543fe87df02a2 0x72c0e28061048a 0x2cba560c0f70f2a) (w 0x2b040af877f0652 0x1ff43a781510fe2 0x64a030c061102a 0x1dfc0af84c500fe))))) (q (q (q (q (w 0x91410a85b500ff 0x5443f881cb038a 0x1fa40ac0f7030a 0x91440a86030652) (w 0x144428a81c5030a 0x1fc407b82150396 0x1fe03084e502a2 0x3dc3ca82150f61)) (q (w 0x1ec61618346848b 0x1dfc359876904f2 0x15f42c585b50fa6 0x14043f482450c06) (w 0x17bc10a85110a2a 0x18403f874f0346 0x1842ac80f70f2a 0x16f422785d880ff))) (q (q (w 0x1fe03f87de8347 0x145416182d5128d 0x8542ce42458a1e 0x15f43e980f70f2a) (w 0x30c14c829f05ee 0x85417b8aec8b3b 0x3dc3ca859d0ed2 0x2102359c0c30546)) (q (w 0xbdc14c4815814a 0x1acc2be82450676 0x1da410a85590186 0x3dc3ca80610b3a) (w 0x1ace28180608b3b 0x169c097896709ad 0x1fa2097c15f05fe 0x4bc3a7494789fa)))) (q (q (q (w 0x13942ce877f0d66 0x1e540a887f100c2 0x1f4c03f87fd01ee 0x9a409589468b3b) (w 0x9543b482450d67 0x1d3c2ac812f0efe 0x5443f8806109ca 0x1fc3fe80f70f2a)) (q (w 0x16742c282470fa6 0x602030c0610a06 0x12ca03fc04b033a 0x144c287819f0336) (w 0x199c369419d80c2 0x66c25a42458a7e 0xdfc344459d833e 0x15bc2de8951099e))) (q (q (w 0x178401680a5078e 0xb5447c8b270bba 0x1840aa87ad0a0a 0x12640a887f10b42) (w 0x1f1422a80f70f2a 0x2254259437f8fbe 0x143c1a5859b0e9e 0x1840aa82150a26)) (q (w 0x67452a45138932 0x1da41bf87f90b2e 0x2c9a1bfc4fd0a26 0x165c1b687f905aa) (w 0xd2c0ce859d0ed2 0x13f41bf84eb0e9e 0x1fc4030850f0932 0x1e543ef87c502a2)))))))) (q (q (q (q (q (q (q (w 0x2d74482419d81ee 0xd2e3ef87c50ab6 0xd1a1bfc7ad1361 0x1e543ef82150766) (w 0xd2c1d043b381ee 0xdec0e5807f06da 0x1fc40ce87e9083e 0x1840cf815502a2)) (q (w 0x1fc42d87d280ff 0x1da413b809f0f8a 0x1ec4030819b0766 0x3dc3ca87df042a) (w 0x14fc2fa848a80ff 0xa9433386d3115e 0xcb41a1834103fe 0x1fc3a78193024e))) (q (q (w 0x1f1410a87ad0a0a 0x107c2d0892107ba 0x3dc3ca87df09ce 0x5443f8819d0fd2) (w 0x176a030c06102aa 0x48c138407f8b76 0x546237848681ef 0x144428a85b511dd)) (q (w 0x67644587f88337 0x12920cfc1550d41 0x9a209ac4a9026a 0x188435f432d8496) (w 0x49c10e81988697 0x4b41b884a88767 0x5841c0841e825b 0x144e30d866a8953)))) (q (q (q (w 0x1676330815d0c39 0x1ec62de842f0bb1 0x66a44ac2c30855 0xca4301419b8c1e) (w 0x1ff42da85110a2a 0x1ff42da829691df 0x1974329429788de 0xbd617a834e920b)) (q (w 0x1992482c90502d1 0x3e217dc30105f6 0x1c1c3d346098c12 0x259e2038a04928f) (w 0xcf252ac5b70545 0xf741d74ac181c2 0xe641c884b495a7 0xe6616d85e08723))) (q (q (w 0x100c24681050df1 0x1ff2576c7df07ea 0x40c1e0427384e6 0x250454b8236960f) (w 0x25ea586c7df00c2 0x42c58687f90c26 0x1ff423782730f2a 0x2bb42b042738fbe)) (q (w 0x934016890a92f7 0xcd413482710332 0x1f7c3d681050666 0xd0c10e89b6961b) (w 0x27bc1808b0d05a6 0x4ac39083c70952 0x1fc427e87e91256 0x11bc576856109ee))))) (q (q (q (q (w 0x1f7c287851100c2 0x9a4168837e936f 0x20242b68b471002 0x24ac39083c7136e) (w 0x13f43f887e90256 0x1444576856109ee 0x1f7c23780610a1e 0x200608187de86ff)) (q (w 0x1da43fe85d306fd 0x1fe21bfc74f04e6 0x1ff4237837f1692 0x140c4bd437f8fbe) (w 0x25ee030850f0a22 0x1ff41bf87df08de 0x6042db820a86ff 0x3e407a8299009a))) (q (q (w 0xeec0e583150186 0xe4c00241818216 0x9a4015812b024a 0x168c3d685050eb6) (w 0x57c4ff420b8492 0x82a1c9c7f1000a 0x6724dbc3050606 0x26dc16183550c26)) (q (w 0x1f7c3fe806105ee 0x1e5408582730ed2 0x13dc26e419d86fe 0x55445287f106f6) (w 0x67445588090dfe 0x168c28881810efe 0x11bc1dd83b708fe 0x9cc3b487df0ffa)))) (q (q (q (w 0x6063a7837f0f2a 0x1fe440884550f89 0xd3c1ab82c30c26 0x42c18a87df00c2) (w 0xbdc0598608833b 0x158445582930806 0x1b4444850302aa 0x18428783b70a22)) (q (w 0x6743bf82490216 0xeec1db847f0b46 0x60413987690ffa 0x21020c0c37f0f2a) (w 0x9c412685ed005a 0x12a4095892b04d2 0x13dc27e87f10fd2 0x143c2888aed0ac2))) (q (q (w 0xa5c14180610f5a 0x18343fc82d50fbe 0x1da42f788ef0e9e 0x25ec3ca81811146) (w 0x6763ef82970f2a 0x66c451810b05e9 0x73c0e2819d062e 0x123a0cdc18100c2)) (q (w 0xfd4223819d8206 0x166430685630bc6 0x18428785110a2a 0x1f7c3b48181038b) (w 0x9ce5a487de839f 0x178401281dd15ad 0xcd424184c50326 0xbe43ef87ad0a0a)))))) (q (q (q (q (q (w 0x20e43f8815f05fa 0xf0c2f0429788ce 0x2ca433a8459091e 0x57c49489ff052e) (w 0x11b423488390fe2 0x1eb4282827308ce 0x1f7c0cd877f0b46 0x9cc55d87de84e7)) (q (w 0xb6c3a781cf0ff2 0x1f7a0e7c1cf0ff2 0x13e40c141c5838a 0xef40a081af034a) (w 0x1a456680bd0182 0x244a0e5c0610396 0xbe4425427388b2 0xd0c19e81f70442))) (q (q (w 0x66c3bf87ad0a0a 0x86c17e83408443 0x88416482d90cce 0x11b42348273075e) (w 0x20040e586f912f6 0x73c0e287f916ce 0x1f7c3d685050f2a 0x1da40cd877f0302)) (q (w 0x1843088854838b 0x7160c081c50397 0xcec17c82fd0415 0x73e0e2819b0efe) (w 0x20cc105c0b70c39 0xbe4330422193fe 0x85c0c382211156 0x9a40e78129024a)))) (q (q (q (w 0x9242d187ad0a0a 0xb4c0e2819b0efe 0x73e0e2874f0f2a 0x255c2af82c30d65) (w 0x143c288810b0c22 0x7143a7824900c2 0x8860c0819b0efe 0xbe417e88390725)) (q (w 0x9ce2d187ad0a0a 0x9cc19d81871155 0x9a4094812b024a 0x1792139c2490b46) (w 0x1fe430686010afa 0x119c13982c305aa 0x1d3c1108795039e 0x60428785110a2a))) (q (q (w 0x73e0e2819b0efe 0x72c3ca422192f6 0x24a20e5c1810442 0x2cf409b416582ca) (w 0x212c33084590c92 0x8863ef87ad0a0a 0x75459b84830685 0x181c30687f90442)) (q (w 0x144417b82f905fa 0x8863ef84670492 0x2dc05a85130449 0xa440fa81d5020a) (w 0x88419d833d1156 0x1eb413582690056 0x1dfc12481810b46 0x73c0c281c50336))))) (q (q (q (q (w 0x1e540e5846908da 0x7143ca82d30fbe 0xc7430886068337 0x6040e584670336) (w 0x61c13441818a22 0x66e124833b1156 0x71605d800d0c71 0x22f20e5c447154d)) (q (w 0x12ca0e7cac30af2 0x55445542218b2e 0x6043e9422585ee 0x123c1fa85608303) (w 0x143c288810308ae 0x1f7c0c084e500c2 0xa5e056861c84e7 0x1fe43fe845502a1))) (q (q (w 0x157c1fa86130c22 0x18428785110ac2 0x1f4c3ef818109ca 0x1863e282730f2a) (w 0xe140208047032d 0xd0c16b82fa8303 0xd0406f833a84e7 0xdfe1ed842885eb)) (q (w 0x28ca116c22d1675 0x1a341d78375085e 0xaac153833a8727 0x27d420b43b78cde) (w 0x198c2bd43bb86de 0x15ea1dec50d037a 0xf7421c447f8866 0x251a282c4750846)))) (q (q (q (w 0x1dc1c5450f8702 0xe2e1d0808b07e2 0x1a0a1f8cb3b0845 0x2d2c50745118652) (w 0x144e2d182fb08ea 0x113c50d45158cc2 0xf54224869e8c03 0x123421183c10916)) (q (w 0x123a304c4070b46 0x142459246b38c52 0x1be60af884713fe 0x20743fa89630f05) (w 0x16643c682ed131a 0x1d3e155866e8dff 0x6540cc81f502d5 0x10a405986fe8ed3))) (q (q (w 0x65237fc3db08ea 0xc74269477f808e 0x1e562d18a3e89a7 0x1eb609c81b50cdd) (w 0x1f162f585b90bed 0x5aa3e9c5bf0bb5 0x282c09c81970362 0xc2c19c47df8ed2)) (q (w 0x4e40da81b103b6 0xbb430c430b9416 0x1fc61ae89508fd3 0x17e23fcc3bf091d) (w 0x6543fec5c30992 0x19345058a1f066a 0x76c2f9833a9003 0xedc26381390af6))))))) (q (q (q (q (q (q (w 0x193440081970332 0xede1ed862310be 0x283c19e84c3138d 0x87450f82fb0b86) (w 0xa340ae885e9003 0xf6c55f82ff025e 0x207620385a30852 0x57c2628a0b0329)) (q (w 0x20ce311885f0c9a 0x20e63c088230f05 0x23be0ca8a0b032d 0x2542489c1ff0611) (w 0x20a43b6492b804e 0x9ce1398340928f 0x26de4f7897b943e 0x271e09582d304e1))) (q (q (w 0x212a4fac4c90ad1 0xd7c21c89ed07ba 0x2afe1be884a9437 0xeba576c6230cdd) (w 0x11cc23a85bb12ce 0x2cf61df8950961b 0x18ec2b4843315a5 0x286a569c62305f6)) (q (w 0x286e21c894103fe 0x7fc1d78681060d 0xcec1d982fa9683 0x26dc07f80e300b2) (w 0xebc33a862f143e 0x64a5a3c9ef14ba 0x258c3ed4b4f824e 0x2c5417b82ff0eee)))) (q (q (q (w 0x1e345a383dd06fa 0x108c02283c50166 0xdc44a484070b46 0x24c4e58384968f) (w 0xebc34f86270d26 0x11421c85bb07ba 0x11445a387609397 0x2d1e203841b0832)) (q (w 0x16cc2a6832b11e5 0x1c840c3892096a7 0xcec4d9c9b30a7e 0x27740dc82c7055e) (w 0xe14249878d0af6 0x189c34986cb0126 0x168c1d7869f0ce6 0x11420c83c514ba))) (q (q (w 0x2776203841b06e2 0x18344108a591139 0x1f843ed85c70b66 0x27741be871f0fc6) (w 0x111c2d184231292 0x101c20c8b4708a2 0x2776487876100c2 0x1f84176861303d9)) (q (w 0x277448787610932 0x27762038419088e 0x341de86f910bd 0xeb4285857b0126) (w 0xdc44ee850d0756 0x106420d83c514ba 0x101c2d18423008a 0x130c2bd43bd9292))))) (q (q (q (q (w 0xea42198a3f070a 0x1f7c07f80588867 0x10cc344837d136e 0x1944347864f0c5e) (w 0x24c342868d0d16 0xf1452e895106ea 0x26de2d18423008a 0x29744db80b512a1)) (q (w 0x168c2118045078a 0x26de20389490f1a 0xbdc2db89f50f21 0x55412a8299053e) (w 0x13cc52384dc93bb 0x1dbc145815f0f22 0x2cc3ab878f13ba 0x101c2d1842306f6))) (q (q (w 0x10cc55f49dd82aa 0x194c330865f02d6 0x2a342b4416b8cba 0x1a5c0b582ff025e) (w 0x27744f7821d143e 0xbc0cc819503ea 0x29744db8003004e 0x168c2118045078a)) (q (w 0x1a220b5c949080e 0x10ce1e2837d08a2 0x171418581b91315 0x1642bd822301fe) (w 0xe143ef86a30752 0x1a2c04984070866 0x29740228951016a 0x1a1434786510cee)))) (q (q (q (w 0xdd4346862f0c9e 0x228c3bb430b878a 0xc2e185878c8867 0x2e2317c5c714f5) (w 0x194652e869f0c6e 0x1964312c6250171 0x1144328837d0ed2 0x1a5c3514651808a)) (q (w 0x1f6c2798b1a8cef 0x19440af87d90fc6 0x9c017819502aa 0xf144a4830b0006) (w 0x101c2d1842306f6 0x4e40c9416b82d6 0xb2616487d28617 0x57c4a8802f0329))) (q (q (w 0x243c0b546519256 0xef420384190836 0xbb4309884882d7 0x111c3b087d90fc2) (w 0x20e44b787e28fbf 0x1db457a87549073 0x1a2c1ba48399072 0x1f8a4dbc64d1317)) (q (w 0x27763b087e11046 0x10640b5890f0fbd 0x5ae3ee83bd080e 0x212a1dec62715a5) (w 0x19820adc37d02b6 0x1b444d947df969e 0x26ce10b867516c6 0x27d635c82a91601)))))) (q (q (q (q (q (w 0xa3c2b78187094d 0xcd419b824f0566 0xaa42bd4187943e 0xa2424e86650676) (w 0x65c0cc81570516 0x61e1d98521030e 0x1a2431e80030171 0x11241e28a5d115e)) (q (w 0x28fe18b829c8767 0x101c20c845702d5 0x257e030895e82d7 0x742523c17d09bd) (w 0xa7c1868313023a 0x8f2546c061053a 0x8c501423d8152 0x2afe23187969407))) (q (q (w 0x23c52e80a91081 0x168c211804515a7 0x662580c949080e 0x8f25a3c0230056) (w 0x297417f856907ba 0x101c2118045011e 0x2d3e2d189ed1292 0x23c5a38625143d)) (q (w 0x15ea312c841008a 0x2c6a5aac50d0a16 0xdf434e4b1b89ee 0x15ec11e8661024e) (w 0xa2c35c8b550326 0xce417c82fd050e 0x114407480e1080e 0x188c30e862708c6)))) (q (q (q (w 0xce6022808f0152 0x3a407087dd1651 0x11404780a90c46 0x29744a484070846) (w 0x5ac3c68b010b46 0xbb4309892696b3 0x118c3f08407082a 0x249e130816b16b2)) (q (w 0x168c21180451081 0xbd25b0ca5d16bb 0x27b44f782ff143e 0x2dae0af885e96cf) (w 0x188c5b08b670f19 0x249c20b802d011e 0x101c211804514ba 0x168c130816b1292))) (q (q (w 0xb8c0ff866096c3 0x248c21c89411352 0x25242038b5c9247 0x27843bb4b5d94ba) (w 0x2db610c866096cf 0x3340a3805f0dc5 0x9dc526810b057a 0x1664176827b04b2)) (q (w 0x95c5248b6f80c2 0x16641768a4d04f6 0x2cc130816b013e 0x2d860308b611292) (w 0x1fda491c9230fc1 0x2d8449185071172 0x108c01680450c3a 0x168c4a4808f082e))))) (q (q (q (w 0x9840b58a5d080e 0xb441384923924e 0xcc42b64927824a 0xbc13682710332) (w 0x934561456d804e 0xf14493856d077a 0x2b440a43bd8836 0x189240aca5d0adb)) (q (w 0x27bc047804514ba 0x2d86016885e8c4b 0x2d3c2b4841707ba 0x23c31282ff025e) (w 0x29740b587670eae 0x168c21180451246 0x9c2312c949080e 0xeba5a7c12503ae))) (q (w 0x15a42fd83dd0b82 0x2dc652e88408b83 0x20b45b9c12b12a1 0x168c2118045016a) (w 0x106420d83c51292 0xb75880e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,10779756650938334606390874889960962898313741484036),(3,32039854985043496312889349),(5,9445881489759424290976),(6,1805979735667294212),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,657604719426961424),(24,103366240837765),(25,73752887527039391577047177),(26,100616052572296),(29,604186074354943536044875022504),(40,1107994922022486151),(45,936845490254913671),(48,235),(51,1040424433796546693),(57,108313439215748),(60,8781695141208258961583),(63,69827377856572),(68,3006791),(78,572017632124526614),(93,84024698282161779601981458),(105,139105066508434),(109,36875705900513246224818197),(123,90713736257556),(134,70729281746455554384216209),(136,9408893426019696132256),(137,468429893160902701),(138,1153060607592603709),(139,92919471194260),(140,631425893670486598187381924002),(150,3837377684775725506565),(151,38387232159450402621153321),(154,722988418740655753939327975428),(155,10773348923201055662084),(156,10773348927599370608644),(167,810742502202318980),(168,572010485164728400),(169,1040456870329131143),(173,144296839210555928168030771995941166981159),(178,4353900032387388465159),(179,10846928735012546469894),(180,10847144907794660253702),(181,415979288739577498482359214100),(188,572010485164728352),(191,819750800968704134),(192,98531291680769657035685929),(193,1035927981531652230),(195,166214239969901352308046158388796891169958505536244077199114821640),(205,35665710034617308832768041),(206,53332488618049),(207,91816603738213),(209,68726725238869),(217,5172638441441696566927977390407852),(219,38387748641262869798314016),(223,1806001728584532012),(224,138551150149807),(226,2393537278867217863065048172249092),(228,9445881510650816422063),(229,121502545199169),(230,9003038032051945513128),(231,53332018733109),(246,77380587534779238151790760),(261,119989097627488584571437060),(263,626473226745202394264494555204),(265,9445786914167115235473),(272,9335115478367811158180),(274,860279345967980597),(276,8633945523490613698722),(278,30830597092504843537399812),(283,869298093987987519),(286,262471398990104467993778077702),(290,38085258972469627871150124),(297,15089697890763104739346),(313,14905541226988472500256),(315,103366241058964),(320,77380587377131808972079252),(326,34088551759894),(330,2576168112700570624422407651729452),(331,119989023840511190087385094),(332,104465886920854),(336,1107989974220185750),(344,155039394127890),(350,8633945524590058242210),(356,68726725025851),(377,8560104498502420471974),(378,35738289045525),(381,14905541226988472623148),(389,5922721126019523290836145675747332),(391,1053948428495978658),(392,9408893426020367302818),(400,9408893446910551335048),(403,68725181653069),(406,32989308690468),(412,94295173361831874289343495356805620970024565544771605),(418,9445881521099197178046),(419,53330676514864),(421,1643872141999194156),(429,80273342496835),(433,216060880781411),(434,887298196832829572),(435,896305396087570564),(436,14631461010),(437,124804368744580),(441,3099395315889445421062),(442,1459221259950268420),(447,4353859491194313760790),(449,1468220762757849094),(450,1468229558850871302),(453,574473699137772625688639185032),(455,454899300049502253),(456,1062975419496824969),(457,8275485591804860788177345702281220),(458,53330676531248),(460,68726725247041),(461,9076870067985376362662),(471,15053020595190753755202),(472,923326993851793540),(473,17614299425298978765985462970919084038),(474,932334193106534532),(475,428037701049077246909050345336234529543331011282142986697630510268420),(476,986377388634980484),(477,3837377684775725842509),(478,95042366073918660532663837056264637331519910061441030),(480,53332622811168),(487,1153052362061488304),(488,35737349496864),(498,38387453479846891496267846),(499,1035925232349929606),(500,77380034150470326601253037),(501,1153061706366836926),(502,1153051262549876912),(504,807172572689305748030863581190),(514,9335097462319832539309),(521,1053947328648847525),(527,56631627399206),(530,51682885550102),(533,1153060608667254972),(537,140199880032310),(538,52232909922324),(540,572025880072536158),(543,74357940935342691024781490),(544,139652943691931),(546,1031430430090764457),(572,311992929939422362203222278210),(575,4353873005292334759986),(586,213861857525859),(596,463926292795170823),(598,468429892825489444),(599,140750441922748),(602,1062977070777794724),(604,604183958513249628683049336892),(605,1416241616446957777358985134688689933623803908),(610,3837386668332997222408),(617,1148557008704356545),(618,633902378359536635932738773170),(619,4686004471159463534630),(622,1071984270166769830),(624,125906229469331),(642,4686036009552672604239),(647,463926292795531271),(648,140204712976567),(649,549957119701172210641203032638279221911596),(650,4505289598187145576770025466120169486176075820),(655,1639370194458083372),(656,1639378441399271468),(662,1148555905367113890),(663,76473561146694288360972484),(664,631425893227742222419611631776),(666,34088551882790),(670,1648378493358686254),(671,1648386740299874350),(675,140754602811582),(677,1148545463832297679),(692,69826371108926),(693,1071984270166614182),(694,25692108880252118103138310),(705,100617059377302),(718,17613609726801645310645872814238875652),(736,8275537590727082831315641160974398),(738,14352134411077055889466),(744,74357940935341590908985522),(756,4686004479955556556822),(758,51682885394454),(766,77078097852481246535712930),(767,9408893446911222489250),(768,68725584339004),(771,1153061708313116862),(772,980480551227332701892322541600),(779,1751936540138848260),(780,869298094457880736),(781,1769950938648330244),(782,1787965337157812228),(783,1153027620096827559),(784,1751958533056086060),(785,1823994134176776196),(786,31904879658119600022317411119531458601),(787,1842008532686258180),(788,468429892288651341),(790,127005875388591),(791,1153061709319807196),(795,3252503),(797,69827176415294),(798,3350807),(803,3219749),(804,3252517),(805,3285285),(807,3350821),(808,17282053281004062463399841271317151750),(810,3252519),(811,3285287),(813,3350823),(814,1769972931565568044),(815,14646976032994075500562),(816,1783483730447679532),(817,14757656497436332810258),(818,1819512527466643500),(819,1842030525603495980),(820,32038895664264827462058000),(823,14905230450026009223186),(824,14352044320389790793794),(825,14499618272979467206722),(826,14942340130748496445506),(827,179776997064803),(832,3350847),(833,140204712976574),(835,3219781),(836,262473514794756239832709087236),(837,3318085),(839,3187015),(841,3252551),(842,3285319),(843,3318087),(845,218259904036963),(846,224307217989731),(847,14610298737421724516418),(848,60480052568102),(849,222108194734179),(850,32039854998555396720312336),(851,3318097),(855,80273342496875),(857,31435797989182994966487072),(858,15053110685878018850874),(859,14499708363666732302394),(860,14905536733288342437946),(861,436900847075958805),(864,572025879535558743),(866,2990417),(868,756685010740740136),(870,563003285574426644),(871,1026900988382969956),(874,80273342496852),(875,864771401797632064),(876,1134987379439861884),(877,1143994578694602878),(878,80273342496854),(879,819735405523927094),(880,1035908187637710950),(881,80273342496864),(882,4353927053985890770982),(883,5192923326925279062997258722361504),(886,810728206269186100),(890,1035953268285317136),(892,1315884179831807271071589527514254725945016324),(895,2821343746173191234787854391864777638316343350),(897,46732935602212),(899,56631627014151),(900,8634116662475879710870),(901,1153060608197230779),(903,127005338443912),(904,3984965149811403989012),(905,3837377668281373466665),(906,15053034108739421585474),(908,1031427681311695017),(910,1108012515215138985),(912,59380540940324),(914,68726255427661),(916,631425893227580086235621040293),(917,77078356106898277798420642),(919,35737685065760),(920,1148544912331382946),(922,69822679752751),(928,8560329705973257527465),(935,14905252968024146075666),(941,32989040254996),(948,727940178934492589958258294790),(952,77077654900915705845399702),(959,3837242545447534395399),(963,46734747664437),(970,69826371084375),(974,17282012711237326575327518455906025508),(976,9445881513402213130416),(978,9445881513402145570985),(979,47834460635158),(980,6752319061932744146996),(982,8194816467083355486296141260275716),(983,633902377658542324192136994978),(984,68726725271643),(986,454896551270432809),(988,9335106449724992143520),(994,5132053815797784654234915712122974),(1001,68726724984891),(1007,8032096677770187802019807749283878),(1012,9334921796642577711264),(1016,3689691126247949647876),(1020,436899746557763616),(1022,38387748668275670194282535),(1024,549917408832256450148386765086974221295648),(1025,572025878461734974),(1026,531476438915391510),(1027,391858251249369095),(1028,69825297276990),(1029,8523332619641111781512),(1030,531458844581601302),(1031,50583374045204),(1032,69827377725500),(1033,10134519892),(1034,3136189716049103593478),(1035,1067452076055625780),(1036,130300450209876),(1037,4353927054535982620742),(1038,172880724286826282951558387770916390191108),(1039,1148553160883421371),(1040,1148557007965880501),(1041,1148557007965921461),(1042,77380661348783180349800610),(1043,140200014823574),(1044,140200014921878),(1045,9335151507164830122180),(1046,30240126828564),(1047,633901773896631307477961785506),(1048,1153027620231151785),(1049,1159774876231773952154741563768845182663966724),(1050,53332018757652),(1051,9445881522748867313852),(1052,4462608007834487754805459173163060),(1053,572024229194113079),(1054,125351372841056),(1055,69827377872958),(1056,2435213424755130548228),(1057,1112523260997050516),(1058,3173137230899041058820),(1059,495452590638030889),(1060,1153060608197492924),(1061,262470492037476332793191841836),(1062,9408915966558156980386),(1063,1148549309102653602),(1064,9445881513402212679855),(1065,9445872513898734166197),(1066,140754602696880),(1067,1148522370866495638),(1068,855784545856962695),(1069,47834460618772),(1070,563007134804648013),(1071,30830486412040401280090116),(1072,5192923329947815094563755007525026),(1073,1842001935952134150),(1074,127005405552775),(1075,12282282047),(1076,855784546259771542),(1077,9408893424920318804130),(1078,468430992873914404),(1079,127554691555464),(1080,126459138875433),(1081,572022030372397118),(1082,106112939622536),(1083,11342733448),(1084,1044930232648515720),(1085,1148518522240155798),(1086,9335097462319832473764),(1087,1044930232648499336),(1088,8560158544446727987336),(1089,1153027620230996128),(1090,10134519894),(1091,1153052358101770376),(1092,106114214838408),(1093,69827377766453),(1094,571992890495352870),(1095,68723033915428),(1096,454893802491289620),(1097,274854729019115366590001463342),(1098,1153060608667254845),(1099,9445881522749001547998),(1100,262468981064678267941168398340),(1101,3911173669917072728105),(1102,9335106447525834768546),(1103,68727664771137),(1104,32989040255012),(1105,17114259637),(1106,572010484829143110),(1107,436899746759057425),(1108,1098977826827305021),(1109,531458844581601318),(1110,571992890495377446),(1111,123314344747336099095494722),(1112,75566866777478066511241399),(1113,3837377660034230853670),(1114,631420149206578397316054794390),(1115,572010484829167686),(1116,69827377856604),(1117,50583239802933),(1118,53332018872373),(1119,423386199433461815),(1120,9445602264932790042685),(1121,562985691106377760),(1122,114905475416096),(1123,414377898519330836),(1124,103912238432348),(1125,563000535318700052),(1126,531454996156563478),(1127,563017029805252677),(1128,56826191711672146827321412),(1129,81919790981188),(1130,1098981675453816996),(1131,8634116660276118233255),(1132,67623992074260),(1133,35667149065299893718212646),(1134,563009333223923732),(1135,8633945525140149616802),(1136,68725651431484),(1137,563000536661000252),(1138,1098977826827509908),(1139,77380587570812985120686244),(1140,1044935730676441223),(1141,53332018872340),(1142,53332622876704),(1143,722988418703555085364703068164),(1144,1148553160883396798),(1145,9445881522749001547966),(1146,3837161484502867968005),(1147,68725651243059),(1148,563000534983155732),(1149,9445881522749001416894),(1150,53332153114644),(1151,53332153114677),(1152,87970863448087),(1153,46733271162933),(1154,262474118076930293647676858374),(1155,292766963879641105),(1156,554007631661555782),(1157,2435051291319650533380),(1158,4685896383670841393178),(1159,68725315903508),(1160,68725315903541),(1161,11732696745459514335290),(1162,436895898266763281),(1163,636364051456599911014700556424),(1164,68725181661204),(1165,9408915964908889538722),(1166,869298644079460476),(1167,1098981675319574549),(1168,4353927054535982620710),(1169,3671532124501384362435873585405993),(1170,314470321470415540720478142508),(1171,292763115857453076),(1172,35667149065317486306836487),(1173,30225949706249592599814150),(1174,1153027620231045280),(1175,9445786914167584997536),(1176,74357424264358147099336872),(1177,9076838540034976899143),(1178,9445602264932722991264),(1179,38387748645770867539173426),(1180,463926292258414633),(1181,8634058124478226407589),(1182,1040432131183132807),(1183,454892702778163205),(1184,69827377741886),(1185,1148524020133937318),(1186,1153060609606852796),(1187,6752319076777224814644),(1188,51682885672982),(1189,124807187701924),(1190,124806717800596),(1191,9408911461862038323366),(1192,30225949706249592599789572),(1193,1107989974220185766),(1194,4353895502396998885398),(1195,1148524020469465248),(1196,1031423832416747653),(1197,9445881521099733713007),(1198,1153061709319749815),(1199,76473819180408546650243222),(1200,1040435979809603759),(1201,1040435979809628310),(1202,103912372674645),(1203,563017029469773901),(1204,69827377668161),(1205,77077654900917355112841366),(1206,531458295094239270),(1207,1148524020133961878),(1208,1153061707843215536),(1209,9335106449725394895010),(1210,68725181661237),(1211,106115154362518),(1212,77380661402821425928437922),(1213,122106193731489567393259552),(1214,633902378211967181993612247202),(1215,490942942623146004),(1216,531458844581347347),(1217,36876591420795475506798642),(1218,53332421550148),(1219,69825498669088),(1220,572010485097603104),(1221,1824012829767278596),(1222,106115690905654),(1223,1026918033095172228),(1224,77380587633871627382005948),(1225,981897982156210240),(1226,4353854987594686193683),(1227,4353679326865501896711),(1228,1153060607593193645),(1229,563003285440167968),(1230,16912310332),(1231,1153027619761291424),(1232,38085074315869460290191404),(1233,8389484636),(1234,4501537032622733484087),(1235,68725651243067),(1236,8389361723),(1237,572024230804594735),(1238,6174711875),(1239,69826908086334),(1240,37480722203628425615786028),(1241,772470551192115505362256930172283664919646410170536632326),(1242,572022027821965350),(1243,1319609671501783044),(1244,1098981675453816980),(1245,1148557009711063262),(1246,1134976383651856436),(1247,1139542110049312935),(1248,1044935730206638215),(1249,122603935899713),(1250,30239858483222),(1251,454899300049428500),(1252,4353679326866038972454),(1253,11602063203519841583571329132167241122663383621636),(1254,1144006672785416293),(1255,68725651152941),(1256,311992929976338370547801489474),(1257,68725651284027),(1258,4353900032388126400519),(1259,4353900032388327940143),(1260,76473560971027511392895124),(1261,486445941273698340),(1262,8117436656437840052276),(1263,35667149065323536439697440),(1264,1139516820879220884),(1265,860252403705200678),(1266,11732696752056584101934),(1267,9445881511203122577584),(1268,486445941273698372),(1269,1139516820879220900),(1270,69826908086366),(1271,69825297129531),(1272,8117382613242311696448),(1273,141295700901952),(1274,122106156919098101251711024),(1275,1153061707843354814),(1276,170158797759864816824706172686144343425028),(1277,1044943978355630216),(1278,35738289135648),(1279,531472588476825619),(1280,108312969494662),(1281,468396903785209861),(1282,563017029335531597),(1283,123314455468331288261861442),(1284,1148555359436914878),(1285,10773348927599706152964),(1286,58830852235332),(1287,572022031244574779),(1288,14315123789751604518916),(1289,53332488618001),(1290,269902968788186869195566759997),(1291,1837529677708247086),(1292,563003286044188704),(1293,2576175540340363560793196414320684),(1294,1148553160413692070),(1295,14905446628855839596585),(1296,571992890025566240),(1297,9076843046387410460847),(1298,1491063),(1299,140204712566957),(1300,9408839382824302059682),(1301,119860593524822),(1302,1153027620096893104),(1303,21103644601263457654040081686669410348),(1304,38085074311363111413989420),(1305,50583642480708),(1306,77078245480481981489201327),(1307,824241753930367072),(1308,38388006931716396070641746),(1309,10134519904),(1310,1099008066820260036),(1311,9408947469215358926998),(1312,9408979019154983493822),(1313,122408425186410819356295234),(1314,572024230267830327),(1315,74357498236005667501957255),(1316,1053948428160475298),(1317,463904850171043881),(1318,134153036538019),(1319,2576128491667288936085707345477676),(1320,9297978721614351212598),(1321,609136625549358428175966994566),(1322,8523251546600273920150),(1323,9445881521099733713071),(1324,1153061709118619823),(1325,31133566525269388095316006),(1326,67),(1327,631420755293017883389604470946),(1328,4021840609817492029444),(1329,269901155104287026273338302525),(1330,4353895506245625200687),(1331,463906499438460975),(1332,4353895502396998729735),(1333,4353900032388126875727),(1334,1148553160413692102),(1335,42374132388109497791028127430919815206),(1336,563017030878896181),(1337,9335151485721131761812),(1338,230282539526695494737429979142),(1339,53332622876737),(1340,571992890830938144),(1341,1153060609606852828),(1342,9445777926760882086064),(1343,127006345191605),(1344,2576128490155799620174094440783916),(1345,73753035317174659844440212),(1346,1044942874816946247),(1347,170161456337575601869779096912309474443270),(1348,81919790997589),(1349,9113515823514512384134),(1350,9076667379610442629270),(1351,572022030170832955),(1352,103912372674652),(1353,9003056068993060610221),(1354,572025878663045180),(1355,103912372674657),(1356,9003074085041173471396),(1357,463922444504834070),(1358,563000535318634528),(1359,15089819494550180372486),(1360,68725181661252),(1361,34088551882774),(1362,4501537032622733451317),(1363,53332622934081),(1364,572010484829167681),(1365,1153061707239112879),(1366,5704802357),(1367,47834460618805),(1368,81922005327925),(1369,35737685082132),(1370,9076870068535266394319),(1371,1031427680908943508),(1372,1153061709118496990),(1373,53330676531260),(1374,4353872999243007352887),(1375,1135012665455452224),(1376,418870503634599957),(1377,46733606690866),(1378,46733606707253),(1379,17114341545),(1380,252559716987521837668862312452),(1381,140204713099439),(1382,92918800089233),(1383,4686035998007800373303),(1384,9335151507164830122148),(1385,382835656684118022),(1386,9003042531802678108308),(1387,262463237744553761983627837444),(1388,35738154827793),(1389,9003056070092773687460),(1390,571992890830938160),(1391,4686004455216075153430),(1392,562985691106394148),(1393,1062977070777794597),(1394,563003285440184388),(1395,1107986124788383891),(1396,563009333223759925),(1397,8560329682331811217544),(1398,163425616602537183589726994436),(1399,140204712960220),(1400,1148555359906676919),(1401,6161744002556537618502),(1402,1148524020133838998),(1403,1040432131183288470),(1404,17614096561584327188230061121174118446),(1405,1031423832416878740),(1406,1031424932129833108),(1407,144295842370696156140246925981062556663840),(1408,423386199433330709),(1409,553978492321488928),(1410,1031424932129874068),(1411,53332622811201),(1412,119860593524820),(1413,99515802632276),(1414,1010197460063806521014512951362),(1415,2028404386586195586886435954900998),(1416,4685936918815998386255),(1417,1040435979809603750),(1418,572017631654699070),(1419,9408911461862038323398),(1420,572017632325853246),(1421,140203236311206),(1422,119860593524832),(1423,1153060608801571021),(1424,5963320608758734235036160794886150),(1425,1040457421293019305),(1426,262470492037476332790507159556),(1427,563003285440069692),(1428,122105418783588137889505312),(1429,5192923331761572821935160869372066),(1430,9445872504003733618864),(1431,12752183462),(1432,563017029805056045),(1433,87970997764241),(1434,9445872510601273114812),(1435,563000534513369133),(1436,454892702778335252),(1437,1468229559052197894),(1438,30226134173690329695305732),(1439,17047535735),(1440,18445188599786478742658568088633950262),(1441,119687567288493311217205314),(1442,125906229543045),(1443,468400752277233669),(1444,68725987065921),(1445,1648378493358686257),(1446,68725181481013),(1447,238717721305751572),(1448,81922005573714),(1449,1153061709319823535),(1450,64878367359026),(1451,17614096576439607659654618920056406020),(1452,31904879601171940289759209321356754985),(1453,563003285440184340),(1454,3468379745757845143556),(1455,572025878663061566),(1456,252563344687448504474666156038),(1457,262474119257666047147430658054),(1458,1108016365720846502),(1459,9334921795540850835510),(1460,50583374045237),(1461,1582203756519714167225437116219396),(1462,119687567112827634096349201),(1463,76471679349086046831935584),(1464,243207025469734916),(1465,1541633985552179897879048667316228),(1466,1906761930002201560774593006960644)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720568,get4 s2720568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11452e83bd0f19 0x168c4f689490846 0x18921dec4070832 0xef631283bd0156) (w 0x1482312c9230ec1 0x4ac388827103be 0x20b40948b749247 0x114056884096eb)) (q (w 0x2de6043890a96ef 0xc0c5474b7b8332 0x92409284ba96fb 0x1c7c08587b896ff) (w 0x29745ba80610eee 0x2dfe0958b7e9703 0xef431280ab1701 0x113c1668a1a877b))) (q (q (w 0x142421c87f69437 0x1da4228815a9703 0x7d45a786610caa 0x6540cc824b02b7) (w 0x114094802704da 0xf144a485a30846 0x2d3e20384190836 0x9ac0928a1b0fc1)) (q (w 0x2d3c5ae824d04da 0x297420c841b078a 0x168c5c084070846 0x108c0228a5d0ada) (w 0x15b62d18949080e 0x18942b680ab16e9 0xff21deca5d077a 0x121c08083d5077e)))) (q (q (q (w 0x115c47686a9082e 0x108c0228a5d0c4e 0x252404784070b46 0x19d43688b4a8adb) (w 0x57c229856907ba 0x65420b89850516 0x8c016802b168e 0x29740b58b010ada)) (q (w 0x27b420384231292 0x17ea2b6c3bd0b46 0x15b2152c5c3054a 0xef61de8407117a) (w 0x13c42a08497162d 0x18962da8a3e8adb 0xf1452e812916e5 0x44c2eb852091db))) (q (q (w 0x189c36389510e22 0x11420c841b078a 0x252420385a30846 0x175e136857704e2) (w 0x9c0ca815b0331 0x23b4136824b0bae 0x106420d83c514ba 0x101c2d18423008a)) (q (w 0x19d4351415b9292 0x1714351857a8baf 0x1a24342868b06fa 0x25d422882cb06ea) (w 0x934136826b0256 0xf1452e815b0006 0x168c21184190836 0xef40b587dd080e))))) (q (q (q (q (w 0x117c227869e82b7 0x87e10f8b6c8b8b 0x1a2e29184fd0969 0x87c0fa890b0329) (w 0x23b652e861d0cc2 0x177a196c2cd0659 0xaca4c2c5bf059e 0x2de40cb42b38ade)) (q (w 0xf4610e83d09437 0x56a51fc08f16e1 0x297450d415b9602 0x64c0ab86609437) (w 0x106c1e28950969f 0x4a44164b5d8832 0x22445ae4b6d815a 0x2dea5b8cb6d080e))) (q (q (w 0xf1c2f04b7394ba 0x18742e289f9082e 0x29740558b7096eb 0x3aa5b8c0b7016a) (w 0x20cc067890b01fe 0x105c4a883a3074a 0x18fc20385a30672 0x297405b80b50c3a)) (q (w 0x286c07e80cc819f 0x15c20b8951077e 0x20cc03a823d02be 0x168c21180b310be) (w 0x1874319809f080e 0x29744a480b7016a 0x18fe4ee878c8c67 0x6642518417088e)))) (q (q (q (w 0x277652e84071216 0x21e07380e1010d 0x2dc40b5809f1201 0x240602b815b1292) (w 0x1b4c42f853f108d 0xabc2bd4b798c4e 0x2dbc3f042af851e 0x177a5b7c78d0ec2)) (q (w 0x64c2de84a301b6 0x108c42f815f0df2 0x261433040db8b46 0x65c09384a302ae) (w 0x15c43a4b7b8332 0x36c1d5878d16f6 0x2d430e809f0166 0x217452e8949016e))) (q (q (w 0x36e2038463082e 0x275e42f89d716f1 0x33a5bdc10701d5 0x2d5433083c903b6) (w 0xbf417c89510326 0xbd420b828b050e 0x187420385a30672 0x33e52e80b7016a)) (q (w 0x18cc0af81b10615 0xe8c1d383c910be 0x101c2d1842312a2 0x297405a86230c9a) (w 0x1d9a319c949016e 0x6d435a49f193e2 0x1a8c14481390af6 0xf7c1be8a1b16e6)))))) (q (q (q (q (q (w 0x3844f8823d07aa 0x105c22380e708a2 0x168c21180cf0c66 0x188c3268627080e) (w 0x252405b8a5d016a 0x105c1d18950819f 0x88c4858b591066 0x2dc05a8a5d065e)) (q (w 0x108c5b8816b019e 0x56c4a484070b46 0xab40754451877a 0x87c127896d051e) (w 0x20cc0af890b0102 0x25441d183c910be 0x20652e861d082a 0x33c10a845116dd))) (q (q (w 0x2dc40b5809f0166 0x33e0ad83bd1292 0x2dd40af82e30615 0x254404083a30302) (w 0x33c23184171346 0x168c2118b7102d6 0x19343138699080e 0x2dc52e80b50c46)) (q (w 0x10ea040c15b1292 0xa3c50d857301b2 0x2de41fd81ff0402 0x211c0af86270d52) (w 0x240407e8a5d10be 0x2dc42f84c50df2 0x5ac20a8a5d016a 0x101c2d1842316e2)))) (q (q (q (w 0xdbc1de815b1292 0xbe43ef40cf8102 0x36617a828b05fa 0x9dc42a822f1239) (w 0x15c0cc81230fc6 0x27cc3c688750ec2 0x2cc06783ab01b2 0x5ac040861d013e)) (q (w 0x2d405b83bd16e2 0x33e52e815b1292 0x277433082b30949 0x55c1458289024e) (w 0xf7c0438a1b16e6 0x38419c823d07aa 0x283407480e701ba 0x20430e80cf082e))) (q (q (w 0x108c1de8b7102d6 0x2d405b84070b46 0x21e52e815b1292 0xb1c19e80d5030d) (w 0x88c50f890b05f2 0x297431386c70c46 0xdbc4eb83ab16de 0x5ac040809f0166)) (q (w 0x168c21183bd16e2 0x252405a80b7080e 0x21c10a8a5d02b6 0x3845948b6e819f) (w 0x33c20b8a0d01d2 0x27c0598087042a 0x2dc40b580810c46 0x252405a80b7080e))))) (q (q (q (q (w 0x36a043ca5d02b6 0x118c4d1861d01b2 0x252405a8a5d016e 0x3562b985d8819f) (w 0x7dc25180d9851e 0x287c33488ed02ae 0x26a406789cf043e 0x21c23184171346)) (q (w 0x297430e86230102 0x2dc40b580b7016a 0x56c4a484070b46 0x25245b8816b0152) (w 0x24ac47a408182b6 0x23fc040408792a2 0x1d8c577876a819f 0x115c04040db8eda))) (q (q (w 0x1140168a3e81bb 0x1224080890a81cf 0x25441d183bf1066 0xb402280e714ba) (w 0x252404784170846 0x5ac04084070b46 0x121a073c0dd019e 0x275c262415b9676)) (q (w 0x4041ea8b3b1216 0x1a64580848b090e 0x37420b83710c4e 0x39c04083bd14ba) (w 0x114067816b011e 0x252420385a30846 0x33e57787d88103 0x287a06ec7e1088e)))) (q (q (q (w 0x37420c40e78496 0x18344ae40dd880e 0x21c073826c82d7 0x1a2400180010252) (w 0x101c45e80dc810f 0xb0c07b88e681bb 0x21a07bc5231092 0x1fec3f1846d0cea)) (q (w 0x106c21a83c501ba 0x21e52e84070832 0x25e444b82b51099 0x12c408d81e90b12) (w 0x148c2cb84fd0d16 0x37603085c7128a 0x21e04080ab010d 0x1dfa0c3c95d0eed))) (q (q (w 0xfc0ca42018082 0x80610084290086 0x21e04380ab138d 0xb4c56180e70675) (w 0xf143ee867505f6 0x2ac20c841b124e 0x11cc2378a5d080e 0x21e043808108ea)) (q (w 0x1f84073c0f70fb1 0x111c45e836d13e6 0x2ac20384190836 0xab6309878c81ef) (w 0x111c1b687e101ce 0x11bc05584190836 0x1b0a073c40701ee 0xdc412689230c3a))))))) (q (q (q (q (q (q (w 0x106420d826d095a 0x4ac10080ab0256 0x168c040808701ce 0x1f8a043c40714ba) (w 0x47414d40e7830e 0x183c3c640f7823e 0x15c0cb41878fc6 0x10845b5829280af)) (q (w 0xc2e345878e8567 0xe6a19cc5410689 0xe6e2d984970a82 0xef62da83170c09) (w 0x15ec28f869b0d85 0x101c4ba808687bf 0xfee0af84d0810f 0x2e423b87fd0851))) (q (q (w 0x19cc35586350b46 0x297433a86590ed2 0x20c113443b832a 0x12042418007067a) (w 0x6d40dc82a70876 0xa4337874f0332 0xdd4001802f004e 0x19d4338866d0d0a)) (q (w 0x106c1e2843514ba 0x1da2003c4070832 0x18e401780270cae 0x132c04980b91082) (w 0x1c1ed83e10852 0x106c2bb8a5d0b46 0x19343d64007880e 0x2400082011316)))) (q (q (q (w 0x106420d83c5000e 0x1d82003c4070b46 0x1f843bb878d13d6 0x21c00380808053) (w 0x106422b87dc800f 0x1cac3fd4083880e 0x1e04180068877 0x1e0a041c3c513a1)) (q (w 0x266453d873712be 0x18343f144518c5e 0x26f405987d908a2 0x20c1ed84290ec2) (w 0x20e2238a5d0b46 0x9ce11180ff04e5 0x287c26482fb141d 0x6640ca8429043a))) (q (q (w 0xbc01380b90ed2 0x18d434486590006 0x20c23a86750ce6 0x1c5aa808714ba) (w 0xf1404084350b46 0x20e20384190836 0xfc02189b711dd 0x114600083db0852)) (q (w 0x1a22240c0010d12 0x168c52e8b55078a 0x101c20d84350832 0x1ddc08587e88913) (w 0x66410a878d0ec2 0x106c244802f004e 0x1345454489880e 0x20c24487e0894b))))) (q (q (q (q (w 0x10d420c83c50902 0x21c0038b550836 0x168c2038a5d0102 0x13440aa88388913) (w 0x26f405986ff0f1a 0xf8423a84290ec2 0x1204041848907b6 0x106c21a8447078a)) (q (w 0x101c2d18b550832 0x1c043808114ba 0x2bbc3f1400791fa 0x1b62041c4470fb2) (w 0x25ac05f8489818a 0x2bf44ac88e50236 0x1e043ff859b04aa 0x12b6030876b0fd6))) (q (q (w 0x184396843b0ef9 0x183406e87d88877 0x1f8c04f84ad06da 0x119c2038083082e) (w 0xef2256c09f095a 0x1db43aa87570b8e 0x18be52e868889a3 0x48c1004633805a)) (q (w 0x1f9c0488aed15fa 0x27c52e81bd16aa 0x18e62c684b0837b 0xe141db88010331) (w 0x1a44139842900b2 0x186c31188410c56 0x28c09182010c2e 0x11d404f8a5d04fa)))) (q (q (q (w 0x168c20381bd04aa 0x1663bb802d0b32 0x8041dbc0a30479 0x101c12a827d0246) (w 0x1f742cc809f14ba 0x168c02c84170eee 0x1d842568475080e 0x1d845b3878c80b3)) (q (w 0x1f8402c809f095b 0x16600380870102 0x119c3b6816b0ea9 0xefc0ce462b88de) (w 0x101c0de864d8c66 0xb420a846908da 0x195c3be864c8caf 0x1936234846d082a))) (q (q (w 0x193432bc457082d 0x19362d1862b080e 0x2784336c8a30f31 0x42c30783528d17) (w 0x1dbc3c1898d05da 0x27c315864d0d16 0x183c268462b88de 0x26f2268c76d0eae)) (q (w 0x1c02c846f0c56 0x12c2003c0870102 0x125c291805989e2 0x166406787ed0fea) (w 0x33e1ed83e107f6 0x33e06787dd13a1 0x287a315c0b51301 0x9c0cc821d0a26)))))) (q (q (q (q (q (w 0xebc3688627005e 0x11d42d184810cea 0xbfc097862b135e 0x33e1b685a3019e) (w 0x144e3f188230f19 0x193612889370c55 0x214c2f185230f1d 0xa24214468b8b32)) (q (w 0xbc0138195070a 0x1a8c326857b0c4e 0x652354c475080e 0x27fc313802f004e) (w 0x1a2e156868a804f 0x9c0af86a90b72 0x19d433983af0d22 0x11d452e84070902))) (q (q (w 0x1d8406785130fba 0xf1422384350b46 0x297420384190836 0xe6c3b240cf8fc2) (w 0x1fba289c7630eda 0x1aa63f387fb0736 0x574020c04111dd 0x57402084288d87)) (q (w 0x106323861b016e 0x1a3c363c15f0709 0x193c34286c3004e 0xe941d6839306ea) (w 0xb452e85a30727 0x15dc4f18606875b 0x57c1fd84cf0a6e 0x23c05b89508c9f)))) (q (q (q (w 0x168c1d283ad0852 0x21c0408a5d080e 0x1b1c21443ad805a 0x1a5400480b513fe) (w 0x11dc35586ad0082 0x297420385a3075a 0xeb601680870102 0x1144214808f12a1)) (q (w 0xeb4347c3a307b6 0x297420385a3005a 0x2040438007019e 0xeb40418416875b) (w 0x20721d6c4070107 0x1b1e2d182ff0c56 0x2d2c28a850d0bf1 0x188c17a8217043a))) (q (q (w 0x1b2c36380b70c3a 0x2974203802d0082 0x168c17f862b08ea 0x3a45604515825e) (w 0xbfc28a841701d3 0x11da37fc0cf080e 0x10435587698726 0x11dc1d283748eff)) (q (w 0x10431386ab0d1a 0x1a36214808f016e 0x1c37f83ad0fc1 0x1dfa1d6c081010e) (w 0xb40518a5d080e 0xb452e84070d1a 0xb452e84070d1e 0x16624b80588d1b))))) (q (q (q (q (w 0x1d8c3b288170b2e 0xc4603083108d1f 0xc3a0e8c06103a1 0x184394430f80c2) (w 0x1c2603087088dff 0x14c2394c06111bd 0x184497453180c2 0x1eb603088248eff)) (q (w 0x21aa209c0610825 0x1844b947df80c2 0x2006030889c8ffb 0x1dc240ec06112f9) (w 0x184190477180c2 0x4e03080128643 0x2182373c0610dcd 0x18400c482580c2))) (q (q (w 0x76030801c8033 0x20ba395c0610e55 0x1842fe482f80c2 0x20ce0308a5e8bfb) (w 0x2922109c0610425 0x184088483980c2 0x17fe03085fe8223 0x4323dcc0610f71)) (q (w 0x184595410d80c2 0x8a603082289083 0x24ea15ec0610579 0x1840d9484980c2) (w 0x213603088d68367 0x22d208cc0610231 0x754334406180c2 0x93c32489c5043e)))) (q (q (q (w 0x201c10086c30302 0x101c020869116c2 0x1a5c1c24669805a 0x2432686a310a7) (w 0x297420387dd0cd2 0x33c346842108ea 0x174c041464d8b46 0x8f2041c407030a)) (q (w 0x10a404780b70fba 0x21c0678a5d0b46 0x105c040808308ea 0x101c0c285d3000e) (w 0x15ec14285e8847b 0xd8c36885b90a7a 0x271434886970d16 0xac5a38385032a))) (q (q (w 0x1982011c0010046 0x93c32489c503aa 0x201c10086c30302 0x8c020885f0d22) (w 0x20c23a8a5d0b46 0x10842038417088e 0x33c1d687dd047a 0x20404385d3000e)) (q (w 0x21c06780a3030a 0x61404085d3000e 0x8e0c280870ec2 0x242c0c689b5043d) (w 0x2dea015ca5d0c3a 0xac4476821f03ae 0x23bc144857b0b86 0x190430e8a0b0056)))))))) (q (q (q (q (q (q (q (w 0x297430b8645001a 0x2dcc06f81e0831b 0x55c0c480750cca 0x15ec2e185f3051e) (w 0xc2a0c4ca5d0c46 0xa240c9812313b2 0x41a0cac599048e 0x76c03a80eb010a)) (q (w 0x6640cb84bb02ae 0x15ec0c485c30562 0xf1c1e4818d032a 0x27c3ee83af077e) (w 0x1904313841506da 0x2974016808f001a 0x18c4321869d0d1e 0x23c05b80410c4e))) (q (q (w 0xdb4016864d0852 0x29742d184070046 0xeb40438007019e 0x20c23a84730ba6) (w 0xfea011c1850102 0x91c159828f0bea 0x48c18582ed04fe 0x16643ee802b0326)) (q (w 0x20c23a809f075a 0x185c32288ef06da 0x168c4ff8a5d1252 0x33c016802302be) (w 0x174c0038081010e 0x6140438761030a 0x105c3ee83b68057 0x8c0af89290056)))) (q (q (q (w 0x101c067808308ea 0x297404380810b46 0x8e0c285d3000e 0x15ea015c24f055d) (w 0xac35a821f032a 0x189c2e988ef1216 0x297430b86450c3a 0x242c113819880eb)) (q (w 0xaa409c80eb0202 0x15ec35a82b1036a 0x174c03a81570512 0x191400686410c4e) (w 0x10a41e48a5d0c2e 0x189c5b0869d075e 0x8c234846f08da 0x10541b6809f0102))) (q (q (w 0x1c01680410cd6 0x61452e80870ba6 0x10a2006c5a3080e 0x101c00680b70cd2) (w 0x1c52e80870b46 0x204011846d0ba6 0x42c298400d830a 0x1cb43f387fb0f26)) (q (w 0x204011846f001a 0x134c3b2400d830a 0x15ea03ac7570eda 0xd8c340808393ca) (w 0x55c1c286910d32 0x2444ff862b0852 0x1d40068009016a 0x119c04385a3080e))))) (q (q (q (q (w 0x11bc23685d3000e 0x360c280810046 0x14fc2bb81ff051d 0x2160af83fb099e) (w 0xebc1df8a131215 0x204011846908da 0x19144778027082a 0x168c4ff89290c2e)) (q (w 0xb40af808714ba 0x3ae0c285d3000e 0x24a407583a70ca1 0x168c006815f13fe) (w 0x6142e9800714ba 0x23ac01184070cae 0xeba006c023080e 0x297431381030ff2))) (q (q (w 0xcd40c040eb805a 0x10a414683bf091e 0x3ac05b815d0902 0x168c20380410d22) (w 0x174c0038a5d010e 0x614040846908da 0xb420a8023001a 0xd8c35b857a820f)) (q (w 0x62434883848313 0x244315842905f2 0x101c0838009016a 0x11b42e980070b46) (w 0x204011846908de 0x26ea083c00d030a 0x6263fd87ef0b66 0x1ae41a082850af5)))) (q (q (q (w 0x195a0c6cabd143e 0x11bc0c48407020e 0x61404084670046 0x2ca40c68026820f) (w 0x22bc33a84810d46 0x106420d848308a6 0x168c2038189020e 0x1c2338a5d010e)) (q (w 0x11a4237846d0ba6 0x8c00681850102 0x105c59e848e820f 0x297450184570206) (w 0x106c2298650831b 0x27fc494818d0832 0x8c006810702be 0x168c20385d3000e))) (q (q (w 0x442006c18514ba 0xdb427984b70236 0x18aa011c4970b36 0x189c0ab80910106) (w 0x9e340802d004e 0xebc5a1869b0902 0x20e234846f08da 0x1fcc3ff810b0045)) (q (w 0x8e3b587eb0f2e 0x41e2f080df091d 0x21c1df83c70046 0x614040846f001a) (w 0x268c3fb4023882a 0x101c0118082831b 0x297404380810b46 0x3420a818d030a)))))) (q (q (q (q (q (w 0xefc1e381068047 0x8c00386330107 0x11a4236800d031a 0x8e20a81850102) (w 0x4e201ac0350f05 0x8c32b410783ba 0xa9c3314023880e 0x191432584950af6)) (q (w 0x10dc3d88601020e 0x105400389a30c66 0x11441008009005a 0x101c0c28081010e) (w 0x12542bd41398b46 0x27e41ba80910d0a 0x168c2038633086e 0x6140038a5d0102))) (q (q (w 0x1df20cac139005a 0xdfa0ccc767037a 0x20409c8195147e 0x614043802d0332) (w 0x23ba09cc4070b46 0x10a40218195807e 0x6f61008a0b0302 0x28fc0ebc3850851)) (q (w 0x1ab43238695037a 0xf1c45c84770d56 0x101c09c83a3074a 0x1c04380810b46) (w 0x4e60168415030a 0x1c8c39b839b0e4d 0x8c09c41e1823a 0x61420380071542)))) (q (q (q (w 0x12041c984288273 0x2042d18407016e 0x25440c28a5d010e 0x11444a8421f94ba) (w 0x168c20380a3043e 0x6140408a5d010e 0x10544d1802d0272 0x87e011800d0fc2)) (q (w 0xd8c34a81bd004d 0x1aac35686b10c8e 0x1b62013c02d08ee 0x22e43f041bd817a) (w 0xe8c1d283c7004e 0x2042d18407043e 0x340c28a5d010e 0x9e20a81390046))) (q (q (w 0x177c123859b1151 0x14343b38b550fce 0x9c55041398a0e 0x8c00687e1080e) (w 0x9e2df89a48047 0x11b452e80830d11 0x11540c2808108d2 0x20e2038ae5005a)) (q (w 0x87e09182150325 0x20a113c277069e 0x168c20384550272 0x20e0c2809f010e) (w 0x89c48e81c70221 0x1ffc0af810b063a 0x20c003876b0f2e 0x614043808108de))))) (q (q (q (q (w 0x8f6011809f001a 0x1802142c66d0edd 0x42c4c682270586 0x89c0b08950844f) (w 0x61452e808113a2 0x105c05480a3013e 0x10a2113c40708c6 0x186c1c08161032a)) (q (w 0xe9411341618c8e 0x584355808108ee 0x21c52e80a30152 0x58620385a3030a) (w 0xf6c2288a3f0851 0x58414241958746 0x105c0ca823d0046 0x20404380a908c6))) (q (q (w 0x1d8420385a3030a 0x58611e8185010e 0x11d42dd89670c65 0x118c20b816108e6) (w 0x5860c28081080e 0x2161fd83e10109 0x8f404283db0ed1 0x2c3402086cb0d56)) (q (w 0x118c20b80810c4e 0x6140438a5d1406 0x8c0af89ff1252 0x8e20385a302c2) (w 0x101c01184630271 0x27c0c280870b46 0x8e006823d0fc2 0x10cc3f14085921e)))) (q (q (q (w 0x4c37641398ec2 0x1c47580ce82c3 0x21c0408407010a 0x3e2003c023030a) (w 0xc5414c829d094a 0x2542011c2550186 0x18042f083c70902 0x118c16d8199082e)) (q (w 0x168c20380a30152 0x61452e80870102 0xa2c0c94085800e 0x191450f810705ea) (w 0xf6c30b86230852 0x1aac2b98477100e 0x10430085dd0bc2 0x2a423189a905b6))) (q (q (w 0x2042d184070146 0x1c0c28a5d010e 0x268a020c0850106 0x106020808388c6) (w 0x10404285151541 0x6140438081080e 0xbf43324041800e 0x106020890e810b)) (q (w 0xefc051848101d5 0x115c2478419082e 0x21c2d184070206 0x11a423687f714ba) (w 0x61402083ad0102 0x1a92003c00d000e 0xfc214400d8432 0x123c0068181032e))))))) (q (q (q (q (q (q (w 0x212c2f0815901be 0x12a410081270946 0x11a45a186930c3a 0x168c4d48a5d08da) (w 0x61404080870272 0x1c42e80a90146 0x260a006c407082e 0x16ec58688b904a6)) (q (w 0x101c20b89a9001a 0x297404380810b46 0x203c0518007030a 0x1062ea8982801b) (w 0x3604184630019 0x9c067c8ed169d 0x297430e849b0a36 0x297430e80ce820f))) (q (q (w 0x15bc17185de819f 0x41c4c284a7019e 0x1a7a067c5a30402 0x20442e84a30f62) (w 0x2a40678a5d0c3a 0x118c20b89190146 0x340038407030a 0x56623185e0820f)) (q (w 0x39450d81f701b1 0xf5c1f1815901be 0x18743308157020e 0x9c093808114ba) (w 0x33c25185a3093a 0x61448c80a30152 0x342318407082e 0x35440340e5800e)))) (q (q (q (w 0x2a406784a301ca 0x118c48c84170146 0x20c003800d080e 0x101c0518418801b) (w 0x48c1768276819f 0x18742688201050a 0x29742378b43137a 0x12b44de40e588ce)) (q (w 0xa2083c5a301ca 0x1a7c30e82010246 0x394083847308ea 0x168c1b8836f019e) (w 0x61452e80870102 0x106404f800d000e 0x33e2038417080e 0x2405a86f903ad))) (q (q (w 0x6040fb866481cb 0x10a4127828d024e 0x201c0ae82010952 0x1a4c072861d016e) (w 0x11b42348b430cea 0x1d43b541078b46 0xac4898a5a80eb 0x168c249884702be)) (q (w 0x65652686e682b3 0x1f840c382ed0b32 0x5643c680750216 0x12642338185080e) (w 0x1d20acc67b00eb 0x6040fb865d0cf2 0x93c146812707b6 0x57410084a90852))))) (q (q (q (q (w 0x1a4c30e80b7100e 0x41c05185a302b2 0x105c1b78a5d06e2 0x33c00384070832) (w 0x6140408087001a 0x49c1828a4e80eb 0x574100824f051a 0x1a7c30e80b7100e)) (q (w 0x28c03a847308ea 0x106420b837106de 0x2042d18407019e 0x1d6003818514ba) (w 0xa43f48039131d 0x42c3f08b670eee 0x115c24c878d0ec2 0x340038185010e))) (q (q (w 0x115c03a402980ea 0xeec09686f88073 0x101c24989390952 0x33e0038a5d0b46) (w 0x111c00680870c7d 0x5660c280750072 0xe40aec00d0fc1 0x91c09182788303)) (q (w 0x18720c3c8070402 0xedc20d837101ca 0x118434f8693030e 0x10bc52e85a3080e) (w 0x11d4003802900ea 0xbb40c2808102b2 0x21c3b081810b32 0xe43c681850072)))) (q (q (q (w 0x124c4fa857a8053 0x10a404889b316c6 0x19d42d18a3f01d6 0xb1c581403994ba) (w 0x1d3c4fe40758d72 0x40c03a857b0cbe 0xe40048201093a 0xdc41b78b430cea)) (q (w 0x168c2038419082e 0x340038a5d010e 0x204234846f08da 0x2622b8029030a) (w 0x105c1b8836f020d 0x1c52e8081080e 0x2622b8009030a 0x61400480870271))) (q (q (w 0x33408486f28073 0x954061803304e6 0xce2cc81850eee 0xdbc23a86750932) (w 0x1f8452e8473082e 0xa420c809f0072 0x340048007080e 0x21c3b081850102)) (q (w 0x57203ac009030a 0x14ac2f540e58012 0xc7c069880103a2 0x1dc07c80f3064a) (w 0x2c437986e30212 0x19d40198273015e 0x1ddc38f80c308c2 0x119c52e8599088e)))))) (q (q (q (q (q (w 0x10bc00480070932 0x614040847500ea 0x1d8407280290072 0xce0048185010e) (w 0x1eb201cc01d0db1 0x1f6c03ac60d144e 0xcc0408467019e 0x21c3b0871f01ca)) (q (w 0x34e00487e3030a 0x7cc2548b790c9d 0x3ce3d688010fb6 0x168c3068a271042) (w 0x41e3f1871f14ba 0x183451380f3106d 0x28c083846507a6 0x166406983a9085a))) (q (q (w 0x168c38f87610fc6 0x2042338a5d010e 0x106407280330012 0x101c0c2841706e2) (w 0x6437040d3800e 0x1d2079c013003a 0x1f6c3f1871f08ce 0x10bc06780090ec2)) (q (w 0x20401980e501a6 0x1b1a004c185010e 0x29741b8836f16ae 0x20423a8473000e) (w 0xa400482ff0c56 0x1d62d18033030a 0x1d420b80e90835 0xa4019800905fe)))) (q (q (q (w 0x211c21d4009880e 0x1c04084670312 0x61404387670a12 0x1e00680090fee) (w 0x1c006c46f0fb9 0x1e0c280810012 0x2a405183810c39 0x217420c869f0852)) (q (w 0x442004c5a3080e 0x1c38080298216 0x1ce203acac70067 0x21e00380818156) (w 0x21a067c249100d 0x1d64078075158e 0x18741bd80b70851 0x123c1fa80a30742))) (q (q (w 0x1b452e840701fa 0x21e2d180070e7a 0x7bc200840300e1 0x50401e83a104ee) (w 0x30421486d706f6 0x21c08b80b3017a 0x1b404f8407050a 0x1c39e85030b46)) (q (w 0x1c60558756807b 0xdc41b78b43007a 0x101c57286cd06da 0x1d43c6879714ba) (w 0x1d60678a9e807b 0x140c0d781410eda 0x2f406086db047e 0xebc0368035019a))))) (q (q (q (q (w 0x2b94366836f013e 0x2974203846d08d2 0x1f8c08580070ea6 0xd601e87ff0f32) (w 0x50c27f859b1505 0x21e0b68728807b 0x34e00e801902c1 0xd4c1ac82330621)) (q (w 0x41e29384b281cb 0x2020acc4ff027e 0x101c3a984190066 0x2bec3914033800e) (w 0xca0aec11f0236 0x2ac3b64161958e 0x253416184b88303 0x61e0a1859b156e))) (q (q (w 0x1fb420b836d0302 0x101c04f81610ffe 0xce4078033006a 0x30c030c32900c1) (w 0x20a42c7860482c3 0x6262da80c30652 0x105c1b6818700e1 0x1e5c3c7809f080e)) (q (w 0xd401980070e7a 0x95c1144033901e 0x293413b827b0dfe 0x8a201ac59905da) (w 0x39642a80e505ce 0x65e30787050216 0x3920ccc22906ad 0xa0404040e58c1e)))) (q (q (q (w 0x1c040858419013e 0x2063078007080e 0x65a01aca890069 0xcc040803516d2) (w 0x3040a086da806b 0x9ec08b827704b2 0x1d4c2cc82ed1512 0x604040c10b000e)) (q (w 0xd60198035101e 0x2aaa0cbca591039 0x80640081d78656 0x289c0cb858b04f6) (w 0x27cc0cbc5990b8e 0x1c43cc870d0ba6 0x742038c80f013e 0x119c03842198656))) (q (q (w 0x2072019c0350066 0x9dc2c5813b1596 0x210a01ac59904f6 0x213c30540718afa) (w 0x1d2113c58f04ae 0x2dc4e24075880e 0xbf431583410c3a 0x2a74332423d8b46)) (q (w 0x9ce11e825393a6 0x20ca140c7510e76 0xb6c3bd85e10a2e 0xdec2148a3f0e0e) (w 0x1b428188770742 0x168c20387810ef2 0x3aa142c02d06da 0xdec214808f016e))))))))) (q (q (q (q (q (q (q (q (w 0xa1403685030742 0x168c2038281007a 0xa06016836d013e 0xa02142c9d51641) (w 0x12145a186751146 0x119c00383f5077e 0x26b4407846908da 0xcc0ce8407082e)) (q (w 0xa2e25181368503 0x2d0c1348b370c92 0x17842ee83c70ae6 0xa9e3a8873905aa) (w 0x94c1a181f70679 0x1e04157c2d50553 0x94c3b542b18eaa 0x26b41588075047a))) (q (q (w 0x203c2038417005a 0x5d4537876484a7 0xca441382db02aa 0xac62da876b0186) (w 0xebc33a8253039e 0x119c1df84851686 0xb4153846908da 0x101c20b89ad101e)) (q (w 0xcc140819d000e 0x94e0818272833b 0x9a2139c03d0fd5 0x19d412942818ae6) (w 0xb4234846d1686 0xdbc0c387ec84a7 0xdb44d6809f04a6 0x1ffc3a98407082e)))) (q (q (q (w 0x1d45038ae8830f 0x1ffc3c181870eda 0x105c4078007033a 0x11b423489ad080e) (w 0x1c1c07541878066 0x2bdc3fa80a30012 0x1d4c58280c30fda 0x98412a89bd033a)) (q (w 0x105c407809f000e 0x11b423489ad080e 0x94e0c382830066 0xabc56681050df9) (w 0x6743ff876d0186 0x94c1538187013e 0x105c4d6880f005a 0x61e0038033080e))) (q (q (w 0x1db433a83c715d1 0x94c0ce81870ffe 0x11b42348417135a 0x1d1a0c3c033080e) (w 0x3f408b419d800e 0x188c154819d04a7 0x2cc04780b705b6 0xb404f83db0852)) (q (w 0x203c20385a3082e 0xaa6333869c854f 0xa9c4e882db0c01 0x29740c380330eee) (w 0xabe0c387e1054f 0x101c20b83c70731 0xdb404f82730567 0x9ce203841706de))))) (q (q (q (q (w 0xabc13982b30ea1 0x9ce4078033000e 0xe600980190071 0xa9e01982b3054d) (w 0x9a458781d50675 0xace2638168855f 0x106415380ab0ed5 0x1d4a139c40704e6)) (q (w 0x9cc00382a79146 0xc8400487da8617 0xf6c21089ad00da 0x26139830b030e) (w 0x21ec0aa841f0fb5 0x2421480b315ee 0x101c1858255030e 0x61c3f185a304e6))) (q (q (w 0x2445187ec8013 0x203c04f830b160a 0x10dc44f400984e6 0x1772004c0330012) (w 0xc2e25182818502 0xc863b08ae905aa 0x132c25a84f30e95 0x9a41ed83e10246)) (q (w 0x18042b9856f13a2 0xb5428b83c70bba 0x26b439c874915d2 0x105c004832106da) (w 0xcc0c385a3080e 0xac43b64335800e 0xcd4019800908ce 0x26dc09b427384e6)))) (q (q (q (w 0x17742b98b3704d2 0x9cc57482d5078e 0x105c01680090642 0xcc0038407101e) (w 0x260c387e1030e 0x4de27f85230969 0x44c1a181d50f39 0x201c2bb824f1096)) (q (w 0x40c051823d01d6 0x203c01680070e76 0xdbc5a1846908da 0x29742038033082e) (w 0xe04405877a830f 0x18340cb427386f6 0x1dec27d886f0563 0xfd413984290e0e))) (q (q (w 0x40c051848f01d6 0x105c1b6809f00da 0x9ce2d18407101e 0xb0c091879d0685) (w 0x15dc127827b04fa 0x8f40758807048e 0x242cc81030146 0x11b4407802d013e)) (q (w 0x105c1b78b4308d2 0x8f652e84070066 0x61c11e82730f05 0x11a4236800908ce) (w 0xefc34441878066 0x297411ec103091e 0x105c016846908da 0x61c019880f080e)))))) (q (q (q (q (q (w 0x47c08d827c830f 0x166404f82b104e7 0x166413981968643 0x119c19087e2832f) (w 0x61e40781870012 0xa9c0b68325165d 0x27c13d82731002 0x9542cc8007101e)) (q (w 0x3720c3c009030e 0xcac51a40dd8c1a 0x73c3aa42a78b66 0x1d941bd880a8643) (w 0x2dc28783f50852 0x1ce4075848f00da 0xebc03a81030146 0x297400385a306de))) (q (q (w 0x61c20c841706da 0xcc234846d080e 0x28c0e787628147 0x28e01981870642) (w 0x28c24c802d0479 0x105c52e846d08d2 0xce20380330832 0x61c20c80ab0ec1)) (q (w 0x5aa019c033080e 0x26004803308ce 0x24019c8bb0ed9 0x2082004c407030e) (w 0x22051c60d0402 0x45c3a340eb88ae 0x1c7c05187e0830f 0x24223846308ce)))) (q (q (q (w 0x118c004420181d6 0x2422b8760847b 0x31442c40098402 0x8ac11a81d08403) (w 0xcae28181a90643 0x119c073c60d01cd 0xcd611e80eb0fc2 0x2b0c3c6810b01c9)) (q (w 0x1c7c3f083350492 0x1c11e80eb0e8e 0xacc2bd40098012 0x166c0a188d4847b) (w 0xc9418f81d08567 0x3ac00487e2863f 0x27c129848a8013 0x40437440eb901e))) (q (q (w 0x1cf4245810b1666 0x115c2038419013e 0x2400389490166 0x252405980ea866b) (w 0x159c103880081d7 0x14a42008b1f0bca 0x11f44c942078b32 0x15242b1436388f6)) (q (w 0xf3417488010642 0x171c29485e30bca 0x24075437f8b32 0x1baa19ac457066a) (w 0xe4e1d081050806 0x1560b7807b00a9 0x108c03dc0451029 0x2c6c11286828733))))) (q (q (q (q (w 0x2453b8334844b 0x1d8458287d8866b 0xea609184a68747 0x42c407809f022d) (w 0xeb64a480b30f1a 0x111c41184630fc1 0xcd40ce83ad0f1a 0x67619a87610012)) (q (w 0xeb62038ad30831 0xbf417a81f5051d 0x254428d8661075a 0x17842ee83c70ae6) (w 0x23c05482db0c3a 0x297420c841713a6 0x101c2d18423008a 0x2c7217ac4631292))) (q (q (w 0x65c1bf847b08fa 0x27c0cbc71f0c1a 0x101c3a387e10832 0xcd40ce82f5000e) (w 0xdfe19a87610012 0x65e00381970e8d 0x17402a88011041 0x65c05780b10dc6)) (q (w 0x2524059842306f6 0x101c3a3871f0fc2 0x15622380070b46 0x1520cbc4890f01) (w 0x2419a819d05ea 0x15619a876106fe 0x42c07289750fc1 0x1c3a384070f1a)))) (q (q (q (w 0x14cc2f540e58e3e 0x11f41618585163a 0x39c53a882908f6 0x1c7c03085c70f46) (w 0x106c22387770166 0x24443f088150832 0x101c2d18423008a 0xcd44a480070e8e)) (q (w 0x394562800900aa 0x2bda02ac055066a 0xb4c53a40e584ba 0x742073c04514ba) (w 0x1154075419d861a 0x1ffc22b808085eb 0x1d4c00487e305ea 0x1543b68799000e))) (q (q (w 0xbd647f87e28103 0x1f8a040c0550102 0x154004808114ee 0x2bdc2c887408013) (w 0x40450c405589f6 0x1d442cc8a728103 0x17c36482590102 0x2ccc06686e900ca)) (q (w 0x11bc4a480b30216 0x1d1c04f80070e72 0x23f43a34065800e 0x1c39e800700ca) (w 0x27ac39940658012 0xc1411e40818236 0x8f614882930be6 0x1042bd84c30d45))))))) (q (q (q (q (q (q (w 0x17dc15287d30556 0x130c5b140418b76 0xd745a042ab8af6 0x168c21185f707ba) (w 0xa1c1554335880e 0xf7433a8041066a 0x108c2fb835d008a 0x252422f844f0836)) (q (w 0x101c2dd8941101e 0x61a155c0090b46 0x1c13b81411476 0x11bc4b281878216) (w 0x11bc0c343358012 0xbb43f041878012 0x27c19a818706ff 0x61e487800908de))) (q (q (w 0x11142808229035d 0xab43bf43358286 0x11bc08587e1075b 0x1f8417681870012) (w 0xeee0c3800908de 0x1ccc48e85991499 0x1940c383bb038e 0x61e004846f0f1a)) (q (w 0x12bc1ac8233061d 0x11bc0c38760838f 0xc4c0ce41878012 0xeee22b80ea833b) (w 0x68613b81a1069d 0xbdc05980cd12ca 0x42c00489411292 0x6821e4c065030e)))) (q (q (q (w 0x46c05980cd061e 0xdfc4a482770276 0x61c08583bb0792 0x1c7c1d641a180ca) (w 0xdfe1dd87e10776 0x8a40b7805d0349 0x247413a87330db2 0xaac1bf82ed05ca)) (q (w 0x68404f80af0162 0x6860c380650216 0x61c03283bb0f19 0xeec3b041a18342) (w 0x1960d08065030e 0x61e0b488530cb1 0xa3426481fd008e 0x11d420384290bd2))) (q (q (w 0x168c003800905fe 0x245548064808f 0x13240fe81868343 0xbfc2b484d707ba) (w 0x101c2118045000e 0x61e00489490b46 0x68600381a10e8d 0x126c2bd80910cdd)) (q (w 0x105434489d31172 0x101c33a85bb005a 0x2a842dd89670b46 0x297423a8473080e) (w 0x246487800900ca 0x5b413ac31f165d 0x9544dc88e51002 0x1f843bb859904e6))))) (q (q (q (q (w 0x242378091051b 0x4ec18f40918342 0xaae400820111aa 0xdfe0bb84f50355) (w 0xc942cc80170555 0x1ddc3f086e30402 0x2bc058890f0403 0x242378091013e)) (q (w 0x94c19e40918342 0xdbc3ec8ab70586 0x189c1d783b7082e 0x2cc52e84070152) (w 0xf43ec4253816e 0xf141d7862706e2 0x94c407841b06da 0x18ac0d0846f080e))) (q (q (w 0x11c05b85a305fe 0x11d452e809100ca 0x2bca01ec00908e6 0x12dc0d587db0922) (w 0x166c0a1850106fe 0xdb4371805d0fb2 0xf141d7862706e2 0x2bc058880f0836)) (q (w 0x108405b803d013e 0x24417f80470c56 0x11bc239847514ba 0x168c0048065080e) (w 0x11e580803d8342 0x1dda048c863115d 0x113c4e542538746 0x94c1b8828d06be)))) (q (q (q (w 0xf1420385a30846 0x2bfc089833e84a7 0x124c2b4853b124a 0x17c40b389208227) (w 0x124c2bd81130602 0xf1405c83b30126 0x19545b180938892 0x123430483d50c6e)) (q (w 0x94c224811701fa 0x11c407841b078a 0xd7c05989ef000e 0x168c2038423008a) (w 0x24032803d1292 0x118c10040478342 0x2bc058880f1552 0x1940d08047013e))) (q (q (w 0x50c56d40478012 0xf40c380468173 0x11bc3b0403d80ca 0x44e01e8009008f) (w 0x1d943b08b110121 0x1c39c875900aa 0x1141bd80b30eaa 0x252420d808f0846)) (q (w 0x101c2d18009082e 0x1d82048c03d0226 0x1c39c841501d6 0x140c1c9809281d7) (w 0x196c036804513de 0xdb43b088af0c7a 0xdec02a876506fa 0x203c3ac89490166)))))) (q (q (q (q (q (w 0x168c203842301d6 0x24400387390eaa 0x24032803d0226 0x154023818680ab) (w 0xf60048065007a 0x42c3dc4055955e 0x1e3438f87e100cb 0x24e4d5833a8123)) (q (w 0x1f6a075c9110079 0x2bdc31386890a1e 0x9c4123824d005e 0xd741d782d31586) (w 0xf1401e80c30122 0x11bc23a8473082a 0xf40758b690012 0x24237877700aa))) (q (q (w 0x774017828a80ab 0x24616a85db04e2 0x1c23780550e8d 0x18742e240558012) (w 0x106c20b80a5015a 0x104048830681d7 0x19cc33a86490cf2 0x259c20a844f0b8a)) (q (w 0xf7407581ff0b76 0x2ab421180450872 0x2b5a020c4070b46 0x2cc415280a5015a) (w 0x7fc02088110832 0x25242118439008a 0x101c2dd8941155a 0xf400480070b46)))) (q (q (q (w 0x1c74420404180aa 0x108c0528b768123 0x101c55689490836 0x3ae02a803d0b46) (w 0x101c2d180e70845 0x184c1a840e79292 0xc5443487fd047e 0x2cc38f87e10f1a)) (q (w 0x252407580e708ae 0x10602a8041007a 0x10602084570eed 0x168c02a83991291) (w 0xf402084070832 0x101c45e87468083 0x1060038041007a 0x1a5c2bd84c70709))) (q (q (w 0xa4c14886590be6 0x15623a8421047a 0x9b41e2802f1649 0x10a405a80ab0836) (w 0x168c239847500aa 0x101c0678249000e 0x10401e800914ba 0x198418285c080ab)) (q (w 0xbc0ed86270c3a 0xf1453a826d054a 0x252405a8787082a 0x9242d18055117e) (w 0x2452e8407019e 0x101c45d8041007a 0x342fb4009807a 0x24284850d0b46))))) (q (q (q (q (w 0x5d426687ee801b 0xf6285850902aa 0xf4020c3290535 0x16d4003874d0b46) (w 0x1df412a800d0ff6 0xa7a02ac0090ece 0x168c4a480b3007a 0x39e00380090e9a)) (q (w 0x2b52075c0830011 0x283420d87e7013e 0x9f41d489508227 0x28a0b3c09f005a) (w 0x111c23387fb0e5a 0x44c0b3880f0147 0x141c07587f70b32 0x1c3a687ab074e))) (q (q (w 0x944123800d0ece 0x24285850d0af6 0x59e20385a300aa 0x2834089859b0fcd) (w 0x1064400891e8227 0x171c2cc80a3054e 0xe043f780eb0fee 0x1cb40b380b70852)) (q (w 0x119c02a800d0ff6 0x142c286857b048e 0x243b385a3080e 0x1f9c2cc80b8801b) (w 0x13ec04183710fee 0x13341b687ef10be 0x91c14484230226 0x252405a80b70af6)))) (q (q (q (w 0xeac28685a3080e 0x343d5850b0a12 0x243a6876700aa 0x16d4020400d800e) (w 0xf43ee846f0ff6 0x9243be80070e9a 0x142c286857b048e 0x2420385a3001a)) (q (w 0x39c2da87fa800f 0x91c28480070bee 0x168c2bd82490efa 0x3428584070a1a) (w 0x151426d40078012 0x148c27f84b28013 0x252c43e81d0801b 0x6bc10188010e32))) (q (q (w 0x1b4280803d8356 0x2f436f40418286 0x18c02e86d880ab 0x50c437803c8107) (w 0x95c09d81d0807b 0xdaa051c27b04ee 0xf4006806300ba 0x2e60a184e109fe)) (q (w 0x39e29283770969 0x15240d682090c0d 0xd417488010642 0xf4c21e8464806b) (w 0x24e180809281d7 0x1372089c0c10379 0x162425b41678a6e 0x30402a41878afa)))))))) (q (q (q (q (q (w 0x30405e86da80ab 0x2d0c0ad88be8343 0x146028836682b7 0x6ac0dec2030305) (w 0x13d45754201835e 0x8de1618236847b 0x147a129c1fb1341 0xfc424342898696)) (q (w 0xa36085899e8517 0xa6e08d811d034d 0xaae1c0837d1649 0x106a0b3c37b02cd) (w 0xc961368b5d005e 0x2c4c12d891b0ad5 0xd2e2298688867f 0xc9420d84190006))) (q (q (w 0x6000834a864b 0xd2e17c82fd15ad 0x662042c2f90109 0xbbc1738199861e) (w 0x321aec10b038e 0x584414813f0b22 0x320b0c5970186 0x4a45bf400d8236)) (q (w 0x180c1f988fa86ff 0x45438843818b8e 0x14ac188411584e2 0x1a0c29587de8727) (w 0x1a0c1c988368733 0xe9e2a185648747 0x165c25883771669 0xeae02f80cc8753)))) (q (q (q (w 0x157a1d6c20309b9 0x17fc2a086830726 0x125c29183a88727 0xde40a684b68753) (w 0xa2c54f86988767 0xa2e2d184070832 0x15442be858109b1 0x16e407e83550bce)) (q (w 0x2c542fb848d05ee 0x10ac5b183dd07aa 0xa2c22384530892 0x22944a4837b008a) (w 0xd562d1840708de 0x20e41bb83ed1091 0xede25984b10b92 0xeee3a384ed0fb1))) (q (q (w 0xf26272855f0a46 0xea627283a90775 0x1c8c1e6c59715a1 0x46c090870109da) (w 0xd541d443d389ca 0xd5600384e514ba 0x20e42a288bd0791 0xf4c1aa82e70ffa)) (q (w 0xd721aac007080e 0x13941e4c06d10de 0x6b21aac00706aa 0xeda1f1c86f0452) (w 0x165c4a2870b0b1a 0x22f43ed43b78a46 0xd56203835507db 0xe4c1f8c9cd0fd9))))) (q (q (q (q (w 0xfce27283d3076e 0x13b42af85230fd9 0xe4c3fe87530a8a 0xb9c27283d31072) (w 0x10862a68a4087f7 0x21ba1f9c3fb07e5 0x153426d43fb80da 0x13941e483f28857)) (q (w 0x1ff441c8850885b 0x21c4291894505ce 0x10ce2e3872709ca 0x101c1aa842d07d9) (w 0x13b439c4355800e 0x5e41d443ed8ec6 0x6540f680fd088e 0xf4c1db83ed0b32))) (q (q (w 0x6561aa800709ca 0x7b641c85450abd 0x1c141f687fd0a46 0x13940ca82e705da) (w 0x5e20cac355000e 0xf240ca43a988ae 0xf8a0cac00709ca 0x21c2216c84d00da)) (q (w 0x10de39384e5076e 0xbb421b835d0e95 0x1c0ca87270eca 0x10cc3a5419586aa) (w 0x20da1aac3f30fea 0xf241aa40eb81d6 0x65600384e5032a 0x23c05480450459)))) (w 0x10644528949090e 0x8b622b846f080e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17614299425298978950484433854215503879),(2,10779756650938334606390874889960962898313741484036),(3,6980034645),(4,9076843046387410395302),(5,9445881489759424290976),(6,9335151505515360886947),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(17,8191223664072585445536),(19,4612217497064990793783),(20,140200686035106),(21,4353872999242873102374),(24,103366240837765),(25,9371756706652786171986),(26,42540468506034024875989613248339148936),(28,1135026966690889852),(29,604186074354943536044875022504),(30,9335097462316812542088),(32,1139536611954204834),(35,810717758291107892),(40,74356280534697629862477956),(42,100065692647478),(43,617050326775963686),(44,1099008066954502340),(45,936845490254913671),(48,9408663730893022838934),(50,139101174423714),(51,1040424433796546693),(56,135802303979668),(57,108313439215748),(58,123615875171906914477318165),(60,8781695141208258961583),(61,3136266277794537988117),(63,69827377856572),(64,869295345544487036),(65,1135000024628928636),(66,14905446628856175190060),(67,58337644489923968843964578),(68,3006791),(72,348491185633619225716220577145691166810274),(73,4686022498752313917487),(78,572017632124526614),(81,73751411787511295856885908),(92,1139544861512736937),(93,84024698282161779601981458),(103,391858251249393671),(105,981897982156111924),(106,68726725247027),(108,37783285780997898615840806),(109,8117378109642684268596),(110,1148557008570138820),(114,1040432130579153043),(115,127558718431396),(116,51131653275669),(117,77380661434358720162930876),(121,1035947774888738918),(123,135252682399907),(131,9003056068993060544676),(134,7121298999747663904913),(136,1148524019999588512),(137,138548599619708),(138,5192923322689463487414233655967764),(139,92919471194260),(140,77078356160925530878091426),(150,3837377684775725506565),(151,38387232159450402621153321),(154,722988418740655753939327975428),(155,1139536612960837796),(156,69275675443252),(167,810742502202318980),(168,572010485164728400),(169,1040456870329131143),(172,1099004218327802025),(173,4415991295129868275898312370162379153385906182),(174,99516742271076),(176,9408979014203959746722),(178,4353900032387388465159),(179,1044962118283944007),(180,10847144907794660253702),(181,140204712902839),(188,572010485164728352),(191,819750800968704134),(192,1144013269855019029),(193,1035927981531652230),(195,1112516666678870180),(196,140754602934455),(198,16912310364),(202,77380587377090573258907733),(203,9297839136966555172918),(204,77378373736312819101745312),(205,35665710034617308832768041),(206,869299743725289634),(207,91816603738213),(208,139648111247486),(209,68726725238869),(217,631425590922509368908993396908),(219,38387748641262869798314016),(222,1035927981732978822),(223,1806001728584532012),(224,138551150149807),(226,2393537278867217863065048172249092),(227,9445602263832808669344),(228,9445881510650816422063),(229,121502545199169),(230,9003038032051945513128),(231,53332018733109),(232,102266259734690),(235,140754602934447),(240,89618654216292),(246,633896635297801651700169564322),(256,70126183859670450447646854),(259,77380587633865028164559010),(261,119989097627488584571437060),(263,626473226745202394264494555204),(265,1153027619626958993),(268,1148522920823586978),(271,797227850733527078),(272,9335115478367811158180),(274,77078356093374280413667381),(275,631423777164660392066855305378),(276,869296994543542434),(278,4685932415216371015746),(283,869291495843684413),(286,8523427186985137373320),(290,38085258972469627871150124),(297,38085074315869460290175015),(313,134152566628500),(314,100616858026146),(315,103366241058964),(320,563000534983155748),(322,5963320608758734235036160794886167),(324,32947139744644019507281964),(325,2069045968353243100729199479398406),(326,140750441865392),(330,2576168112700570624422407651729452),(331,119989023840511190087385094),(332,104465886920854),(333,127555161366691),(336,1107989974220185750),(338,572022030170824763),(339,1148555359436914863),(340,32040297805993102333558828),(341,2150190460839210870385628521054212),(342,141304223498304),(343,16616688747296235092697038377055305734),(344,9408979010355534774420),(345,1031427681043259561),(350,869298093988085922),(356,68726725025851),(377,8560104498502420471974),(378,1143983580423823413),(381,14905541226988472623148),(389,37782953708079374922121269),(391,106115691282594),(392,1148524020670759074),(399,105015642783906),(400,102266461036706),(402,1182075624587606478117804563396240571059306502),(403,68725181653069),(405,6862949995027451101320),(406,68723436593188),(410,8449478080004202184840),(412,1153061709118496958),(415,631419546256333135290557579426),(418,9445881521099197178046),(419,53330676514864),(421,2150098845719631841347876782391300),(429,80273342496835),(430,1153060605781156002),(433,1148540514217754688),(434,887298196832829572),(435,896305396087570564),(436,14631461010),(437,124804368744580),(441,3099395315889445421062),(442,1459221259950268420),(447,21103644531929143198848045331077283846),(448,9445881522749001294014),(449,1468220762757849094),(450,1468229558850871302),(453,574473699137772625688639185032),(455,454899300049502253),(456,1062975419496824969),(457,77380661434352123629805730),(458,53330676531248),(460,9408979018605227597986),(461,140203236565158),(465,633902378470266639970897199266),(467,9445777927860393730224),(468,572010484829167648),(469,87970997764231),(470,8781695141206178537647),(471,15053020595190753755202),(472,923326993851793540),(473,9003056068993060610181),(474,932334193106534532),(475,77380587552798584799199394),(476,986377388634980484),(477,125355600715872),(478,9445881521098123124919),(480,53332622811168),(484,1153060608398598313),(486,1139538264443338916),(487,1153052362061488304),(488,35737148137504),(489,139099496538217),(495,2474746158441767312161170423955500),(497,8560158547195238596744),(498,38387453479846891496267846),(499,1035925232349929606),(500,77380034150470326601253037),(501,1153061706366836926),(502,1026919682362122292),(504,1144039660952993897),(509,15570641059),(514,9335097462319832539309),(521,105015844151461),(527,56631627399206),(528,9408979015304142635183),(530,51682885550102),(533,77078097843478997297914022),(534,8560329687830510272681),(538,52232909922324),(540,572025880072536158),(543,74357940935342691024781490),(544,139652943691931),(546,1031430430090764457),(572,311992929939422362203222278210),(575,4353873005292334759986),(596,463926292795170823),(599,140750441922748),(602,1062977070777794724),(610,3837386668332997222408),(618,633902378359536635932738773170),(619,4686004471159463534630),(622,1071984270166769830),(624,125906229469331),(642,4686036009552672604239),(648,140204712976567),(649,6641575533349660557364),(655,1639370194458083372),(656,1639378441399271468),(662,1148555905367113890),(663,76473561146694288360972484),(666,34088551882790),(670,1648378493358686254),(671,1648386740299874350),(675,140754602811582),(677,1148545463832297679),(692,69826371108926),(694,140203236565190),(705,100617059377302),(718,17613609726801645310645872814238875652),(744,74357940935341590908985522),(747,262474119626695511910847709250),(758,51682885394454),(766,9408947485158948569250),(767,1148544911525945506),(768,68725584339004),(771,1153061708313116862),(780,869298094457880736),(781,1769950938648330244),(782,1787965337157812228),(783,1153027620096827559),(784,1751958533056086060),(785,1823994134176776196),(786,1148524020133937302),(788,468429892288651341),(789,531472588946726931),(790,127005875388591),(791,32040223973969267557703684),(793,32040223973969267557703701),(796,9261364533069216522436),(797,69827176415294),(798,3350807),(804,3252517),(810,3252519),(811,53332018872388),(814,1769972931565568044),(816,1783483730447679532),(818,1819512527466643500),(819,1842030525603495980),(824,14352044320389790793794),(825,14499618272979467206722),(826,14942340130748496445506),(827,179776997064803),(833,140204712976574),(835,3219781),(842,3285319),(847,14610298737421724516418),(848,60480052568102),(849,222108194734179),(850,32039854998555396720312336),(851,3318097),(852,747666814557536356),(855,80273342496875),(857,31435797989182994966487072),(858,15053110685878018850874),(861,436900847075958805),(864,572025879535558743),(866,2990417),(871,1026900988382969956),(874,80273342496852),(875,864771401797632064),(876,1134987379439861884),(877,1143994578694602878),(878,80273342496854),(879,819735405523927094),(880,1035908187637710950),(881,80273342496864),(882,4353927053985890770982),(890,1035953268285317136),(897,46732935602212),(900,1040435979809554582),(901,1153060608197230779),(903,127005338443912),(905,3837377668281373466665),(906,15053034108739421585474),(912,59380540940324),(914,68726255427661),(916,869298644079460514),(917,9408979010355669147810),(919,35737685065760),(920,1148544912331382946),(922,69822679752751),(928,8560329705973257527465),(941,32989040254996),(952,9408663734191759048854),(959,1153027620096721056),(970,69826371084375),(974,17282012711237326575327518455906025508),(976,9445881513402213130416),(978,9445881513402145570985),(979,47834460635158),(980,6752319061932744146996),(983,633902377658542324192136994978),(986,454896551270432809),(994,5132053815797784654234915712122974),(1007,1148522920622260386),(1016,3689691126247949647876),(1022,1139516821281816738),(1024,1139514621721690274),(1025,572025878461734974),(1026,531476438915391510),(1027,391858251249369095),(1028,69825297276990),(1029,8523332619641111781512),(1030,531458844581601302),(1032,69827377725500),(1033,10134519892),(1034,3136189716049103593478),(1035,1067452076055625780),(1036,130300450209876),(1037,4353927054535982620742),(1039,1148553160883421371),(1040,1148557007965880501),(1042,633901773675207329297907171490),(1044,140200014921878),(1045,9335151507164830122180),(1046,30240126828564),(1047,77380587633839737786450082),(1048,1153027620231151785),(1050,53332018757652),(1051,9445881522748867313852),(1052,106115355779234),(1053,572024229194113079),(1054,125351372841056),(1055,69827377872958),(1056,633901773896676362166604251298),(1058,3173137230899041058820),(1059,495452590638030889),(1061,262470492037476332793191841836),(1062,1040433780048076967),(1066,140754602696880),(1067,1148522370866495638),(1069,47834460618772),(1070,563007134804648013),(1074,127005405552775),(1075,12282282047),(1076,855784546259771542),(1078,468430992873914404),(1080,126459138875433),(1081,572022030372397118),(1084,1044930232648515720),(1087,1044930232648499336),(1088,8560158544446727987336),(1089,1153027620230996128),(1090,10134519894),(1091,1153052358101770376),(1092,106114214838408),(1093,69827377766453),(1094,571992890495352870),(1095,68723033915428),(1096,454893802491289620),(1097,274854729019115366590001463342),(1098,1153060608667254845),(1099,9445881522749001547998),(1100,262468981064678267941168398340),(1101,3911173669917072728105),(1104,32989040255012),(1105,17114259637),(1106,572010484829143110),(1107,436899746759057425),(1109,531458844581601318),(1110,571992890495377446),(1111,123314344747336099095494722),(1112,75566866777478066511241399),(1113,3837377660034230853670),(1115,572010484829167686),(1116,69827377856604),(1118,53332018872373),(1120,9445602264932790042685),(1121,562985691106377760),(1122,114905475416096),(1123,414377898519330836),(1124,103912238432348),(1125,563000535318700052),(1126,531454996156563478),(1127,563017029805252677),(1128,56826191711672146827321412),(1129,81919790981188),(1130,1098981675453816996),(1132,67623992074260),(1133,35667149065299893718212646),(1134,563009333223923732),(1136,68725651431484),(1137,563000536661000252),(1140,1044935730676441223),(1141,53332018872340),(1144,1148553160883396798),(1145,9445881522749001547966),(1147,68725651243059),(1148,563000534983155732),(1150,53332153114644),(1151,53332153114677),(1153,46733271162933),(1154,262474118076930293647676858374),(1155,292766963879641105),(1156,554007631661555782),(1158,4685896383670841393178),(1159,68725315903508),(1162,436895898266763281),(1163,636364051456599911014700556424),(1170,314470321470415540720478142508),(1171,292763115857453076),(1174,1153027620231045280),(1176,74357424264358147099336872),(1177,9076838540034976899143),(1178,9445602264932722991264),(1180,463926292258414633),(1182,1040432131183132807),(1183,454892702778163205),(1184,69827377741886),(1185,1148524020133937318),(1186,1153060609606852796),(1187,6752319076777224814644),(1188,51682885672982),(1189,124807187701924),(1191,9408911461862038323366),(1193,1107989974220185766),(1194,4353895502396998885398),(1195,1148524020469465248),(1197,9445881521099733713007),(1198,1153061709319749815),(1200,1040435979809603759),(1201,1040435979809628310),(1203,563017029469773901),(1204,69827377668161),(1207,1148524020133961878),(1208,1153061707843215536),(1211,106115154362518),(1213,122106193731489567393259552),(1215,490942942623146004),(1219,69825498669088),(1220,572010485097603104),(1223,1026918033095172228),(1224,77380587633871627382005948),(1225,981897982156210240),(1226,4353854987594686193683),(1227,4353679326865501896711),(1229,563003285440167968),(1230,16912310332),(1232,38085074315869460290191404),(1233,8389484636),(1235,68725651243067),(1236,8389361723),(1240,37480722203628425615786028),(1244,1098981675453816980),(1247,1139542110049312935),(1248,1044935730206638215),(1249,122603935899713),(1250,30239858483222),(1252,4353679326866038972454),(1255,68725651152941),(1257,68725651284027),(1258,4353900032388126400519),(1261,486445941273698340),(1263,35667149065323536439697440),(1267,9445881511203122577584),(1268,486445941273698372),(1270,69826908086366),(1271,69825297129531),(1273,141295700901952),(1275,1153061707843354814),(1277,1044943978355630216),(1279,531472588476825619),(1280,108312969494662),(1282,563017029335531597),(1284,1148555359436914878),(1288,14315123789751604518916),(1290,269902968788186869195566759997),(1291,1837529677708247086),(1292,563003286044188704),(1294,1148553160413692070),(1295,14905446628855839596585),(1296,571992890025566240),(1297,9076843046387410460847),(1298,1491063),(1299,140204712566957),(1300,9408839382824302059682),(1301,119860593524822),(1302,1153027620096893104),(1303,21103644601263457654040081686669410348),(1304,38085074311363111413989420),(1305,50583642480708),(1307,824241753930367072),(1308,38388006931716396070641746),(1310,1099008066820260036),(1313,122408425186410819356295234),(1314,572024230267830327),(1315,74357498236005667501957255),(1317,463904850171043881),(1318,134153036538019),(1319,2576128491667288936085707345477676),(1320,9297978721614351212598),(1321,609136625549358428175966994566),(1322,8523251546600273920150),(1323,9445881521099733713071),(1326,67),(1328,4021840609817492029444),(1329,269901155104287026273338302525),(1330,4353895506245625200687),(1331,463906499438460975),(1332,4353895502396998729735),(1333,4353900032388126875727),(1334,1148553160413692102),(1336,563017030878896181),(1339,53332622876737),(1340,571992890830938144),(1341,1153060609606852828),(1342,9445777926760882086064),(1343,127006345191605),(1344,2576128490155799620174094440783916),(1346,1044942874816946247),(1347,170161456337575601869779096912309474443270),(1350,9076667379610442629270),(1351,572022030170832955),(1352,103912372674652),(1353,9003056068993060610221),(1354,572025878663045180),(1355,103912372674657),(1356,9003074085041173471396),(1357,463922444504834070),(1358,563000535318634528),(1359,15089819494550180372486),(1361,34088551882774),(1362,4501537032622733451317),(1363,53332622934081),(1364,572010484829167681),(1365,1153061707239112879),(1366,5704802357),(1368,81922005327925),(1369,35737685082132),(1370,9076870068535266394319),(1372,1153061709118496990),(1373,53330676531260),(1375,1135012665455452224),(1378,46733606707253),(1379,17114341545),(1380,252559716987521837668862312452),(1381,140204713099439),(1382,92918800089233),(1383,4686035998007800373303),(1388,35738154827793),(1390,571992890830938160),(1391,4686004455216075153430),(1392,562985691106394148),(1393,1062977070777794597),(1394,563003285440184388),(1395,1107986124788383891),(1396,563009333223759925),(1399,140204712960220),(1400,1148555359906676919),(1402,1148524020133838998),(1403,1040432131183288470),(1404,17614096561584327188230061121174118446),(1406,1031424932129833108),(1411,53332622811201),(1412,119860593524820),(1413,99515802632276),(1415,2028404386586195586886435954900998),(1417,1040435979809603750),(1418,572017631654699070),(1419,9408911461862038323398),(1420,572017632325853246),(1421,140203236311206),(1422,119860593524832),(1423,1153060608801571021),(1425,1040457421293019305),(1427,563003285440069692),(1430,9445872504003733618864),(1431,12752183462),(1432,563017029805056045),(1433,87970997764241),(1435,563000534513369133),(1436,454892702778335252),(1439,17047535735),(1442,125906229543045),(1444,68725987065921),(1446,68725181481013),(1448,81922005573714),(1449,1153061709319823535),(1450,64878367359026),(1453,563003285440184340),(1455,572025878663061566),(1457,262474119257666047147430658054),(1458,1108016365720846502),(1462,382836208453361669),(1470,572022030170808375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720568 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f9a0cac6130329 0x139439684ed076e 0xd541ae874c86ab 0xd560ca80070e5a) (w 0x1f743fd846f13d9 0x6542d183550c1e 0x148c30981ec86ab 0x10b43a684ed0fce)) (q (w 0xd5417782e70ffa 0x1c27287ef0e5a 0xedc3a44195832a 0x1c27283c90e02) (w 0x1c27584e70c26 0x8342af41ed832a 0xd743a3420d87c6 0xfec380435591fe))) (q (q (w 0x13ac272835506bb 0x8321aac195000e 0x205c03687fd0452 0x174c1aa87050e72) (w 0x13940f682ed05ce 0x65400384e709d6 0xc4421041958c26 0xeda0f6c7fd05de)) (q (w 0x139c116420d89fa 0x20b4250885a85cf 0x23ac3f14355800e 0x157c2a287fc876f) (w 0xf8e38588388793 0x1d5c20388bd0f19 0x213421543f3832a 0x14ba1fdc5b303a2)))) (q (q (q (w 0xffc1d3442186ee 0x10042948566874f 0x172c19083a71326 0x1e321d3c70d0b92) (w 0x1c2738785045a 0xd8c55c442b832a 0xe9c103842b0f32 0x13b4273873d0f22)) (q (w 0x65400384e50e1a 0xffc2ae43a787e6 0x17240e889930a8a 0x148c38689450e16) (w 0x157c1c683ac87ff 0xffc40085450aba 0x125c20284b106ee 0x139438684eb0f22))) (q (q (w 0xcaa1c6c5230b32 0x157c2b389bf073a 0x251440082e90456 0x50c09b84b30b1a) (w 0x1e3c291838d0e7a 0x1c272870d074e 0xcae1f98599032a 0x10639e870d0081)) (q (w 0x27cc15687850459 0x1c27585d30656 0xb9c3c7438d832a 0x27cc15680070f0a) (w 0x1040ca85d30656 0x1060ca838d07e6 0x2ad20cac32303a1 0x13a44ed42ad8a86))))) (q (q (q (q (w 0xec0f184b285cf 0x59e0aa81668657 0x74210cc3230431 0xe362c685cb1446) (w 0x1f621cec4f11531 0xc7c38443a7917a 0x1064000841a875b 0xdfc1344001864a)) (q (w 0xfce0928268864b 0xda21ffc3330915 0x22c4160809b0886 0xdc039409b84b6) (w 0x1ce12a8b44806f 0x39a02ac0c300a9 0x16c44ff40e789fa 0x10ae2cf843886d3))) (q (q (w 0x2b7a216c5b10c55 0x48400644338b56 0xece2cd83b2801b 0xab221bc5b71445) (w 0xd8444c42ad89ee 0x10ee27584c486c3 0xe4a005c6110015 0x293405143938c22)) (q (w 0x110e27681928147 0x592228c5ab09ad 0xd7c5b141658b62 0x89e2c5822688c3) (w 0xaaa0e3c10b038d 0x58c46d42ab86be 0xa564f6829482c7 0x32002c5b10009)))) (q (q (q (w 0x165c05c400d8b2e 0xd7e1708b4c8173 0x8a113c11f044d 0x16bc0b140238216) (w 0x11de191882e82c7 0x111c1b686390bd5 0x121627e882a8903 0x1a0a044c0890a79)) (q (w 0x18342e38b5308ee 0x12264c8883688ef 0x181a248c537108d 0x157c2328205087a) (w 0x29ec29184fd040e 0x171c4a288010a92 0x2ac3b242078c1a 0x28e40080a2887b))) (q (q (w 0x21c43a484e70e95 0x216c2408418892b 0x120600384e5080e 0x12763a384eb0fb5) (w 0x12960038aa90775 0x1fd2253caa90939 0x2362256c75309d6 0x17dc2b488150666)) (q (w 0x1141ea83dd091a 0x101c2378427114a 0x112423043338b46 0x109c022828b08a6) (w 0x229419985a3080e 0x15a2145c40708de 0x11bc452845102ce 0xdb40c0885a82cf)))))) (q (q (q (q (q (w 0x125c00384e50962 0xa52224c5970a46 0x11bc45287c507ba 0x16e402085a3080e) (w 0x108458e42958bd6 0x12e624b8597055a 0x83e2918597041d 0x17dc2b988150001)) (q (w 0x2a6c02284bf0f2a 0x101c23788a50666 0x102000c5a3000e 0x27b414543339552) (w 0x210225dc5a308de 0x2c5c10485810396 0x101c211837b1636 0xf4c02084e50b46))) (q (q (w 0x2ae423385410d06 0x1c24a85c70c1a 0x59a0e5c0070776 0x129402044c385fe) (w 0x72e00381cb07e2 0x139419587a10891 0x125c2918597000e 0xe34107432b8396)) (q (w 0x12c41b684051002 0x10dc2db85230b2e 0x183419544a5892e 0x1f8a195c1cb0892) (w 0xcac32b83d3040e 0x101c24b84b106da 0x148c2cb800709ca 0xefc3f8432b8396)))) (q (q (q (w 0x121c04780450893 0x37423384270846 0x106420b802d06da 0x12742568aef088e) (w 0x1c2d184070656 0x12e2047c1cb0932 0x83c14a85870b92 0xe7425e81d303d2)) (q (w 0x12c41b68417088e 0x72c2918597092e 0x23c203800709ca 0x297425e822c81bb) (w 0x1ddc17f80e8841f 0xdb442d8417041e 0xec252808f0962 0x148c2cb849701ba))) (q (q (w 0x139402083d30396 0xa7201dc407000e 0x129a06ec5890b22 0x10404780070076) (w 0x101c26184ba8077 0x23e556800709ca 0x1f8c28888ff0ed9 0x6041aa40e98a22)) (q (w 0x6063f6876d0f06 0x11ec19083e907f5 0x150455c8323162e 0x72e2e3860d0d06) (w 0x16cc0e5811d09b5 0x1c27281810a82 0x1e920e5c0e90076 0xc8c19081d10a56))))) (q (q (q (q (w 0x60430686831596 0x4842c480e90076 0x139c3fa40e98396 0x14a444a41818fda) (w 0x139c25080f304e2 0x216c20c8447074e 0xe041418007102a 0x11423d85b50652)) (q (w 0x257423384270846 0x3ce2d184070c1a 0x72e3b184e70ec9 0x139c3bd843d06a9) (w 0xe9c107c0070396 0x72c0c0840701e6 0x1f6a074c00701d2 0x21e413a40f3907a))) (q (q (w 0x1394047871f00da 0x8b60038175097a 0x14dc15182f70ad1 0x2cc26f84dd0b22) (w 0x16dc452842706f6 0x168c203876108de 0x8b40ba800709ca 0x105c38a84aa845b)) (q (w 0x99c1d7856f06de 0x1e542b48b150bf2 0x2b2439a81fd15ba 0x33c21680ad153e) (w 0x1ddc17f88ad06aa 0x12f4203808f0fba 0x1d82047c5a314ba 0x1de2133c7550986)))) (q (q (q (w 0x99c04787d90986 0x8b400384e5080e 0x104074803b030a 0x1f6c141828a811f) (w 0x2ab4273820f0fde 0x3a4003808f0396 0x1304456420f8082 0x1f9c3ec8001114a)) (q (w 0x2ab400384070fca 0x1c04781cb041e 0x1f8a000c04101d2 0x400688ff02c2) (w 0x2b143bb400d8076 0x36020800d11fe 0x159a047c06d10fd 0x3a61a18215118a))) (q (q (w 0x20dc22382c30206 0x1db406d87610c1a 0x139402085d3001a 0x148c2cb8499000e) (w 0x48c09b400d8002 0x106c161836d04e2 0x165c01d84070902 0x12fc21140db8a46)) (q (w 0x405580da826f 0x3455487608003 0xeda000c0010082 0xdec048400d880e) (w 0x101c20c8423088e 0x42cc803b0b46 0x2ae423385b30d06 0x136a048c5c70c1a))))))) (q (q (q (q (q (q (w 0x24406dc11d0242 0x139400685410b66 0x1c3c051400d800e 0x42cc873700da) (w 0x36006809f0076 0x2048c5990145 0x15042d980db08ee 0x3600384e5001a)) (q (w 0x119c37a80690069 0xfd42478487020a 0x24411585490aca 0x115c20c809f04e6) (w 0x340c0860d01e6 0x10400384e5080e 0x3600085990076 0xe24412855b1015))) (q (q (w 0x2c405786e310ca 0x1b438788010122 0x216c1b68419088e 0xec2038aa90e3e) (w 0x10400680010b32 0x244036870e806b 0x42cc803b04e6 0x3ca01ac035013e)) (q (w 0xd400680070666 0x6000803b0172 0x48439b8541129d 0x4c1b5400d823a) (w 0xfea01ac019003a 0x1f7c589859104b6 0x4ac08a403b82ea 0x47c08e829e8083)))) (q (q (q (w 0x28e10b8a208123 0x2e62db80910759 0x1d0206dc20503a1 0x199208ac36b06ce) (w 0x24320b0c2c705ae 0x1992102c473081a 0x9aa107c2cb05ba 0x1644589422d8496)) (q (w 0xdec29b82f709c6 0x109c212809d1012 0x20240b3409d8b6e 0x494002416788de) (w 0x1652e82490256 0x2652125c40d084d 0x55c4554267881e 0x116c4254273860a))) (q (q (w 0xa2e499842284eb 0x188a072c0bf01c9 0xa2c2b442958142 0x2dc4cb428b9012) (w 0xb5e3338a168597 0x188a16ec175165d 0x83e10780a1014e 0x1ed2191c5970739)) (q (w 0x29c49f432b8492 0x9c412683728667 0x7b60f683a286ab 0x22221b9c24912a9) (w 0x110407c438180da 0xc4408c40f981e2 0x42c1ac411985de 0xe8e23e81d6873b))))) (q (q (q (q (w 0x15a1d3c31d0a8d 0x8bc3fe4057842a 0x151c1d18194876f 0x261c33a897a832b) (w 0x211c49c853e8747 0x2241c243d38d96 0x6de2d181b68113 0xb2c13383030649)) (q (w 0x2a3c1bf43258492 0x99c19282690596 0x3c2192c9ed0492 0x8c40e840f18572) (w 0xfee08783568463 0x2c4a206c0c312ed 0x2934382443d82fa 0x38c07082708883))) (q (q (w 0x1ed41aa871281c3 0x70c08640e38256 0x6de0db848c821b 0x40c23789ef0746) (w 0x6de23781b68387 0x14f21aac46f160d 0x11821d1c5f703fe 0x116e2118427008a)) (q (w 0x43618a810d0e11 0x1186234844d0915 0xe020e1c3550385 0x2d41054355823a) (w 0x111c16180e8816b 0xca416e40e9928a 0xf6280803c8417 0x171c29180e915dd)))) (q (q (q (w 0x1e44273878e81d3 0xc06180833a85bb 0x12060ba85b712a5 0x4cc32e82c504d1) (w 0xe3c0b48ac90ca6 0x22ac2168291016e 0xfa40e841338492 0x17342e7843709b2)) (q (w 0x15042ff83450b1a 0x17720b4c3170c22 0x29c43c943e988aa 0x41448344a18ece) (w 0x142c28486e4894b 0x12ae0ab859c894f 0x108a25cc3c70a3d 0x12ee53583d70aea))) (q (q (w 0x136c26c805302fd 0x13061048934897f 0x130e3ae80010ebd 0x1f5a262c0010da9) (w 0x13b43e644c78b3e 0x458444cb8e8a 0x16bc4aa44d19456 0xbbe177830e89a7)) (q (w 0x14e2b680530735 0x17821f9c2df07e5 0x86c35244d78a2e 0x1dd4000877289c7) (w 0x142e003878a8a03 0x74429682b709a9 0x7241ab835303ca 0x96c41c41c9862e)))))) (q (q (q (q (q (w 0x27040318114856f 0x45607281750356 0x137a26ac0010f79 0xa6a287c11d0242) (w 0xac32e429b847e 0xe0c1b086910057 0xb9c0ec819286c3 0x93c32e4127824e)) (q (w 0x14fc4ea86cb0526 0xb9e00385a506c2 0x2952191c5230645 0xbdc17f86df00aa) (w 0xd8600386d480ab 0x5c008801b0e36 0x1394276835c8707 0x47c00d80548a2b))) (q (q (w 0x15608e80170022 0xe0c28a883f03c1 0x47c02a800c823f 0x6c36b838309ca) (w 0x47e39380170022 0x1ccc1c1c4c50e35 0x4400d8537023e 0x5c1b0411f802e)) (q (w 0xd8627280110036 0x16dc36f81670e3d 0x6c02a836109b6 0x48408e80170022) (w 0x2d9202ac7270e36 0x47c02a86db0b66 0x1b5c090811d0e4e 0x15600b80110036)))) (q (q (q (w 0x1c5c00384eb06b9 0x1561b08055023f 0x29e208fc361023d 0x15436e435d8206) (w 0x15600b801b0022 0xd862e3860d1289 0x712262c2d51529 0x71612480a5015a)) (q (w 0x106214bc0a5052d 0x6c36e45158816 0x47e08f80170022 0x11021aac3550e01) (w 0x110638282ed0b32 0x250a28dc457118d 0x14ae12a896f009e 0x14be05780b10db9))) (q (q (w 0x14c605f80c50db9 0x14ce02e80630db9 0x6ba137c8f704dd 0x11543ff453b89fe) (w 0x150e1248ae08a7b 0x1516546825b03a1 0x133c40d81fd0489 0x7641a142458926)) (q (w 0xb34255454783be 0x122c1eb83fc8a93 0x7ac01b454d891e 0x7ae16d8ad8806f) (w 0xc9e22a8327091d 0x120e2b484830681 0xfea2a8c24f0955 0x4043758243062a))))) (q (q (q (q (w 0x1db43b0845502f2 0x139438285b702d2 0x13ac3b280010ed6 0xc1404443fb800e) (w 0x10ac40180b707ba 0x168c02389490846 0x11e000876b080e 0x34c18d85cd0c05)) (q (w 0x152c4b8854102fe 0x144c2d985ff00a6 0xfec3aa80470eda 0xfb42758765092e) (w 0x1c1400384e509da 0x29f2023c75f030a 0x1ff41f140898802 0xfdc24340d3845e))) (q (q (w 0xfde292805887c7 0xfee3af80070eb9 0x2912289c6111571 0x2754534455d85fe) (w 0x34e30980d28acb 0x15a620b86330831 0x17ea2b5c09f11d5 0x11a42b443a38746)) (q (w 0x90c0464569880e 0x130c3b5410f821e 0x212c16c83068aef 0x17ec21c81ff054a) (w 0xa9633a867f0b76 0x27da183c45d0aed 0x42c08b45878c22 0x12ee1ea84ba822f)))) (q (q (q (w 0x162e06280bf0da9 0x36e15a81e501b5 0x7962c0857d1439 0xa12263c5a3098d) (w 0xa1621284230aea 0x15d62db8389148d 0x2a4a21fc411087d 0x1636279859b092e)) (q (w 0xa8a208c4110ba1 0x16dc0bd80790422 0x95415a827a80f3 0x84404c89628423) (w 0x258a04bc59b012e 0xaec15f89b9012a 0x125c2db80970b2a 0x1e2204bc59b04aa))) (q (q (w 0x16340e8409985b6 0x84604b801b02f6 0x84412a8095053d 0x7c413f40958b6e) (w 0x8462cd81490966 0x8440e880c700f1 0x125c00d8097012a 0x22dc371407984aa)) (q (w 0x25636a86dd0db6 0x24f204bc011002e 0x14404a84df009e 0x95424b85b70766) (w 0xc8a04ac079012e 0x67421e40978236 0x1e4040858d0db2 0x20624b82550766)))))))) (q (q (q (q (q (q (q (w 0x1b7436d86c10dc5 0xecc02884df02fa 0x1e412a84970b6e 0x1441bd850e80a3) (w 0x1cca028c5b7012a 0xe3404d4095812e 0x16dc316880103a2 0x101418f859b04aa)) (q (w 0x3241d64097892e 0x25c1d9858d0db2 0x1e424b8051012a 0x5f41d9836680a3) (w 0x16dc26d84d9023a 0x150403cc079092e 0x1e429b8050812b 0x2352028c4f3012a))) (q (q (w 0x166c0ce87290292 0x256062893c80f3 0x25e3a180010e89 0x7e41f0842f1125) (w 0x167c19d863b0bf2 0x29c41e585d3133a 0x26e16a88110b76 0x6b4063c25b0825)) (q (w 0x4540368af70532 0x212a064c17509f6 0xcf42f081f70786 0x45654e89d30686) (w 0x46c29184fd0441 0x7642ed41218242 0x10e20ecc2d90676 0xe9a108c80303fe)))) (q (q (q (w 0x165c21042218c22 0x99e2d882668547 0x22215ac5ab16f9 0xc4c03c408989fa) (w 0x7b630781ec80f3 0xb2a106c6130419 0x16d40b442bb8b62 0xafe28482d682d3)) (q (w 0x129a086c0c30219 0x13a409342cb8b42 0xb5e2d684ba824f 0x15920ddc1bb09c5) (w 0x16a404e42d98b5e 0x6ee0dd8af8813b 0x4ca0e2ca5d0389 0x27b415241338b62))) (q (q (w 0x4564d18114854b 0x1faa189c5ab0649 0xbca192c7f309ce 0x1204186819d0452) (w 0x602179c29b02ea 0xa6c179831700f2 0x145c571430d89ca 0xdb420a8ae90502)) (q (w 0x268c319438d85aa 0x12821d3c4170832 0x145c02c43ad8a0e 0xf861bb83f68767) (w 0x18040d18a631465 0xe9620383a5089e 0x158426d8203097d 0x4de09b843887ef))))) (q (q (q (q (w 0x101618e80550fbd 0x28ca209c967074d 0x113c0d183a5093e 0x28e41d341a3800e) (w 0x1fac2768750874b 0x2d542eb857a882b 0x1fc0ee88a08833 0x10bc2ee41dd85be)) (q (w 0x43df44218b7a 0x64a21cc7cd085f 0x118c3de443d9392 0xf6415f444f88ba) (w 0x10ac243892503fe 0xde425b44a19282 0x2c413b44a789e6 0x137e00087c08977))) (q (q (w 0xf7421544e38f9e 0xf5c21544e987b6 0x5640e843d987b2 0x10ae06e886902b3) (w 0x5662c8825b02b1 0x10ae14e825b0855 0xe2287c46f1431 0xe62bf85cd07c2)) (q (w 0x50c2228229034d 0x10ae2c2842a8453 0x11163ff8aa90fc1 0xcd409187030ed5) (w 0x1d4411f806d035e 0x1ccc3f9832509d6 0x1daa2b2c00709ca 0xb0c41c831305ca)))) (q (q (q (w 0x1ccc3d9835306ae 0x165645e876a8627 0x42c44183130ea1 0x1c272816705ee) (w 0x1e042b287e108de 0xa3611f828c8627 0x1fcc040c0810b29 0xa343a8841509d6)) (q (w 0x101c22287970626 0x1f843ff800709ca 0x13942038080851b 0x1fcc14686150fc2) (w 0x1c20a875109d6 0x54405484488103 0x11422b88eb082e 0x1e0445b880504ce))) (q (q (w 0x101c3a884ed0102 0x1ffc23780070b46 0x15ac08b40458fc2 0x168c20388050166) (w 0x185402287ff08de 0x1f82022c7e1051a 0xda2040c09f11fa 0x78c030428d82aa)) (q (w 0x1b640cb89c111d2 0x1a8a0cbc2830e66 0x105c1b78aa514ce 0x22bc1d786b50cc2) (w 0xb14168861d0c46 0x228405280ad153e 0x9243d987f7105a 0x48c09d876b019e)))))) (q (q (q (q (q (w 0x207c0e88321035e 0x101c399846708d2 0x1f842f784e50b46 0x1c3c02285410b66) (w 0xc4e003806d064a 0xc863cb8a770fc1 0x229c05483bf0c5d 0x1bec22b88eb082e)) (q (w 0x101c05980a9959a 0x12643fb84690102 0xc843f0846d0626 0x1fdc05443bf8f2e) (w 0x12642348081080e 0x1f84190846d0626 0x15b410040a98f2e 0x44c0608063028a))) (q (q (w 0xefc3d3837b0152 0xa0c190846d0626 0x1e5c022800709ca 0x10ac19240a98fc2) (w 0x30c10583291052 0x23a089c5b50e66 0x394192408f89ca 0x23c09e813f032e)) (q (w 0x44c3c0408f89ca 0x2a602280070152 0x65c11f8145035d 0xec05f83250106) (w 0x1394399808f00c2 0x60c0e0861e80c3 0xe0419a8611009e 0x184399832500da)))) (q (q (q (w 0x184418e87ae80c3 0x2a40308733047e 0x6ca041c007008a 0x18442a0806d110e) (w 0x13940308083047e 0x45c0548045000e 0x12fa030c0810152 0x119c01c82a715e2)) (q (w 0x15b42a5837b0846 0x1fcc2d98541092e 0x1843a8841509d6 0x168c00384e5008a) (w 0x11ec3024039880e 0x83c41640458b9a 0x18444f340619142 0x1f5401c87c68103))) (q (q (w 0x23e22b87c68107 0xebc540863d0175 0x2a62bc84090816 0x122c23683270ad1) (w 0x1d743b383fb09da 0x35c40840e58ebe 0x11bc22582050916 0x44e237821081af)) (q (w 0x8c20c1c5a90a09 0x4f403341978476 0x5662c2815880cf 0x1d742dd82db07d1) (w 0x6ce2bb87610eda 0x7060c283ed07f5 0x30c085831501f1 0x43203ec75700fa))))) (q (q (q (q (w 0x43c06180b903de 0x10dc03e840300d6 0x1d5c2db8705055a 0x13cc24b85750366) (w 0x2d243ab407d8382 0x32638280c881f3 0x1f6061807d0e72 0x69c11e81e70721)) (q (w 0x2c8c27a803b027e 0x19c3d4410d82ea 0x43427d81530076 0x5d403e87050192) (w 0x1ce427683fa8077 0x14b4458403b8076 0x16e44b3406783a2 0x119c236860b0ad2))) (q (q (w 0x1d7420384550846 0x15042b6837b0ec2 0x168c03e85b70ece 0x1d8c261876b0ebe) (w 0x1844023403b8076 0x1f4194803a808f 0x6bc01b838a8077 0x4242018241011a)) (q (w 0x143c3af403780da 0x1bac0828159128e 0x1dac2c18761006e 0x13ac0e584c30e72) (w 0x1c1406183fb09ca 0x2d2201bc03b0eca 0x454247407d88de 0x1d72064c45d05b6)))) (q (q (q (w 0xf0c2ec4037806e 0x1d5a086c459090e 0x16a087c0370216 0x255a02dc2430806) (w 0xef411c85b91192 0x1db42da86110bfa 0x1d5c382846708de 0x130c3b5810f006e)) (q (w 0x35c1524115860e 0xf642dd810d0bba 0x1d942d082830eb2 0x121c261876b0076) (w 0x1ce4023875c8077 0x45401d876d0016 0x43c01b8757060e 0x14b4578400b8ebe))) (q (q (w 0x2e0058760806f 0x141450281a308b5 0x101c23784eb0b76 0x1d7c26183fb0072) (w 0x16943b380470eda 0x2c39c87610eaa 0x40c072403b8eba 0x1d7c261803908aa)) (q (w 0x11e3ab87390eba 0x11a072c2fd0c41 0x19da01dc7610076 0xa1c1c2857b1472) (w 0x109c2828803016e 0x101c23788b7026e 0x2c3aa85a5000e 0x1d843ae84550b76))))))) (q (q (q (q (q (q (w 0x2e3af84c30ed6 0x220a023c5250ac1 0x2b1c3b640b78c22 0x3e4005c03b0016) (w 0x1d8423684c30ed6 0x2d2423480c88077 0x130c3b587590206 0x2c3ab803b0ec2)) (q (w 0xee08180c88017 0x322005c00b0ebd 0xb6c210848f07ae 0x2ccc05786dc81f3) (w 0x234077807700de 0x84c1a4830f0116 0x245c394406f8e36 0x234121834e811b))) (q (q (w 0x1c6c10983f500d6 0xfd4378806b00de 0x121c3c580fd0202 0x1f2c22b8a770916) (w 0x1bc046834e81df 0x1c6c10982430806 0x20e2037c10b00d6 0xbb42cc80d3039a)) (q (w 0x184c1ce808d847e 0x71a087c71b05da 0x13041c041158e36 0x1c6c08a87290216) (w 0x220454882bc822b 0x8fc38d806d0a06 0x1eec22a86110fae 0x4543e5810f0106)))) (q (q (q (w 0x54e0ab843c822b 0x2220abc1110015 0x12fa044c0e7043e 0x16cc2a0849709e2) (w 0xd5c15b893082b3 0x706394800a8367 0x2a0e3c6830f9d 0xf1446741cb85da)) (q (w 0x1ca40a4827683cf 0x15420f7c319061e 0x141422d420184a2 0x2341ac420588de) (w 0xb344d3420b85da 0x84e1e38a608423 0x2cdc14085e10946 0x23e42b880ad082e))) (q (q (w 0x87e124845507d2 0x107401784a314c1 0x1532118c82d11ba 0x1b419a423b864e) (w 0x21e0438228847b 0x1f3a03fc2e100fd 0x1eea114c5a30b42 0x12414c424386be)) (q (w 0x8e41a740498096 0x12e18a80c30172 0x2a0e4c1c902d1 0x21c1594239905e) (w 0xff4362851e810f 0x43425042518786 0x204417182cf01ae 0x12ea06bc45d0b76))))) (q (q (q (q (w 0x8dc4084147828e 0x40412842879282 0x121c24c81df07b2 0x8fc41c81cd1172) (w 0x15f440882870586 0xc5414c811d0542 0x1174085848b0016 0x11bc08a802284a3)) (q (w 0x30c005825108ce 0x1c3de40238106 0x942143c3bb04a3 0xa1e1438051093a) (w 0x8f43de80f3000d 0x1c7c143850305e6 0x8e00580230f96 0xd4441885ff07cd))) (q (q (w 0x28a4076896e847b 0x1c7c3f180ed8222 0x3b608e80ec8223 0x1b2c339851d0cb9) (w 0x133426783dd0a7e 0x17744d4856f0b7a 0x1fd459f845d0bc2 0x1fec3db84ad0ffe)) (q (w 0x7cc4b0816d01da 0x55408e8729033a 0xbac161811104aa 0x1cdc0ce8b2e81db) (w 0x95417580ed1286 0x1e418683f081db 0x21c25641118e6e 0x21e27287370302)))) (q (q (q (w 0x21c240805107e1 0x1c3eb40878222 0x8f2043c7c9010e 0x1844295894301ee) (w 0x3b404385b5062e 0x8e00582550046 0x184c176808d1459 0x8e00580230882)) (q (w 0xe0a043c4d50f95 0x19400d8011002e 0x236208801c80cb 0x9ac076c57314e1) (w 0x32621080c881ef 0x4ca088c4690495 0x10c0e2413383ea 0x10cc456826d033b))) (q (q (w 0x71612482ff0b56 0x924148819d051d 0x297416f8548833b 0x8f2125c269047b) (w 0xd2a11ec0a5015a 0x16c452e819b0576 0xb0c593426b8492 0x1d42143c45511a2)) (q (w 0x1e2a148c73d05b6 0x43c542a185b6 0x97c04642a58f12 0x9241258292811b) (w 0x4de2d381368497 0x39212fc40715c9 0x146434f40e585f2 0x29c403861d161e)))))) (q (q (q (q (q (w 0x17842b885bd0142 0xb8459b85dd0eb6 0xa400540a18492 0x17741ea89088053) (w 0x29e2d282e10142 0x25c01c835f0051 0x1d4c3a187010e8a 0x176424f83a6854f)) (q (w 0xe9215bc40712ce 0x11542dd89670346 0xd5c1db8352859f 0x1d4427482ce85c7) (w 0x25c00388b7080e 0xb3e15387470e8a 0x122a12cc2590015 0x132445242ed8896))) (q (q (w 0x17b2179cb191012 0x4ec00543078166 0x9e613c800a8277 0x2a13ec27d0015) (w 0xb94005427b84f6 0xbae175800a85cb 0x2a13fc27f0015 0x2bc005427784ee)) (q (w 0x2c6058800a815f 0x2a186c5990015 0x50400543138b36 0x95612a800a8283) (w 0x2a12bc2570015 0x50c00542e985d2 0x5260a4800a8287 0x53a0a6c14d0015)))) (q (q (q (w 0xbc4005414f84c2 0xc6646a800a85e3 0x2a018c0310015 0x200400543219146) (w 0xcd64a5800a864b 0x2a0e6c1cd0015 0x289c00543498e56 0xd66410800a8697)) (q (w 0x2a1c0cb0b0015 0x1384005438395fa 0x1ce039800a8717 0x2a113c2270015) (w 0xacc00542b18562 0x1c6038800a8567 0x2a0aec15d0015 0x81c005439188ee))) (q (q (w 0xf601e800a840f 0xca1ceca7f0015 0x1e4005403384c2 0x98613083ac80f3) (w 0x2a028c0510015 0x3bc00543a58976 0x82e105800a81df 0x2a087c10f0015)) (q (w 0x45400543a78a5e 0x1be037800a822b 0x2a0f7c1ef0015 0x16340054147828e) (w 0x2e143800a875b 0x12d41898123111d 0x5643e742878962 0xede24b84a682b3))))) (q (q (q (q (w 0x15e1ab80570199 0xd21bfc30306fd 0x28201ac4db079e 0x29c24340a188ba) (w 0x177428680a108da 0x2861708a5d08ba 0x19d455d83d105f5 0xf0451740a78206)) (q (w 0xeee43687be85f7 0x1c5c309810b0415 0xe600080388417 0x115420e81e70461) (w 0x25fc11841e78b76 0xb64422423191ba 0xa4e2bc840b0526 0xb661bb85251479))) (q (q (w 0x1f2a1bbc15f1159 0xbbc3bf43bd88aa 0x14c2171c61305c6 0x36c2af42ef80e6) (w 0xe3459343bf91e6 0xf0e22a88cb05aa 0x91c12a84d30ee9 0x56426543c58e8a)) (q (w 0x6ba0acc74509d6 0x7fc45543d589ca 0x2da0ffc5a503fa 0xc221eec7d7063a) (w 0x15a0dfc1bf0cfa 0x57c04f88cd0166 0xb0c0ac87cf0eb6 0xd5c1a9822f0bfe)))) (q (q (q (w 0x1694141871b0c22 0x1f5c02bc745063a 0x1f5c38d815707ba 0x8be12c827a82b3) (w 0x14cc01e82a10fa9 0xb0c1b0403d8716 0xf7619782a10faa 0x48c0aa84eb0325)) (q (w 0xe7418c82990f9e 0xf743eb82ff0eea 0x2214161831305ee 0x40c3e5439d8162) (w 0xe741f3c34107bb 0x1f541b087d6873b 0x3f41a082a105fe 0x1dd436e805f019a))) (q (q (w 0x53412a8259110a 0xc4c1ce827704f6 0x221202fc2c3065e 0x9dc06682a1829a) (w 0x1ac0458077074e 0x88c37884030212 0x17e161805f042a 0xcbc02f803d0e89)) (q (w 0x17e10a853a807b 0xf402f83dd0685 0x17e1c585330286 0x1f3a1c5c00f1109) (w 0x2cc36e83c5076e 0x17c1c583a704fa 0xe9c13e82590626 0xa8615083130716))))))))) (q (q (q (q (q (q (q (q (w 0x22c0668077074d 0x1bc4084840300d6 0xf41a182150446 0xf74150805f0e8a) (w 0xf4037878a807b 0x22e450a85dc80bf 0xfe408787d50b76 0x404238846b091e)) (q (w 0x1e7c3e880ef08ae 0x1eec24c806b8f96 0x1e2c0ac805f0de2 0x1ac3eb4077807a) (w 0x95403c82ef10ae 0x1e2c3dd84990e36 0x17e02f86f1007a 0x17c3ba810b00ed))) (q (q (w 0x15a01ec03d0f16 0x42c0ab831d016e 0x7240d940578e36 0x2dc02b87750b6a) (w 0x184438d810b063a 0x11b406440578f16 0x1d143a382910916 0x1ae226827480bf)) (q (w 0x295a03bc4d70969 0x6ec1a140798c22 0x2de18886028117 0x40c39f805f0ea1) (w 0x35a02fc7470e7a 0x11ac17640c988de 0x5660ff85f881af 0x123c01d83d71691)))) (q (q (q (w 0x117401dc5dd0b7a 0x11541ff863a8367 0x1d0c2dd874707d2 0x7fe53b87428393) (w 0x1d0c0e480390e89 0x724167873c8393 0x7fc39e41c98e86 0x7263a381c9054e)) (q (w 0x17a0eac1d51141 0x1d1c2378455054e 0x1d1401c80970392 0x10c406405f8e86) (w 0x15cc59b40439156 0x726469827e812f 0x7fe01c84070825 0xb54574830b164d))) (q (q (w 0x27c559427588aa 0xc142d5815884ff 0x14e423a83e482b3 0xacc02f429187b2) (w 0xa9e17f809a8543 0x23a159ca510ee5 0x43eb408f88ba 0x4044cd42cf8f92)) (q (w 0xbbe02b87d685db 0xc1601e81150995 0x1e72185c47107c5 0x40422180d70e6a) (w 0x2a4013857b0402 0x1dd4378805f0616 0x126c251806f022a 0x204445c802303be))))) (q (q (q (q (w 0xef43e88a5d0b76 0xc14005837110ba 0x167c3dd803d0f9a 0x1f52013c32f05de) (w 0x9e3e58027021e 0x1f8a037c1af00bd 0x20e41ab40a99022 0xc340e5827a81af)) (q (w 0x16042c8827a821f 0x50e0a1805e822b 0x9f208fc11f0e4d 0x51a0d7c0af04b2) (w 0x964087414785d6 0x5341d2410f815e 0x2be057822e829b 0xeaa0efc25f0071))) (q (q (w 0x13b400340c18182 0x304100c6cf0daa 0x8be013810b00be 0x46c09d823f0579) (w 0x155c258425984ee 0xd9415e83530ab2 0x304189814903de 0x96408a810b045e)) (q (w 0x1f22060c2770236 0x125400387bd16be 0xd3c30c8a5305ee 0x3344c78397073e) (w 0x2bc05e80830626 0x42c0608015021e 0x4540388277004e 0x3243e4401584b2)))) (q (q (q (w 0xfdc24a80070f7a 0x156c2ac85530aae 0x9c52e830d0106 0x20e2057c10b06a6) (w 0x33406180af039a 0x534018830f057a 0x1c40858015028e 0x9dc08d8259022a)) (q (w 0x9dc08d8028802b 0xc3c06b4015802a 0xa600384ed02ba 0x139402f829b0331) (w 0xbac01380070052 0xa6085801505ca 0x1c5c0e0830f1259 0x54175810b0052))) (q (q (w 0x72c54b80828053 0x5041ea4031802a 0x1f240d0800700c6 0xd3401381170c22) (w 0xa1a038c0150052 0x125c2b9836d09ae 0xfc425683e9082e 0x72c04184070586)) (q (w 0xa430884e5004e 0x1c0188071002a 0x72c041845d004e 0x18443e44071802a) (w 0xc6018802900e2 0x1ef423186110151 0x20c16180290062 0x1a00ac0150396)))))) (q (q (q (q (q (w 0x2d4400a402989d6 0xc601384070072 0x25202ec05d00bd 0x4040bc407184aa) (w 0x16c0ab86ef0f92 0x1ef4105808f0216 0x9c01883810e2e 0x6ac02f4015802a)) (q (w 0xc60a98060804f 0xf3c04083eb1639 0x180c2e6871f0bfe 0x18442a085b3063a) (w 0x4cc455405b89ee 0x21c4b4808280c3 0x40c19087e30f7a 0x2a62e38488812b))) (q (q (w 0xd92057c5970909 0xdb40ef40bd8e36 0x2f605e86d50dc6 0x30638b80390e35) (w 0xed41d883b909a1 0x17a060c6d90182 0xe43e140d78a06 0x43e48780388203)) (q (w 0x83208ac0ab0029 0x16ac13941178242 0x4ce28682608243 0xe203cc31b00f1) (w 0x16a4089414792ce 0x12e085804a8227 0x10a048c0910a89 0x141c14440438b4a)))) (q (q (q (w 0x5360d180388293 0x3da0a9c5091125 0x16ec04940f785aa 0x55e30683be8127) (w 0x120aec37d0521 0x16b414240058252 0x68652e88448333 0x17a0d1c23300bd)) (q (w 0x4f402f41ab846a 0x4ee09d805e827b 0x17a0e0c23f00bd 0x13e402f41cb89fe) (w 0x7be120805e839b 0x17a105c22b00bd 0x1b402f406980d2 0x18e031805e80db))) (q (q (w 0x17a0a0c14100bd 0x5bc02f416d82da 0x5c60b8805e82df 0x17a0bbc17700bd) (w 0x4fc02f417582ea 0x5160a2805e827f 0x17a0b9c17300bd 0x69402f41a7834e)) (q (w 0x6b60d6805e834b 0x5fa02fc1a900bd 0x6140a7417f830a 0x61615b8038829f) (w 0x1b6a0d4c5a90409 0x145c06a42059172 0xc4c0a184b6841b 0x8be1e186d68457))))) (q (q (q (q (w 0x8ce06b806913f5 0x47408f81cd034d 0xbb400f411b8236 0xe8411983f50dc6) (w 0x2f406084e500da 0x46e36a811b06ce 0x29b2076c0ed15c1 0x1c36e411d8b66)) (q (w 0x8d636784e7023f 0xf0c36b81c10235 0x13f436e800709d6 0x46e36a80c1046a) (w 0x8d40a180290db9 0x47437086d50236 0x1b3a08dc36b06ce 0x139427384eb0456))) (q (q (w 0x47437080bd023e 0x2da115c36b06ce 0x15fc29385550a9e 0x12d40c383a10dae) (w 0x1b3c03683c3096e 0x30427284e709d6 0xd9c08e86e1017a 0x47c115811b06d6)) (q (w 0xc5c25740b78daa 0x4761aa80548237 0x54636d83f502a1 0x5e20c3c20902fd) (w 0x7c36d86dd020a 0x1b5c05e8233016e 0x54371805506ce 0x7c22a86e2803f)))) (q (q (q (w 0x1b7200fc0c10daa 0x7c082c4990402 0x145c2b6820482f3 0x139427584b10dc2) (w 0x1b74371800708aa 0x7c0bc86cf0626 0x30400a805506ce 0x7e36a836b017a)) (q (w 0x7c36a822f0181 0x1b6c0f080b680ab 0x198405a86dc82f3 0x48405680a50496) (w 0x12d436f81e70246 0xb7c16685170096 0x167c40888b90586 0x13ac370805502f2))) (q (q (w 0x2f4357835b09ca 0x1b5422a86cf003e 0x1b8c36a811f0182 0x5441d0401f820a) (w 0xd9c05e806d016e 0x1c27280c108aa 0x1b5400f811d0dba 0xd9c26c401f8dc6)) (q (w 0x1b6c1b58541001a 0x122a006c5b3039a 0x3436d404b81f2 0x1560368026801b) (w 0x2de0d5820b03a1 0x250a05ec45515d1 0x164414540c182ea 0x2cc14c829f05ee))))))) (q (q (q (q (q (q (w 0x2762db8175013a 0x1a8207cc13d0349 0x18940aa858f12b6 0x41618b85b515ea) (w 0x4761c4817709b9 0x316062817315e9 0x47e30881c110a9 0x159c2b1849101ad)) (q (w 0x2c40a08276827b 0x1bc0de80268163 0xa7c06381ac82a3 0x5b40e840c78532) (w 0x1dc43ef825b0532 0x5e60d5806e82ef 0x9f413c80cb01e1 0x5bc02681d104ae))) (q (q (w 0x57423181fe8197 0x1f8427385bb029a 0x3c612887bd010e 0x26a0aec1430705) (w 0x1f6c0ba87a310ce 0x954061829e82df 0x3c43ed81750b6e 0x6f60ba840c834b)) (q (w 0x6940b7878d0fb6 0x5be04387e101e2 0x18c00f80bf15cd 0xc543c640bf80ba) (w 0xbdc12a81a58136 0x1f843d18299053e 0x7863ed85b7010e 0x1f640f3c4ed04a1)))) (q (q (q (w 0x3c43ed816f00a2 0x5be0f3816e8403 0x974371814b076d 0x2e40b787d90b0a) (w 0x1f6c06181e102fa 0xbdc0d240b981e2 0x1e8c06180b9053a 0x1f8407887db0b6e)) (q (w 0x2a1a05cc201010e 0xad418182cd085a 0x24a0a5c2490b76 0xebc127866705b6) (w 0x20ec0ec84730832 0x1e8c00a878d05fe 0x51c07884990fba 0x1ef420381830b76))) (q (q (w 0x1f842d180b90eee 0x52c154416f810e 0x7740ac80cf154a 0x1ef4203818302de) (w 0x16ec3ee87a30932 0x168c05c877701e2 0xe8a0a5c0870fc2 0x1b4c2dd8519149e)) (q (w 0x1f643ee807f0cce 0x16ec0ac81dd0296 0x1f8407887a30b46 0x1fe05c8777010e) (w 0x1fc0c184070f79 0x2a1a03fc0870fc2 0xb3423a842d0086 0x92403f82b50606))))) (q (q (q (q (w 0x1ddc2dd87dd0f46 0x1fe04387e10172 0x6e4164851902a5 0xafa0a9c5bb0aba) (w 0x16ec0ec855d0126 0x11d40a982db05fe 0x543c6883b08e6 0x1ddc0a587d900fe)) (q (w 0x1e8c2dd80f10172 0x1fe04387e10b46 0x3cc276817503c9 0x1ef418980070fb2) (w 0x1fc3f1825504f6 0x2cc03480cc8127 0x3fc4e282170de6 0x2e619e833b01fa))) (q (q (w 0x24c3bb82fd05b6 0x1ef2049c0870fc2 0x4e2078c09f021e 0x2e207fc07f0506) (w 0xb0c07f877705fa 0xaba049c0f10126 0xcec2168a6700c2 0xbf4124819b0086)) (q (w 0x7340d640618b46 0x28dc0bb40b982ea 0x6b409f814502e6 0x1a843ec81cb00de) (w 0x1bcc03480b90fb6 0x8540fc81f50436 0x18c06640b98e3e 0x91c12e827f003e)))) (q (q (q (w 0x30c14c882902e6 0x230c19d80fd05ee 0x2c7205cc2d50172 0x1504073854b11e2) (w 0x94427587db092e 0xa02078c07f0fc6 0x1f64078812301c2 0xb5419d82f71186)) (q (w 0x38604387e10f1a 0x942078c4ed1165 0x3c407080fd89ca 0x2e410b833b03f6) (w 0xb5403087770b6a 0x1f743d1878d0126 0x1fc3f180870fc2 0x1fc02d87e280c3))) (q (q (w 0x9ba05cc0610127 0xb0c09180e188c6 0x1b41a8806f022a 0x1c27586110382) (w 0x21c3f087db0f7a 0x18400a807f0fc6 0x382078c0fd05ee 0x38609182e10156)) (q (w 0x1fc3f1805b01e1 0x13ac12840f180c2 0x2e605c80fd8fb6 0x4fc0a28a370121) (w 0x3cc03681c100de 0x16d4062825109ca 0x2e40f9807f0fc6 0x924532409180c2)))))) (q (q (q (q (q (w 0x1dda07fc7db002a 0x1842d180ff0122 0x18c07c409181e2 0x974033801f0346) (w 0x5d42c285910b26 0x332033c0c1018a 0x1b404387e11562 0x1ddc551810b0166)) (q (w 0x3c405c809100ce 0x1c7c0f98061002a 0x20b2030c07f0fc6 0x8b2017c02f005a) (w 0xf6c2134067859a 0x24c07e40918852 0x1ef4070806e8127 0x21c3f084e50382))) (q (q (w 0x944049806d002a 0x4fc06181768127 0x5d4079806d00de 0x6b205cc4e50e3e) (w 0x94427280b9017e 0x2e603f87e30b6a 0x101c20b849f0bc1 0xb6c3de844f000e)) (q (w 0x48c2a181430fb2 0x1e3404387e100de 0x1ddc06b806d0126 0x7ac3c640b98172) (w 0x1bcc04387e10126 0x2e605c81ef042a 0x2fe092826507bd 0x5240bd81d3006d)))) (q (q (q (w 0x2fc2a1832d0eee 0xde3ed871f0baa 0x6440028a310675 0xdc07682c9024a) (w 0xdec22f842308ce 0x15041cd856d11c6 0x13ac3ec87db071a 0x101c05284e509da)) (q (w 0x1f7416a87bd000e 0x2e4030807f0fc6 0x1f84049878d0b46 0x8244784037810e) (w 0xb640bf82ad163a 0xe6c028849700a6 0x1f6c18985b30a82 0x1f8c27684eb0fb2))) (q (q (w 0x1fe12880b900fe 0xf2c0a44037806e 0x3dc47c80670256 0x1fc16a8271124e) (w 0x1e3403080b9006e 0xde04387e10126 0x2ba030c0c7004d 0x21c3f04067892e)) (q (w 0x4ac055851a80ff 0x35c2a0811c8127 0x41418387b4815f 0x148c1e481168173) (w 0x2205fc0d309e2 0x7a004c1cd02e2 0x4e0098019003a 0x5c00f40198b9a))))) (q (q (q (q (w 0xc62008c01b0022 0x5e18682f10276 0x1f2a00dc50b0f11 0x1c3ba401d806e) (w 0x40c02540c18ee6 0x18340e580e88097 0x31e218847e818b 0x1e6c22e80990075)) (q (w 0x114009403b8206 0x9d41e187788133 0x92459b823081c3 0x3b60e7801c81d3) (w 0x3b4152835f0105 0x1efc08180c481db 0x14dc0cf40f18f8e 0xbdc10a88f3035a))) (q (q (w 0x40c1698abb0e5e 0x3de3e3860d0b6a 0x2acc19982950109 0x5941c782d31576) (w 0x35c07b87730492 0x1f043cd87c301e2 0x1e22042c06d0f7a 0x1eec042803b8076)) (q (w 0x21607687bd0f12 0x18344ae8467154d 0x2aec17b804481e3 0x39c1e6858908ca) (w 0x3c43b988a10246 0xd8457782c3088e 0x1f1a078c7bd0c1a 0x1ef407880f78076)))) (q (q (q (w 0x139427387bf0f12 0x21607687c1010a 0x11e2076c13b02f1 0xac4314809f086a) (w 0x3bc22b8467091e 0x1f4438d85ef13be 0x1f3424987cb0f3e 0x1f3c1148007007a)) (q (w 0x2a1412240f9800e 0x274c2478a9d06da 0x3e404184550016 0x1f34249810313be) (w 0x2142f7806d007a 0x6c3e587d10f9e 0x2e00380d70452 0x12cc1b685910391))) (q (q (w 0x3e628b8313096a 0x3f622a88e116b5 0xa840ae82c3013e 0x238c1b6807681ff) (w 0x1f32082c2db00ef 0x82c037410f89ce 0x138c103810e822b 0x1da000c0110002)) (q (w 0x2dc12b82790586 0x1b400e806f011e 0xc4c0a180830022 0x23c025407789ca) (w 0x20c52e807701e6 0x600580850002 0x3ec11382b904f1 0x13c10c804d016e)))))))) (q (q (q (q (q (q (q (w 0xd8c076802700de 0x3fc008806d02a2 0xb740a1831301ce 0x4152878d0f2e) (w 0x600584e5010a 0x26c2005c10308c1 0x1c841dd8547078e 0x204c065404b8f36)) (q (w 0x3c03680270e2e 0x277c025812302a2 0xc34062842f0926 0x40c00580f70ba6) (w 0x1f042d087170432 0x35c03680ed0f76 0x43de8789010a 0x1efc10380f6801f))) (q (q (w 0x2143de800f09ce 0xc8400087c10e2e 0xb0c07c4001810a 0x608f8000801f) (w 0xcfa026c47b0025 0x1540d681e3080a 0x13e0ba81cd00da 0x18341cc8157106d)) (q (w 0x79402ac5410b66 0x13203bc1cd02ea 0x28943ba8225070e 0x183444b8b1f00ee) (w 0x16cc00880390106 0x13600081cd0a82 0x87c0e6804f01c1 0x4402682d5003a)))) (q (q (q (w 0x13c3b7404d8002 0x1de000804d0022 0x1af4277836f02b5 0x3a403a82970d32) (w 0x115403b80cf082e 0xa943c58797080e 0x1e143c9878d0036 0x13600084bd009a)) (q (w 0x121c2dc84670a25 0x145c04184550bb2 0x2042af839307ea 0x18442a081cd00b6) (w 0x13400080110382 0x82c0b881ac809b 0xe44041405b839a 0x1d6000804d0022))) (q (q (w 0x152c0e8808d0019 0xc4c1f083b70012 0x17bc24b83ad0286 0x2605781cd0b66) (w 0x16c0e889c3103d 0x15042d9806d01da 0x1340008011039a 0x119c40f400d80ea)) (q (w 0x127c35d85e080ef 0x1e3c22a81df11fa 0x7442d9854100ee 0x73403680ed00b6) (w 0x343c5801b0012 0x134000801100ea 0x260268015003a 0x360008011009d))))) (q (q (q (q (w 0x22ac0d581550069 0xbdc10c847d08f6 0x16cc3068683112e 0x1f1a01ac1cd0a82) (w 0x400880350142 0x1dcc3dd85a30f7a 0x1e22006c009001a 0x341c84035802a)) (q (w 0xcbc07b80110002 0x3da026c0090f7a 0x13401a404f8722 0x1452004c009001a) (w 0x16fc1f4400d814a 0x1982026c2cd006b 0x2ab4006861d0422 0x125c27982a280b7))) (q (q (w 0x1694124803080eb 0x103c08682aa8063 0x109c21280210ae2 0x1f0c059858b0222) (w 0x2ce422983748043 0x102c006824d0836 0x20a001c003014a 0xd242804077838e)) (q (w 0xd1c03f40818022 0x3ac1ac408585a6 0xc3404083430586 0x4e404181030c1a) (w 0xe402b80850bde 0x2cdc10980bc8103 0x2061af8080810b 0x23c41c382d90025)))) (q (q (q (w 0x15042b684970626 0x13b43bd87790b66 0x23600480c109d6 0x20604082f70642) (w 0x3940d086850005 0xfc1658193024a 0x169421d837302be 0xf1c0a4400396da)) (q (w 0x9d405e8b2707e6 0x284201fc2d50492 0x12e42f040a181ca 0xb9a052c455164e) (w 0x124c20f8127025a 0x2be0af88471272 0xa05bc2db068d 0xf4c050400389d6))) (q (q (w 0x28617e82f90cba 0xc05081db068d 0x10ec0af8193004a 0xe403b87d109d6) (w 0x20400482f70bde 0xe402b4003816e 0xb410940258006 0x115407e8b270bc2)) (q (w 0x1fc406f83268143 0x84c1b480d50576 0x6342f780a104a6 0x1c27685d308aa) (w 0x2447e81df005a 0xe142b982ba8143 0xdd40488429028e 0x19ec3438695016a)))))) (q (q (q (q (q (w 0x6c418486790cfa 0x13b401680a1036a 0x101c47e81df09d6 0xc0128057000e) (w 0x16940048a5d0bde 0x1fa001c01d0102 0xc19d82db072a 0x13400684aa804b)) (q (w 0x11540c68a5d0a6a 0x543c840818ba6 0xe6c02981868123 0xc1f38056816b) (w 0x1c02b40b7800e 0x31612483f2817b 0x2363bc80b50119 0x1dec3c8835f0045))) (q (q (w 0x15c01c800909d6 0xce41f780188047 0x18442c387310ada 0x61200cc76f0ef2) (w 0x119c2368a090b72 0x77c2b6837b0846 0x5a43c6878f08aa 0x101c01c84e50032)) (q (w 0xca405a87788033 0x13b4008814d0032 0x8c02b85a30012 0x32e05b80250033) (w 0x35606a8a050291 0xb0c11e81170fe5 0x22ac0c588a1105a 0x13ac3f788710b4a)))) (q (q (q (w 0x13ac0018791002a 0x940658009016e 0x8f40f6808281bf 0x2284416878f0b02) (w 0x62c1cd86a909b6 0x442f788ab02aa 0x13b427584e50006 0x32c2d28009016e)) (q (w 0x37c2a085b3004a 0x164106828e81c3 0x1661cd831302aa 0x184418e82210131) (w 0xdb402c878f0e62 0x15c01c81df08aa 0x9406f85b301c2 0x4406585a5003a))) (q (q (w 0x2405b84ed0006 0x9605a87cc8007 0x1afc05283370475 0x274c33286210d4e) (w 0x40c2a6405988aa 0x274c3928a1f0d4e 0x119c1a4409980b2 0x20c00881cf14ee)) (q (w 0x2de0038057014b 0x2dc02c82750641 0x1f2c1118217043a 0x1c3e880570182) (w 0x2cb205bc0030012 0x1643f940cb8c1a 0x87437b84030196 0x1f6c3f78223042e))))) (q (q (q (q (w 0x13ac27688710046 0x85400480b709ca 0xbdc55540238006 0xc940778abb08ce) (w 0x441b082c3158a 0xaa05bc60d000e 0x14fc09686cb0526 0x1f3449c88470926)) (q (w 0x1f44041815f016e 0x85c10e807f0f9e 0x169452e80030bde 0x15c00380090046) (w 0xfc0df402b800e 0x2db4026808103ee 0x11544e785d3031a 0x88c10b8098807f))) (q (q (w 0x11544e785d3031a 0x2060048003009b 0x15cc2bc824f01a9 0x6fc4d080348133) (w 0x57c0b18099051e 0x11544e785d3031a 0x1c9405740358b4a 0x2040488163006a)) (q (w 0x17bc22a818d007e 0x1f2c2e980090006 0xae01180070056 0x16201ac0390f9d) (w 0x11544e78223042e 0xb410980d8807f 0x15c47e81df0142 0x1154016c9cf007e)))) (q (q (q (w 0x63c00e87ef006a 0x169401584eb09da 0x8e00180090046 0x302015c59700a9) (w 0xd605e807f014a 0xcac44883310339 0x2d421c83910b4a 0xc00880770106)) (q (w 0xa0c0038023097a 0xd605e8009006a 0xc004804d00ad 0x1c3e58035000e) (w 0x20c01587cc806b 0x13b427280110eea 0x9403b402b8012 0xe40158283097a))) (q (q (w 0x2401a84ed0046 0xf0c028808c804b 0xd427684e50046 0xfa011c0250012) (w 0xd427680230fce 0x6401280090006 0x6340164019806a 0x174c22a80190b4a)) (q (w 0xd40c784ed004a 0xe00e80090006 0x3da00cc4a50ddd 0x1dcc3de832f02d6) (w 0x98c06340238006 0x4ac02080e30096 0x2bbc3df84a90926 0x12341e0844705ae))))))) (q (q (q (q (w 0x183400485a10916 0x119c08180030f8e 0x2d2400187c10642 0x1ef43b9802308ce) (w 0x3c2011c0030f76 0x2444d87bf09fa 0x4a012c0030f86 0x95c16080a901a2)) (q (w 0x8e41928219032a 0x75c012834b061a 0x1f0400885c70c1a 0xcbc07b80030046) (w 0x62015c0030f7a 0x4f416182e9032e 0x81c18687bf0152 0x443068529004a))) (q (q (w 0x100400187bd0012 0x11ec23e801301ee 0xcbc3e080230056 0x3da00cc0030f7a) (w 0x1ef4011c32f0a22 0x9600187730032 0x1a0c17b82d30335 0x9ac146839a8057)) (q (w 0x31409581290f7e 0xac3e3854305aa 0x6400187c30f76 0x13c00480250b4a) (w 0xc3de832f0022 0x8c3e040198032 0xc004801909d6 0x4c20080468047)))) (q (q (w 0x2d40bf820311e2 0x15042d984e50046 0x15b41c380530736 0x13ac3e084ed0f7e) (w 0x1ef400180090032 0x13f425940198006 0x1e40e8812303e2 0x163c2c2825b04d2)) (q (w 0x189406e87bf048e 0x168430880210172 0xb0c00a83170012 0x643c481190f8e) (w 0x8600185b50022 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17114644520),(1,2089045),(2,2150150837085366486082543937691666),(3,6980034645),(4,2089000),(5,53332421566529),(6,50583239565331),(7,574473395282612384192801513524),(8,163),(9,14631420108),(10,1581108),(11,1139511322648936488),(12,2089025),(13,12885753920),(14,96),(15,9798992004),(16,77075994693907835265990743),(19,1044926384022028328),(20,56630687997993),(23,37936842579973),(24,262474722835028543486132781062),(25,9371513493580740706357),(27,786519),(28,8322211925),(29,105561505669204),(30,15368634420),(33,34088551882759),(34,1153061708849963198),(36,104465886683271),(40,127008962437172),(45,2535563671553217339956758638018564),(46,9195020328),(47,8560081975006121230376),(48,74357498019799896817729576),(49,9195003944),(50,16980123831),(51,139103724937412),(52,9731907624),(53,262472608211071987804788867116),(54,1122344),(55,1044931881580167208),(56,127005875036212),(57,125906363392052),(58,139103724937421),(61,3136266277794537988117),(62,572025878663061569),(65,2064508),(66,20771215915287851732636566486054748164),(67,2072672),(68,9445764402760879775782),(69,17614096561584327188230061121308409888),(71,16912228445),(73,454916894383054889),(74,100609676443681),(75,563017579560869933),(77,38388006918186353922916405),(78,69822218163097842706210856),(81,571992889958408224),(83,21103644608691097889752363336064270377),(88,103363018915880),(93,84024698282161779601981458),(95,9445872503453977682082),(96,12214665270),(100,572025878663061570),(103,391858251249393671),(105,1139536612759576738),(107,1908776),(109,105016045478050),(119,51682818564148),(128,8322375767),(130,70126146885093315647807553),(131,9003056068993060544676),(137,572025878663061551),(138,1044931331824353320),(141,1153061705292939447),(144,571987392802971689),(151,38387232159450402621153321),(153,105561505751093),(154,722988418740655753939327975428),(155,38388006931717495716503634),(159,125905692565544),(160,90718635196456),(161,125905154768936),(163,67076048461901),(166,6107619413),(167,774709854475821097),(168,70126183859667699789512744),(174,1031424929914322984),(176,1819512527936528430),(178,468430991934283783),(179,70126220505421030774784055),(182,100617059360808),(185,100616522227752),(186,127005875298344),(192,1144040764491153513),(193,572025877991931983),(196,140754602934455),(204,727940178971566247381821734952),(206,35666484901452295575085077),(211,1044931881714614312),(212,2576175536713881281387383289954380),(214,1044931881714384936),(215,134151425646644),(217,4612122903879489126432),(219,572010484829118496),(221,2150158271677774314969489882955825),(222,127006546518056),(224,12953460776),(225,38387305919405099762327593),(226,38386567995586860485615652),(229,15638241320),(230,15638257704),(231,53332018733109),(232,102266259734690),(234,270246217769164845),(238,572025875844210733),(239,53332153114692),(255,36875927261441581319364686),(263,32038969464754120205443078),(265,490947339595644932),(271,4612122914324514005045),(272,17114456257),(278,32989308690452),(283,869291495843684413),(289,8389312565),(298,12282388532),(307,51682885427219),(311,4612100382582011887636),(314,4612140935321771057205),(317,1098981675118002228),(318,1098976176620339252),(332,104465886920854),(336,1031427681042202664),(338,16980115520),(339,38388006918186353922859061),(342,135255434215631),(345,1135007168165814326),(346,69825297080375),(349,391843407506776071),(350,869298093988085922),(359,17047724158),(363,468430991934496847),(369,139101174251680),(377,38387195238944507204976679),(378,1143983580423823413),(381,172881056634407381060016889311419118747680),(384,571992890830880815),(390,16980549684),(393,16443547700),(399,105015642783906),(401,139103724937380),(402,1139514621251829812),(410,124807187562548),(418,9445881521099197178046),(430,572010483352567863),(441,4353895502397200211990),(443,4685936901221664596009),(447,21103644531930654356122563617545666566),(448,81922609545268),(467,81922609561652),(468,572010484829167648),(473,1099005318040944749),(480,53332622811168),(481,70126146709437536547643445),(486,1139538264443338916),(488,35737148137504),(500,563017030140862524),(535,139103522553943),(540,16980410468),(543,74357940935342691024519315),(552,572008833883758630),(577,38387453493360987906490416),(610,4686035998007666155573),(611,2080887),(616,139102852333772),(623,139103656788055),(625,16980426854),(640,16980033590),(656,1639378441399271468),(670,9372080965826292457557),(698,1044962122311065735),(709,100615448461396),(781,1769950938648330244),(788,468429892288651341),(804,3252517),(810,3252519),(824,14352044320389790793794),(847,14610298737421724516418),(857,31435797989182994966487072),(920,1148544912331382946),(1028,69825297276990),(1036,130300450209876),(1050,53332018757652),(1078,468430992873914404),(1081,572022030372397118),(1090,10134519894),(1093,69827377766453),(1094,571992890495352870),(1101,3911173669917072728105),(1104,32989040255012),(1109,531458844581601318),(1110,571992890495377446),(1115,572010484829167686),(1116,69827377856604),(1120,9445602264932790042685),(1125,563000535318700052),(1137,563000536661000252),(1150,53332153114644),(1151,53332153114677),(1153,46733271162933),(1154,262474118076930293647676858374),(1162,436895898266763281),(1188,51682885672982),(1219,69825498669088),(1220,572010485097603104),(1268,486445941273698372),(1271,69825297129531),(1280,108312969494662),(1313,122408425186410819356295234),(1317,463904850171043881),(1326,67),(1339,53332622876737),(1365,1153061707239112879),(1373,53330676531260),(1375,1135012665455452224),(1383,4686035998007800373303),(1390,571992890830938160),(1420,572017632325853246),(1431,12752183462),(1432,563017029805056045),(1462,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720568 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x46c01084670311 0x1ef400c87890c22 0x8600187bb0f82 0x344091810703a1) (w 0x3d42be85890062 0x4c23d80451556 0x22427e82210216 0xdcc17b87bf0166)) (q (w 0x4400a8a4b1136 0x1e24308879b0f86 0x13ac2d080030032 0x1eec0b2800902be) (w 0x1f0427580210ee6 0x4a004c0030012 0x173400882210e62 0x1e24308831d068a))) (q (q (w 0xc00485410032 0x40c16d81b28007 0x4408582e28013 0x1074017861a8027) (w 0x10c05d819d0c6a 0x36006824914ba 0x8da00cc13f00dd 0x2afc3c440218216)) (q (w 0x9629e87c88047 0xaf2015c0110649 0x4418f402d8022 0xc600880d2805f) (w 0x2fa01ac01101b5 0x72c00c40118022 0x238c13a80848033 0x115446580ad05aa)))) (q (q (q (w 0x9a4107826c807f 0x10e02189048083 0x8b2022c4e30fe5 0x14043c04047858a) (w 0xb440ea8adc8097 0xbfc02188ac809b 0x13e08087d08087 0x1f22029c003059d)) (q (w 0xb5c24640558006 0x25c598405788da 0x1de203813680b3 0x1dd417b8175165d) (w 0x1f3c52e82a70136 0x5d4061806080f3 0x6f43ba40618b6e 0x1e603c878a80ff))) (q (q (w 0xc3e4803f0f31 0x51c0d4403f8492 0x1e243c58407029a 0x297401f85bb054e) (w 0x7f424140818266 0x11c02f8043042a 0x7140ce800d0246 0x22340b381550f76)) (q (w 0xa9416782ff009a 0x7340408083009e 0xc25e801d00da 0x1f5a006c5a50492) (w 0x10e00187c905ea 0x55445080211155 0x70403781ad0246 0x3403681cd0b4a))))) (q (q (q (q (w 0x1dbc2628772801b 0xc263800d013a 0x1e0a010c01d08de 0x1b4006800300c2) (w 0x840414047839a 0x12f40418079008e 0x1842804021808e 0x3403681cd0042)) (q (w 0x23f403d89488043 0x1dcc023c8b708de 0x84006801d037a 0x34010807f0086) (w 0xb0c00c802c801b 0x60401f821f0382 0x1e0c0038039003a 0x1b400680010f92))) (q (q (w 0x8600e888b0033 0xbfc23782f308a1 0x11402582a5010e 0x6400680210106) (w 0x8400980828033 0xb8413740198032 0x70403781230156 0x60401283c30f32)) (q (w 0xe400e806d09ca 0x43e48053000e 0x11c3e04001801a 0x1e2403b801a8043) (w 0xfa401d402588de 0x34010802505aa 0x42dd80190506 0xf04045400d803a)))) (q (q (q (w 0x261c16981b7091a 0x297423789ef0206 0x20c152804f0002 0x340418087001a) (w 0x744458000801b 0x403280828003 0x90c000c019001a 0x660e787ba801b)) (q (w 0x600087cb0002 0x3404180130549 0x19415240018002 0x410b8300801b) (w 0x8646089028027 0xad413380050081 0x13c52e82bb08de 0x1600081210492))) (q (q (w 0x71427181230645 0xc167800106ee 0xbdc01040258f76 0xc400880451496) (w 0x94152810b0c26 0x463dd80830002 0x1eec00880930871 0x1404180c10002)) (q (w 0x3040018083059e 0x861218005803a 0x1c012c88b0f91 0xc00e80050042) (w 0x740e7800c800b 0x90c3dd87d5000a 0x6dc035848a801b 0xb4c081801307a2)))))) (q (q (q (q (q (w 0x11bc4f787c314ba 0xc3e48001003a 0x6a009c00d000e 0x4c3e3800500ca) (w 0x92002c00d000e 0x1400680070006 0xdfc0204005803a 0x11bc0b382bb04ce)) (q (w 0x139452e81210022 0x142758045009e 0x92404180530002 0x222c006c04b003a) (w 0x4447f87c88023 0x7400680030486 0x44c22a805a801b 0x20c0ee80cf003a))) (q (q (w 0x1fb43bc840716da 0x1efc3f384390f9a 0x400284ed001a 0x64152400d8006) (w 0x17aa008c00d00ca 0x7a412e85c9087e 0xde40a78a0109a2 0x20640338323055a)) (q (w 0x1d42cb84ed0072 0x125c2ba85b70106 0x42758045001a 0x72009c00509ca) (w 0x4604180130022 0x9400840138486 0x22e401940198006 0x77c02c80ad0426)))) (q (q (q (w 0x64203845511fa 0x400284ed0026 0x4600e80110006 0x1f343f680470039) (w 0x3414180110f7e 0x400284ed0006 0x160b080a68003 0x122006c0010079)) (q (w 0x5cc0d38027006a 0x3e00788b88023 0x4e00f806302a1 0x20a00cc1050f91) (w 0x3c1f440218012 0x42dd87890046 0x17408a802a801f 0xc8c1e68013066a))) (q (q (w 0x50c18981af0396 0x1f400c40138002 0x72c0098083011e 0x400680030286) (w 0x660b384de8027 0x62011c2ff025e 0xbfc27e802309d6 0x7fa00ccacf0106)) (q (w 0x101c2dd814d0306 0x1dcc02585010566 0x8200cc4990032 0x2974009801900a6) (w 0x50c0074013801a 0x1e6400d84e5054a 0x543c480390006 0xdb41d9400f8002))))) (q (q (q (q (w 0x13ac20b88b90f22 0x1e6400d8313001e 0x2afc01c84070006 0x400a82a50f12) (w 0x9f2007c013001a 0x413d40138002 0x86000830c8033 0x952011c0010625)) (q (w 0x401540258002 0xae0008072804f 0x142016c0010269 0x407740318002) (w 0xd600083a68067 0x50a01dc0010701 0x400a403d8002 0xfe0008070802b))) (q (q (w 0x252020c0010281 0x40d740438002 0x12600082a0808f 0x2c2026c00102b9) (w 0x400b40518002 0x3e007801c8003 0x4200bc0030fc5 0x12401e803b0396)) (q (w 0x7a026c00f009a 0xf4011802b008e 0x1c2728011001e 0x340078049007a) (w 0xa43fa4007809a 0x154003800f0062 0x2c17d40118006 0xf443de846f036e)))) (q (q (q (w 0x1f0c00680430146 0x297402a800f000e 0x10c1d4801c803f 0x3400f8011001e) (w 0x1e44275801a801b 0x1c0078031002a 0x18a40dd4007801a 0x29dc247834108e2)) (q (w 0x115c081835d058e 0x1aca006c2ff10e6 0x27c41a400f88a6 0x1bc40348109019a) (w 0x1441b78915110a 0x123c16182c70376 0x40c55d84710682 0x1e7c3e6803308ae))) (q (q (w 0x131c17f88730fa2 0x4600387cb0bde 0x1e7c00884ed0019 0x131c3c587d10f9a) (w 0x1c3e587bb0bde 0x9c01a8018801b 0xbc14c816d02e6 0x2404180210002)) (q (w 0x63cf80c3004a 0xcc2388a430009 0x427680a3001e 0x26243e887cd0f3e) (w 0x1dd400387cb0086 0x543dd878b001a 0x202426484228003 0xa9417f84511632))))))) (q (q (q (w 0x20c000846f0b52 0x29740648000800b 0x59a002c005001b 0xa943e082ff039a) (w 0xe404180050002 0x1482002c00d0002 0xb443689e90262 0x6641bd83a106da)) (q (w 0xfd432486550d7e 0x35c036869f0ce2 0x15c00583c1091a 0x13c23784e70926) (w 0x1c025842f0086 0x4c020858a8017 0x5d42db803b053e 0x940058045007e))) (q (q (w 0xe452e804b0f12 0x1400080830042 0x1e3c273801a8017 0x2743c84007800e) (w 0x16a403e876f000e 0x14000800b08de 0x1f0c3cd81c2800b 0x400280390f12)) (q (w 0x401b8015001a 0x152002c7d70003 0x2400b40078002 0x1400380010072) (w 0x1e62002c00314ba 0xc0008005002a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h44 h58 h60 h64 h76 h79 h92 h100 h108 h120 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u108 (R u100 (R u76 Z2258 76) 100) 108)
  have u106 := (R u108 (R u100 (R u76 Z2264 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2267 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2269 76) 100) 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720568 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1145 21),(R u120 (R u100 Z2049 100) 120),Z3258⟩,⟨Z370,(R Z1340 u92 92),Z2437,Z3612⟩,⟨(R u14 Z792 14),Z1562,(R u100 Z2689 100),Z3982⟩,⟨Z985,Z1785,(R u121 Z2932 121),Z4063⟩⟩,⟨⟨Z35,Z1196,Z2188,Z3323⟩,⟨(R u14 Z465 14),(R Z1392 u92 92),Z2557,Z3668⟩,⟨(R u85 (R u65 Z875 65) 85),Z1592,(R Z2777 u56 56),Z4001⟩,⟨Z1027,(R u100 Z1867 100),(R u60 (R u57 Z3001 57) 60),(R Z4084 u107 107)⟩⟩,⟨⟨(R u1 Z92 1),(R u120 Z1227 120),(R u101 Z2317 101),Z3446⟩,⟨(R u79 (R u76 Z543 76) 79),Z1496,Z2604,Z3811⟩,⟨Z923,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2837 120),Z4021⟩,⟨(R u85 Z1060 85),(R u37 Z1907 37),(R u57 Z3117 57),(R Z4117 u106 106)⟩⟩,⟨⟨(R u100 Z177 100),Z1288,(R u14 Z2347 14),Z3521⟩,⟨(R u14 Z684 14),(R u14 Z1519 14),Z2645,Z3871⟩,⟨Z946,(R u37 (R u1 Z1677 1) 37),(R u120 Z2908 120),(R Z4041 u112 112)⟩,⟨(R Z1102 u150 150),(R u37 Z1972 37),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z4139 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z9 1),(R u85 Z1166 85),(R u57 Z2070 57),Z3262⟩,⟨Z402,Z1355,(R (R Z2457 u44 44) u176 176),Z3635⟩,⟨(R u79 (R u76 Z808 76) 79),(R Z1577 u15 15),(R u37 (R u21 Z2716 21) 37),Z3986⟩,⟨Z992,(R u100 Z1801 100),(R u121 Z2936 121),(R Z4068 u106 106)⟩⟩,⟨⟨(R u1 Z42 1),Z1213,(R (R Z2194 u44 44) u171 171),Z3328⟩,⟨(R u14 Z477 14),(R u21 Z1456 21),(R (R Z2565 u58 58) u178 178),Z3696⟩,⟨Z897,(R u79 Z1598 79),(R u120 Z2793 120),Z4005⟩,⟨Z1038,(R u37 Z1879 37),(R u57 Z3011 57),Z4090⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1239 57),Z2330,Z3491⟩,⟨(R u79 Z555 79),Z1504,Z2613,Z3818⟩,⟨Z927,Z1641,(R u120 Z2841 120),Z4026⟩,⟨(R u85 Z1066 85),(R u37 Z1912 37),(R u121 Z3137 121),(R Z4123 u106 106)⟩⟩,⟨⟨(R u76 Z184 76),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2383,Z3545⟩,⟨(R u14 Z690 14),Z1533,Z2651,Z3900⟩,⟨Z959,(R u101 (R u65 Z1703 65) 101),(R u57 Z2919 57),Z4045⟩,⟨(R u85 Z1107 85),(R u101 Z1985 101),Z3208,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1170 85),(R u121 Z2109 121),(R u120 Z3299 120)⟩,⟨(R u1 Z414 1),(R (R Z1364 u28 28) u155 155),Z2488,Z3644⟩,⟨Z830,Z1583,(R u101 (R u85 Z2742 85) 101),Z3990⟩,⟨Z1002,(R u100 Z1848 100),(R u121 Z2943 121),Z4072⟩⟩,⟨⟨(R u65 Z63 65),(R u120 Z1218 120),(R u37 Z2281 37),Z3384⟩,⟨(R u76 Z499 76),(R u21 Z1467 21),Z2588,Z3757⟩,⟨Z902,Z1608,Z2797,Z4013⟩,⟨(R u21 Z1044 21),(R u101 Z1890 101),(R u57 Z3015 57),Z4094⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1251 57),(R u14 Z2336 14),Z3498⟩,⟨(R u79 Z660 79),Z1511,(R Z2619 u179 179),Z3824⟩,⟨Z932,(R Z1654 u92 92),(R u120 Z2889 120),Z4032⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1938 101),(R u121 Z3150 121),(R Z4127 u107 107)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2390,Z3559⟩,⟨(R u79 Z771 79),Z1544,(R u120 Z2674 120),(R Z3908 u107 107)⟩,⟨Z969,Z1732,(R u57 Z2924 57),Z4052⟩,⟨(R u85 Z1111 85),(R u101 Z1997 101),Z3226,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1188,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3318⟩,⟨(R u65 Z447 65),(R Z1388 u92 92),Z2541,Z3651⟩,⟨(R u21 (R u1 Z849 1) 21),(R u79 Z1587 79),Z2770,(R Z3997 u107 107)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u100 Z1854 100),(R u121 Z2979 121),Z4078⟩⟩,⟨⟨(R u65 Z69 65),(R u120 Z1223 120),(R u37 Z2296 37),Z3427⟩,⟨(R (R Z533 u12 12) u15 15),(R u85 Z1481 85),Z2592,Z3773⟩,⟨Z908,(R (R Z1627 u28 28) u160 160),Z2823,Z4017⟩,⟨(R u21 Z1050 21),(R u101 Z1898 101),Z3105,Z4102⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u121 Z1271 121),Z2343,Z3505⟩,⟨(R u14 Z676 14),Z1515,Z2641,Z3866⟩,⟨Z942,(R Z1658 u92 92),(R u120 Z2903 120),Z4036⟩,⟨(R u21 Z1080 21),(R u37 Z1961 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4133 u112 112)⟩⟩,⟨⟨(R u79 Z334 79),(R Z1336 u92 92),(R Z2408 u15 15),Z3608⟩,⟨(R u79 Z775 79),Z1554,(R u120 Z2680 120),Z3913⟩,⟨Z979,(R u100 Z1754 100),(R u57 Z2928 57),Z4057⟩,⟨(R u21 Z1133 21),Z2026,(R (R Z3233 u64 64) u191 191),Z4159⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1156 85),(R u120 (R u100 Z2056 100) 120),Z3259⟩,⟨(R Z375 u136 136),Z1341,Z2439,Z3613⟩,⟨(R u14 Z793 14),Z1566,(R u120 (R u100 Z2692 100) 120),Z3983⟩,⟨Z988,(R Z1787 u36 36),(R u121 Z2933 121),Z4064⟩⟩,⟨⟨(R u1 Z37 1),Z1199,(R (R Z2191 u44 44) u171 171),Z3325⟩,⟨(R u14 Z466 14),Z1393,Z2560,Z3670⟩,⟨Z883,(R u79 Z1595 79),(R u120 Z2790 120),Z4002⟩,⟨Z1028,(R u37 Z1873 37),(R u60 (R u57 Z3002 57) 60),(R Z4085 u112 112)⟩⟩,⟨⟨(R u1 Z102 1),(R u120 Z1228 120),(R u101 Z2320 101),Z3470⟩,⟨(R u79 (R u76 Z544 76) 79),Z1500,Z2606,Z3813⟩,⟨Z924,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2838 120),(R Z4023 u106 106)⟩,⟨(R u85 Z1062 85),(R u37 Z1908 37),(R u57 Z3118 57),(R Z4118 u106 106)⟩⟩,⟨⟨(R u76 Z181 76),Z1294,(R u14 Z2348 14),Z3522⟩,⟨(R u14 Z687 14),(R u14 Z1520 14),Z2646,Z3872⟩,⟨Z954,(R u37 (R u1 Z1678 1) 37),(R u120 Z2909 120),Z4042⟩,⟨(R u85 Z1103 85),(R u37 Z1973 37),Z3205,(R Z4140 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u85 Z1167 85),(R u57 Z2074 57),Z3263⟩,⟨Z404,Z1358,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3639⟩,⟨(R u79 (R u76 Z809 76) 79),(R Z1579 u15 15),(R u37 (R u21 Z2719 21) 37),Z3987⟩,⟨Z993,(R Z1817 u107 107),(R u121 Z2938 121),(R Z4069 u107 107)⟩⟩,⟨⟨(R u1 Z43 1),(R u120 Z1215 120),(R (R Z2195 u44 44) u171 171),Z3351⟩,⟨(R u14 Z478 14),(R u21 Z1458 21),(R (R Z2566 u58 58) u178 178),Z3752⟩,⟨Z898,(R u79 Z1599 79),(R u120 Z2794 120),Z4006⟩,⟨(R Z1039 u92 92),(R u37 Z1880 37),(R u57 Z3012 57),Z4091⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1242 57),Z2332,Z3493⟩,⟨(R u108 (R u76 Z604 76) 108),(R u14 Z1506 14),(R Z2615 u179 179),Z3820⟩,⟨Z928,Z1646,Z2849,Z4027⟩,⟨(R u85 Z1068 85),(R u37 Z1913 37),(R u121 Z3138 121),(R (R Z4124 u107 107) u112 112)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2385,Z3546⟩,⟨(R (R u14 Z695 14) u142 142),Z1537,(R u60 Z2656 60),Z3901⟩,⟨Z962,(R u101 (R u65 Z1704 65) 101),(R u57 Z2921 57),Z4048⟩,⟨(R u85 Z1108 85),(R u101 Z1986 101),Z3209,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1180,(R (R Z2112 u106 106) u107 107),(R u120 Z3305 120)⟩,⟨(R u1 Z420 1),(R (R Z1365 u28 28) u155 155),(R u57 Z2490 57),Z3645⟩,⟨(R u21 (R u1 Z836 1) 21),Z1584,(R u101 (R u85 Z2745 85) 101),Z3991⟩,⟨(R (R Z1011 u28 28) u148 148),(R u108 (R u100 Z1849 100) 108),(R u121 Z2944 121),Z4073⟩⟩,⟨⟨(R u65 Z64 65),Z1219,(R u37 Z2284 37),Z3385⟩,⟨Z512,(R Z1470 u157 157),Z2589,Z3765⟩,⟨Z903,Z1609,Z2799,Z4014⟩,⟨(R u21 Z1045 21),(R u101 Z1892 101),(R u121 Z3036 121),Z4099⟩⟩,⟨⟨(R u65 Z130 65),Z1256,Z2340,Z3500⟩,⟨(R (R Z669 u69 69) u78 78),(R u14 Z1512 14),(R Z2620 u179 179),Z3825⟩,⟨Z934,(R Z1655 u92 92),(R u120 Z2894 120),Z4033⟩,⟨Z1076,(R u101 Z1939 101),Z3158,(R Z4128 u107 107)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1322,Z2394,Z3560⟩,⟨(R u79 Z772 79),(R Z1550 u78 78),(R u100 Z2676 100),(R Z3909 u112 112)⟩,⟨Z970,(R Z1734 u36 36),(R u57 Z2925 57),(R Z4054 u106 106)⟩,⟨Z1129,(R u101 Z1998 101),Z3227,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1190,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3319⟩,⟨(R u65 Z450 65),(R Z1389 u92 92),Z2547,Z3661⟩,⟨(R u85 (R u65 Z862 65) 85),Z1588,Z2771,(R Z3998 u107 107)⟩,⟨Z1016,(R u108 (R u100 Z1855 100) 108),(R u121 Z2981 121),(R Z4081 u106 106)⟩⟩,⟨⟨(R u65 Z71 65),(R u120 Z1224 120),(R Z2299 u173 173),Z3428⟩,⟨(R (R Z534 u12 12) u15 15),(R u85 Z1482 85),Z2593,Z3774⟩,⟨Z920,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2824,Z4018⟩,⟨(R u21 Z1052 21),(R u101 Z1901 101),(R u57 Z3106 57),(R (R Z4114 u106 106) u107 107)⟩⟩,⟨⟨(R u100 Z174 100),(R u121 Z1274 121),(R u14 Z2344 14),Z3506⟩,⟨(R u14 Z677 14),(R u14 Z1516 14),Z2642,Z3867⟩,⟨Z943,Z1659,(R u120 Z2905 120),Z4037⟩,⟨(R u21 Z1081 21),(R u37 Z1969 37),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z4134 u112 112)⟩⟩,⟨⟨(R u79 Z343 79),(R Z1337 u92 92),(R u79 Z2424 79),Z3609⟩,⟨(R u79 Z776 79),Z1557,(R u100 Z2683 100),Z3916⟩,⟨Z980,Z1765,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4058⟩,⟨(R u21 Z1140 21),(R (R Z2032 u36 36) u56 56),(R (R Z3234 u64 64) u191 191),Z4160⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u85 Z1157 85),Z2064,Z3260⟩,⟨(R Z376 u136 136),Z1352,Z2444,Z3632⟩,⟨Z797,Z1571,Z2700,Z3984⟩,⟨Z989,(R Z1788 u36 36),(R u121 Z2934 121),Z4065⟩⟩,⟨⟨(R u1 Z38 1),(R Z1205 u56 56),(R (R Z2192 u44 44) u171 171),Z3326⟩,⟨Z469,(R u21 Z1449 21),(R (R Z2562 u58 58) u178 178),Z3689⟩,⟨Z894,(R u79 Z1596 79),(R u120 Z2791 120),Z4003⟩,⟨(R Z1036 u92 92),(R u37 Z1875 37),(R u60 (R u57 Z3003 57) 60),(R Z4086 u112 112)⟩⟩,⟨⟨(R u1 Z103 1),Z1229,(R u101 Z2322 101),Z3488⟩,⟨(R u76 Z546 76),Z1501,Z2607,Z3816⟩,⟨Z925,Z1634,(R u120 Z2839 120),(R Z4024 u107 107)⟩,⟨(R u85 Z1064 85),(R u37 Z1910 37),Z3129,(R Z4119 u106 106)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z1296,(R (R (R Z2377 u78 78) u106 106) u112 112),Z3524⟩,⟨(R u14 Z688 14),Z1527,Z2647,Z3898⟩,⟨Z956,(R u101 (R u65 Z1692 65) 101),(R u120 Z2910 120),Z4043⟩,⟨(R u85 Z1104 85),(R u37 Z1974 37),Z3206,Z4141⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1168 85),(R u57 Z2076 57),(R u120 Z3292 120)⟩,⟨Z405,(R (R Z1362 u28 28) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3641⟩,⟨(R u79 Z811 79),Z1580,(R u37 (R u21 Z2720 21) 37),Z3988⟩,⟨Z995,(R u100 Z1845 100),(R u121 Z2939 121),(R Z4070 u112 112)⟩⟩,⟨⟨(R u1 Z44 1),Z1216,Z2276,Z3352⟩,⟨Z479,(R u21 Z1461 21),(R (R Z2567 u58 58) u178 178),Z3754⟩,⟨Z899,Z1601,(R u120 Z2795 120),Z4007⟩,⟨(R Z1040 u92 92),(R u37 Z1885 37),(R u57 Z3013 57),Z4092⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1245 57),(R u14 Z2333 14),Z3495⟩,⟨(R (R u76 Z612 76) u92 92),Z1507,(R Z2616 u179 179),Z3821⟩,⟨Z929,Z1647,Z2850,Z4028⟩,⟨(R u85 Z1069 85),(R u101 Z1933 101),(R u121 Z3143 121),(R Z4125 u107 107)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2387,Z3550⟩,⟨(R u79 Z757 79),Z1539,(R u60 Z2662 60),Z3905⟩,⟨Z967,Z1712,(R u57 Z2922 57),Z4049⟩,⟨(R u85 Z1109 85),(R u101 Z1987 101),Z3210,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1182,Z2135,(R (R Z3313 u112 112) u124 124)⟩,⟨(R u65 Z434 65),(R (R Z1366 u28 28) u155 155),Z2511,Z3647⟩,⟨(R u21 (R u1 Z842 1) 21),(R u79 Z1585 79),(R u101 (R u85 Z2746 85) 101),(R Z3995 u106 106)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u108 (R u100 Z1852 100) 108),(R u121 Z2945 121),Z4074⟩⟩,⟨⟨(R u65 Z67 65),(R u120 Z1221 120),(R u37 Z2287 37),Z3424⟩,⟨Z528,(R u85 Z1475 85),Z2590,Z3767⟩,⟨Z904,Z1614,Z2804,Z4015⟩,⟨(R u21 Z1046 21),(R u101 Z1894 101),(R u121 Z3038 121),Z4100⟩⟩,⟨⟨Z139,(R u121 Z1265 121),Z2341,Z3501⟩,⟨(R u14 Z672 14),Z1513,Z2627,Z3854⟩,⟨Z936,Z1656,(R u120 Z2899 120),Z4034⟩,⟨(R u21 Z1077 21),(R u37 Z1959 37),Z3166,(R Z4131 u107 107)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1331,Z2399,Z3561⟩,⟨(R u79 Z773 79),(R Z1551 u78 78),Z2677,Z3910⟩,⟨Z971,(R Z1735 u36 36),(R u57 Z2926 57),(R Z4055 u107 107)⟩,⟨(R u21 Z1130 21),Z2011,Z3231,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1193,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3321⟩,⟨Z455,(R Z1390 u92 92),Z2551,Z3663⟩,⟨(R u85 (R u65 Z868 65) 85),(R u79 Z1589 79),Z2773,(R Z3999 u112 112)⟩,⟨Z1021,(R u100 Z1857 100),Z2999,(R Z4082 u106 106)⟩⟩,⟨⟨Z87,Z1225,(R u101 Z2304 101),Z3430⟩,⟨(R u79 (R u76 Z539 76) 79),(R u85 Z1487 85),Z2594,Z3800⟩,⟨Z921,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2829 u56 56),Z4019⟩,⟨(R u21 Z1057 21),(R u101 (R Z1904 u69 69) 101),(R u57 Z3111 57),(R (R Z4115 u106 106) u112 112)⟩⟩,⟨⟨(R u76 Z175 76),(R u121 Z1277 121),(R u14 Z2345 14),Z3517⟩,⟨(R u14 Z678 14),(R u14 Z1517 14),Z2643,Z3868⟩,⟨Z944,(R u37 (R u1 Z1666 1) 37),(R u120 Z2906 120),(R Z4039 u106 106)⟩,⟨(R u21 Z1083 21),(R u37 Z1970 37),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z4135 u112 112)⟩⟩,⟨⟨(R Z349 u69 69),(R Z1338 u92 92),(R u79 Z2428 79),Z3610⟩,⟨Z777,Z1558,(R u120 (R u100 Z2685 100) 120),Z3917⟩,⟨Z982,Z1782,(R u121 Z2930 121),Z4059⟩,⟨(R u21 Z1142 21),(R (R Z2034 u36 36) u56 56),(R (R Z3235 u64 64) u191 191),Z4161⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u85 Z1159 85),(R u57 Z2067 57),Z3261⟩,⟨(R Z377 u136 136),Z1353,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3633⟩,⟨(R (R Z802 u12 12) u15 15),(R Z1574 u15 15),(R u37 (R u21 Z2710 21) 37),Z3985⟩,⟨Z990,(R u100 Z1797 100),(R u121 Z2935 121),Z4066⟩⟩,⟨⟨(R u1 Z39 1),(R Z1206 u56 56),(R (R Z2193 u44 44) u171 171),Z3327⟩,⟨(R u14 Z476 14),(R u21 Z1452 21),(R (R Z2563 u58 58) u178 178),Z3694⟩,⟨Z896,Z1597,(R u120 Z2792 120),Z4004⟩,⟨(R Z1037 u92 92),(R u37 Z1876 37),(R u57 Z3010 57),Z4088⟩⟩,⟨⟨(R u1 Z104 1),Z1235,Z2329,Z3489⟩,⟨(R u79 Z550 79),(R u14 Z1503 14),Z2610,Z3817⟩,⟨Z926,Z1640,(R u120 Z2840 120),(R Z4025 u112 112)⟩,⟨(R u85 Z1065 85),(R u37 Z1911 37),(R u121 Z3132 121),(R Z4122 u106 106)⟩⟩,⟨⟨(R u100 Z183 100),Z1305,Z2382,Z3525⟩,⟨(R u14 Z689 14),Z1530,(R u60 Z2649 60),Z3899⟩,⟨Z957,(R u101 (R u65 Z1698 65) 101),(R u120 Z2911 120),Z4044⟩,⟨(R u85 Z1106 85),(R Z1983 u167 167),Z3207,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1169 85),(R u57 Z2080 57),Z3294⟩,⟨(R u1 Z408 1),(R (R Z1363 u28 28) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3642⟩,⟨(R u76 Z820 76),(R u79 Z1582 79),(R u101 (R u85 Z2736 85) 101),Z3989⟩,⟨Z996,(R u108 (R u100 Z1846 100) 108),(R u121 Z2941 121),Z4071⟩⟩,⟨⟨(R u1 Z45 1),(R u120 Z1217 120),(R u37 Z2278 37),Z3359⟩,⟨(R u76 Z488 76),(R u21 Z1462 21),Z2586,Z3756⟩,⟨Z901,Z1606,Z2796,Z4008⟩,⟨(R Z1041 u92 92),(R u37 (R Z1888 u5 5) 37),(R u57 Z3014 57),Z4093⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1248 57),Z2335,Z3496⟩,⟨(R (R Z644 u5 5) u15 15),(R u14 Z1510 14),(R Z2618 u179 179),Z3823⟩,⟨Z930,(R Z1653 u92 92),(R u120 Z2888 120),Z4029⟩,⟨(R u85 Z1073 85),(R u101 Z1934 101),(R u121 Z3144 121),(R Z4126 u107 107)⟩⟩,⟨⟨Z285,(R (R Z1313 u58 58) u154 154),Z2388,Z3557⟩,⟨(R u79 Z767 79),Z1541,(R (R Z2670 u36 36) u56 56),(R Z3907 u106 106)⟩,⟨Z968,Z1729,(R u57 Z2923 57),Z4050⟩,⟨(R u85 Z1110 85),(R u101 Z1995 101),Z3211,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1187,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3317⟩,⟨(R u65 Z441 65),(R Z1367 u155 155),(R u121 Z2516 121),Z3649⟩,⟨(R u21 (R u1 Z847 1) 21),Z1586,Z2753,(R Z3996 u106 106)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u108 (R u100 Z1853 100) 108),(R u121 Z2977 121),Z4077⟩⟩,⟨⟨(R u65 Z68 65),Z1222,(R u37 Z2290 37),Z3425⟩,⟨Z532,(R u85 Z1478 85),Z2591,Z3769⟩,⟨Z906,Z1620,Z2806,Z4016⟩,⟨(R u21 Z1049 21),(R u101 Z1896 101),(R u121 Z3040 121),Z4101⟩⟩,⟨⟨Z141,(R u121 Z1268 121),(R u14 Z2342 14),Z3503⟩,⟨(R u14 Z674 14),(R u14 Z1514 14),Z2640,Z3865⟩,⟨Z941,(R Z1657 u92 92),(R u120 Z2900 120),Z4035⟩,⟨(R u21 Z1078 21),(R u37 Z1960 37),Z3178,(R Z4132 u107 107)⟩⟩,⟨⟨(R u79 Z331 79),(R Z1335 u92 92),(R Z2406 u15 15),Z3606⟩,⟨(R u79 Z774 79),Z1553,(R u120 (R u100 Z2679 100) 120),Z3911⟩,⟨Z972,(R u100 Z1750 100),(R u57 Z2927 57),(R Z4056 u112 112)⟩,⟨(R u21 Z1131 21),Z2020,(R (R Z3232 u64 64) u191 191),Z4158⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1194,Z2183,Z3322⟩,⟨Z459,(R Z1391 u92 92),Z2553,Z3665⟩,⟨(R u85 (R u65 Z873 65) 85),(R u79 Z1591 79),(R Z2776 u56 56),(R Z4000 u112 112)⟩,⟨Z1022,(R u108 (R u100 Z1864 100) 108),(R u60 (R u57 Z3000 57) 60),(R Z4083 u107 107)⟩⟩,⟨⟨(R u1 Z90 1),(R u120 Z1226 120),(R u101 Z2310 101),Z3445⟩,⟨(R u76 Z541 76),(R u85 Z1488 85),Z2600,Z3810⟩,⟨Z922,(R (R Z1630 u64 64) u160 160),(R Z2830 u56 56),Z4020⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1906 37),(R u57 Z3112 57),(R Z4116 u106 106)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R u121 Z1280 121),Z2346,Z3519⟩,⟨(R u14 Z683 14),Z1518,Z2644,Z3870⟩,⟨Z945,(R u37 (R u1 Z1672 1) 37),(R u120 Z2907 120),(R Z4040 u107 107)⟩,⟨(R u21 Z1085 21),(R u37 Z1971 37),(R (R Z3183 u58 58) u190 190),(R Z4136 u112 112)⟩⟩,⟨⟨Z353,Z1339,(R (R Z2429 u107 107) u112 112),Z3611⟩,⟨(R u14 Z791 14),Z1560,(R u120 Z2686 120),Z3981⟩,⟨Z983,Z1784,(R u121 Z2931 121),Z4060⟩,⟨(R u21 Z1144 21),(R u120 (R u100 Z2043 100) 120),(R (R Z3236 u64 64) u191 191),Z4167⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
