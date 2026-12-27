import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s2675589 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178801) (lf 57349) (lf 57349)) (node (lf 999903581619536014) (lf 125359358771296) (lf 999903581619536014) (lf 999903581619536014)) (lf 139101174472885) (lf 9298167940976408625308)) (node (node (lf 11342520455) (lf 3318163) (lf 11342520455) (lf 11342520455)) (lf 30239724216359) (lf 125908377247941) (lf 1108016365720617126)) (node (node (lf 14161240211) (lf 100065759117336) (lf 14161240211) (lf 14161240211)) (lf 12684992677) (lf 7449731143) (lf 1728691)) (node (node (lf 14429642899) (lf 105565196386356) (lf 14429642899) (lf 14429642899)) (lf 33538661834773) (lf 1540282755446358038) (lf 3260675))) (node (node (node (lf 1409359877) (lf 3391803) (lf 1409359877) (lf 1409359877)) (node (lf 12953329821) (lf 2031851) (lf 12953329821) (lf 12953329821)) (lf 4362592303) (lf 14967038159)) (node (node (lf 24740957888517) (lf 3178861) (lf 24740957888517) (lf 24740957888517)) (lf 127005875364007) (lf 118211393151111) (lf 68726792429613)) (node (node (lf 46731190509573) (lf 100066027552796) (lf 46731190509573) (lf 46731190509573)) (lf 16040468655) (lf 1513262256791076940) (lf 8389615675)) (node (node (lf 720660063086346376) (lf 123157516910646) (lf 720660063086346376) (lf 720660063086346376)) (lf 1396146124410372118) (lf 8255135771) (lf 3326223))) (node (node (node (lf 13221798021) (lf 3162439) (lf 13221798021) (lf 13221798021)) (lf 123708011454617) (lf 1441187619047702560) (lf 1153045214564843680)) (node (node (lf 11745239183) (lf 3391869) (lf 11745239183) (lf 11745239183)) (lf 96768366002340) (lf 1695949) (lf 16040911055)) (node (node (lf 117108257235077) (lf 12215148598) (lf 117108257235077) (lf 117108257235077)) (lf 11215908654132681342992) (lf 1712273) (lf 139105067180253)) (node (node (lf 14698373275) (lf 16644571200) (lf 14698373275) (lf 14698373275)) (lf 12685107355) (lf 53332555767885) (lf 3490073))) (node (node (node (lf 13356032135) (lf 3375445) (lf 13356032135) (lf 13356032135)) (lf 55528894341157) (lf 811075) (lf 125909249589412)) (node (node (lf 7674566190327676371080) (lf 100065222246416) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1532067) (lf 7315496973) (lf 140753461969072)) (node (node (lf 47832447000599) (lf 16912769148) (lf 47832447000599) (lf 47832447000599)) (lf 7084346957107568115856) (lf 1744981) (lf 17249050873)) (node (node (lf 6936696433977169445004) (lf 16913031292) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723839311917) (lf 121510733455517) (lf 3309861)))) (node (node (node (node (lf 1106053) (lf 3227955) (lf 1106053) (lf 1106053)) (node (lf 35736342732825) (lf 16644833376) (lf 35736342732825) (lf 35736342732825)) (lf 103915996946589) (lf 53332690001999)) (node (node (lf 92919001325701) (lf 3490145) (lf 92919001325701) (lf 92919001325701)) (lf 56627600613383) (lf 8412670172895966150788) (lf 24160026664)) (node (node (lf 29138736029715) (lf 116558433779736) (lf 29138736029715) (lf 29138736029715)) (lf 15906349229) (lf 14966989007) (lf 16712130743)) (node (node (lf 14429905047) (lf 117659824472116) (lf 14429905047) (lf 14429905047)) (lf 1387137825643986964) (lf 135804653068487) (lf 3416479))) (node (node (node (lf 4630683653) (lf 3350935) (lf 4630683653) (lf 4630683653)) (lf 15100813465) (lf 106115691405495) (lf 53332690051105)) (node (node (lf 95118293082253) (lf 3244399) (lf 95118293082253) (lf 95118293082253)) (lf 8486322024707295297670) (lf 14027382921) (lf 15906676909)) (node (node (lf 83418980732527781374738436) (lf 116558702215196) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819226767) (lf 14027448465) (lf 16980599003)) (node (node (lf 87971199090824) (lf 15772074038) (lf 87971199090824) (lf 87971199090824)) (lf 1107989974220161190) (lf 14832853147) (lf 3522833))) (node (node (node (lf 4764803079) (lf 3342663) (lf 4764803079) (lf 4764803079)) (lf 417827) (lf 106115557105825) (lf 106993846205060452603936802)) (node (node (lf 13892968591) (lf 3539325) (lf 13892968591) (lf 13892968591)) (lf 96768365985928) (lf 1794255) (lf 1076488969238724782)) (node (node (lf 117110136348821) (lf 1597603) (lf 117110136348821) (lf 117110136348821)) (lf 12953460911) (lf 6107603027) (lf 1153060609606910172)) (node (node (lf 51129505521685) (lf 14362001475) (lf 51129505521685) (lf 51129505521685)) (lf 9224227824150620029082) (lf 53332555702301) (lf 3244315))) (node (node (node (lf 22541129293831) (lf 3539285) (lf 22541129293831) (lf 22541129293831)) (lf 95119098552453) (lf 1859779) (lf 7449927751)) (node (node (lf 7674638256168252833928) (lf 116557896908816) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288703013) (lf 14832738501) (lf 811091)) (node (node (lf 10256777027746147745798) (lf 11274838056) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 3557187603) (lf 1531274456545771540) (lf 17249050817)) (node (node (lf 8117414157133615890572) (lf 126458065109076) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723570810909) (lf 123709890928797) (lf 3408169)))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 1204359) (lf 1204359)) (node (lf 53330676293661) (lf 15772450916) (lf 53330676293661) (lf 53330676293661)) (lf 7084401006900703232156) (lf 6376054863)) (node (node (lf 10268844169) (lf 3391845) (lf 10268844169) (lf 10268844169)) (lf 88859811084653856798556166) (lf 12027736546106338197510) (lf 876643)) (node (node (lf 46732801122323) (lf 126454038577176) (lf 46732801122323) (lf 46732801122323)) (lf 3288719399) (lf 13893165199) (lf 17181909238)) (node (node (lf 13745439023113) (lf 15772057652) (lf 13745439023113) (lf 13745439023113)) (lf 103366241173652) (lf 1108003719927611542) (lf 3547567))) (node (node (node (lf 10000343173) (lf 3473729) (lf 10000343173) (lf 10000343173)) (lf 88521223381137) (lf 12953575599) (lf 12986944728738600452128)) (node (node (lf 112711552966797) (lf 3359091) (lf 112711552966797) (lf 112711552966797)) (lf 3288670247) (lf 114362498449544) (lf 139104127590605)) (node (node (lf 117108257235091) (lf 126454307012636) (lf 117108257235091) (lf 117108257235091)) (lf 1450033) (lf 15101206733) (lf 68726792364093)) (node (node (lf 1270064576834273307) (lf 13087801408) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 9076653868811560468630) (lf 9224371956933029675162) (lf 3277077))) (node (node (node (lf 4765048839) (lf 3260747) (lf 4765048839) (lf 4765048839)) (lf 1466531) (lf 1153027620231151792) (lf 59930162520133)) (node (node (lf 44531361882121) (lf 3441023) (lf 44531361882121) (lf 44531361882121)) (lf 876603) (lf 5436448837) (lf 17248936113)) (node (node (lf 7822230220957885309074) (lf 15033172003) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 11879686313) (lf 102157552558725185994768402) (lf 1153060608667254972)) (node (node (lf 85837127663781805736280084) (lf 15301640259) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723839311931) (lf 68725718556701) (lf 3375389))) (node (node (node (lf 22541666164741) (lf 3490135) (lf 22541666164741) (lf 22541666164741)) (lf 125905424130181) (lf 11953868503918561476612) (lf 61029808365607)) (node (node (lf 1812127763) (lf 126453501706256) (lf 1812127763) (lf 1812127763)) (lf 4094009381) (lf 14832738445) (lf 2023651)) (node (node (lf 118207768879251) (lf 123156577386536) (lf 118207768879251) (lf 118207768879251)) (lf 12282405043) (lf 121510330671253) (lf 141303956119745)) (node (node (lf 14966595735) (lf 138552693194836) (lf 14966595735) (lf 14966595735)) (lf 106115557187765) (lf 139103053717709) (lf 3522857)))) (node (node (node (node (lf 1597587) (lf 3408183) (lf 1597587) (lf 1597587)) (node (lf 53330676293649) (lf 15772467302) (lf 53330676293649) (lf 53330676293649)) (lf 35738356244535) (lf 123710025162959)) (node (node (lf 15944059559941) (lf 3211625) (lf 15944059559941) (lf 15944059559941)) (lf 100616656707719) (lf 15503909063) (lf 1925347)) (node (node (lf 29138736029701) (lf 138548666662936) (lf 29138736029701) (lf 29138736029701)) (lf 7449600047) (lf 8781650092566125265038) (lf 2097401)) (node (node (lf 1261025489527685128) (lf 12214362166) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1499191) (lf 6376104027) (lf 3326217))) (node (node (node (lf 11074117765) (lf 3178821) (lf 11074117765) (lf 11074117765)) (lf 123705863938193) (lf 1581121) (lf 1153045214564942032)) (node (node (lf 1216014781417381894) (lf 3449251) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 10920688686960707141640) (lf 647245) (lf 7449927759)) (node (node (lf 86321931657349) (lf 138548935098396) (lf 86321931657349) (lf 86321931657349)) (lf 26941055115281) (lf 123709085556881) (lf 14020088513050138345532)) (node (node (lf 14698127515) (lf 125357211287616) (lf 14698127515) (lf 14698127515)) (lf 4228341787) (lf 53332555816989) (lf 3375385))) (node (node (node (lf 11208351879) (lf 3211601) (lf 11208351879) (lf 11208351879)) (lf 55528357437477) (lf 1153027620096835744) (lf 59930162274341)) (node (node (lf 82208726765350394861289480) (lf 85771570872336) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1532077) (lf 6241755205) (lf 17248690353)) (node (node (lf 30238247673875) (lf 1925283) (lf 30238247673875) (lf 30238247673875)) (lf 106114751733905) (lf 14698602707) (lf 210014909087806)) (node (node (lf 103914386186381) (lf 1925187) (lf 103914386186381) (lf 103914386186381)) (lf 35738221977645) (lf 123709890978005) (lf 3522845))) (node (node (node (lf 92918464454791) (lf 3178845) (lf 92918464454791) (lf 92918464454791)) (lf 6641602578041397330052) (lf 13758931077) (lf 1108016365720846534)) (node (node (lf 10403094675) (lf 85772107743256) (lf 10403094675) (lf 10403094675)) (lf 11879686309) (lf 5436465223) (lf 2056403)) (node (node (lf 100615582834823) (lf 15771959336) (lf 100615582834823) (lf 100615582834823)) (lf 12282388627) (lf 990909030104334484) (lf 3187075)) (node (node (lf 855771900466610318) (lf 14362173526) (lf 855771900466610318) (lf 855771900466610318)) (lf 139100906021045) (lf 9298167940976811344076) (lf 3260715))))) (node (node (node (node (node (lf 155653) (lf 3211569) (lf 155653) (lf 155653)) (node (lf 999903581216882830) (lf 126458870415456) (lf 999903581216882830) (lf 999903581216882830)) (lf 106115557073053) (lf 1826911)) (node (node (lf 84122371432581) (lf 3375457) (lf 84122371432581) (lf 84122371432581)) (lf 56628003282983) (lf 117111747289221) (lf 9076870067985174806694)) (node (node (lf 7748434236364146507923) (lf 105563317338136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11611185293) (lf 7449862223) (lf 1126035161941164210)) (node (node (lf 118209782145171) (lf 12080144436) (lf 118209782145171) (lf 118209782145171)) (lf 11363464594523139899412) (lf 1540278906820018198) (lf 3293443))) (node (node (node (lf 2483101701) (lf 3178813) (lf 2483101701) (lf 2483101701)) (node (lf 15100813469) (lf 16912449643) (lf 15100813469) (lf 15100813469)) (lf 4228341815) (lf 1008928926708973774)) (node (node (lf 9887797121270329483268) (lf 3309933) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 127005875298439) (lf 127008023044231) (lf 13429720636300764741676)) (node (node (lf 46732801187861) (lf 105563585773596) (lf 46732801187861) (lf 46732801187861)) (lf 12819226791) (lf 1513254010252525584) (lf 1007707)) (node (node (lf 87971199107220) (lf 125356540198966) (lf 87971199107220) (lf 87971199107220)) (lf 1396149973036613654) (lf 104576584825608357357961242) (lf 3440913))) (node (node (node (lf 7231862348606289805445) (lf 3211591) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 123708011454609) (lf 11806208975238779502624) (lf 1153045214430625952)) (node (node (lf 13892722831) (lf 3416479) (lf 13892722831) (lf 13892722831)) (lf 792726454291169416) (lf 1679555) (lf 16040911023)) (node (node (lf 117110136316053) (lf 12885426211) (lf 117110136316053) (lf 117110136316053)) (lf 106114751783081) (lf 15101206673) (lf 141304224653533)) (node (node (lf 1286173) (lf 138551351017536) (lf 1286173) (lf 1286173)) (lf 16845873339) (lf 68725987057749) (lf 3522841))) (node (node (node (lf 7305658333200028598407) (lf 3391829) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 55528894275589) (lf 1614019) (lf 129757741613220)) (node (node (lf 7674638247921714299016) (lf 105562780467216) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1925307) (lf 14027432133) (lf 140753327751344)) (node (node (lf 47832446984211) (lf 98967321215016) (lf 47832446984211) (lf 47832446984211)) (lf 1466419) (lf 51132995510293) (lf 141304224751841)) (node (node (lf 8117288054694580748428) (lf 117661971955796) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723839311901) (lf 139103053766813) (lf 3211559)))) (node (node (node (node (lf 1204357) (lf 3309875) (lf 1204357) (lf 1204357)) (node (lf 53328528777241) (lf 138553498501216) (lf 53328528777241) (lf 53328528777241)) (lf 139100905971885) (lf 6510338135)) (node (node (lf 10268778629) (lf 3514795) (lf 10268778629) (lf 10268778629)) (lf 30239724199943) (lf 1630279) (lf 1925227)) (node (node (lf 46730922074131) (lf 117657945423896) (lf 46730922074131) (lf 46730922074131)) (lf 15906218125) (lf 16040730831) (lf 16577781975)) (node (node (lf 118209782145159) (lf 123157382692916) (lf 118209782145159) (lf 118209782145159)) (lf 11363464594523139899412) (lf 1108007568553951430) (lf 3449251))) (node (node (node (lf 4630814725) (lf 3375425) (lf 4630814725) (lf 4630814725)) (lf 12953329809) (lf 12953575611) (lf 1585320401457348688)) (node (node (lf 112710479126669) (lf 3285391) (lf 112710479126669) (lf 112710479126669)) (lf 1384489) (lf 14027366537) (lf 16980484301)) (node (node (lf 83418980840616371454885892) (lf 117658213859356) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 16040583343) (lf 15101206735) (lf 16980598971)) (node (node (lf 1269787) (lf 16644489270) (lf 1269787) (lf 1269787)) (lf 1107989974220161174) (lf 16846151899) (lf 3391763))) (node (node (node (lf 1543626759) (lf 3162443) (lf 1543626759) (lf 1543626759)) (lf 811043) (lf 141300197728433) (lf 15504023779)) (node (node (lf 927837190414786694) (lf 3359103) (lf 927837190414786694) (lf 927837190414786694)) (lf 385069) (lf 1794243) (lf 17248936173)) (node (node (lf 117110136283269) (lf 14228414548) (lf 117110136283269) (lf 117110136283269)) (lf 11879702673) (lf 5704933395) (lf 1153060609606910140)) (node (node (lf 51131384569877) (lf 14362894422) (lf 51131384569877) (lf 51131384569877)) (lf 1548349) (lf 68725987057693) (lf 3277083))) (node (node (node (lf 22541666164743) (lf 3359063) (lf 22541666164743) (lf 22541666164743)) (lf 125905692598437) (lf 1613893) (lf 7449927719)) (node (node (lf 1204243) (lf 117657408552976) (lf 1204243) (lf 1204243)) (lf 4094042157) (lf 15906480325) (lf 679987)) (node (node (lf 10256777044238822162438) (lf 13087604776) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 3959873587) (lf 1531270608053633044) (lf 141304224555201)) (node (node (lf 12819112091) (lf 14227955796) (lf 12819112091) (lf 12819112091)) (lf 68723570745373) (lf 139103322218701) (lf 3424553)))) (node (node (node (node (lf 1335431) (lf 3506485) (lf 1335431) (lf 1335431)) (node (lf 35736342700049) (lf 16644866148) (lf 35736342700049) (lf 35736342700049)) (lf 9298023808194401697964) (lf 12913153249393756520526)) (node (node (lf 11342585993) (lf 3424613) (lf 11342585993) (lf 11342585993)) (lf 100617059377319) (lf 14430101703) (lf 1007723)) (node (node (lf 15944596496389) (lf 10201423896) (lf 15944596496389) (lf 15944596496389)) (lf 4228259887) (lf 16040845519) (lf 17181909238)) (node (node (lf 10330320810210796666888) (lf 16644472884) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 99517749035156) (lf 1108007568553853078) (lf 3383707))) (node (node (node (lf 11074084997) (lf 3506497) (lf 11074084997) (lf 11074084997)) (lf 106113677893785) (lf 12819325111) (lf 1585320401457250336)) (node (node (lf 918828891648401540) (lf 3391859) (lf 918828891648401540) (lf 918828891648401540)) (lf 2751782921) (lf 13289160840) (lf 139104127590573)) (node (node (lf 99516339626131) (lf 10469859356) (lf 99516339626131) (lf 99516339626131)) (lf 35737416622121) (lf 1712333) (lf 1711436586065690716)) (node (node (lf 1270064576834265106) (lf 116561118134336) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 4228358203) (lf 1810525) (lf 3211543))) (node (node (node (lf 10134560903) (lf 3293515) (lf 10134560903) (lf 10134560903)) (lf 1859747) (lf 1153027620231151776) (lf 7315693637)) (node (node (lf 44533509398541) (lf 3506559) (lf 44533509398541) (lf 44533509398541)) (lf 10994736881380318609442) (lf 6241787981) (lf 16040730801)) (node (node (lf 7822230220957683957892) (lf 15033720928) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106114751766673) (lf 14430150867) (lf 8255168575)) (node (node (lf 85837127663781805736230924) (lf 15302418532) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 33539064504349) (lf 68725718491165) (lf 3391773))) (node (node (node (lf 22541666230281) (lf 3539287) (lf 22541666230281) (lf 22541666230281)) (lf 99517413499013) (lf 11953940561512599404548) (lf 61029808136231)) (node (node (lf 5570224147) (lf 9664552976) (lf 5570224147) (lf 5570224147)) (lf 7315234853) (lf 15906480269) (lf 2023635)) (node (node (lf 10268893319) (lf 125355600674856) (lf 10268893319) (lf 10268893319)) (lf 12550840499) (lf 120960574963908) (lf 17248821441)) (node (node (lf 14966841505) (lf 123159664394326) (lf 14966841505) (lf 14966841505)) (lf 106115557187741) (lf 121510330736797) (lf 3162411)))) (node (node (node (node (lf 873787397950718084) (lf 3424567) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10625612834976674545680) (lf 16644882534) (lf 10625612834976674545680) (lf 10625612834976674545680)) (lf 4362592315) (lf 15101321431)) (node (node (lf 24740152582149) (lf 3228009) (lf 24740152582149) (lf 24740152582149)) (lf 127005875314855) (lf 14430036103) (lf 2056427)) (node (node (lf 46730922074117) (lf 10940022812) (lf 46730922074117) (lf 46730922074117)) (lf 91277957943850287122137102) (lf 1712209) (lf 2056315)) (node (node (lf 1261025489527668744) (lf 13087719478) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 34638307680295) (lf 6241869851) (lf 3178765))) (node (node (node (lf 13221601413) (lf 3227973) (lf 13221601413) (lf 13221601413)) (lf 123708011454621) (lf 35738356260897) (lf 1013431976714698912)) (node (node (lf 1216014783430647814) (lf 3187075) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 92919941079177) (lf 745549) (lf 7449927727)) (node (node (lf 99516339658901) (lf 11275624488) (lf 99516339658901) (lf 99516339658901)) (lf 35737416605713) (lf 14027432081) (lf 1711436585126035516)) (node (node (lf 120407060603027) (lf 126456722931776) (lf 120407060603027) (lf 120407060603027)) (lf 8254873627) (lf 68725718605909) (lf 3408153))) (node (node (node (lf 13355835527) (lf 3244369) (lf 13355835527) (lf 13355835527)) (lf 29139809902597) (lf 565315) (lf 13134568224772871192612)) (node (node (lf 82209907429036952849072136) (lf 10939924496) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1925293) (lf 7315497029) (lf 140753462198480)) (node (node (lf 47830433718291) (lf 2031651) (lf 47830433718291) (lf 47830433718291)) (lf 12953460905) (lf 14430134419) (lf 210014908956734)) (node (node (lf 121506572230797) (lf 2031683) (lf 121506572230797) (lf 121506572230797)) (lf 35738221977629) (lf 139103322218715) (lf 3293473))) (node (node (node (lf 9731907719) (lf 3277149) (lf 9731907719) (lf 9731907719)) (lf 8412490009117514285188) (lf 15369674949) (lf 1108016365720846502)) (node (node (lf 12013707411) (lf 10939990040) (lf 12013707411) (lf 12013707411)) (lf 12685025453) (lf 6376005711) (lf 2056371)) (node (node (lf 118207768879239) (lf 16644374568) (lf 118207768879239) (lf 118207768879239)) (lf 12550824083) (lf 120960574849172) (lf 3195139)) (node (node (lf 999887088542466190) (lf 15772336214) (lf 999887088542466190) (lf 999887088542466190)) (lf 139100906021021) (lf 8265136760400524181660) (lf 3309867))))) (node (node (node (node (node (lf 548869) (lf 3309873) (lf 548869) (lf 548869)) (node (lf 1318945) (lf 15033262176) (lf 1318945) (lf 1318945)) (lf 139101174472877) (lf 53332690034775)) (node (node (lf 92918464454789) (lf 3408225) (lf 92918464454789) (lf 92918464454789)) (lf 30239321546759) (lf 125907840311429) (lf 6913040425)) (node (node (lf 1220629) (lf 10201096216) (lf 1220629) (lf 1220629)) (lf 15906218149) (lf 7449731087) (lf 16712130791)) (node (node (lf 12282159239) (lf 13087703092) (lf 12282159239) (lf 12282159239)) (lf 1387141674136125476) (lf 1540282755446259734) (lf 3326211))) (node (node (node (lf 4630585349) (lf 3277117) (lf 4630585349) (lf 4630585349)) (node (lf 10805780625) (lf 16913358972) (lf 10805780625) (lf 10805780625)) (lf 4228309039) (lf 1843297)) (node (node (lf 9887797121271134789636) (lf 3342701) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 6715398561535624495238) (lf 8486466157489704943750) (lf 16980484325)) (node (node (lf 46732801122309) (lf 10469531676) (lf 46732801122309) (lf 46732801122309)) (lf 11745419407) (lf 15101206735) (lf 1007675)) (node (node (lf 84122707067016) (lf 126456051843126) (lf 84122707067016) (lf 84122707067016)) (lf 11437260579116744491030) (lf 14967087323) (lf 3457297))) (node (node (node (lf 1105927) (lf 3227975) (lf 1105927) (lf 1105927)) (lf 303139) (lf 1441187619047604256) (lf 1859683)) (node (node (lf 11745222791) (lf 3441021) (lf 11745222791) (lf 11745222791)) (lf 92919873962120) (lf 1794253) (lf 16040714415)) (node (node (lf 99516339626117) (lf 12886237248) (lf 99516339626117) (lf 99516339626117)) (lf 11879702697) (lf 1728595) (lf 141304224522429)) (node (node (lf 51131384569883) (lf 14227767363) (lf 51131384569883) (lf 51131384569883)) (lf 12819325083) (lf 53332555767837) (lf 3162395))) (node (node (node (lf 1122313) (lf 3424597) (lf 1122313) (lf 1122313)) (lf 88255274378863047984037892) (lf 1630403) (lf 1892455)) (node (node (lf 7674638256168252850316) (lf 9664225296) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1053944579064430754) (lf 14832771277) (lf 1007699)) (node (node (lf 47832446984199) (lf 100066832859176) (lf 47832446984199) (lf 47832446984199)) (lf 3691421747) (lf 1531274456545771588) (lf 141304224751809)) (node (node (lf 8117414157133615939732) (lf 123159530176596) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33538661785629) (lf 123709890928845) (lf 3309863)))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 1335429) (lf 1335429)) (node (lf 35736342732817) (lf 126459138850916) (lf 35736342732817) (lf 35736342732817)) (lf 139100905971869) (lf 6510338127)) (node (node (lf 11342520453) (lf 3539297) (lf 11342520453) (lf 11342520453)) (lf 56628540203047) (lf 56630687948871) (lf 893035)) (node (node (lf 29139004465171) (lf 123155503644696) (lf 29139004465171) (lf 29139004465171)) (lf 8707709976289488437388) (lf 14966972615) (lf 16577781943)) (node (node (lf 1253401) (lf 125356405981236) (lf 1253401) (lf 1253401)) (lf 1387141674136010772) (lf 999917328870719638) (lf 3457285))) (node (node (node (lf 78582687194285503361908741) (lf 3408193) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 15100813457) (lf 106115691372719) (lf 12986944728738600452128)) (node (node (lf 112711552868493) (lf 3342703) (lf 112711552868493) (lf 112711552868493)) (lf 26940786663461) (lf 13960265924) (lf 16980484269)) (node (node (lf 86321931657363) (lf 123155772080156) (lf 86321931657363) (lf 86321931657363)) (lf 16040452239) (lf 123709085573265) (lf 16846119099)) (node (node (lf 1270046982634954770) (lf 138550679928886) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 1107986125593821334) (lf 14967070875) (lf 3490067))) (node (node (node (lf 2617434119) (lf 3195211) (lf 2617434119) (lf 2617434119)) (lf 1351843) (lf 141300197728417) (lf 8634112179769926238370)) (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (lf 483373) (lf 1053962173398220994) (lf 16040960209)) (node (node (lf 6641530511650192507012) (lf 14362001443) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751766697) (lf 6107619411) (lf 1153060609606779068)) (node (node (lf 51131384569869) (lf 15033172035) (lf 51131384569869) (lf 51131384569869)) (lf 35738222026805) (lf 68725718556749) (lf 3293467))) (node (node (node (lf 13745036271621) (lf 3408215) (lf 13745036271621) (lf 13745036271621)) (lf 99517145063557) (lf 55531042086981) (lf 6912794663)) (node (node (lf 1543675923) (lf 123154966773776) (lf 1543675923) (lf 1543675923)) (lf 3288702989) (lf 13758931085) (lf 1666398938913718322)) (node (node (lf 10268893331) (lf 116559507521576) (lf 10268893331) (lf 10268893331)) (lf 3691405331) (lf 12544200348022960848916) (lf 17249018081)) (node (node (lf 10805764239) (lf 15772319828) (lf 10805764239) (lf 10805764239)) (lf 95507501207548606221221916) (lf 123709890863261) (lf 3457321)))) (node (node (node (node (lf 1597575) (lf 3522869) (lf 1597575) (lf 1597575)) (node (lf 53328528744465) (lf 138553766936676) (lf 53328528744465) (lf 53328528744465)) (lf 9298023808194401632412) (lf 123710025195735)) (node (node (lf 11342651529) (lf 3359079) (lf 11342651529) (lf 11342651529)) (lf 96218610196615) (lf 15503843527) (lf 1941739)) (node (node (lf 29139004497941) (lf 15771828248) (lf 29139004497941) (lf 29139004497941)) (lf 7449485359) (lf 14966972559) (lf 17181909238)) (node (node (lf 1261025489527685140) (lf 138550545711156) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 846776247694688404) (lf 9076798001593970114710) (lf 3178761))) (node (node (node (lf 13221568645) (lf 3522881) (lf 13221568645) (lf 13221568645)) (lf 123705863938201) (lf 12819292335) (lf 1585320401323032608)) (node (node (lf 918828892453732493) (lf 3506547) (lf 918828892453732493) (lf 918828892453732493)) (lf 2751766537) (lf 13960265864) (lf 9298226494919463764140)) (node (node (lf 117108525670547) (lf 15771861020) (lf 117108525670547) (lf 117108525670547)) (lf 35737416622097) (lf 14027432081) (lf 1711436586065690684)) (node (node (lf 10537361555) (lf 117660629778496) (lf 10537361555) (lf 10537361555)) (lf 4094124059) (lf 53332555817045) (lf 3277079))) (node (node (node (lf 11208302727) (lf 3342667) (lf 11208302727) (lf 11208302727)) (lf 1351717) (lf 9445602264933595480224) (lf 7315693605)) (node (node (lf 44532435656713) (lf 3539327) (lf 44532435656713) (lf 44532435656713)) (lf 1433773) (lf 7315529805) (lf 17248919761)) (node (node (lf 7822230220957885309060) (lf 15302156388) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12953460909) (lf 14698586323) (lf 7449862207)) (node (node (lf 121506840682651) (lf 15435874371) (lf 121506840682651) (lf 121506840682651)) (lf 68723570860085) (lf 105181121531399715726917660) (lf 3440925))) (node (node (node (lf 9740061023700435124228) (lf 3359067) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 125906229502117) (lf 14295867589) (lf 13208364209366475784230)) (node (node (lf 82814444134824463330082835) (lf 16644177936) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4094009357) (lf 8707854109071898083468) (lf 2023603)) (node (node (lf 12282175639) (lf 126455112319016) (lf 12282175639) (lf 12282175639)) (lf 12148170899) (lf 120960574963860) (lf 1157563659344150720)) (node (node (lf 10403111055) (lf 125358687682646) (lf 10403111055) (lf 10403111055)) (lf 139101174472891) (lf 139103053717661) (lf 3195179)))) (node (node (node (node (lf 1089541) (lf 3506487) (lf 1089541) (lf 1089541)) (node (lf 10805813401) (lf 138553901154406) (lf 10805813401) (lf 10805813401)) (lf 35738356211759) (lf 15101321423)) (node (node (lf 24740957921293) (lf 3309929) (lf 24740957921293) (lf 24740957921293)) (lf 127004935774343) (lf 15503777927) (lf 1941613)) (node (node (lf 46732801155093) (lf 92369446043676) (lf 46732801155093) (lf 46732801155093)) (lf 11879702695) (lf 53331750412305) (lf 1024123)) (node (node (lf 88520954929289) (lf 116560447045686) (lf 88520954929289) (lf 88520954929289)) (lf 1396149973036711974) (lf 6376087635) (lf 3244301))) (node (node (node (lf 11074183301) (lf 3293509) (lf 11074183301) (lf 11074183301)) (lf 106113677861009) (lf 11806208975238779502624) (lf 1153045214564941984)) (node (node (lf 9731956871) (lf 3219847) (lf 9731956871) (lf 9731956871)) (lf 97318121808009) (lf 745551) (lf 7449731119)) (node (node (lf 117108525703317) (lf 12080930868) (lf 117108525703317) (lf 117108525703317)) (lf 35737416572945) (lf 1843409) (lf 141304224768221)) (node (node (lf 12550627475) (lf 12885778496) (lf 12550627475) (lf 12550627475)) (lf 94905178124558541550665754) (lf 51133398294557) (lf 3424537))) (node (node (node (lf 11208417415) (lf 3293521) (lf 11208417415) (lf 11208417415)) (lf 55528894308389) (lf 581699) (lf 129757741859012)) (node (node (lf 82209907429036952849055752) (lf 92368640737296) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1532079) (lf 5167947789) (lf 140753462198448)) (node (node (lf 30238247673863) (lf 2031779) (lf 30238247673863) (lf 30238247673863)) (lf 11879653521) (lf 14698569875) (lf 210014103650366)) (node (node (lf 88521223348365) (lf 2031811) (lf 88521223348365) (lf 88521223348365)) (lf 68723839311925) (lf 123709890977949) (lf 3178789))) (node (node (node (lf 92919001325703) (lf 3342685) (lf 92919001325703) (lf 92919001325703)) (lf 8412526040113556504708) (lf 14295801989) (lf 1071983720075411622)) (node (node (lf 14161191059) (lf 92369177608216) (lf 14161191059) (lf 14161191059)) (lf 11879686285) (lf 7449747535) (lf 1859795)) (node (node (lf 118209782161559) (lf 138549740404776) (lf 118209782161559) (lf 118209782161559)) (lf 6863008549520194945170) (lf 1761367) (lf 3227907)) (node (node (lf 999903581619568790) (lf 16644751446) (lf 999903581619568790) (lf 999903581619568790)) (lf 106115557138605) (lf 9298167940976811344028) (lf 3326251))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3326257) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 18143888220177) (lf 15772418144) (lf 18143888220177) (lf 18143888220177)) (lf 139101174472861) (lf 6510338139)) (node (node (lf 9731907717) (lf 3440993) (lf 9731907717) (lf 9731907717)) (lf 56628540153895) (lf 125908377182341) (lf 24160026724)) (node (node (lf 15944596496403) (lf 13087473688) (lf 15944596496403) (lf 15944596496403)) (lf 12684992653) (lf 14027448519) (lf 16712130775)) (node (node (lf 14429642887) (lf 116560312827956) (lf 14429642887) (lf 14429642887)) (lf 1387141674136125460) (lf 12617996332616565440534) (lf 3350935))) (node (node (node (lf 2483200005) (lf 3211583) (lf 2483200005) (lf 2483200005)) (node (lf 12953329817) (lf 16913465468) (lf 12953329817) (lf 12953329817)) (lf 11732417495893935570990) (lf 53332690051153)) (node (node (lf 86321394720901) (lf 3211631) (lf 86321394720901) (lf 86321394720901)) (lf 8486285992611741450374) (lf 14027382981) (lf 15906676941)) (node (node (lf 83417800140907063963435012) (lf 13087506460) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040452263) (lf 1712335) (lf 8255135803)) (node (node (lf 87971199107208) (lf 12214689846) (lf 87971199107208) (lf 87971199107208)) (lf 855784546461073558) (lf 14832853203) (lf 3490065))) (node (node (node (lf 1543577607) (lf 3293511) (lf 1543577607) (lf 1543577607)) (lf 319523) (lf 1441187618913386528) (lf 6913040483)) (node (node (lf 13892706439) (lf 3506557) (lf 13892706439) (lf 13892706439)) (lf 96768366002312) (lf 1695939) (lf 131407143362735)) (node (node (lf 117108525670533) (lf 1335363) (lf 117108525670533) (lf 117108525670533)) (lf 106114751783057) (lf 5839167571) (lf 139104127525053)) (node (node (lf 33537319477269) (lf 14228676692) (lf 33537319477269) (lf 33537319477269)) (lf 16845889723) (lf 68725987057741) (lf 3195163))) (node (node (node (lf 13745036271623) (lf 3490133) (lf 13745036271623) (lf 13745036271623)) (lf 99517413531813) (lf 1728707) (lf 6913024039)) (node (node (lf 7674638256168252850312) (lf 13087408144) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1417261) (lf 15906513101) (lf 1007667)) (node (node (lf 10256632912558071889926) (lf 105564391079976) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 3959857203) (lf 12544200348022960848916) (lf 17249050849)) (node (node (lf 8117414157133615939724) (lf 125358553464916) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68723570810925) (lf 139103322218709) (lf 3375401)))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 1597573) (lf 1597573)) (node (lf 53328528777233) (lf 15301697636) (lf 53328528777233) (lf 53328528777233)) (lf 139100905906333) (lf 6376087639)) (node (node (lf 92919001391241) (lf 3195235) (lf 92919001391241) (lf 92919001391241)) (lf 56628540137479) (lf 56630687883271) (lf 909419)) (node (node (lf 46731190509587) (lf 125354526933016) (lf 46731190509587) (lf 46731190509587)) (lf 1433647) (lf 16040714439) (lf 16577650871)) (node (node (lf 18143619768341) (lf 126455917625396) (lf 18143619768341) (lf 18143619768341)) (lf 103366241173668) (lf 1108007568553951382) (lf 3514795))) (node (node (node (lf 9463472261) (lf 3440961) (lf 9463472261) (lf 9463472261)) (lf 15101075617) (lf 12953575607) (lf 1585320401457348640)) (node (node (lf 112710479093893) (lf 3482023) (lf 112710479093893) (lf 112710479093893)) (lf 22542605918217) (lf 114362498449544) (lf 15906480301)) (node (node (lf 99516071190675) (lf 125354795368476) (lf 99516071190675) (lf 99516071190675)) (lf 8781505959783715618958) (lf 14027448465) (lf 2072701)) (node (node (lf 1270064574820999186) (lf 12885450816) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 1107989974220062870) (lf 14698569883) (lf 3178773))) (node (node (node (lf 4764917767) (lf 3244363) (lf 4764917767) (lf 4764917767)) (lf 1368227) (lf 869299194305052832) (lf 1876069)) (node (node (lf 26939175837705) (lf 3408255) (lf 26939175837705) (lf 26939175837705)) (lf 876591) (lf 1679437) (lf 17248936145)) (node (node (lf 7822122132367603810436) (lf 14362632278) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 97318390276241) (lf 5839151123) (lf 1139548160517701820)) (node (node (lf 85837127537679366701088780) (lf 15033983072) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 35738222026781) (lf 51132995575837) (lf 3326235))) (node (node (node (lf 22541129293829) (lf 3424599) (lf 22541129293829) (lf 22541129293829)) (lf 125906229469349) (lf 55531042021381) (lf 61029808365639)) (node (node (lf 1812111379) (lf 125353990062096) (lf 1812111379) (lf 1812111379)) (lf 7315267629) (lf 15906611405) (lf 2056439)) (node (node (lf 100615582834835) (lf 117659019165736) (lf 100615582834835) (lf 100615582834835)) (lf 92484965266054652776169490) (lf 1531274456545656852) (lf 17249018049)) (node (node (lf 12819112087) (lf 16644735060) (lf 12819112087) (lf 12819112087)) (lf 95509714816837451367415836) (lf 139103322218653) (lf 3506473)))) (node (node (node (node (lf 1335443) (lf 3359031) (lf 1335443) (lf 1335443)) (node (lf 53330676293657) (lf 15435915366) (lf 53330676293657) (lf 53330676293657)) (lf 1564735) (lf 15101321435)) (node (node (lf 6198790635083801870468) (lf 3178857) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 127005338443943) (lf 13893165191) (lf 1958123)) (node (node (lf 46731190542357) (lf 16644243480) (lf 46731190542357) (lf 46731190542357)) (lf 7449468967) (lf 16040714383) (lf 2040054)) (node (node (lf 1261021641035644936) (lf 105565330604086) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 103366241058964) (lf 1794139) (lf 3227913))) (node (node (node (lf 10000375941) (lf 3547567) (lf 10000375941) (lf 10000375941)) (lf 106113677893777) (lf 864796144299327662) (lf 141302345474209)) (node (node (lf 918828892453707908) (lf 3252619) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288670217) (lf 13960249480) (lf 1957999)) (node (node (lf 117110136283283) (lf 16644276252) (lf 117110136283283) (lf 117110136283283)) (lf 35737416605737) (lf 15101206733) (lf 1711436586065559612)) (node (node (lf 12550643867) (lf 123158187999296) (lf 12550643867) (lf 12550643867)) (lf 4228341811) (lf 68725987057755) (lf 3326231))) (node (node (node (lf 13355786375) (lf 3178833) (lf 13355786375) (lf 13355786375)) (lf 29140078370853) (lf 1153027620231053472) (lf 6778560549)) (node (node (lf 44533509398537) (lf 83572547584016) (lf 44533509398537) (lf 44533509398537)) (lf 1417379) (lf 5436448781) (lf 17248919729)) (node (node (lf 1237015) (lf 15436374118) (lf 1237015) (lf 1237015)) (lf 11879686289) (lf 14295916691) (lf 210014909087838)) (node (node (lf 121506572230805) (lf 15436636262) (lf 121506572230805) (lf 121506572230805)) (lf 68723570860061) (lf 105181121517887267174711324) (lf 3490077))) (node (node (node (lf 84122371432583) (lf 3391835) (lf 84122371432583) (lf 84122371432583)) (lf 125906229436549) (lf 15369609413) (lf 135805726941383)) (node (node (lf 10134659219) (lf 138548129792016) (lf 10134659219) (lf 10134659219)) (lf 7315365933) (lf 1695823) (lf 2056419)) (node (node (lf 14429659287) (lf 11275165736) (lf 14429659287) (lf 14429659287)) (lf 12550856883) (lf 117112082825364) (lf 3162371)) (node (node (lf 14966513807) (lf 126458199326806) (lf 14966513807) (lf 14966513807)) (lf 103916399665309) (lf 139103053652125) (lf 3244331)))) (node (node (node (node (lf 872488965) (lf 3522871) (lf 872488965) (lf 872488965)) (node (lf 10805813393) (lf 2031723) (lf 10805813393) (lf 10805813393)) (lf 4362592311) (lf 14967070935)) (node (node (lf 42333143965709) (lf 3342697) (lf 42333143965709) (lf 42333143965709)) (lf 100617059360903) (lf 127008023109831) (lf 68726792429645)) (node (node (lf 29139004465157) (lf 98966515908636) (lf 29139004465157) (lf 29139004465157)) (lf 12819243183) (lf 53331750395921) (lf 8389615707)) (node (node (lf 720660063086346376) (lf 117659958689846) (lf 720660063086346376) (lf 720660063086346376)) (lf 1396149973036711958) (lf 6376087579) (lf 3211535))) (node (node (node (lf 13221666949) (lf 3342661) (lf 13221666949) (lf 13221666949)) (lf 123705863905425) (lf 1441187619047702576) (lf 9445746397716005126304)) (node (node (lf 96216999387271) (lf 3375485) (lf 96216999387271) (lf 96216999387271)) (lf 792726454291169416) (lf 12175328519692063703106) (lf 13503516619794991923246)) (node (node (lf 99516071190661) (lf 12214255651) (lf 99516071190661) (lf 99516071190661)) (lf 11215841098488869093392) (lf 15101206673) (lf 141304224768189)) (node (node (lf 14698111123) (lf 15772155968) (lf 14698111123) (lf 14698111123)) (lf 12819341499) (lf 68725718605853) (lf 3473689))) (node (node (node (lf 13355901063) (lf 3342675) (lf 13355901063) (lf 13355901063)) (lf 55528088969221) (lf 680003) (lf 129757741858980)) (node (node (lf 6493974569610265067656) (lf 98965710602256) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1925295) (lf 7315628109) (lf 130857723101360)) (node (node (lf 47830433718279) (lf 16912449571) (lf 47830433718279) (lf 47830433718279)) (lf 12953460881) (lf 8043744303020015894674) (lf 1720442135247568958)) (node (node (lf 121508719763613) (lf 16912449603) (lf 121508719763613) (lf 121508719763613)) (lf 35738221912093) (lf 139103053766869) (lf 3227941))) (node (node (node (lf 10268778631) (lf 3211615) (lf 10268778631) (lf 10268778631)) (lf 1368103) (lf 15369543813) (lf 1108012517094375590)) (node (node (lf 14161207443) (lf 98966247473176) (lf 14161207443) (lf 14161207443)) (lf 15906250925) (lf 6375989319) (lf 1859763)) (node (node (lf 12282159251) (lf 100067638165556) (lf 12282159251) (lf 12282159251)) (lf 1482805) (lf 1540282755446358086) (lf 3252619)) (node (node (lf 999903581619568782) (lf 138552827412566) (lf 999903581619568782) (lf 999903581619568782)) (lf 106115557138589) (lf 9298167940976811278492) (lf 3359023))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x28a624686090afd 0xf6c3a785f5126d 0x1bd41d74a2b8796 0x22e444343a7874e) (w 0x65431783af8f7a 0xe5a516c11d0b86 0x28be0a282730812 0xe5a518c3710755)) (q (w 0x1d6a519c14504da 0x151c2c04a358e3a 0x1ccc3728564946f 0x28ee372875a9473) (w 0x1612448c8c31121 0x6643dc879310d6 0x28fe27680b2947b 0xd94520c11d070d))) (q (q (w 0x2916466886a9487 0x1ee4523c8cd102d 0xd940ca839f1493 0x2302526c11d1497) (w 0x29464428a4f9186 0x171c529c62f0e66 0xa041ce4a558d3e 0x1fdc13282d3084a)) (q (w 0x1df43bc877f0fba 0x19ea52bc0070eee 0x65252cc6f50dfe 0x29143dc4a5b82c2) (w 0xe7a52fc58114bb 0x2074530c75b0dce 0x21c43c5878f11a2 0x1bac2c04a6390de)))) (q (q (q (w 0x299e37c857494cb 0x10da534c365073d 0x15a2535c37b06f2 0x23344654a6d8a8e) (w 0x1d6c538c8bf14df 0x4cc0f04a738e6e 0x5cc00d4a75836a 0x1bcc2c94a7782da)) (q (w 0x1864249858d8b1a 0x29e623e85768b27 0x4541c34a7b8296 0x1e4c465875c94fb) (w 0x27c435289e694ff 0x2a0e11481a69503 0x2a16215843105c9 0x1f4a543c227034d))) (q (q (w 0x50c2ba47d39186 0x2a2e3b187189513 0x21ac546c8cd10c1 0x282411789c0951f) (w 0x204445c87d49523 0xe0e1c181d31527 0x213254ac8c31059 0x12fc3cf8a97917a)) (q (w 0x600280010176 0x220a002c53d0c71 0x2a6e4658a99919a 0x22c43764a9d8c66) (w 0x232c3ad48b18f26 0x204254fc82b0f26 0x2a1c4db4aa19172 0x2032551c1a70452))))) (q (q (q (q (w 0x232c3ab4aa5948e 0x230c4314aa78f26 0x1972555c8851553 0x21aa556c47b0d4a) (w 0x2abe2bf8a999532 0x222253fca7f1105 0x2ac641988899116 0x10f4559ca95101d)) (q (w 0x16841dd81b2956b 0x168638783aa8777 0x2ade3c4880f0711 0x1d5a55cc4990b21) (w 0x231c39b4abb8e3a 0x2afe45c8864957b 0x2b060e9856d0faa 0x219c3c788130711))) (q (q (w 0x2b1637287569587 0x18d2563c78f11a5 0x2b264318789110a 0x1d62565c4750ae5) (w 0x151c2b34acd8e3a 0x9bc50882e48acf 0x1c5a567c24d04ce 0x126c2c64ad18e0e)) (q (w 0x2b5620f875a95a7 0x23344154ad78e3a 0x2b6e29e84b495b3 0x11123e3c8bd0f8d) (w 0x2b7646587931056 0x8744914adf8eb2 0x59a570c1a7150e 0x166c31841678f66)))) (q (q (q (w 0x291c415459b8b3e 0x2b8e10e81f88c63 0x2b964178aa10719 0x2b9e48f81431251) (w 0x5a2574c6f50721 0xd3417247b38f66 0x2bb623a857a95d7 0x1162577c41f0889)) (q (w 0x8740fd4af186b6 0x2bd629e864295e7 0x1d5a57bc3650711 0x50c4b14af98dce) (w 0x1c2438b4afb92da 0x264c0a189ee95fb 0x2c06352875095ff 0x1f5a581c6fb0e95))) (q (q (w 0x220442947d78f1e 0x2c1616984bf0ff6 0x1c52583c7070e29 0xdd41c84b098e12) (w 0x6a586c1371617 0x105c1d54b0f8936 0x1e2c432856e9623 0x2c4e2e281cf0faa)) (q (w 0x1ff616987870ff9 0x15fa58ac5530ae9 0xa641d34b179476 0x1d3258dc42f1633) (w 0x1cac1724b1d881a 0x2c863058632963f 0x261a591c21d0341 0x2b9e573813b027a)))))) (q (q (q (q (q (w 0x12d2592c5f50ae9 0x1eda593c4b309c6 0xbe417247b78f0e 0x2cae461880e9653) (w 0x27764ae89dd0035 0x2cb62fb86ab0ea1 0x2cbe433888b1025 0x2cc61b28ac30ad5)) (q (w 0x15ea599c49b0b21 0x2cd623a85f3026a 0xe9a59bc40d0721 0x2b644654b398526) (w 0x2b7656e875c95b3 0x219a564cac90add 0x11945874b3b9116 0x93412782c4961f))) (q (q (w 0x2cfe30a8ad2967b 0x16325a0c2350341 0x233444a4b438c36 0x2d16391875a912b) (w 0x14f45a3c6a50db5 0x1c041d64b498ece 0x1b9c3ad4b4b8de6 0x2d3e07c81f8969b)) (q (w 0x15aa5a8c5eb0c71 0x1fec1694b538dd6 0x169427484cc8ff7 0x2d5632086430a1a) (w 0x2d5e2ae81bb0b61 0x2d6635683510dc5 0x16025adc6ef0e99 0x21ac4658b5d9476)))) (q (q (q (w 0x272c53b4b5f8f26 0x74a5b0c177129e 0x252c53b4b638b96 0x1c3c1d64a77938e) (w 0x93c128894116cb 0x2cde1b88b3696cf 0x11025b4c35b058d 0x2a844624b6b8c62)) (q (w 0xfa439b838716db 0x2dbe38e81150b96 0x2db439b4b7186ca 0x11025bac38d16e7) (w 0x1e244168b77883e 0x2de61b28387101e 0x1c5a5bdc5cb0e6d 0x17cc5764b7d8e0a))) (q (q (w 0x2e0604881a096ff 0x69a5c1c71d0e6d 0x29c439a4b858122 0xe7452388be970f) (w 0x2e2638e841f0e6e 0xe72539c71d14e5 0x1e4c40b8b8b883e 0x107c5b5839c971b)) (q (w 0x23025c7c36516d7 0x2e462208a95952a 0x20aa5c9c1390351 0x19825c6caef171a) (w 0x1cb43814b9588f6 0x1cdc3c888c8972f 0x2e6e305857e9733 0xe1a5cec79310d6))))) (q (q (q (q (w 0x2a5c4534b9f8dd6 0x10845d0c6bf097e 0x23444388b169747 0x206c40e878b0f1e) (w 0x2c5e20f860b073a 0x23445d2c8b910dd 0x1b9c3758ad50afe 0x206a58bc60b162e)) (q (w 0x2e9e468881b9172 0x1df25d4c75b073a 0x1c3fb8bab916e 0x2ebe20582e4975b) (w 0x2eba3f5c8b90fd5 0x2eac4274baf87f2 0x1cda5d5c4bf000e 0x1cda5d8c7891182))) (q (q (w 0x2ed631a8bb394a2 0x213a5dbc3650709 0xdc41c94bb9916e 0x2e765ce88609777) (w 0x16c25dec0850591 0x19725dfc1b90bc6 0xd941ce4bc18d62 0xfec20782e49787)) (q (w 0x2f1654d875a87f7 0x8040fd83c5086d 0x1e163c38784886f 0xb223c3c3750205) (w 0x2f1e137865f0dae 0x2f262b286eb0739 0xe44219830105c9 0x2f2e1b88a310726)))) (q (q (q (w 0x18aa5e6c3770e05 0x2f464698bcf9112 0x2f4e2b2846b0cb9 0x21c25eaca45117d) (w 0x2f6640e8bd79116 0x1d6a585c1331615 0xddc1724bdb8e36 0x1cdc21d8a3497bb)) (q (w 0x220c45f88d10c5e 0x21ac43787930f16 0x170c38e85470afe 0x3be07781ac97bf) (w 0x2ea25f0c41f1785 0x48c2b44be3883e 0x1c425f3c5c517cb 0x9541c44be98e0a))) (q (q (w 0x2946528863497d7 0x11025f6c42908a5 0x18ba5f7c62f1562 0x2aac3174aaf955e) (w 0x2fce1e5845497e3 0x11025facb910e6d 0x2fe61c38bf79566 0x1b6a5fdcbb30c5d)) (q (w 0x18ba5fec6e105fe 0x2ff435a4bff9532 0x2a5439a4bfd8db6 0x300e1ee84471803) (w 0x2492602cbd90741 0x1f0a492c8e5043e 0x100c54247c38f22 0x301e110845908ae))))))) (q (q (q (q (q (q (w 0x2312604c117123d 0x1ccc2b78c0b957e 0x197c330869d08d6 0x1cdc3728568981b) (w 0x1e3c4628867181f 0x1e3e40888130f16 0x1df63bf877d000d 0x1bac3c588650ad1)) (q (w 0x1e3c39b8387118a 0x151c5ce85688eff 0x219e37585689023 0x7f25cec51b0db5) (w 0x194c3994c11836e 0x66260ac5651827 0x21945e44c1780e6 0x23143c9878b102e))) (q (q (w 0x15645cb478b917e 0x4741ee877e90cb 0x2f263fe88ac972f 0x1cca60cc69d0dbd) (w 0x2f741d54c1b89b6 0x15ba5eec24f0542 0xdc41c74c1d820a 0x1fc63c887f0983f)) (q (w 0xb9240fc791103d 0x47457b4c21852e 0x308e0db82e495ef 0xb4a3c8c7911029) (w 0x1a743994815975a 0x309613a8c1e975b 0x309e373878f070d 0x2e5e5cb83dd023a)))) (q (q (q (w 0xb4a614c96712c6 0x302c2b447f78fee 0x213c25f4c2b8e66 0x30b61f882e4909f) (w 0x30be20483f705c9 0x1cda618ca950e75 0x23042b28c338dca 0x2b2261ac78910c6)) (q (w 0x230c3dd4ac98b8a 0xc041c84c37901e 0x30ee08e83889873 0xc32604c11d1811) (w 0x1b9c56a4c3d8152 0x205c4658b8b187f 0x20bc2224c418f26 0x66c1d786349887))) (q (q (w 0x311e359865e988b 0x248a624c46b0ad5 0x662625c2170416 0x1eea626c3a31492) (w 0x31462b58c4f9552 0x1dde3bc8777000d 0x113a3bcc1b503f9 0x218c2b44c53885e)) (q (w 0x291440648638f12 0x1fb645787ec98ab 0x160a62bc48b1735 0x151c0b08a5b14ba) (w 0x21c4563875698b3 0x316e2a38b9a958f 0x18ba62ec5c50c5d 0x30142c14c5f8416))))) (q (q (q (q (w 0x2f7e3058bde98c3 0x652631c1570b09 0x2e0a632c569189e 0x20b4633c7891182) (w 0x662635cb7718d3 0x22e43de4c6d82ba 0x654637c82f0f7b 0x31ce3058aae98e3)) (q (w 0x2f2263ac2550571 0x1d6c18c86bf0836 0x30dc1c44c778eae 0xd941d04c798336) (w 0x4142d9857498f7 0x31fe243866098fb 0x18ba640c6eb0b05 0x2e6441a4c838c16))) (q (q (w 0x321608c819a9733 0x1e4e3c988170741 0x39240bc1b503c9 0x1b9c39b4c878152) (w 0x203c4608c89870e 0x20b422047898f12 0x1f1645d87c4901f 0x18ca460c3311831)) (q (w 0x39254cc5851532 0x121c2bd4c8b86ae 0x323e15b8446991b 0x40a648c60b12dd) (w 0x325609a8c93836a 0x325e46388131911 0x111464ccab10c69 0x327604180e09937)))) (q (q (q (w 0x7923f3c8cd0fcd 0x8940d34c9f8372 0x328e10e81a29943 0x2f225fbcbf70709) (w 0xc6437686bf0496 0xbdc1ea838109fa 0x18ac3ab8a350d1a 0x234445a87330e6e)) (q (w 0x22e444588bf1106 0x21ac4378871119a 0x1c742a38c5b1022 0x154c2c743818b86) (w 0xe06305838090df 0x21c625f8a9710fd 0x32a43fc0a71939 0x2540d44a97864a))) (q (q (w 0x327619e84469793 0x30b25eccbd90b05 0xc0420a4c2d87fa 0x329e3c58732994b) (w 0xe8a654caa5070d 0x18ea655c4450c62 0x302c2b24cad8c36 0xf8c1048446995f)) (q (w 0x32ce10e8bc89963 0x32d61f485d10efd 0x30b265bcc0b0e6d 0x32e622b8453068e) (w 0x29b265dc1171241 0xe3a65ec1170ba2 0xbfc3a586fb05f2 0x32de65b8568997f)))))) (q (q (q (q (q (w 0x3040734cc18ba2 0x33162e885689987 0x162a663c76d0e25 0x1642664c5590c2a) (w 0x332e38781830ab6 0x21aa666c18313b9 0x2a3c2b447e78fce 0x100c172486b946e)) (q (w 0x9ec1c74a8f87e6 0xeb2667c2d906e6 0x2772668c05f00c2 0xe4460f80f7007a) (w 0x1aec5824cd386e2 0x1540d34cd58d72 0x11642168a8e99af 0x2a3c5f64cd988ae))) (q (q (w 0x33641aa834905ca 0x3366298864297db 0x302c39c4cdb8bd6 0x224e45c889299bb) (w 0x2a1245cca8d1195 0x232e229845906aa 0x1902546c61b0c81 0x190a66fc52b0c32)) (q (w 0x22c5c94ce18bda 0x3396245868299c7 0x339e0d380310345 0x1c62674c5b30af5) (w 0xefc6524ceb8eda 0x115a652c3930722 0xff46168a85063a 0x11641a98a8499db)))) (q (q (q (w 0x3041974cef88a6 0x30b46768a85068e 0xeaa676ccef07fa 0x1bec1c84cf182ae) (w 0x33d615083a899e7 0xe5a67bc1b70791 0x79267cc0310066 0x1a943a54cfb836e)) (q (w 0x2ca618f8b2899fb 0x41409d8cc5126d 0xe5c1b98b2899ff 0x15da680c4590722) (w 0x112c6614d038286 0x341e60587329a0b 0xe4a684c6ff071d 0x14f43704d0b8dfe))) (q (q (w 0x1e163c280069a1b 0x1632687c2871435 0x1c2c33f4d118c2a 0xa8c1d64d138c96) (w 0x345e06082009a2b 0x1cda68cc0bd01cd 0xb7420a4d1b8ba2 0x347e13b83929a3b)) (q (w 0xeb2690c3270751 0x348e1b88a310646 0x3496377872b05ca 0x28c2693c70d19e9) (w 0x30e41c94d298e1a 0x20d641b88349873 0x2f2a695c54301d1 0x30c28c4bcb9a46))))) (q (q (q (q (w 0x15dc23d827a9a5b 0x16406f4d2f8726 0x2a1422b4d3180aa 0x1741d44d33845e) (w 0x1a9c23b865c9a6b 0x34e6301863c9a6f 0x34ee20283f505c9 0x19e269ec1231989)) (q (w 0x151c4354d3f8c96 0x350601a857690d7 0x68a5c3cb871469 0x127456d4d4382ea) (w 0x351e24584ae9a8b 0x35264d683e31241 0x11cc25f8bb91075 0xff41aa84589077))) (q (q (w 0x1bec34a874a9773 0x100422983911a02 0xe4181827a9a03 0x28fe01d8a3e9a97) (w 0x352a02cc059152d 0x9441be4a97849a 0x1b2634b86c886fb 0x1932252c4650949)) (q (w 0x119c2af464d88d2 0x122623184888abf 0xaa2152c24f0549 0x93c15342a9849e) (w 0x1ad634a86b4854f 0x9e213dc24d04f5 0x93413e4279849a 0x352e3848a3084fb)))) (q (q (q (w 0x1a8a594c24d1651 0x91c14846a38d1a 0xdbe124836e8523 0x11ca2a8c45f0aa1) (w 0x1174248447388b6 0x11c622d84708923 0x192235fc68f0d7d 0x91413246498d22)) (q (w 0x2c6e0c28b1a84cb 0x32fa43fc23110fd 0x118c5aa4cbf8816 0x2f763868bdc96ab) (w 0x333a65ac1231969 0x8ac6774ccf85c2 0x33563478cd499df 0x295a676c22b19d9))) (q (q (w 0x1e0c0034245848a 0x1dee3bd80068f07 0xb2003c781000d 0x1eac07a402d8f1a) (w 0x3d63d680f48f03 0xb4a3c6c7f305a5 0x1fe416947ab8fea 0xc6e3ff831a85a7)) (q (w 0xdba3d6c80906dd 0x20841de436f9016 0x1fce42584be877b 0x12fa3fac84d097d) (w 0x214c25f47f990a2 0x12fe42a84be8fff 0x168a2a8c85f0aa1 0x21dc2d1480990ea)))))))) (q (q (q (q (q (q (q (w 0x192644786488b47 0x1bb2405c8b30dd9 0x233418d46ed916a 0x202646688088637) (w 0xef23c0c8c30f01 0x230c2d143bd9186 0x202e461880a8b47 0xb23d2c8af0f49)) (q (w 0x222c3d3402d915e 0x1f0644587c08f4f 0x1f6207ac88b01e9 0x20dc3d447d9906e) (w 0x208645d88408f53 0x1fca3c6c8bb0f19 0x22f43bd47f39176 0x1eae45e87aa8ef7))) (q (q (w 0x19223fac8bd0fe9 0x22dc3cb4649917a 0x1f7e45b87de8f2f 0x226a41bc8b71089) (w 0x22dc3d64841916e 0x1e45580068f5b 0x1fe2169c8ab05a5 0x22043e647f99156)) (q (w 0x1f6e44087da8f9b 0x211a41ec8811079 0x220442e48459102 0x1e0e4408782908f) (w 0x1e823ffc8810ffd 0x20a43e747a19052 0x1e6641487988f9f 0x6a403c829100d)))) (q (q (q (w 0x119c00d44c7898e 0x118e231801a88cf 0x6a232c4650035 0x130c00d446988d2) (w 0x132e265801a8987 0x6a414c96b0035 0x271c00d484b93a6 0x21464d8801a909b)) (q (w 0x6a429c9e10035 0x266c00d48559396 0x217e4eb801a90bb 0x6a43ac9070035) (w 0x261400d4877939e 0x222e473801a9103 0x133200dc9270035 0x252426640198032))) (q (q (w 0x3e00784cc911f 0x223a00ac0150999 0x94c32644cd92b2 0x11a612984688c9b) (w 0x20a2125c24b0c91 0x255442546499276 0x212e4a5884c9053 0x214a426c94510a1)) (q (w 0x253c42a485192c2 0x21564a0885c90a7 0x21d242ec95710bd 0x254c43b485f91f6) (w 0x21de49e888090eb 0x6a440c8db1115 0x2f741d3401b9236 0x223e03f8d449117))))) (q (q (q (q (w 0x15ec2ab847d08cd 0x205244dc5e70aea 0x96c455c36906ce 0x12da457c38d070e) (w 0x22d629e88b388f6 0xe4c61c803304f5 0x5400c89dc916f 0x12da45dca21001e)) (q (w 0x277245ec53d08fe 0x19fa461c17902de 0xe7a466c29b0e1a 0x239e46a88db903e) (w 0x1b8c39583510821 0x241e35287510e92 0x246e13783750725 0x249e09881410c91))) (q (q (w 0xdc44a0c26d0725 0xf741f1891e9293 0x2566295863892af 0x25ae23780991581) (w 0x26160bc816f0c91 0x115a4cdca63146d 0x34c41d649b1885a 0xe3a4e3c70f0316)) (q (w 0x333c1b989cb807a 0x32fc18f82e5139f 0x274e680845908a6 0x275e2a585491755) (w 0x66c4f0cc4f0add 0x2f762e2811714af 0x2cac5548b53070d 0x1d3417f8b1e96a7)))) (q (q (q (w 0x309c3bf42ff8ea2 0xa0c14488148eff 0xa2620089d28507 0xe4401e830504f5) (w 0x1d443a686fb071e 0xdcc4e78390902b 0xd4c1a382e4939f 0x274e0ac877c86a7)) (q (w 0x2d12613c417089d 0x4cc4254b458c0e 0x3516089819a999f 0x6d41ba87290791) (w 0x3044ee88bb05ca 0x2ac05480bd0186 0x257407480e7014e 0x15645df4d4d9442))) (q (q (w 0x22ea5dfc7290c3e 0x1946a685290a6a 0x156c0c081029a9b 0x4cc0da83751a9f) (w 0x28841a988f49aa3 0x1c3da4d5392ba 0x5743c24d5582d6 0x66408d810b1aaf)) (q (w 0x42c0ca4d598336 0x1ac3c24d5b82b2 0x35666ad8d5900e2 0x2d146aeca9b0c5d) (w 0xe7a6afc5b50c0e 0x358e0ac8d6186da 0xdc40c4842f0755 0x18ba6b2c9ab0e1e)))))) (q (q (q (q (q (w 0x35a62da8d678c0e 0x2aa45378a3b0ad1 0x35ae31788851106 0x20926b6c72b0e99) (w 0x1ec2169c3ef05a6 0x16e46b343ef800e 0x209617c827a8f63 0x6526b3c1490ae9)) (q (w 0x29826b7c159020e 0x162c2c8860302ae 0x35ce27488ba9ae3 0x15d26bac5f11595) (w 0x187c45d4d778296 0x35ee2c78d798c42 0x154c6ba870f0312 0x35fe08387829afb))) (q (q (w 0x22ec23285df1aed 0x163c24d84930302 0x35d46bc895d0b16 0x644264d778aa6) (w 0xe726c0c00f002a 0xa141d04d838dce 0x29c04380e89b0b 0x346603d8d189b0f)) (q (w 0x37a6c4c52901d1 0xb26c5c0bd0152 0x97c038811b08de 0x97e0ae89d2805b) (w 0x27744e9c18715a5 0x15d423e813715a7 0x355a6c6c5530ae6 0x66c6b781990226)))) (q (q (q (w 0x207c5378a609aaf 0x18d2530c88d1106 0x1cd45114d8f8b86 0xfb26c8c68d0d26) (w 0x1a4c3994d939046 0x2cce0c38b329b2b 0x1cda6cbc6210b19 0x366e1eb8d998e42)) (q (w 0x36766c38d1913b9 0x367e0c0818713b9 0x1d62666c18b1999 0x15926d0c313062a) (w 0x1d726d1c45f08b6 0x16426d2c313062a 0x360c6d04da78312 0x20026c1c3130622))) (q (q (w 0x215a1a0c3410f1a 0x162a6d4c5230fe6 0x20fa6d5c70b0932 0x116c01484710f0a) (w 0x20fe1b8839088e3 0xede1db87ad0fed 0x93c34b8327175d 0x201e40384be8f5b)) (q (w 0x1cea6cac68d1b29 0xf446cc4dad85d6 0x4ae1f7812a9b33 0xfbe038811b0335) (w 0x15a42b7846d13ad 0x100441f4da39b46 0x36c62008c1e9b5f 0x36ce25e84bb0a45))))) (q (q (q (q (w 0x21ec08581070bad 0x36d642787f90efa 0x1d326dbc6ad1509 0x1d5a6dcc3950df6) (w 0x1d6a6ddc6930d1e 0x36fe20d8dbd8e4a 0x12c26e0c4990cf1 0x13f43ab4dc38a82)) (q (w 0x11026e2c60d0c66 0x154c6b34dc78836 0x372e02084629b93 0x15a2636c06b18d9) (w 0x20a2079c10b01e6 0x20a60078019002a 0x2ae26d6c2ef1b59 0x1f040ca4dcd8aa6))) (q (q (w 0x374620b875a9b9f 0xec26e5c24d1b95 0x26fc6c04dd38312 0x216e42d85229b03) (w 0x1d626eac60d0eb5 0x13a42ff4dd78e4a 0x361c2444dd98aee 0x37764e782e49bb7)) (q (w 0x377e061852f01c9 0x14bc360849f0a31 0x119224fc6210186 0x135451c4de18032) (w 0x228c3514de389a2 0x22b435f4de58ffe 0x379e28d84b4915b 0x1ccc31a84d51609)))) (q (q (q (w 0x1c742e183e11b8a 0xebc0cc4de99ad2 0x164430181570c5e 0x1b8a6f5c5530b16) (w 0x371a6dbc4551b6e 0xcdc3fd4dc787a2 0x10845824ded8666 0x19ea6f7c44507c2)) (q (w 0x214a6f8c6c30542 0x27ec00c800f002a 0x37d621784509be7 0x35446fbc21f1b39) (w 0x7f41ab8c229bf3 0x28844ae821f1b3a 0x366454a8dc69847 0x37f61e58b829bf7))) (q (q (w 0x12fa6f7cdef088d 0x357456a4dff8d3e 0x27bc6e489369c03 0x37262d985c30b96) (w 0xe5c41683cb18cd 0x37b401980311bde 0x14cc23c87ff0962 0xa8c45d89dd099e)) (q (w 0x156433c867f0d82 0x6242ca86fd0ab6 0x180c6fd860d0c0e 0x27044ed8a1f12b6) (w 0x319e6e484990e16 0xcf4371854111e9 0x13a40f44def8662 0x308c10f84b11af2))))))) (q (q (q (q (q (q (w 0x51447a8541014e 0xae44ee806500e6 0xec413f82a10546 0x111420b81891aa2) (w 0x1a7432a89371bde 0x1dd439983cb07c6 0x1fc4527871d1706 0x18bc4468885106a)) (q (w 0x18944d5837118ce 0x126438589c10e5e 0x284c6e486851436 0x27bc2368ca698cf) (w 0x37bc6f58b050d3a 0xadc1588333066e 0x1c2c4ed8a1f12b6 0x37ec20f871d0932))) (q (q (w 0x1a1450d86070c1a 0x1adc34e8b9c994f 0x1d643998635173b 0x20cc5378a4f1112) (w 0x37be38e882b105a 0x37bc2228ca71c01 0x319c3ba871d083e 0x1cbc4fe86251b92)) (q (w 0x163a633c9c11426 0x34ba653c70f199a 0x29ec1ba81371872 0x25743018ad31a5f) (w 0x1642569c55314f6 0x37be387849b0316 0x15dc2d684931ae5 0x4dc0818ccb0aea)))) (q (q (q (w 0x329c6f789dd0306 0x332e2a98a7b06e2 0x1fea6b9c8350881 0x111c20d842107be) (w 0x2a7c2204e01888a 0x2c12701c3cf153f 0x2ebc6ee4dbf9b7e 0x1ef441784409bbb)) (q (w 0x2c146ab83cf1c0b 0x10cc1724d57897e 0x36741ab834b1846 0x28844ae8541043e) (w 0xbd400080a49847 0x111c06e80db0842 0x641787a3088a 0x36d41ca804d18e9))) (q (q (w 0x6640cd83ef020a 0x4052c7bd0fd6 0x308c47a8073067a 0x24dc3cd840d1aa2) (w 0x189c2e085c50fe6 0xdc44ed8a1f12b6 0x624303860d0c06 0x65138d7d13de)) (q (w 0x189e0c48d511845 0x36a407884d7039d 0x22140ca86351aaa 0x21a455487c30fb2) (w 0x189c49b81171b46 0x1c4035807311ea 0x27f44ed8a1f12b6 0xcf406d47a39356))))) (q (q (q (q (w 0x24dc025862711ea 0xfbc07981171aaa 0x1ea455481990336 0x18d444688850f86) (w 0x26ac4fe89db12b6 0x11b45ee89368f53 0x287c47a8da90c4e 0x17dc27a4c2393b6)) (q (w 0x27743558479015e 0x19fc36082a31176 0x12642ca86fd0cf2 0x35445df86851436) (w 0x289c0c4870f126e 0x381e637819a98eb 0x1ffc63a81171c02 0x146c611833d0a3e))) (q (q (w 0x27bc00087a30f52 0x180c30686071afa 0x27f44ed8a1f12b6 0x37e2000c9ab144e) (w 0x1ea649b87a38662 0xd2c58fcb1f0e9d 0x35e46a686ab1847 0x189c5df821f05ce)) (q (w 0x105c20d842105a6 0x20d43d48445088e 0x256c4ae837f111a 0x23d42a08a21143e) (w 0x289c49b840d00e6 0x1cc3d188f48f53 0x1aac1ab8c228f47 0x2efc10f8d791a9a)))) (q (q (q (w 0x28844ae84170c4e 0x308e206807311ea 0x18cc27e87a315b9 0x1cc47a85410f52) (w 0x27bc2e289371846 0x1e8e51385b31996 0x111419983371b7d 0x2234441883514de)) (q (w 0x308c3d18da90c66 0x16d42e085c5126e 0x276c50f895b0b66 0x1cc66589ef144e) (w 0x6542a58d548f47 0x2aa444687c30ad2 0x22ea3d4c62f110a 0x3a263ac5f70bc6))) (q (q (w 0x353647a8331043e 0x308c2fb8d790c4d 0xe5454b8d4d088a 0x41408b8937081a) (w 0x18bc44688350f52 0x1cc47a85410f46 0x256c032807100d6 0x41b88a2713b6)) (q (w 0x27bc4e08c670556 0x284c4fe89ab1996 0x23d42a08df88c4f 0x24dc3d1c331067a) (w 0x9fc12c82b88f53 0x10840ab83b105a6 0x111c0cc84170836 0x20d43e187f1088a)))))) (q (q (q (q (q (w 0x3536395874e9847 0xd2c17f86d7163d 0x147447a8df906ae 0x308c44686330a36) (w 0x171449b840d0f52 0x256c4ae837f0b66 0x1c3c5138a21143e 0x2c7e66589ef06e2)) (q (w 0x66c08b87a91845 0x3806317888d0f86 0x287c4ad837f163e 0x332c4f783710e1e) (w 0x36a454e8dbe963f 0x382619e8333066e 0x36d417a804b01b1 0x6640cd83ef088e))) (q (q (w 0x1fb43d387c11062 0x9fc12c82b90fde 0x106c21083b10ffa 0x11140c484bf082e) (w 0x18cc6d480a5105e 0x10347048c23111a 0x16d42e085c5126e 0x276c50f895b06fe)) (q (w 0x38041b8870f144e 0x332c4f78627163e 0x26ac38783710002 0x284c50f895b06fe) (w 0x64e089fd18ce 0x1ef441787a30889 0x171425f89371ab2 0x276c50f895b0b82)))) (q (q (q (w 0xf3c3c18dec8097 0x20d440f84411ac6 0x1c40358da310d2 0x11b46ab40a5822e) (w 0x37e449b80a517ba 0xccc19b88f50a82 0x287c4ad8331067a 0x22ea052c04b13b6)) (q (w 0x24dc50d8bbf093e 0x147c08b88f50d0a 0x18d425f8da3099e 0x22246368d5907de) (w 0x20bc4198aa90f7a 0x12c0528445105a 0x18343038ad313de 0x276c50f895b0556))) (q (q (w 0x3632025c9c1083e 0x2e2a052c5b31af2 0x35c4373870b1a1e 0x220c40f8a6f15aa) (w 0x126c052862f111a 0x34bc53d8d7513ba 0x107c4ae82ab0aa6 0x27bc2e287a8814b)) (q (w 0x12fa17aca27014a 0x22246ac863309fa 0x2b7441788330f7a 0x256c2e082f5088a) (w 0x27bc6af89db143e 0xbd620f8a27014a 0xccc19b872505a5 0x29bc222844115aa))))) (q (q (q (q (w 0x22344418117106a 0x27bc17a862f1ad6 0x420f804b014a 0x284c50f895b06fe) (w 0x27044fe8c67144e 0x367c6bc858c8003 0x29bc61f839e8097 0x111441580a5948e)) (q (w 0xffc0a4883e85eb 0x1ccc3c28dfe8c4f 0x22143e18a4f1ade 0x1ca445d47a3911a) (w 0x1ab4056874b0f4f 0x289c3b48455150a 0x8ac1af8a2112ba 0x1914449865a815b))) (q (q (w 0x1c2c24c867f118a 0x135450d84d10e66 0x18d434282b51b52 0x2b438e8dc90f46) (w 0x30406182a5185a 0x3a40738937017a 0xd7c2a0822b1bf2 0x1c4035807311ea)) (q (w 0x256c4ae82ab00ca 0x284c4ed8a21143e 0x35644f740ad8732 0x55c34f886f097e) (w 0x1f0c52781990e66 0x287c4ad888d110a 0x46c52b42b593b6 0x1df44f7846f0f47)))) (q (q (q (w 0x55c0ac815d10de 0x14623d4c9db12b6 0x1b1406484930a4e 0x1cac39482e51176) (w 0x1d443a686ab0d5a 0x10043b48a2112ba 0x224e2d98dc9144e 0xfb43758423073d)) (q (w 0x1a843298bdd0aca 0x293c52387370e66 0x35643dd87b91552 0x1fcc25f87a91046) (w 0x276c50f895b109e 0x1c2c6f589ef0e3a 0xfb63428a1b0932 0x23d449b835f1bf1))) (q (q (w 0xfb4236851f17ba 0xad44f786350a36 0x10e41bf871d1bd6 0x1a1450d84990e16) (w 0x26c4eb42b59126 0x2ec32280d91016 0x9fc142839b0cfe 0x1fec19c82590572)) (q (w 0x2ee2118753084a 0xdac3fd809b0059 0xe7c14082850efa 0x1e9405d83a31ac6) (w 0x8ac6db402d8fda 0x26e3b4835f0a82 0x1ee43df8a470059 0x1ea43cf8d590f76))))))))) (q (q (q (q (q (q (q (q (w 0x213c3fa84bf0ffe 0x180c4ed8a1f12b6 0xa22016c4990e16 0x11b45ee89370442) (w 0x27bc04d88f5005a 0x289c20087691aee 0x286c3858893056a 0x183430380ad0d0a)) (q (w 0x257415586031aca 0x44fe8a131442 0x2b62a98daa805b 0x1a8421184250ff5) (w 0x2ee399875b0f06 0x1f0c5278a6f1ab6 0x18bc44688851106 0x1da4513871d1b92))) (q (q (w 0x3664ed8a1f12b6 0x38a12cc6b70ead 0x165415ac0e903da 0x22ec24485590076) (w 0x1b8437186c109d6 0x2b425889ef01b2 0x1a1450d870b0932 0x1cc47a835f0a82)) (q (w 0x284c032807100d6 0x27f4000802d1aca 0x18bc6e48a268673 0x372431743ed8ed2) (w 0x31b41f780d88ca7 0x3661f6888d0f86 0x31b46ad83ef0175 0x220c3e18a4f14de)))) (q (q (q (w 0x3724329888d110a 0x276c50f895b0e3a 0x19e419382e48177 0x1ab437b872b0cfe) (w 0x22ea1f6c7510e9a 0x17dc33c86538d82 0x165449b86fd0ab2 0x6640cd8157022e)) (q (w 0x2a141e447538e16 0x22ec17285a906e6 0x1aac3a086c10d86 0x257437186e10d5a) (w 0x37723cfc4011442 0x146c3cf83550692 0x1d4c3de88870c5a 0x289c20083ed0b66))) (q (q (w 0x2b44f780d90176 0x1a1450d870b0932 0x25741558d650672 0x44fe8a131442) (w 0x126425a4339805a 0x29ec6cf85908ea7 0x1ea624c870b0aa6 0x1fb629385331175)) (q (w 0x1cac3a586ab1af1 0x1e7c1aa834905ca 0x10041f685a50fda 0x27bc06c80bb144e) (w 0x257438584990f52 0x1a1450d40bb9442 0x359450980bb01b3 0x27f4000802d0672))))) (q (q (q (q (w 0xb659688ba8003 0x35441af85411b39 0x85449b89c111ea 0x4102820b042e) (w 0xf0c4e7400193fa 0xce65c88b828177 0x30523cfc72b0e95 0x20b43758aa9149e)) (q (w 0xadc1598445171a 0x28d2159c71d083e 0x170c15947a99aba 0x208e5248d628567) (w 0x213c25f877d1ab2 0x224e7038444910f 0xb945d786ad0e95 0x2b4e38e8bfa9493))) (q (q (w 0x2fd258fc0151b95 0x11025c8c5cb07c6 0x181c3ff4bf59802 0x181c4274c158c1a) (w 0x208c0cc4c238c1a 0x2ea2411c25f0efa 0x308c3fb872506d6 0x574237846d1046)) (q (w 0x11b44434823989a 0x1a7c4434c3f88de 0x295c3c587330236 0x57461f85c30e3a) (w 0x1a023c5cd5f189a 0x35aa443c6c1092a 0x15aa52bc5c5022e 0x22c44304c3f9552)))) (q (q (q (w 0x332e46a875c98cf 0x30b2558cab10c5d 0x33bc6768cb90656 0x170c3174cb98456) (w 0x343e28f863499db 0x172c3174d578b82 0xd541a482e49ab3 0x944126838e9ab7)) (q (w 0x35be37d83929abb 0x35c60cd83af0c65 0x35de2ca86fd0cfd 0x6a6c6c5c31359) (w 0x37826cec1490296 0xe7a6d5c4930936 0x29ea6dac82b148e 0x11e425b4db78aa6))) (q (q (w 0x30c42234dc98a6a 0x2a5654a84469863 0x377624986210b15 0x378659384890965) (w 0x2926cec1371b39 0x1ef462140a5883e 0x31340cc82b11887 0x37226f5c41f0566)) (q (w 0x150425a4dc9810e 0x1a643264df980f6 0x12d401a84ac8c9b 0x380624484ac9bff) (w 0xbd2704c6851349 0x1a144dd42f5883e 0xa1c6554e0b9372 0x383e09b85769c1b)))))) (q (q (q (q (q (w 0x18bc708caab0ad1 0x272e4e583909c27 0x12ba70acad10001 0x385e04384790a6a) (w 0x1d5a70cc55b08cd 0x39254dc62f1536 0x33d270dc34b0182 0x30bc1c84cf5886a)) (q (w 0x2bf44cf4e1d8292 0x388670a80011c3f 0xe52711c7611611 0x7a42ba8a970e02) (w 0x125c6f94e258292 0x253c2ab855508ce 0x1a1424a89f69c4f 0x389c2ba85e11be6))) (q (q (w 0x12dc25a847508fa 0x19403988eb0a82 0x107c38e8b911256 0x1a144fb4e29842e) (w 0x12d402a88871c57 0x214c6f98e270a4e 0x155c2aa847508fa 0x16cc2ba857b0de6)) (q (w 0x14643018a9a910f 0x125436080c30d7e 0x17cc2f08df309ee 0x87c45383cb1c4a) (w 0x23ac3d58c6b0a82 0xaac19e8333066e 0x2e4449589f9129a 0x27dc6fd841f0e3a)))) (q (q (q (w 0xae2712c9f50d0a 0x1a7c32a8b050502 0x37545c1873307c2 0x29bc52787eb168a) (w 0x1114415882d105e 0x38a44438dfb1c4a 0x27e44e4894d0292 0x27d438e8b911256)) (q (w 0x26d47108217083e 0x1e8c3c146559c2a 0xcdc1588ded1046 0xac620f82170666) (w 0x2e0c6f482810f15 0x29bc52788891baa 0x1114415882d1066 0x37ec0ac815d0562))) (q (q (w 0x85c2e18deb0566 0x278a158c41f0e3a 0x27244a682b10caa 0x27fc4da8e2113f2) (w 0x12d2158ce1513ea 0x1c1471542b38916 0x1d8432ac9f50e22 0xac670a80010562)) (q (w 0x1dbc0008e150ca9 0x3312000c0010562 0x20f445142b1822e 0x28e232ac6a308e6) (w 0x293c554869f08da 0x1074146839c8f17 0x97c14783a08f47 0x208e3fd87f70f06))))) (q (q (q (q (w 0x20f6073802f01c9 0x15ba443c33b088d 0x1cd251cc46f0236 0x13142fe4de987ba) (w 0x1dbc38c45fd8c02 0x39c01780b68c03 0x84462e402f81ca 0x187429286409bd7)) (q (w 0x7ec19480ca9bf7 0x132430b80cb83fa 0x385640588ce8653 0x1292710c7630e21) (w 0x4fc0d44e258a1a 0x5cc3244e278116 0x1d9c3a44e2982da 0x38b62f3857a9c57))) (q (q (w 0x3452717c6a50e91 0x1a7c39c4d158e1a 0x38ce35386629c63 0x160271ac6a70dc5) (w 0x160271bc883148a 0x38dc3174e398dca 0x38ee0be858e9c6f 0x2ec638e8bb1119d)) (q (w 0x29ce2e583e914e5 0x7e271ec0830351 0x20c4c24e3f8182 0x1c563b08714930b) (w 0x39060be8b4b0b21 0x2aa44428c910c5d 0x391603f84669c87 0x894723c173034d)))) (q (q (q (w 0x5b43244e4980ee 0x16cc71b4e4b9c4e 0x393e6488ad29c9b 0x39460d180530351) (w 0x2fec729c6e51c6d 0x395e68586609cab 0x11ce3bb883908e5 0x15e241cca510e75)) (q (w 0x9d432f4a518aaa 0x146c0734e598d52 0x192c32f4e5b8182 0x30418e80de9cbb) (w 0x34861958d2081bf 0x192272fc5530b21 0x4dc3244e618266 0x34d46a54e638296))) (q (q (w 0xa9a69ac3710e12 0xd4c6034e6580ba 0x2f14317435387e6 0x399e2a9857287e7) (w 0x7421a9c35319dd 0x11ec2b94e698356 0x39b629e86e29cd7 0x347a737c4091849)) (q (w 0x5147304e71828a 0x39ce2a68e369cc3 0x111a73ac5b70c0a 0x39de1f08dad9b5a) (w 0x15a273cc53d0c81 0x160a2cec5990b3a 0xd941c34e7b82c2 0x39fe20f839e9cfb))))))) (q (q (q (q (q (q (w 0xe1c6e7cdcf1025 0x3a0e38e880a9d03 0x3a162b9803f0ae9 0x6525eec20b17b9) (w 0x82c2e289e193c2 0x2245c94e87822e 0x3a2e10586349d13 0xe5c1c883751b95)) (q (w 0x3a0e1b28e829b97 0x3162746c2170329 0x17142b74e8f822e 0x107c5314e91822e) (w 0x32bc5c14e938c16 0x39ea657c5d107c6 0x37aa74ac45f08ba 0x2cbc1c34deb8c16))) (q (q (w 0x51c23e857a9d2f 0x2dde1088b769d33 0x8b431d4e9b87b6 0x3a7e2a1863e9d3b) (w 0x18ea750c7670009 0x174419c4ea38a7a 0xf8c5c14ea587c6 0x3aa624a86789d4f)) (q (w 0x3aae09c80830341 0x15da6e0c70b1b81 0x48c1c34ead88f6 0x3ac611381a29d5f) (w 0x9e2759c70b0b21 0x2540d24eb5860a 0x2ae63858ab89d6f 0x380275cc5f50e9d)))) (q (q (q (w 0x10143a54e019bfe 0x186c1118ea29d77 0x236e46d88729d7b 0x198a75fc64b1729) (w 0x1bbc3894ec188f6 0x163c28685908e27 0x3b0e383858e8a1b 0xe1a762c2251701)) (q (w 0x2062763c8b1101a 0x1d945834ec99016 0x20b45548e909d97 0x15d427485769d9b) (w 0x37666ec85749d9f 0x1102768c8c91705 0xcf42224ed39b6a 0x1dc63b887189dab))) (q (q (w 0x3b5e38e8e1515ad 0x163a76cc7910711 0x154c76dc58b00be 0x1a144e84edd8e0e) (w 0x3b7e0c3859493a3 0x197a770c707198d 0x88c31e4ee38d4a 0x3b9e38d880a9dcb)) (q (w 0x2c5a774c6f30e21 0x182c56b4eeb850e 0x3bbe2a98d749ddb 0x154c778c13d1649) (w 0x3bd6542844e9de7 0x12da77bc3e9070d 0x1fc0d04ef98a4e 0x3bf631089d29df7))))) (q (q (q (q (w 0x80277fc60315ad 0x8242204f01818e 0x186c4e94f0387c6 0x3bde1b28ef69e0b) (w 0x18ea723c07f1c8d 0x11dc2574f078a62 0x156c0814f098a62 0x3c2e0b8812f06ea)) (q (w 0x2cfe2c98b3f0029 0x1e7a786c5570ae9 0x22c45e479f8d4a 0x126c7848b3e9e1f) (w 0x3ab259fc07f02f6 0x187431d4f098aae 0x17b4111863a9e23 0x3c561b28e7e9e27))) (q (q (w 0x1c644ed4f1782c2 0x32d278cc9db0eda 0x207c6654cb58e3a 0x3c6e2ad8ab89997) (w 0x3b5a54eca9d0eb9 0x2734230845f0c16 0x27244cc83651e32 0x25445b4ed795a2)) (q (w 0x1bcc37a8ead1e3b 0x55c38b8143034a 0x2e9474a8587120a 0x2f7c56b89c511a2) (w 0x117476b89830c16 0x272478c89cd08be 0x1c622c3c99915a2 0x161c4ef89058ec2)))) (q (q (q (w 0x161c30089ae8b0f 0x266605580e88b0f 0x10345804e958a76 0x1b1429386e09daf) (w 0x1b8c28586dc9e33 0x3c86325865c9e3f 0x12b22c3c58713b5 0x3c8e249852708f6)) (q (w 0x1102792c2550cc5 0x187c2c74f278422 0x105c1d84f298ab2 0x3cb629984b69e57) (w 0x1972797c5590b1d 0x3ad432e4f318dfa 0x3cce37e8eb58cc2 0x3c2279ac53d096d))) (q (q (w 0x1fc0d34f098262 0x198279cc1791e6f 0x2c0279dc64b04e2 0x1c3c1d84f3d8ece) (w 0x276c57e85869e7f 0x3d0e38787169e83 0x5d47a2c0951505 0x14f404a84b69e8f)) (q (w 0x3d2e0a183929e93 0x3d3601a803f0349 0xe4a7a7c6ff0759 0x69a7a8c26f025e) (w 0x3c740d24f53812a 0x15740dd81029e3b 0x15761378bba8377 0x12227aac3dd0881)))))) (q (q (q (q (q (w 0x3d5e2568dff09d6 0xe827acc11d14b5 0x644254f5b94ca 0x3d764f68015001e) (w 0x3d7e097813f1095 0x16342c784a31c31 0x2ac0f14e198e16 0x18a45d44f618bda)) (q (w 0x107c38e8b6b1712 0x9bc1b9838e9ec7 0x2bae1a18aea9ecb 0xfec36183450db9) (w 0xd141634f678ea2 0x1c341d44f69852e 0x143c02b84a49ed7 0x12fa7b6c4ad096e))) (q (q (w 0x37327b7c4df0b32 0x1c345e64dcd8e16 0x108c2128b04979b 0x170c38e8a529ee3) (w 0x3dd602082789ee7 0x2a6a696c5291a59 0x35327bbc5c30e3a 0x1e126a6c2e507f6)) (q (w 0x30d27bcc111024a 0x4dc3c34c358b86 0x29941cf47878aae 0x3dee5228a4702c2) (w 0x1cd401387851edd 0x3df61c28737070e 0x3dfe02c8175074d 0x2c8a455c8ab070d)))) (q (q (q (w 0xfa45bd4b2382e6 0xf9c39b4b7b8e3a 0x3e0e2f28aca9f03 0x1f7c0b28d8504c9) (w 0x36163fd87f70f06 0x2d727c2c4f90921 0x68a7c3c41f0c16 0xf8c5fd4f898452)) (q (w 0x122c2c24f8b8b96 0x3e3e09f8d1e9f1b 0x224a702ce050329 0x38a449c073067a) (w 0x25020eec0e703ba 0xc416249418296 0x12646894f9184da 0x22a641b88a89a27))) (q (q (w 0x39a7c9cafd12b5 0x16027cac543047e 0x1cc0cd4ac5958a 0x3e6638083929f2f) (w 0x16027cdc71912b5 0x9d46234c05980a 0x3e7e11384529f3b 0x3e6a7d0c5531d59)) (q (w 0x1d627cdc95b0ec2 0x3e9620f8fa3974e 0x30327d3c6f90b29 0x1bd47a54fa9820a) (w 0x182c3ab4fab8e2e 0x182c5f14fad8e3a 0x24fc12482470e3a 0x2544568894d1f26))))) (q (q (q (q (w 0x91e7cd895f19d6 0x91e12386011285 0x1652124c5c314d9 0x50c5e4493f82ae) (w 0x25362ab8d2e9287 0x66a4a8c2271de9 0x91c4ad495f840e 0x256e04a819e848f)) (q (w 0x29b6245851b0959 0x15e25f1c5ef0e99 0x134c2eb4d2f8df2 0x13e43728b9a9deb) (w 0x2cbc2b44f939b8a 0x3ebe2e1877e9f37 0x1b2278dc1711e35 0x3ec636e86e30a16))) (q (q (w 0x3ece35585370dc5 0x361a7dac4071659 0x92a7dbc2390a7e 0x154c761424b88c2) (w 0x3b0e0a18f5e88c3 0x33d27afc7691f69 0x8e47b04cf58e1a 0x3dbe3468f6e9ec3)) (q (w 0x1e2a4a6c0171299 0x1c3c720478b8b9a 0x2e461088b909c83 0x25aa449c2131125) (w 0x82c52b496b8242 0x544005815494af 0x19f437886808017 0x5561ba8f5082a3)))) (q (q (q (w 0x378233ec5cd1bc5 0x23d2340c4b3007e 0x27726f1c97b0126 0x36c27a8c97b0102) (w 0x170425f4fb584ce 0x44c6bf4fb98b6a 0x17bc76b4113848e 0x2c7e00c8b1e9aff)) (q (w 0x11ca76bc2630711 0x2cbc1c64473848e 0x211e42388a29f77 0x3d6e5238a451eb5) (w 0x18fa7dec53f0c85 0x297451b4fbf8a7a 0x33127e1c1951f83 0x1b9c37587371816))) (q (q (w 0x20a650888289f8b 0x3f1e356840b0ea1 0x66c0cc80ed08e1 0x56c2c04471848e) (w 0x1f414c82c49f93 0x56c2468baa9f97 0x2eae1238a370afe 0x11cc25f85bb0ac9)) (q (w 0x15927e6c2470f0a 0x293c55485cd1836 0x1ddc3d781269837 0x4fc71e4127848e) (w 0x5c409781a29c7b 0x3f4612081a89f9f 0x3f4e0b9816d10e9 0x3d8e1b283dd1ec5)))))))) (q (q (q (q (q (q (q (w 0x5840b18165024d 0x3f5e21783a69fab 0x10fa443c213110d 0x36d620f83651b6a) (w 0xe7c1ce804d02d1 0x14c02b858c82d3 0x1c2c24c8cc89fb3 0x1c8c30787569993)) (q (w 0x3f7611681fa9fb7 0x2c127efc8490921 0x3f86123860f0c22 0x3a7f1c3671481) (w 0x15e27f2c5390a5a 0x134c3174fe78dfa 0x91c63b44d38c66 0x33561238cd498ef))) (q (q (w 0xa0a457c247115d 0x91c3bb4283848e 0x1e12380068eef 0x275a3bdc2470ef5) (w 0x91c3c249d7848e 0x1df6123877c8f0b 0x1fea3c1c2470f05 0x91c3fe47fb848e)) (q (w 0x1fde12387f68ffb 0x1eaa3c6c2470f19 0x91c6d147ab848e 0x35561238d549b47) (w 0x2c126dfc2471b7d 0x91c1db4b05848e 0x37b61238dec876f 0xb4a1a0c2470681)))) (q (q (q (w 0x91c09542d3848e 0x97e123825e8257 0x3dc2411c2471045 0x91c4554f71848e) (w 0x3df61238f7c9157 0x36127bcc2471ef1 0xa641634247848e 0x1d844f84d8580fa)) (q (w 0x4b409c89dc9fd3 0x3fb626984be9fd7 0x1f963c187e50521 0x1fe443d4fef8cd6) (w 0x3fce3c187fa9fe3 0x3fd66d4833b1609 0x3fde4fa825d12dd 0x1b7a7fcc0950591))) (q (q (w 0x35cc46a4ffb8d92 0x1bec14983ac9ae7 0x3ff63a78d4d0dde 0x3ffe18282f90dbd) (w 0x1e5603a87770f29 0x1f8613287830fc1 0x384a800c60b1ad5 0x3f0a801c6050b6a)) (q (w 0x401e08b900582c2 0x402635585330db5 0x13e4805c785097d 0xa423680ed009e) (w 0x15942bf8a370c56 0x2aa45d288890ad2 0x151c46788d111a6 0x10646f6500d8c16))))) (q (q (q (q (w 0x3562807c441088e 0x3e8c5e14d598422 0x3e8e14686bb084a 0x156c38781830b1d) (w 0x404e35286e2a023 0x9741c450158a7a 0x406627284aea02f 0x406e16380330581)) (q (w 0x308280ec6fb0e91 0x9c3f04c21849e 0x59a3f0c385070e 0xb7420841678ef6) (w 0x3b4093501f85aa 0x1824302884e824f 0x17440918c88a043 0x2d2644ca4f1656))) (q (q (w 0xf6c75750238616 0x11f40a0857aa04b 0x1bdc37f83c8a04f 0xd940b0839ea053) (w 0x40b62458150a057 0xe446e587011a05 0x12426e5c1431ca2 0x2a1a41bc84f106e)) (q (w 0x3b7a817c17300fe 0x5f41d64edf8946 0x69c07b81a8a063 0x40d61438bc2a067) (w 0x65a81bc6011441 0x39941d550398f86 0x5047e84e658752 0x40ee0a081a89fa3)))) (q (q (q (w 0x3d6a81ec2430c85 0x5842c2503f82c2 0x3f7e3c28fdea083 0x318e1d8848b18c5) (w 0x24d2821c70d0d06 0x197a822ca251d72 0x3dd432e504784aa 0x153c40550498cbe)) (q (w 0x413609c819ea097 0x413e38681751461 0x335a828c1310345 0xa47ea4cd780ba) (w 0x3e42324fd58aca 0x58417a5053807e 0x161217ac60b042e 0x328282ac60b1d26))) (q (q (w 0x197a82bc09102ea 0xb8c16f8a11159e 0x288234cc6990d2a 0x5d45414a1196fa) (w 0xf6c1ee90449507 0x1a6e34a869b0796 0x1ff2567c3191609 0x10fa822c3cd07b2)) (q (w 0x1db450350599566 0x1c1c4fd82f520b7 0x2bf44d487190e2e 0x40dc51089bf0662) (w 0x1d140ef8414a0bb 0x2a2415e81a90722 0xb8c16d8fab0286 0x1bd43798719206e)))))) (q (q (q (q (q (w 0x18447be505f8e2e 0x2764345871d15ae 0x1d84512468b86ca 0x29bc5958a4f0d16) (w 0x20ac416816302ca 0x264434d843f1b6a 0x27ec4d4841f20be 0x26fc1988ad115fa)) (q (w 0x2882345c719206e 0x3de47b7469b920a 0x1cd45c1828f0d72 0x2f0c3ac8ad5070e) (w 0x291c5378b2b149e 0xd9421f882b105a 0x3df61ee871d083e 0xcc44ec869b144a))) (q (q (w 0x27b45088a19137e 0x245457e89a90d16 0x1a6e81b8a2120ba 0xe3c1c9813b0829) (w 0x417e17182db13b3 0x33142e88fc518cd 0x41409d893507c6 0xe4410e8414926b)) (q (w 0x417c15e89350352 0xb8c16d8a250e3a 0x1d842a39037137e 0x1a6c4c886990c8e) (w 0x1c5c37a870713f6 0x245438c868b13da 0x28845088a1920ba 0x245404884b485c7)))) (q (q (q (w 0x27ec58b82f50916 0x1db436c8707140e 0x26fc19887190e2e 0x284450c8287206e) (w 0x40dc16d836112f2 0xda414142db85be 0x170c5cb428386ce 0x1a2e57e89a885bf)) (q (w 0x1b6a16dc2e305b6 0x1dec3d942e38a82 0xb6e16d8a208d33 0x1a6e20b81570761) (w 0xe723d9c2170889 0x1bd41c74935850e 0x284603084a4940f 0x1d7258bc7091351))) (q (q (w 0x107c7498a6511ce 0x2f3a633c60b02c2 0x2b5c2ba88d30b66 0x1c5c0a189a90de6) (w 0x146c51289bf15fa 0xb6c30089050dbe 0x27ec30586950d2e 0x2b5c58b4bcf95a2)) (q (w 0x18ac4418a6f0e2e 0x26fc5e789ed0b86 0x241436f851b144a 0x1a5434b82db0c02) (w 0x1a5656889fb0c16 0x25e41c282550581 0x235413f82870f22 0xb6c56b83651ec6))))) (q (q (q (q (w 0x27ec305868b07ba 0x289430089bf15a2 0x26445be8a19120a 0xa1c7b142db8d2a) (w 0x1c6416d905a8d17 0x29943398ba885b7 0x319c3058e9320aa 0x416c34ac161083e)) (q (w 0x1c1c50c89a913f6 0x1c7438b87050e12 0x289430089bf0e32 0xb6e16d8915120a) (w 0x17fa34bc5b719a9 0x24562b98577027a 0x111a4bcc13d0345 0x31b43c149919562))) (q (q (w 0x298c53288e69353 0x107c0b08ad711cf 0x27b612e8384937f 0x21ba4fdc60b2081) (w 0xe7250cc70f0312 0x1ae43ab4a2586d6 0x17a46564ab18c1a 0x2f3e3c688a0962f)) (q (w 0x155c1bc817f1929 0x331612f8194992b 0x1cca7e2c0f31aa9 0xa143be50378b9a) (w 0x57c3c250418fee 0x1e5c3fb505582b6 0x85c7aa479780ea 0x317e2e58c5e9eab)))) (q (q (q (w 0x416e210841b0ff5 0x306a82ec42f08ad 0xd42bd505f8a8e 0x32360a38c8c806b) (w 0x4132591c0771645 0x171c68750618112 0x418e0b2877c9a1f 0xe12832c1410349)) (q (w 0x1e4421f8bc3055a 0x1ed2156c835103e 0x2c120b4c169000e 0x8cc4bc47b58a3a) (w 0x419e1bc8c9292f3 0x1df2834c2191da9 0xb6c510506b824a 0x1ac0af819685b7))) (q (q (w 0x41b60e3843e9443 0x2f8a837c78320b5 0x2aea838c767081a 0x41ce308857f0a02) (w 0x175203ac21300e9 0x12923fcc7f910f6 0x12c40738511017a 0x175425e849090f7)) (q (w 0x4154104884910fa 0x1940cb819b02be 0x15fa2eac48b0966 0x183c25f48499f0a) (w 0x41d6350873490fb 0x54283bc46d0ac9 0x53a83cc2a10d86 0x36c66d78db1007a))))))) (q (q (q (q (q (q (w 0x1d5a83dd0551f71 0x35fa83ec74f0e36 0x107c3ac4d7f8ece 0x42060128472a0ff) (w 0x65c27f80251075 0x136451b859d0b06 0x16762a385690ad6 0x1a343498de91379)) (q (w 0x9741ed838ca107 0xdbe3c1836ea10b 0xe32843ca6f1b75 0x1d2844c3d904c2) (w 0xf8483a40498092 0x8a43b38af480eb 0x422e29e84aca0eb 0x2cda846c07f10a1))) (q (q (w 0x1e147dc508f8276 0x349616d8d24a123 0x22c2849c2a30cfd 0xe32348c6930d22) (w 0x12fa84ac25707b2 0x1d743ad85010e46 0x42662178452a12f 0x9126dec4231b79)) (q (w 0x426e12e836504ae 0x1d6a84ec0bd00c5 0x18ca84fc7250766 0x8d457a50a189f2) (w 0x17342dd884ea147 0x28042f7892ea14b 0x42a63528662a14f 0x1c9e3fb87271161)))) (q (q (q (w 0x15a42b584d908e5 0x42b62038454a157 0x428a857c6e70e65 0x93c1d450a38bde) (w 0xf941c650b184a2 0x58c07a50b384ae 0x42d60bc885081eb 0x358285bc6f70cb9)) (q (w 0x1acc13c4d6182c6 0x72c0e484408d67 0x72e16d82e48393 0x2a12172c2db16a9) (w 0xb6c4454a8585b6 0x2d5616d8bca9117 0xfea5e5c2db180d 0xb6c61743fb85b6))) (q (q (w 0x30b616d8c2c980f 0x2ff2547c2db151d 0xb6c4654bfd85b6 0x2ca616d8b289197) (w 0x34ca617c2db19dd 0xb6c69d4cef85b6 0x2ebe16d8bae9a67 0xa22007c2db001d)) (q (w 0xb6c17f428985b6 0x5616d801485ff 0x26a00cc2db0031 0xb6c1f6409b85b6) (w 0x292616d8a4887db 0x32e269dc2db1c39 0xb6c6ad4cb985b6 0x2fb616d8bec9ab7))))) (q (q (q (q (w 0x2cfa6d5c2db1b55 0xb6c1a94b3f85b6 0x2bae16d8aea86a7 0x353270ec2db1ecd) (w 0xb6c7f24d4d85b6 0x254616d89509ecf 0x3ff258fc2db163d 0xb6c6104fe585b6)) (q (w 0x30861b588b085b7 0x3ff67a080ed02cd 0x3dc285cc2f70d45 0x5b442850bb85ee) (w 0x30863908c20a17b 0xe9a85fc00f10ed 0x10743fd50c1830a 0x364e3c68d92a187))) (q (q (w 0x2132144cd5d0511 0x6442850c5825e 0x6400a885ca18f 0x1adc37050c9801e) (w 0x395e1378e56a197 0x42fe00c8015217d 0x9ae13586a90cc5 0x433600780190c91)) (q (w 0x2bc2867caeb08ad 0x10a457550d18802 0x26c2869c45908a6 0x434c1fa8d3315d6) (w 0x434e05380429363 0xe1286ac3dd0e75 0x5486350d78dce 0xba421f50c7801e)))) (q (q (q (w 0x1fea3f0c3850fc2 0x247286cc3cd07b2 0x8d45e450db87c6 0x435e86b8736a1bb) (w 0x437e128824d0725 0x438610e82291259 0x438e10e822511b1 0xb1a872c21d1239)) (q (w 0x19c0cc50e786ba 0x2c660bc8b18a1d3 0x43ae1a283510395 0x6dc0e550ed8586) (w 0x7a40f280a921df 0x9bc60f50f187f6 0x10d421981caa1e7 0x43de0ab886aa1eb))) (q (q (w 0x2eba7fec1251ff9 0x40243a586e30642 0x6a87cc6ab0a66 0x43ee0078019002a) (w 0x217a65dccbb1201 0x43f647c8133028a 0x26b22d1c71f0b45 0x9841c250b5a16a)) (q (w 0x5486650ff87b2 0x10a621481caa19b 0x134c82a84f9097d 0x63c08d86331ad2) (w 0x4342880c45d0c16 0x3db468650d18ed6 0xa648604d0d86b6 0x2ebc87a8b389edb)))))) (q (q (q (q (q (w 0x8bc4d851038816 0xd3454251058ed6 0x33ba7cfcf9f08b2 0x441e20283f515d6) (w 0x392a214c42d0851 0xa42725c1a31ca2 0x61443a4291862e 0x46c3c2510982fe)) (q (w 0x10d459c510b8216 0x443e1798384a21b 0x44463b3852b0c7d 0x72a5f6c77317d9) (w 0x10fa608d0f51822 0x1a9485b51139b42 0x402288bce2f222b 0x44661fd8fb30642))) (q (q (w 0x3f2c6c284331651 0xbc41324b199632 0x2f0c148875c85e3 0x17441f48cdc8523) (w 0x5d47c44cdd9a7a 0x6140bf89dc9b0b 0x24dc08b89169f13 0x446e23584b09f97)) (q (w 0x222451b91010afd 0x364a880c54717ae 0x13643fc511d85ee 0x37ac2e28e10a23f) (w 0xf8c6604e118a8e 0x27c5604cc18e3a 0x3292890c5cf08da 0x2f8a891c391175e)))) (q (q (q (w 0x3dc1d34be38ec6 0xb04162831f1ea2 0x9bc2ae82ab1f22 0x284c8798baf0526) (w 0x27722aec95d144e 0x19ea7c8c16d02e6 0x177445d51258d86 0x14b429c88baa24f)) (q (w 0x15ac6278a5a8a5b 0xd1416445398a8e 0xd1414a82c6989f 0x8a47138f90a253) (w 0x1874016512b922e 0x44ac7a2402d8e52 0x44ae30e88ba9e8b 0x41c43b3802d1f7d))) (q (q (w 0xb61118a27081a 0xca2888c61d2221 0x6347a24329837e 0x3f2c1048c649e8b) (w 0x28da896c917126e 0x24da897c60b1d26 0x44c62d985c5163a 0x4342899c161225d)) (q (w 0x43464e08a091522 0x2f5c89888d317b5 0x105c1028a371c6e 0x1da42288af10c16) (w 0x2bc6200854706b6 0x27025edc21511e9 0x2bc651390d115e2 0x2aa43e08bd70b39))))) (q (q (q (q (w 0x362a868c819103a 0x1d9c7174d8b80f2 0x342462381caa263 0xb2418e8baf1eca) (w 0x9bc04a8c47858a 0x44d60b688549ecb 0x44de09d8c07072d 0x13042838489096d)) (q (w 0x2cf462351399bc2 0x9fc1624c4784de 0x44f640c839ea277 0x6540cb80491cf5) (w 0x1260b087c117ae 0x14e281cd03910e5 0x375a89fc1170412 0x375e392836b1c2a))) (q (q (w 0xe5c1b982670395 0x45066038e158722 0x1e14024881d1ac5 0x362e1a78d8aa287) (w 0x21428a2c5c318c9 0x21da8a3c1450266 0x1a847f0514982da 0x44ee12a913aa297)) (q (w 0xe8a8a6c5ef0059 0x1248a18051103a 0x1fe43cc82091d1e 0x11b42378563097e) (w 0x1cca024c1610a8e 0x310c0cc4799918e 0x1adc8168a1a8ff3 0x3a3e0328c4c9887)))) (q (q (q (w 0x122816c1611335 0x401c89f85bd0c22 0x16cc01689370412 0x245c50483990b0e) (w 0x4534896402d883e 0x289c5048547005a 0x449a016c91702c2 0x11dc33140498bda)) (q (w 0x16942fd50078d4e 0x449e1318b308bf7 0x22ac889c4212225 0x1e441c6908904c6) (w 0x2d4c41688cf10d2 0x5cc85e513f8ad6 0x12dc28384a4a17b 0x1adc0a851438966))) (q (q (w 0x584868902aa29f 0x9c423f8662a2a3 0x1f0459d859ca2a7 0x16764068813148a) (w 0x11fc8aac6f10cc1 0x5cc89a515784e2 0x2e0c5ea8a36a26b 0x11928acc5c30c16)) (q (w 0x48c7084cd199a2 0x2f9c5979024a2b7 0xc74154515d86ca 0x5fc0c28850a2bf) (w 0xe8489d8af6a2c3 0x4744ed90d10b3a 0x16ec582459d86ca 0x2f3c351513b8b9a)))))))))) (q (q (q (q (q (q (w 0x17141058bf0979f 0x14ac45d4bf197ce 0x2e0c5388eeca2c7 0x2126424862aa2cb) (w 0x18aa8b3c4350761 0x1b8a555c5691556 0x381c22051698a66 0x45b60b08c64a2d7)) (q (w 0x78a8b7cb2b2049 0x182c43551718372 0x28da8bac16122e7 0x123480551778c06) (w 0x122c8a7500b891e 0x45be8b78818a2f3 0x41840968b1913b9 0x2c660ba821d12b6))) (q (q (w 0x178c2b287ed2235 0xac2b550618b66 0x2cac55483892156 0x6c43e287dca157) (w 0xf641e682650b6a 0x15a400181630f02 0x2aa485583870712 0x151c8ae83651656)) (q (w 0x6c606180e68007 0x310a3c0d14f1435 0x449a3e2c75d04fe 0x236c51b4c4388de) (w 0x191c146872691b7 0x22141ce90ff1092 0x2aa440f8791148a 0x1c9e1b2886910c2)))) (q (q (q (w 0x316c3ae86730521 0x2f843f18a4514de 0x2184131881f0ef6 0x151c2b58b3110d2) (w 0x44bc0b18165083e 0x1c9e39385688523 0x27043b5860b1411 0x2126036906e8fc7)) (q (w 0x15ac2b4846f20f5 0x41ec3174b318a8e 0x2aa43c888851dae 0x85c08e8b3110d2) (w 0x446e19a8adca0f7 0x449e08e82171f85 0x449c8a7c7691381 0x1942458de6a2f7))) (q (q (w 0x22140cd8c5b0c66 0x218455487c3148a 0xa4c1d84de790d2 0x43d46a686f10dfe) (w 0x11ac2d9826b0cba 0x1a946f3856b0ad2 0x379a135c95d0a8e 0x56c840517d823a)) (q (w 0x29b4319508182be 0x1f0c522888d0afe 0x151c840819b0f72 0x9aa536c46b13b6) (w 0x2fc449b811d042e 0x26ac0ab8a130a8e 0x22ea135d17b02c2 0x22ea840c5db0bd6))))) (q (q (q (q (w 0x336c31e8dfb0bb6 0xa3c2478c60a2f7 0x45fe66d8a0898c3 0x46066fd86171175) (w 0x460e8ad821d126d 0x433a861c4192185 0x3e7c20283f5150a 0x8a48bd4f9f844e)) (q (w 0x3b8a867ca09122e 0x46028bdd1310dee 0x245c11490cf22fe 0x3e6c81250cf9412) (w 0x16cc2f789370246 0x46061a182fea2ff 0x2cb24add18312b5 0x3efc30b88bb2232))) (q (q (w 0x88c2f7895d2222 0x1ff419a843ca233 0x20cc8448fe320b6 0x4743dd87c11656) (w 0x41528c1c20907b6 0x460c0ca819b00da 0x151c89084bf0ffe 0x184410483db023a)) (q (w 0x39a47ee51858c1e 0x55c43480c30fb2 0x17ac89685691176 0x8b474f85b30bb6) (w 0x151c301918511ea 0xf6c08e818d13b6 0xec2734c9370412 0x1b2487a870d0536)))) (q (q (q (w 0x407480f900916b2 0x22ec29b86ab0ea2 0x25747df91110c2e 0x7f45ac90f49fbb) (w 0x14ac3ec81d10356 0x15a445d88690c3a 0x3f742d985db0bd6 0x6ae49b895d0a8e)) (q (w 0x41548c1806d1909 0xf6c89084bf0ffe 0x3f762a3811d0412 0x33c21ed05b0879) (w 0x1f640cd908903a6 0x1e0c41a87c30f22 0x4742b4896b10d2 0x72a067c20907b6))) (q (q (w 0xec437f8377224a 0x24da4b5c70d21ea 0x14dc58f501fa2b6 0x241c88b87290a56) (w 0x29b2483d13122f6 0x45f42b4856b0b82 0x449c10b811d0a8e 0x445e2d98e1294db)) (q (w 0x447a536c60b14d9 0x3164632859709fe 0x149410988bb0a72 0x3a7c31f88f50a62) (w 0x276c39785470c06 0x282411181c302c2 0x21cc3c88a42a243 0x401451b88db0876)))))) (q (q (q (q (w 0x10ee0b08365023a 0x8248128c371eb1 0x45fc89048db86ca 0xd9408e85471412) (w 0x448646d89370876 0x2cac3fe83d91485 0x1eec7dc8419083a 0x449e3048a4d18ca)) (q (w 0x1d32898c2171d1a 0x290a8bec729080e 0x13fc5958f7107ca 0x293463287bb09b2) (w 0x81c7ac853918b2 0x22ec2cb917d126e 0x18fc47a85310a4a 0x4744ed85471d3e))) (q (q (w 0x2824117860302c2 0xd6420b8bf289b3 0x1e4447a902b1486 0x24dc4348207103e) (w 0x16cc2f78c650ad2 0x4742a3822f09b2 0x129226cc1611412 0x34cc7ab86c50d86)) (q (w 0x1b8c22886e10d4a 0x2214316851b06b6 0x24dc5f385c51552 0x158458d842f0442) (w 0x26c410285470afa 0x3192298c60b12ba 0x30fa29cc5c50416 0x65463287bb223e)))) (q (q (q (w 0x5b40b9884c9637 0x3ee439384be97e7 0x1e143be846d1086 0x151c62182910ef6) (w 0x58c0b2841f0c16 0x403484b4727a25e 0x161c2a391308ef7 0x58421d811d0732)) (q (w 0x210e1268ee28877 0x318261fc25b2135 0xc7c17f4c5982ca 0x3186561856885ff) (w 0x7f274fcb3b17cd 0x145c21b4f59950a 0x18b221bc6c70a26 0x2a12363c457040a))) (q (q (w 0x2b0c5f3500d997e 0x1fc8624ac38246 0x389c5f981a70346 0x305e10a8c16a137) (w 0x432a862c2151f2d 0x2bda865c35f0a82 0x20648688b2b04ba 0x4740b0902b223f)) (q (w 0x40e681c8a36a263 0x21a43c890b3115d 0x447c1d050b382be 0x447e08e816106ca) (w 0x45f624a86c102a1 0x72a61fcc3f0711 0xa844b5518399ee 0x230b)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(1,4649841502959057529392961616838444913766072326),(2,140752589668572),(3,1805979735667294212),(5,954862087519273109),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(22,2765538794309295230176048188941690750110195752),(23,515044718053547161499015979150),(26,990909025943101573),(36,1117016417478754461),(37,1117010918779699332),(44,113260906021007),(58,14020088513049668362285),(77,1139516821214609553),(82,1860038327513047062),(86,127008492937429),(93,1130528863346401448),(101,67102983767830900373586054),(103,9683574660187793367249644087812301420015674073094),(108,136354877710377),(111,6457112614906776092808),(119,1270046982634954773),(121,12544200348019135275027),(122,1062178850868946647605405974547),(137,14942159953224739758086),(147,163423802254450953630540414980),(149,207993875794555023565875363844),(168,130857387475110),(170,1031423831812808851),(179,19949268380100378662846468),(180,51509329287318229683920247373133037572),(213,12857055425155464893484705812623078684288901273978814547099668),(216,7674777876553801015432),(221,8080475631340185878675),(228,11806335077677747380245),(229,102266259734690),(238,62870636581021727692275848),(290,3456759802112509794809503356636015011421011972),(291,28317776298909169624835092882556359134184931999748),(292,12544348973408069525524),(293,216060880781411),(300,210022760923230),(303,14647012062339038109700),(306,10773348923201055662084),(309,2865990164976004907585101702039156853001592857),(316,810742502202318980),(317,1026915284316102788),(318,1026919682631049348),(321,2150190453584401461496005454520324),(324,633901773084789921749530902688),(328,1126319677704355523350017616774119525661868052),(338,819750800968704134),(339,1035923583082487942),(340,1035927981531652230),(342,1072075721353374567144484126761),(344,12544348966810663755801),(345,13959757895),(346,7674638251220450508936),(361,307041168527758110209454997532),(365,1040433780048076967),(367,4612122914324849532953),(369,140753462198417),(370,9445746390018014355616),(376,10773348932546904498180),(378,3579060199205053530137),(383,77380587498734498214191266),(397,124825649438156246720233486),(404,68010157747885589478375558),(412,4612100385331395133472),(416,32038895664264827462058000),(425,1153027618351849617),(439,163425616602537183589726994436),(446,837769598330101906),(448,37782695435645196773670965),(449,1866130252360779871084523250941964),(467,104465886920854),(471,2892057),(475,262462330902642123870004674578),(477,155039394127890),(478,126035017979635242799349786),(502,633901773749043862782241898658),(503,10330559509787811454981),(505,4501442454832206561312),(509,1139514621251829917),(532,869299743725289634),(539,72241841050086835198623894),(541,262472607989742583567708758041),(542,1000352269719158943043243311136),(560,1121518367436087446),(561,887298196832829572),(562,896305396087570564),(563,950348591616016516),(564,124804368744580),(568,693271812246240726328182636550),(569,30225949706249592599789572),(580,1026937276964839556),(584,1468229558850871302),(591,127008023109777),(594,1035945575865442438),(607,15053020595190753755202),(609,923326993851793540),(611,932334193106534532),(613,986377388634980484),(614,119860593524899),(617,1585320401457225760),(620,23386847579154239854045323766109179500238362550297),(646,1108003719927685270),(662,1117016417277452433),(664,42540427928823628714153599438066196533),(668,29319587441458402151284756),(680,15052948535398095282194),(686,9150409318808891129956),(687,981902380739747986),(691,12544200349122673803284),(707,1491011),(710,122060220711062),(713,123709488226454),(717,12986944727088527310875),(718,337588190685652091714793988442330560143382),(720,968378385771675798),(721,126035128804232467466305562),(746,209538779505600599381653059362383824067785231805087748),(765,8265145769249046364316),(766,1135030266232471708),(768,2040001),(787,959372835784401053),(792,2629943),(804,756685010740740136),(806,15436906723),(809,1117024114731335884),(810,4021840609817492029444),(830,14021056788617746849869),(832,1026937276561793160),(837,37782732329121247551463465),(840,227056332455986),(842,36876037964422370969444377),(843,2535576054278599099717986134999084),(844,25994340200031293565616132),(845,9076622340864583655447),(849,1639370194458083372),(857,76473302878739515617616004),(858,1135037413527748780),(863,1648378493358686254),(867,7140042064123183455770915153608784),(868,131407076245678),(886,1927607717301207090),(905,17181925625),(906,16980582646),(915,1182076985717013314641638093337423558260097044),(937,127008023117960),(952,16711950529),(955,1751936540138848260),(956,8191210140627708854419),(957,37269473828923741569502806886022554894785839644734),(958,1787965337157812228),(959,4612100396326377136148),(960,1117001570380013670),(961,1823994134176776196),(962,1842008532686258180),(963,959366236768223379),(964,15385147558008749203476),(965,1878069770868924493),(966,1751958533056086060),(967,11400650838089163833364),(968,3547445),(969,1860016886029533206),(970,19948751844240868136501252),(971,2150079032935904588249800676261892),(972,1927609368179474524),(975,1153060608197230779),(976,3350799),(977,11437445232199360462895),(978,3481873),(979,1139548711078707404),(980,4612122919274463871008),(981,1769972931565568044),(982,1139542110049312935),(984,1585320401255530525),(985,11806353092076257017881),(986,17614238560735380151424580822902341649),(987,3350807),(990,3449113),(992,3514649),(993,3547417),(994,115461565817676489925574695),(995,3219739),(998,3318043),(999,3350811),(1001,3416349),(1003,3514653),(1004,3547421),(1005,3318049),(1007,3252517),(1008,3568538476257635046128936893837132156448686086),(1009,9482766000938252165184),(1010,252559716987521837668862312452),(1011,2810153),(1013,3449129),(1014,16644784337),(1016,3547433),(1017,14352044320389790793794),(1018,14499618272979467206722),(1019,1783483730447679532),(1020,19647332181193240051105800),(1021,1819512527466643500),(1022,1842030525603495980),(1023,14942340130748496445506),(1027,11252991316006586122306),(1028,124826092304153396034289690),(1029,1878068121400131634),(1031,1873533183275270176),(1032,3579082729299831734292),(1034,77380587534779238151790760),(1035,8117414157133615890579),(1037,3449143),(1039,3547447),(1040,3187015),(1041,3456759802610970293228846808983953707041439748),(1042,1026918033095172228),(1044,1026940575633997924),(1050,3547457),(1051,262474119257666047147430658054),(1052,37782916796576829731733536),(1053,262473514794756239832709087236),(1054,7674638256168252850309),(1055,103366375415956),(1056,3252585),(1057,139103590695075),(1058,3318087),(1059,2990417),(1060,17613609744135223638407868587557593094),(1061,954843394345042004),(1062,864771401797632064),(1063,14610298737421724516418),(1064,1134987379439861884),(1065,963850593599782998),(1066,819735405523927094),(1069,1783469987894755344),(1070,1035908187637710950),(1071,684627416702812184),(1073,1878051627853299732),(1074,9076816018191838306482),(1075,1531274456545517588),(1077,3468402264857574031380),(1079,1108007568553975958),(1080,12950091770787864870978),(1082,1008886589873487968),(1083,810728206269186100),(1085,569517103277352646072343863432),(1086,123314344738325600836091970),(1087,7674552683927042113669),(1088,657604719426961424),(1091,11806208974138261053457),(1092,3514721),(1093,1040435979809554582),(1095,127008693756039),(1096,3416421),(1097,2398355975300804935697),(1098,3383655),(1101,9335065928322052685958),(1108,3006791),(1109,51177427936563469212387987540404125700),(1110,1837529677708247086),(1111,51177427936563469212387987541813526534),(1112,1860053722890649650),(1113,125908377272456),(1114,125909182619784),(1115,8412530547011919970441),(1116,3137877),(1117,136354073264332),(1118,125909181988997),(1120,130855843242033),(1121,1116993323170717828),(1125,1153027620096721056),(1126,1040455772025577641),(1133,26297272815874931079487513),(1139,14130629346659406372886),(1154,2072825),(1155,5192923325414011229617768054988956),(1162,623989487689469876103349305497),(1165,1031423831812767891),(1170,88515182559248),(1171,7859069664260307075112),(1178,11437445230550093021225),(1183,9076798001593970114583),(1184,959366238378991749),(1185,959366237774938265),(1188,824258248953725061),(1190,117110136438931),(1192,7121289985950399873177),(1195,810733703222796349),(1196,1153045214564942031),(1197,41209495975410401392554721483684323381),(1199,10330307299411780313096),(1205,8523220015354763034774),(1212,959372834039341206),(1218,55314555042511816999641128),(1224,29319919527907518755242016),(1228,62871706577752443885592712),(1229,3468379745758382317590),(1236,8215069155850231684807248299835396),(1240,77380587377132908953485472),(1247,4612109404625479065625),(1251,532369531816794499237045960839),(1253,103366241173637),(1255,1026924081684324520),(1256,125351238328361),(1257,14899929223),(1259,262468981064678267941168398340),(1260,623979815102177205570130706585),(1262,136349240836228),(1264,27808430103891370167156756),(1270,11363649245956354228265),(1277,12618009843414642122777),(1283,135802303979684),(1288,1035945575865442471),(1292,122060220833975),(1296,10330568516986596392967),(1298,1396149973305188390),(1300,12618036870511105556559),(1301,626473226892776360596723966005),(1302,309514329740841444447195701270),(1303,99517413433477),(1304,1107989974220185750),(1305,846776247090651269),(1306,210015110283326),(1307,1540282755446382614),(1308,12544240884268098854917),(1309,210013029818430),(1310,28412966809682178847457288),(1311,108313439240333),(1312,11363577188362316300313),(1313,11363577188362450542617),(1314,3383639),(1315,3383607),(1316,77380587633839737786450082),(1317,18740379584583234373206036),(1318,25691961310803128658108438),(1319,3416445),(1320,990912328840544404),(1321,37783433354953239219109920),(1322,37783433323428041827393568),(1323,3579091735398031007769),(1324,130857387319462),(1325,10330568524683647590420),(1326,2810137),(1327,1265563178176757782),(1328,1589822349669490710),(1329,1544786353395785750),(1330,1540282755446104086),(1331,138003474981012),(1332,1396149973036736534),(1333,864796143829500051),(1334,614048486210099192280174207001),(1335,3383679),(1336,3137917),(1337,4612122919272450531357),(1338,6936791011218812985484),(1339,954847243776589908),(1340,117112082432133),(1341,117112082702469),(1342,11363464594523139842073),(1343,194071185047614),(1344,1067469668241670228),(1345,123707340300424),(1346,106115691282594),(1347,106113140965512),(1348,990909030104211609),(1349,16980582625),(1350,1153045214095081632),(1351,869298643609600157),(1352,136350247157824),(1353,2531613),(1354,1715907196182986784),(1355,125355601207437),(1356,29319919505397767626555414),(1357,4501501003276764282912),(1358,4058720597062372016160),(1359,4501428928088392564768),(1360,3449141),(1361,689133215487361088),(1362,2548021),(1363,227057339318366),(1364,3416405),(1365,29319919527918515348176916),(1366,139103590695125),(1367,29319919527919614859722784),(1368,1720442134777831503),(1369,2629941),(1370,11400380605617169367072),(1371,1878030185027371028),(1372,127008023134358),(1373,210015110414430),(1374,1927609368179343420),(1375,3449173),(1376,1866192158128120523177374324523020),(1377,29319587441471597968654365),(1378,14094852763866106617878),(1379,188574432346206),(1380,29319587432472643843104788),(1381,120960574963917),(1382,210015110414398),(1383,2251609936497372893390938420232236),(1384,2040023),(1385,4612122919274463854624),(1386,1720442134173589559),(1387,1720443783441031223),(1388,3137857),(1389,15101116552),(1390,4058707070319363227680),(1391,4501500985682430394400),(1392,689133215487098908),(1393,7010469897823791005838),(1394,1445688469291827220),(1395,689132662241525788),(1396,135802303979668),(1397,869296994543542434),(1398,120960574922900),(1399,1441187618577842208),(1400,614072969614444169422204043286),(1401,8191061518541202309262),(1402,140752589652128),(1403,11363577185613537116185),(1404,210014103650355),(1405,6198795141428650868776),(1406,2039991),(1407,1116976830227316788),(1408,1153060608197492924),(1409,1153060608666992819),(1410,262470492037476332793191841836),(1411,17181909207),(1412,17181909175),(1413,103366241001619),(1414,117110606307475),(1415,968383332164452484),(1416,1107986125593690175),(1417,240186059803931909357631078412),(1418,120960709206164),(1419,8302003224201131196573),(1420,1116993324244508825),(1421,11327819759493404175905871173449046082901741060116),(1422,9445872513898734067869),(1423,981897982156251301),(1424,1585320400987488288),(1425,707149264069992583),(1426,1139527817807241364),(1427,13758939272),(1428,105015844151461),(1429,3416373),(1430,1153060606586618013),(1431,2793781),(1432,462801633332184017079218392570527962292244),(1433,135254360342663),(1434,117111746961555),(1435,1139511323186667668),(1436,855784546259771542),(1437,3514709),(1438,11342733448),(1439,1031448024155627655),(1440,8301741982433502462088),(1441,123709488152726),(1442,210013231210558),(1443,1153060608801546448),(1444,139104194699489),(1445,116010759012502),(1446,210013029646387),(1447,7010483406423381401742),(1448,9445872500154973159629),(1449,15384967400829514850324),(1450,9076622342513583374484),(1451,9224371956933029240979),(1452,1153060606787821737),(1453,1153060609405452476),(1454,14094852755069543628822),(1455,1860038328989499414),(1456,84122774044758),(1457,703187724824897537175839735820),(1458,968374537145335958),(1459,118208439959606),(1460,106114214838408),(1461,2398346975799809458208),(1462,3121461),(1463,4612122896731656658969),(1464,4612122897831369613337),(1465,1391681012522254396),(1466,37783433282875301464145940),(1467,11806353092076122857501),(1468,2398346975800010735636),(1469,1711436584387518493),(1470,2040039),(1471,117111746961556),(1472,720660063086346385),(1473,208915598639164),(1474,87971199107217),(1475,4612235516961863745596),(1476,37782326356633689086378022),(1477,1396151622304153638),(1478,2398324455052759318560),(1479,2398346975800010784800),(1480,4612235510912603635741),(1481,720662262310830213),(1482,125909249728676),(1483,4612100396326712680473),(1484,1445724208050700348),(1485,1540284404713799750),(1486,140744938332241),(1487,1387154318989631508),(1488,274854729019115366590001463342),(1489,2251609940124593083105291987853375),(1490,3449175),(1491,3137847),(1492,4501428926438655279142),(1493,31240779577655527425639675988981227375052806209540),(1494,1711498158918287452),(1495,1139514621721690274),(1496,210564866080828),(1497,1589839396126556220),(1498,37783433305410893599178784),(1499,1387141674270367780),(1500,1153027619627049120),(1501,100617461989524),(1502,792726454156796037),(1503,139102919516317),(1504,1139536614974398660),(1505,1396149973036736550),(1506,194071990353982),(1507,9482657902458339401864),(1508,92919471218836),(1509,1153027619291414685),(1510,9224412492627606724791),(1511,32947139744644019507281964),(1512,1724931989905834064),(1513,102767402561894836414881874),(1514,3121495),(1515,3514711),(1516,1400667318371532822),(1517,1116971878934913049),(1518,3579051193653321211912),(1519,4612122915425703477313),(1520,1396151622304178214),(1521,9335178538108174434461),(1522,12544200348022960726045),(1523,12544222866021097578525),(1524,17181909223),(1525,1387199398496583700),(1526,8301904128513567621277),(1527,29319919527907518889558048),(1528,29319919496391666742566937),(1529,864775251229179968),(1530,37783433354935644885319712),(1531,19647332235247982129479712),(1532,19647332235247982129446932),(1533,37783433305411993916112928),(1534,9445868003702574022860),(1535,1544788004811014176),(1536,1445724208050831420),(1537,37783433354935644281241632),(1538,28412966863738020437475350),(1539,851279847053607069),(1540,810733700538114069),(1541,3121493),(1542,567044848352607465658708041748),(1543,114860497212360430753120276),(1544,549700692219197857197966205078),(1545,14020088513049668583493),(1546,14942340134597927993410),(1547,10330613552982870114321),(1548,130855843790957),(1549,15385147574503101579341),(1550,1531305793096949828),(1551,103366375415972),(1552,15237573608719084118071),(1553,14610298741271156064322),(1554,1031427681043259565),(1555,869298093987987519),(1556,475423382946137693177195593753),(1557,37783433354950489835978772),(1558,869298644079460514),(1559,1153027620096721041),(1560,37782916774043986845630496),(1561,1711436584052219964),(1562,15385147560759206117436),(1563,2531609),(1564,99517749108884),(1565,11363577184513824161817),(1566,71333560125763489279221905),(1567,3457034751261902909926668778704163414525231110),(1568,1860038327513047078),(1569,30528513261087326856183813),(1570,29319845686869884097691656),(1571,1139536611954204808),(1572,1531332180906229780),(1573,864776896871931929),(1574,18740379517029239962648584),(1575,96218610172040),(1576,1265558230038773780),(1577,869298094457880736),(1578,2810165),(1579,1540340480477945938),(1580,3800421137435417001991),(1581,1540284404713824326),(1582,12986944728738130296861),(1583,12987070831177568067609),(1584,27808430166953311500271636),(1585,6937193211099269804917620864696407),(1586,27808430166941764950343700),(1587,4058720593213074628633),(1588,176480005619772),(1589,4612100385331260874784),(1590,10330424401798990340103),(1591,2629913),(1592,1445673074249875476),(1593,3579082729299630407712),(1594,1139547059999326365),(1595,945823066162697938683457708076),(1596,16020111946448387969286152),(1597,1396146124611698710),(1598,117112081981461),(1599,1031448573777313925),(1600,1540278906014556182),(1601,1585320401323089952),(1602,10330415389651463372805),(1603,62870636653085369849487502),(1604,15385147554160458506269),(1605,7674624745369370738828),(1606,1031445275242373253),(1607,11806208974137992675337),(1608,963862685744357416),(1609,7748434238013413949587),(1610,117110270566547),(1611,15790975927630359339028),(1612,1445708812874547232),(1613,29319845686888028522807328),(1614,11806208974137992675345),(1615,8117553784115428565140),(1616,84122707042440),(1617,86321931665556),(1618,76169411045732989051043988),(1619,9150584977888808198276),(1620,1400652473018236948),(1621,19647332212727234408218646),(1622,1013430876867526816),(1623,4612068869480255070237),(1624,11806479192864883712025),(1625,92919269892244),(1626,68725181423645),(1627,37783433282889047305846804),(1628,1153027619626958993),(1629,6715317487940734992405),(1630,12544348967910376710169),(1631,1153060604975915181),(1632,4612068869480053448724),(1633,7674638264415596716168),(1634,983009018435182895615164186628),(1635,16712122593),(1636,127008694296791),(1637,170981440864318),(1638,1117010917370028164),(1639,64079746868077093224218708),(1640,74356280534697629862477956),(1641,9150431837907345137798),(1642,33551491928950896100589612),(1643,91819959591047),(1644,1153045214430601376),(1645,1153060607928934560),(1646,37783433354946641343717405),(1647,1153045214095073440),(1648,9445746390018416705693),(1649,87971467567237),(1650,9076870067985174544455),(1651,87971199107205),(1652,117111142907997),(1653,2040033),(1654,12987070831177568526368),(1655,9445746381770133438626),(1656,1107989974220161047),(1657,138001327235220),(1658,127005875388591),(1659,9224227824150620029085),(1660,103366240837765),(1661,8117414171977224265876),(1662,1153060609606852796),(1663,841874186793285181288087199826),(1664,77380587377131808972079252),(1665,959382182505652377),(1666,636364051456599911014700556424),(1667,1535796200598241372),(1668,124807187701924),(1669,124806717800596),(1670,633894821650741259777816928425),(1671,12987070831176427241489),(1672,1013430327111630998),(1673,127008962699430),(1674,1040432131183132807),(1675,8191210148874247389329),(1676,936845490254913671),(1677,14020088513048594579485),(1678,9298023808193663434908),(1679,1031423832416747653),(1680,1108016912255041711),(1681,1107986125795221654),(1682,76473819180408546650243222),(1683,1040435979809603759),(1684,1040435979809628310),(1685,8301827554674377588872),(1686,1071978770998018193),(1687,1130524467044843668),(1688,6494006103054195196039),(1689,1139516821281816738),(1690,1121500773102297223),(1691,15369781453),(1692,1153045214430232671),(1693,7859128224801036189853),(1694,12544348966810663952413),(1695,1108016365720871110),(1696,959382179284066437),(1697,100616052613268),(1698,10330320812410021150725),(1699,114362363740231),(1700,9297978754048064987190),(1701,1121500773102297238),(1702,76473265944715673285705885),(1703,968371786755506323),(1704,118209647976595),(1705,1116998822943662096),(1706,25994340335139282386731012),(1707,12986944723789791100945),(1708,12987070831177568362525),(1709,106115355779234),(1710,12617949347),(1711,436899197338763296),(1712,1396163717401862163),(1713,1396149973036507155),(1714,1117010918041362486),(1715,990909030104211613),(1716,1585320401255964704),(1717,29319919527918514005606420),(1718,1153060607593251003),(1719,138000857333908),(1720,29319919473846178935898120),(1721,1724914395572043808),(1722,139102516822221),(1723,74357461301979076122427542),(1724,136354408882380),(1725,9150693064279865262230),(1726,1139547059596730551),(1727,1139536614907093149),(1728,981897982156210240),(1729,1720545485649223727),(1730,123707340300436),(1731,7674638256169058181253),(1732,7637744768020833730696),(1733,6383334645811997974663),(1734,9297978721614351212598),(1735,12987070831176964505632),(1736,208924121587772),(1737,262462633392378466706752110620),(1738,208915598762076),(1739,118211393142934),(1740,1711436584052072507),(1741,1711436584052023325),(1742,959366236432547868),(1743,136353871487108),(1744,210014908588079),(1745,6896281739058667973788143892611076),(1746,210013029539887),(1747,1108003719927611575),(1748,32039854998555396720312336),(1749,8043748802220791185540),(1750,940931148534558564588571697184),(1751,1139516820879220884),(1752,626461740068109465145184551058),(1753,184724061036560),(1754,2398346975800010866710),(1755,118211795656837),(1756,77380587498732848476881044),(1757,25636462686),(1758,210013029621815),(1759,63472786966907651102848931733105393708),(1760,130857387704535),(1761,108864805675144),(1762,14094897806459651350560),(1763,1441220604597854240),(1764,13758505093),(1765,959370086870941849),(1766,127008023158934),(1767,1391629878721429524),(1768,210019539697758),(1769,9076766462650871070886),(1770,1720442134375030846),(1771,4058725094063721635895),(1772,76170591758968490734878868),(1773,4624914339080907636745215457599633),(1774,135254360342735),(1775,932341890627543180),(1776,1026937276561686660),(1777,136348636086288),(1778,269902968788186869195566759980),(1779,844304426712134747995058151444),(1780,14020088513050138124341),(1781,12986944724889839869981),(1782,14905446628855839596585),(1783,118211594346631),(1784,1108012517094252719),(1785,981902380337037398),(1786,1153027620096893104),(1787,9150521906049991196817),(1788,13288743047),(1789,140752589545632),(1790,208919893876828),(1791,13960265861),(1792,1026937277233332422),(1793,36875705778900111823470621),(1794,19647332235236435579551764),(1795,1445673074249859080),(1796,1035927976631779369),(1797,1035953271506206761),(1798,255035295425001063863829135382),(1799,959382182505652371),(1800,3579060210200840740884),(1801,29319919527918515347783700),(1802,6936791018916199809172),(1803,112713230590085),(1804,8523395679379461947524),(1805,936844940499099788),(1806,633901773380108981306104496285),(1807,136903559659574),(1808,139104933036257),(1809,16980582583),(1810,1035950524204638342),(1811,99516540985477),(1812,756688860172288040),(1813,1139548160517742812),(1814,1139534415078654100),(1815,1153060609606852828),(1816,114852565098902885036040252),(1817,125907840303268),(1818,1153047412648550576),(1819,29319919527919614859411478),(1820,1540298698834763798),(1821,9076798001593969991833),(1822,815239503753126021),(1823,7010550965915685666961),(1824,968382783818088601),(1825,103068822085268754718326816),(1826,7785255666367503343748),(1827,10738671751),(1828,10268844167),(1829,6678478047391455019048),(1830,66796730625444760787353622),(1831,529889116310689490254967406624),(1832,87971199090823),(1833,37178048044889095121666070),(1834,309514329740872988338164072470),(1835,1031432078955454612),(1836,125909249466541),(1837,6494042131851214127185),(1838,129757876101284),(1839,1108003720128938134),(1840,6678478045741919027240),(1841,7859128219301800099880),(1842,74357424264358147099312296),(1843,120960709206212),(1844,23386847579159556502357140093286353735452356681753),(1845,125908847075538),(1846,140753327890608),(1847,1031424932129906845),(1848,1031423832416821381),(1849,29319919527921814218211350),(1850,4612122917624860639254),(1851,114859759342597481028755488),(1852,140752589668512),(1853,12617964804669589348377),(1854,1387141674270367764),(1855,1396151622304153622),(1856,18135842874288826065534996),(1857,15385147561308760498229),(1858,120960574963845),(1859,3579051193653321211926),(1860,761196308493181061),(1861,12986944727638283100185),(1862,10330613566177009647636),(1863,41407996965785061592080406),(1864,12544222866020157857817),(1865,12654903331561725681686),(1866,7563957791726800871560),(1867,1535760461839351828),(1868,120960574529669),(1869,11806353092075787296797),(1870,1013431976714698897),(1871,15827743311141397766173),(1872,139103322226908),(1873,123709958095008),(1874,4612068860134003310621),(1875,1711436584052072477),(1876,1108016365720846543),(1877,5903665252851260727429),(1878,125908377288852),(1879,11363577188362316300317),(1880,106113140965524),(1881,1040449725517054102),(1882,8449626707038980866180),(1883,92919001432212),(1884,9335178530960543547549),(1885,9445872513899807908013),(1886,123709823836317),(1887,127008962683044),(1888,129757741752484),(1889,815235655193903188),(1890,84122707067025),(1891,36875853429412795251048468),(1892,1400686560898859058),(1893,139104932782273),(1894,11843246591219194896409),(1895,117112082899092),(1896,237502900961340),(1897,19647332235249081641074710),(1898,11806208975237504303121),(1899,11363649242107861958661),(1900,1950087779065298964),(1901,1108007568553951367),(1902,1121518367436087431),(1903,9076838537839242788999),(1904,16711950551),(1905,139103590695076),(1906,1153045214564941981),(1907,1878139039900123186),(1908,17181909203),(1909,31133418915278655752429609),(1910,14093875475599671697463),(1911,139102651064525),(1912,1139527817807241369),(1913,1139528917520195737),(1914,105181121517887267174752284),(1915,11363757329598631878676),(1916,13893140616),(1917,720660063086346375),(1918,14430101639),(1919,1720497661591167031),(1920,8191286718314249896071),(1921,11806479192865823236121),(1922,15101255815),(1923,1013431976714674336),(1924,125908376821907),(1925,968373436022988947),(1926,120960574455955),(1927,125909182128261),(1928,1013430876397756576),(1929,1013431975909367965),(1930,1396151622304178198),(1931,11437373174605322559513),(1932,140751381332143),(1933,127008022667411),(1934,8412530547010913353876),(1935,140753327743152),(1936,129757876101316),(1937,125908511531215),(1938,129757741613093),(1939,11806353092076257116189),(1940,135254628819094),(1941,9076622340864584368191),(1942,13758922888),(1943,1108007568822427798),(1944,129757741736132),(1945,8449559153044570308740),(1946,15101100168),(1947,87971199107207),(1948,100616052613255),(1949,1040457421158686853),(1950,1139536614907412668),(1951,7932955736241568268438),(1952,67),(1953,16711868599),(1954,1117016414794096793),(1955,123707340431513),(1956,123708212846745),(1957,959366238378950809),(1958,108312164221061),(1959,1108010315185176726),(1960,1116972981131706408),(1961,92919471218838),(1962,96718677692073663508422681),(1963,1067478470241157318),(1964,67102504206532578171371670),(1965,15237433991081509568534),(1966,981901280825409620),(1967,139101979811997),(1968,8301958157414907936913),(1969,4612122903329062166566),(1970,9335083925128846000281),(1971,1013429776952729733),(1972,127005338443912),(1973,1040435979809603750),(1974,104465886945415),(1975,15053034108739421585474),(1976,262470492037476332793527459884),(1977,4612172460519766794272),(1978,887308094182588581),(1979,4612181467719021535264),(1980,15089819494550180372486),(1981,15237433991081979469849),(1982,309516142797443911269879291952),(1983,7600914342913118437519),(1984,14020088513049064284205),(1985,123709354033357),(1986,1468229559052197894),(1987,115465033783040500491018262),(1988,136351724003460),(1989,37783433305411992103944221),(1990,1540340480276619286),(1991,1031423832416788613),(1992,136349710737540),(1993,945892588104166460805685567520),(1994,8301827550826086908040),(1995,10330361346455935025169),(1996,116010624778388),(1997,1391662868097286164),(1998,1139536614974202029),(1999,9445872482559229968537),(2000,125908511531156),(2001,549495783079452719),(2002,1400686561704026167),(2003,9261373532570748764310),(2004,567044848352715553701045698645),(2005,1121513417351659673),(2006,1720443784515035223),(2007,4612122914324513988628),(2008,1153051262415405230),(2009,1153060607928934576),(2010,9334921796642577686697),(2011,1013406683718885509),(2012,123314344747336099095494722),(2013,1535760461839237140),(2014,1153045214430232721),(2015,1153045214564941984),(2016,1265563178176782358),(2017,28412966877236173258014740),(2018,56494056015493839418056447216622551044),(2019,1153060607593193645),(2020,12617996332616565071891),(2021,1116978479696093205),(2022,3791296842547965798877896812522907600360095748),(2023,968373436425642131),(2024,8301994206003068993669),(2025,1008890439305035872),(2026,462799306899207946952516221462738133770261),(2027,106115154362518),(2028,122060220211335),(2029,210014103625815),(2030,9683574657465866799758022283645675760782804181009),(2031,30830486412040401280090116),(2032,262472003526792244406432153644),(2033,11363577188362718978073),(2034,42041622560114869826175201392704331926),(2035,1022438075987951764),(2036,1157562007659970644),(2037,1116979029519540358),(2038,8276094660117651752209828521984032),(2039,274842637694658682617046548484),(2040,12876304794493026664514),(2041,262463237744553761983627837444),(2042,17614096561584327188230061121174118446),(2043,8412679160296561352741),(2044,96768365985945),(2045,8707899145068238733486),(2046,25691666153874806527926278),(2047,130855843766437),(2048,29319845718424221030547476),(2049,29319808824936074953621524),(2050,28412966877248818111520788),(2051,15369609380),(2052,140754468847821),(2053,2150190460839210870385628521054212),(2054,77380587377137307805425826),(2055,1000352269719158943043713048608),(2056,122060220588179),(2057,1153060608197394608),(2058,1153060608197533872),(2059,11363649242107862130708),(2060,995408230879887496),(2061,96768366002309),(2062,1153060608667254963),(2063,74959156637155004527419445),(2064,119687567288493311217205314),(2065,1067465272343003277),(2066,11363577191111095369757),(2067,120960574496901),(2068,1022421581635739802),(2069,11437373172956055117849),(2070,3468379745758382317593),(2071,12953264263),(2072,9076766458802244731033),(2073,87971199082632),(2074,11437445230550093045801),(2075,14020088513050138288205),(2076,28412966877232324765974536),(2077,959354691828908165),(2078,9445746396615688069265),(2079,15237433991081509568537),(2080,17613609726801645310645872814238875652),(2081,56829324605287432133439569433671221335),(2082,15089914069593136472110),(2083,129757741858853),(2084,8707894651362471149736),(2085,15385134050510213890067),(2086,5903665252851260653701),(2087,1040435979809628313),(2088,959354691829022867),(2089,7342691439533838475398),(2090,15089828501747556081668),(2091,12282175633),(2092,1391648023146627120),(2093,1819512527936544812),(2094,1153027619761291424),(2095,15385147574503235821645),(2096,6896645737863001515347799857340498),(2097,119989097627488584571437060),(2098,959350843336884357),(2099,7748456756011550802067),(2100,11806353092076256960529),(2101,119989023840511190087385094),(2102,96716463925149483609071637),(2103,262463238002884740209226858500),(2104,1139548159779184797),(2105,14094852772111974023247),(2106,139103322210457),(2107,12544240884268099321933),(2108,127006882062511),(2109,9683574666994936188622765056676698160219438653463),(2110,115461750888668854173417566),(2111,1720442135247331383),(2112,1139547060267884750),(2113,1711473419906539573),(2114,93091014645392451370721300),(2115,27716837470),(2116,11363649248705133256724),(2117,15101116612),(2118,9297848144166145523836),(2119,1139511323186667673),(2120,2150175606465360032561454028734468),(2121,9076838540037124972679),(2122,11363487112520941248532),(2123,1010274528383776625181474701374),(2124,1153027620096893088),(2125,864790644996120640),(2126,7305658333200229924999),(2127,210013029638203),(2128,12986944728737727963168),(2129,1153060607928541337),(2130,119688268305299409180672066),(2131,9335079443514820132892),(2132,139103590449316),(2133,69288037731723697135179020372218626054),(2134,77380587377136757713928349),(2135,1711436585126035507),(2136,135252682399907),(2137,3802421350529738965303974243037624140682158100),(2138,76167972019532010070442038),(2139,138004548853956),(2140,1639370194458083389),(2141,2211045117290069552543043917684791),(2142,1134991228871409788),(2143,981897982156111924),(2144,104465886920839),(2145,14905446628856175190060),(2146,10330613552982870097937),(2147,1135026966690889852),(2148,1035947774888738918),(2149,140750441554031),(2150,981897982156013608),(2151,1153060609471545368),(2152,6308091860250353609142682482032660),(2153,59243416400319521383055493),(2154,14020088505352482988085),(2155,114859316620739711664037924),(2156,14905446628856040955950),(2157,6198808639032118452264),(2158,1013402835428253844),(2159,12148039828),(2160,88520954478620),(2161,88520953921552),(2162,756693258352263196),(2163,92919873806472),(2164,10330320810210796642311),(2165,102266461036706),(2166,6862949995027451101320),(2167,783720904035377307),(2168,626464157218677832465591206033),(2169,1031427681043259561),(2170,105015642783906),(2171,5571340099208631459860),(2172,9445872513897727434914),(2173,981897982155915292),(2174,6678405983748827086872),(2175,11363649248705133297709),(2176,1062184593820167800035664404501),(2177,76471531784143406464516246),(2178,9335065917328345866402),(2179,77380587521253595929714850),(2180,1008906931979452512),(2181,15089819494548301324294),(2182,100617059377302),(2183,11363685274753373192237),(2184,1139534415548506272),(2185,14094753691269427855407),(2186,139105067114692),(2187,66796730625443661275725844),(2188,1153060609472602269),(2189,33248928320056223494045713),(2190,269902967459890680502558244892),(2191,2150150845246021605861960022540313),(2192,348491185592707738562348733727240748441625),(2193,475426707971995715189270085780),(2194,1108012517094187174),(2195,1722604315411533379705876354372066193560482734379326685204),(2196,96218609942663),(2197,1117016417613070540),(2198,614065413200738163195948572694),(2199,3579060210200840953878),(2200,2150150845246021637388257731092505),(2201,3579060210200840953881),(2202,819739254955474998),(2203,6678505071188846551193),(2204,1026937277165666436),(2205,2535563671855448907461402672087084),(2206,1873531533537984534),(2207,1360489753617170144185781189860499247757164550),(2208,6678505073937625620628),(2209,1035945575193837702),(2210,309514329408786528776199782420),(2211,9297974251003831173244),(2212,6641517000300547833908),(2213,20771398479259925756917312190813782062),(2214,9335169517711827116156),(2215,141304224743488),(2216,17614299400537759427590288122937810964),(2217,129757741392005),(2218,135805055565988),(2219,135805055344773),(2220,4612122915425703395350),(2221,3579060210200840937501),(2222,29319587441478195374104605),(2223,1035927981732978822),(2224,1135007721545826428),(2225,1117016417277452492),(2226,37782510945686460199043127),(2227,9076622340865188479126),(2228,140753327726768),(2229,19647332235236435579535368),(2230,227807264501402406704774324244),(2231,11474257655553352679453),(2232,8117553768722064375948),(2233,3579082729299831341076),(2234,29319845718424220560728084),(2235,1540353673946374166),(2236,127004733988935),(2237,1139536614907412644),(2238,15503843494),(2239,5132063715993589362929527905755186),(2240,633901772789642016569909649570),(2241,619027450555899340452879679645),(2242,8523220017004433129622)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2675589,get4 s2675589 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2675589 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bdc8c3c6570ad5 0x21cc43687911552 0x4742a38161146e 0x462e36086e0a313) (w 0x1cac45d87ed1ab6 0x1b6a8c6c95d0e52 0x463e45d87ed0d82 0x3e6e0928f9b1dad)) (q (w 0x3aea062c0c50395 0x197c23b8f75231a 0x3aee32586a50cba 0x3dd60b282851809) (w 0x245c119895d1195 0xd945618937080e 0x2b0e482854704ba 0x43da84cc2272131))) (q (q (w 0x24dc44581230b8a 0x426420284070852 0x26ac3058a1b12ba 0x114c8068458a133) (w 0x4036113840112ba 0x2774826c08b2099 0xe9c1d582a306f2 0x12f43bd50f78e1a)) (q (w 0x4947bc8fdf0972 0x27747c88efa8ef7 0x197435986609ef3 0x46367cf897a8d67) (w 0x24144ae89171586 0x2b0e48289172132 0x2b0c5098f9f1d75 0xdfc50d895d122e)))) (q (q (q (w 0x433a561c769120a 0x2b0c84cca090ed6 0x403448b4ac3920a 0x46465c088f4a01b) (w 0x1fc4ee5193820a 0x11fc13b8660a32b 0x264c3b4900ca32f 0x2a12561c9051586)) (q (w 0xde47b5500d880a 0x3c7c58f51998852 0x19743948d5b08ee 0x2bac1634b1f8cbe) (w 0x1bdc58f4f1f967a 0x2c7e3528cfd0f3e 0x3cea59ec0951679 0x71407a4f3b88fe))) (q (q (w 0x48c2b490ab070e 0x3d655483650a8e 0x25743428b1f1425 0x25747cf8916838b) (w 0x241456181c512f6 0x22143634f9f8ed2 0x1b8c554832b0a36 0x182c2e28be70dba)) (q (w 0x284c6ad90990d4a 0x46344ae85470d0a 0xfd4561895d122e 0x101c49b895d1a66) (w 0x24147cf84011326 0x18ac0488e5a8d8f 0x2aa4107888511ea 0x28242e28be71c26))))) (q (q (q (q (w 0x1dac3f1844b089a 0x264c69981230d8e 0x151c48b895d126e 0x3e7c2008407120a) (w 0x16cc37b8bd28897 0x11363528b0119fa 0x23d443487c32189 0x24dc548822b17ce)) (q (w 0x1b1e08e85470442 0x105c898842f1355 0x276c50f86c708a6 0x1362561c9050896) (w 0x167226cca1f0c16 0x13648c4903900ca 0x167650f811d02c2 0x26ac2988a911361))) (q (q (w 0x24144ae859d1363 0x2414561897b0896 0x40143058a909587 0x8846804bd3840a) (w 0x34064ae81051f96 0x26ac0ab842f1a51 0x8145e985b318ca 0x24142a38289102a)) (q (w 0x3dc44542898896 0x2f4c4d58daf1b62 0x24142b084530442 0x3e74542844b031a) (w 0x24144ae82890c96 0x286c225818d1a02 0xaac4828ac31326 0x20560b08af08513)))) (q (q (q (w 0x2bc6482844b0e5e 0xa6c7da84291ed5 0x2bc44d54d0186e2 0x25ec482895d1a02) (w 0x286c56189930512 0xd8c67a4289920a 0x2cac52183871356 0x1cc103819b0f76)) (q (w 0x1b1c54284571aa6 0xfd420283cb1436 0x24dc604895d1a66 0xa242008993080e) (w 0x3d42363c44b120a 0x3c7c80d89ab2332 0x25ec16d8aeb0b3a 0xfd420089930d8e))) (q (q (w 0x25742258289080a 0x460a144c9051436 0xb6e38683b10542 0x2ac45d85291bed) (w 0x7940f481b9036a 0xa263b482888b3b 0x447a0e2c9050389 0x3b9c3a646c7850e)) (q (w 0x30142d9886d0cce 0x5841b2886b146e 0x25744d8811d0a8e 0x26aa333c44b120a) (w 0x182c26c8a09220a 0x24144ae844b0cce 0x199e7da842889b3 0x114433388151355)))))) (q (q (q (q (q (w 0x1cbc26c899306b6 0x7144bd895d0896 0x7161448769120a 0x151c29c90b317cd) (w 0x284c6ad901489b3 0x1364504895d0d0a 0x264c4ae8d33061e 0x10042038c09126e)) (q (w 0x112c50f89db0796 0x241414481c507ea 0x14c45e989aa8513 0x441c5428a0908ae) (w 0x101c2258c09080a 0x257457584011326 0xa244bd83f5120a 0x2822144c905038a))) (q (q (w 0xa243b587e317e2 0x101c20089371326 0x112c4828547038a 0xa268c08454838b) (w 0xbc657b82f11485 0x356a225cc370719 0x24144e044d98f3e 0x195c1c641c5838a)) (q (w 0x21cc436879116a6 0x14e614982c68a63 0x462a333c4771781 0x425c5cd47e38a4e) (w 0x22ec24a83ec902b 0xfb64ae87290e82 0x1d063a885e3231d 0x22ec39585e30e99)))) (q (q (q (w 0x257436186c10396 0x1bbc1f649b1965a 0x1224061887e87db 0xc741b080910962) (w 0x22ec370917d092a 0xfb43a685e30fda 0x10e42b086ad1362 0x24dc5968741165a)) (q (w 0x245c86781c522b6 0x1d321b0cbe91326 0x2cb43a0c75107da 0x2fc470989370b66) (w 0x7142a3860b042e 0x55c896487f823a 0x1d3444585b30bde 0x1ab435583ed21ea))) (q (q (w 0x176c32943ed92ba 0xfb43a886db0bd6 0x2824890853d1356 0x2fa450f899310fe) (w 0xfb60e2818d0a8e 0xd8216dd0f505b5 0x1ab40e5436187da 0x1cac6f8875107db)) (q (w 0x1fea329c74d0dee 0xe1487f8281213e 0x207c3c888d317c2 0x1dec5cd887317ae) (w 0x9747cd878318c2 0xd943058f75083e 0x1dee89781630a8e 0x2cc243fcbe91425))))) (q (q (q (q (w 0x2e6c6dd8f412142 0x29145378b3b1112 0xe347e1880d1026 0x182c2a3825d023a) (w 0x3b9473449b1842e 0x28242ea857f0c06 0x11bc23685b31362 0x2cec2b5856908d6)) (q (w 0x20344098a450f82 0x1cbc2a3811d071a 0x7144ed8a1f0cca 0x5d48c245d584ba) (w 0x456c49b83fb081e 0x330a561c95d038a 0x2442a08af18696 0x107c5fb821911ea))) (q (q (w 0x26ac1fd821d06ca 0x433c8ad8ac3126e 0x264c12e85d5122e 0xf2c0e28be912ba) (w 0x2b721b0c36110fe 0x37b482d87fb0d7a 0x2cc42b5846f0f06 0xf346f3815f02b6)) (q (w 0x26c410b8fc307b2 0x276c50f8547023a 0x43d487b45d58c16 0x24dc4ae8175043a) (w 0x28242ea891722b6 0x1d840e28a130ece 0x6e405888ba90ff 0x31d45e0c1e503d2)))) (q (q (q (w 0x7a410c911697a7 0x1b7c1ab82fd11ea 0x8745e985270d82 0x24dc30585470d5a) (w 0x3f7a5f8c1c522b6 0x16cc6398e37009e 0xbf447a81e90432 0x149c36086df06ae)) (q (w 0x44410e8bd309ee 0x19942a38bf1024a 0x456c49b860b13b6 0x1ab40e285d5122e) (w 0xa8c7a7867e97a7 0x4e47f588c3093a 0x24dc386887f17a6 0x28242ea891722b6))) (q (q (w 0x1d840e28a130ece 0x2914537881490ff 0x310c1c48785101a 0x266c0b183650a8e) (w 0x465240ac60b083e 0x67c0da8bd38116 0x87440a810503ca 0x3dd40ab85b30b82)) (q (w 0xd9420f899b0ef6 0x19942a3887f1356 0x182c12e89db143e 0x175448b915b126e) (w 0x264c50987671412 0x21fe1b08761038a 0x170410c91931029 0x8747ba8bf702ae))))))) (q (q (q (q (q (q (w 0xd9420f899b0ef6 0x21fc1e58ac31356 0x456c49b85d5122e 0x284c504825d0c16) (w 0x1d9c50f89db1326 0x7142a383610ec2 0x1b0475443618cca 0x21fe18e86dc8bab)) (q (w 0x2b0e08e82171c25 0x24445f8c685121d 0x310e34289109813 0x330e50086851405) (w 0x97463083651c11 0x285c3bd89a498c3 0x3406342877b8b0e 0x20a424585271ead))) (q (q (w 0x24bc4d185e31dd6 0x1aac2d98d01141a 0x1d842b0874b0e9a 0x1d8438981c522b6) (w 0x280c5f189308e27 0x16cc63081230d0a 0x40d2414c7610e9a 0xd9420f9025154a)) (q (w 0x28344d190a7154b 0x1c44377874d1052 0x7142a38afd0e26 0x263a389c76106c2) (w 0x1c4c414c98d0d0a 0x1b1436d471386c2 0x21fe193887e97c7 0x8640828ec511e1)))) (q (q (q (w 0x3dd45fb8157102a 0xd9420f912f0b82 0x151c50b89a50ef6 0x310c12e860b0b0e) (w 0x7141e586851362 0x23bc0828ec48ef7 0x58c40c82192156 0x316481a8b6b02ae)) (q (w 0x107c143912f121e 0x283c4d186c706ca 0xf2c2a3877b141a 0x2f923bdc1c50b0e) (w 0x2cec57a89310b66 0x310c40982292146 0xd9420f9131070a 0x151c50b89a51406))) (q (q (w 0x1a1412e8587038a 0x24bc59580f49363 0x40d48518819103a 0xd9420f890f18b2) (w 0x283c4d18a010d8e 0x161c3bd89b1141a 0xd840e2854715fa 0x3d638983cb0ec2)) (q (w 0x1104363cad91699 0x20a2389c41f16d6 0x284a07ac36101ea 0xd8407a877b81b2) (w 0xd8617c86e281eb 0x33f482483010cbd 0x1d8435286ef0de2 0x26c6104892c9053))))) (q (q (q (q (w 0x1d845f2c8290e21 0xd8432f4c4381ea 0x178c37b87ed2092 0xd8635287510e96) (w 0x1bc437f90f50751 0x103c1fd904910fe 0x7148ad893706c2 0x21fe4c9895d0d4a)) (q (w 0x318682482f90cbd 0xbec20883bf1cc9 0x192c7178cfd0bde 0x318437886f70dfe) (w 0x405429e86db0642 0x10e443f86a51412 0x104607a8c43038a 0x178c3f68be31175))) (q (q (w 0x412437b8e2f0bee 0x1a941b0840f07f6 0x236c867436192ba 0x26ac1b0893722ba) (w 0x3d40e285470822 0x1d3a1b0cc431326 0xf22208c7290bc6 0x76c37f81cb21ea)) (q (w 0x384630834b06ae 0x23d4061809101ce 0x22ec1028219122e 0x1cf42fb8e131586) (w 0x28244c9895d0b66 0x1a9420887ed0ece 0x1adc553886083b7 0x197c2358fff0ad6)))) (q (q (q (w 0x1bdc38d90490cba 0x10443f681db0e9e 0x33c47e141db8d4a 0x6e43f6487f842e) (w 0xc941938ae30dbe 0x245c0ba83b1063a 0x1bc437f90f510fe 0x76c20783fb2092)) (q (w 0x182c4ae86a50a8e 0x28240e2915b126e 0x350a0edc9930ece 0xc7436f487f843a) (w 0x245c082887e954f 0x76c8ad8937023a 0x7144c987671412 0x318613f917883b7))) (q (q (w 0x40d45e187c51735 0x182c40c886d119e 0x41465147c5883e 0x55c0b187c52156) (w 0x10ec8978f75122e 0x24dc0ed89ab06ca 0x1d9c504860b22b6 0x287c4ed899306c2)) (q (w 0x151c07a864f1886 0x315451440f5838a 0x151c83d81db870e 0x14c45d54361823a) (w 0xd84373913f08de 0x86446e4361a006 0x4142458ec5155e 0x13dc29387271eae)))))) (q (q (q (q (q (w 0x1d342d985e3219a 0x25a42b0874b165a 0x25dc21d88fd12e6 0x55c2a3915d123a) (w 0x1c9a3e2c1c5225e 0x76e1b2854703b6 0x22c03f8c930c91 0xf2c0ed81050342)) (q (w 0x324489781570f8a 0x1c4437786f30dea 0x25d447e891d21ca 0x25945f4843b22ba) (w 0x7142a3857d15fa 0x1d844b4897712c6 0x390c2b441db92e6 0x25c45f281da8f8b))) (q (q (w 0x3d44bd876119d6 0x1adc13f815081eb 0x2d343ae848b1716 0x207c5228a6f1736) (w 0x107c305886910c2 0x1cac6f881ca83b7 0x122c51e49738dee 0x2f9687a82009757)) (q (w 0x310e292861d0c71 0x2052445d0f51115 0x431232bc4b90cae 0x1f9c15c48158f76) (w 0x315603581988fcf 0x459a678c3671609 0x107c8164d018542 0x14d405584f49aa7)))) (q (q (q (w 0x1ac635884770bee 0x2fe26d7c2570709 0x55c8c846c78d8e 0x34063868d009b63) (w 0x40608085af0abd 0x29bc5958b4d070d 0x157e21f882b105a 0xddc5e681010791)) (q (w 0x16be27990228203 0x44d25e6c3711f1d 0x1d9c7d94e0982ea 0x396e3b390a29c87) (w 0x210a58bc223162d 0x1db473c484384a6 0x3aa63b390149ccb 0x275a6f8c70d1be1))) (q (q (w 0x116c23949d788be 0x35de3858d7688e7 0x49a0b3cf4102cd 0x11747ef41279e82) (w 0x2fb611d8bec9dcb 0x3ff2194c0110651 0x437c8a04ee7823a 0x38566ae8e149e3f)) (q (w 0x20ea5aad0df16a9 0x117441b445b88b6 0x20ee22e900a906f 0x375a7a7d0df2245) (w 0x117484b4dd78846 0x167610f859c88bb 0x3f3263bcdbb18ed 0x10345854f5793ae))))) (q (q (q (q (w 0xe4438085749f1f 0x3e6e20681490bea 0x32226c5c21f1b15 0x36ec22e4c8987d2) (w 0x3e7e3b18be888bb 0x3ece235848b0959 0x268a7dac2310351 0x81469c4fcd8d0a)) (q (w 0x3f7e3b08be89a73 0x18e630b85db0c71 0x25c27fec2291bf5 0x1cac1f6497199d6) (w 0xfb61fd874d0ea2 0x151c56185c106c1 0x182c10b8fc302be 0x1c9c32b829086c3))) (q (q (w 0x59430583990b0e 0x461c1c44291a25e 0x21b43c88aa92156 0x2bf4480465790e6) (w 0x400e5be898e8e4f 0x25ac86c83611435 0xb5418782930f06 0x276c53683ed08de)) (q (w 0x24dc21d89ab12ba 0x287c6f3856b22b6 0x2b0c2d98905042e 0x10ee2a381c50c16) (w 0x195c82d88d31699 0xd8451483d917ae 0x41543c1889f0d12 0x10ec1358b3108de)))) (q (q (q (w 0x55c0ad815f0ad6 0x151c3058fc31bce 0x241450f82ab13b6 0x2332135c1c5042e) (w 0x9ac504436198ae 0x284a135c905122e 0x8247e18f3b1cd2 0x25ac49b81571f12)) (q (w 0x14f45ac895d2232 0x1d9c89089ab0536 0x189448b8a1f038a 0x3f7221dc90504d6) (w 0x8b447a80cf0b7a 0x56c0af848d0356 0x14c47e1857f02ae 0x10e44ed85471cd2))) (q (q (w 0x189450f91211356 0x24dc1ed82091436 0x71407a87672232 0x33e4828993122e) (w 0x144c3cf83c10405 0x43ac45d8f890a2e 0x176c2f591530db6 0x284c48386a51d52)) (q (w 0x257488c90f5019e 0x26ac29e8b590872 0x287c0e287672242 0x245c07a826b0c4a) (w 0x3d421d89051326 0xec2067c9051326 0x44aa0d5c6ef0df6 0x2c6480f426b8c2e)))))))) (q (q (q (q (q (q (q (w 0x24140e289931412 0x33c7a380cf01ea 0xaac148443b81ea 0x26ac5048a1f01ea) (w 0x24144c981c50876 0x9fc33687808523 0x2e6c5f0875d0916 0xc32b8819119e)) (q (w 0x107c1b289db0a8e 0x44bc0b181650c16 0x144e37b874e8007 0x24140e282ab0005) (w 0x3d44c98a090522 0xe482843b1356 0xc8bf9075019d 0x7142a3899306ca))) (q (q (w 0xe482843b1356 0x33e3f686d50821 0x122c0cd8a5d1735 0x33c25b84ad00ca) (w 0xfb46f3856b08d6 0x24dc2d98d01081a 0x1a147088e131436 0x26ac1b8895d0a8e)) (q (w 0x71410b860b0006 0x42dc3a740cf920a 0x384c2b585b308d6 0x159c7d98c728523) (w 0xc9c553443b8a8e 0x3e7487a81cb0356 0x16cc3a786f70e56 0x103420887ed0876)))) (q (q (q (w 0x1a94001890512ba 0x1f0c86288f4864f 0x37ac21d888d0a82 0x379c19389370b8a) (w 0x182c4d580cf1426 0x55c48281c5042e 0x182c48b82171f86 0x33e0e289051412)) (q (w 0x423c193ce11126d 0x10ee0e289050006 0x3f9416386d707d9 0x1a0414c912900be) (w 0x307c7a889dd04ce 0x103459b8a331616 0x384470989370b66 0x1584397855d0c9e))) (q (q (w 0xc305895d0a8e 0x85c48281c512f6 0x282421d8917019e 0x33e48289ab038a) (w 0xaca21dc72f2299 0x29140cd857f00ca 0xace43488610f86 0x43e4252867712e5)) (q (w 0x12b445d80572012 0x11ac7e38c431e6a 0xacc2b4856b0b66 0x24144ae85470afa) (w 0x1d9c29e86390006 0x241448b80cf1356 0x82421d89368567 0x27421e4517922e))))) (q (q (q (q (w 0x1e9441980dd039a 0xcf40cd87bf0f82 0x216447a852100e6 0x18fc3fa87ff045a) (w 0x276c50f85b30b9e 0x7364bd80dd8c4a 0x1cc47a822d0c81 0x15a443487c30336)) (q (w 0x1d9c2a3897b039a 0x184430189170a7a 0xacc21d89370c1e 0xc06781c50a2e) (w 0x406c7c441cd920a 0x2ebc8818293068a 0xf2452442b392ba 0x53c6928b3901f2))) (q (q (w 0xacc41f89cb19a6 0x7345ac90f51eda 0xdc44ae85610876 0x1d9c00189051356) (w 0x12d20e6c0cf0a7a 0x63486742b380fe 0x1d9c3128905039a 0x11ac6a340cf819e)) (q (w 0x21a4439856b0afe 0x1cac08041cd8a8e 0x3e745d790f50396 0x10ee1b8864b1a02) (w 0x10f687a8d171821 0x33c0e28d53122d 0x3746324521920a 0x14f428b802d1636)))) (q (q (q (w 0x287c2a3872f0ece 0x44bc504800313b6 0x33c0e2891702c2 0x148430786110c06) (w 0x2ebc226402d920a 0x1b6c3dd83211552 0x3aa428b86a514b6 0x25742a387670a7a)) (q (w 0x5848978a090006 0x284c06781c5122e 0x4242016c905005a 0x22ec05984f7003a) (w 0x1b5c35686ab0b3a 0xe546dc86fb0e9e 0x7a40f28a970372 0x10344ed8a1f0b66))) (q (q (w 0x3e1445486be81bb 0xe7428083170ce6 0x22145a6875d0c56 0x2184554881f14de) (w 0x374408856910d2 0x59449b813b043a 0x182c8978e1102c6 0xb420f80030a8e)) (q (w 0x71406789050c9e 0x28243b390ce889b 0xb40c6844d0a2f 0x44a44ee444d920a) (w 0x10345198b0b1c2a 0x384449b813b0a43 0x113404a8f451412 0xb44828003038a)))))) (q (q (q (q (q (w 0x76c624865c889b 0x2b52298c5470c96 0x21843a78a6f0e36 0x151c80082910b66) (w 0xa460e2860b083e 0xe742b588b91699 0x734258881f08d6 0xa4410c88f50122)) (q (w 0x286c1438eeb0916 0x25ec20f85470a62 0x33c016895d1eca 0x10443f681c50c16) (w 0x10342268a130d4a 0x71419389050006 0xb40c68517120a 0x8240ca4003920a))) (q (q (w 0x33e3c987b8805b 0xe220e6c04513b9 0x1b1c220429184b6 0x84410b88f8864f) (w 0x3b9425c845c889b 0x1a144418c7314de 0x37ac10885c50f0a 0x84c3fc45178242)) (q (w 0x41b4222453180e6 0xcdc84f82d28abb 0x85c3d984410666 0x9fc6f682b885a7) (w 0x6440af83b10f06 0x87c47a456782ae 0x16cc3e181e9182e 0x16f62c08e3710e6)))) (q (q (q (w 0x16f42b3870d01b1 0x287c0828a13152e 0x9544bd821713b6 0x16cc3368c728b7b) (w 0x1bbc6f6874f0572 0x6440af85670f06 0x1ae46d44191842e 0x220c83e8c170c66)) (q (w 0x16cc2da85c10f86 0x160471b8873148a 0x71410b860b0a8e 0x15f421d8a1b0322) (w 0x46c4ae85470ac2 0x106c20b87ef0216 0xb4c20f89ab06e2 0x45c880883311a6))) (q (q (w 0x4744c9872f0c16 0x276c00181c50d4a 0x16f413b8f89143e 0x107c20d89ab06e2) (w 0xe5c12a82d3082e 0x20cc3f788d3081a 0x45c08591011326 0x245c7e5811b023a)) (q (w 0xc08285470e5e 0x714305897b143e 0x38dc02781668323 0x43c10885c518e6) (w 0xe6484789370242 0x71430580030a8e 0x76c50d42d3831a 0x37423785650d0a))))) (q (q (q (q (w 0x151c0e1821d024e 0xdfc0c6897b020a 0x59400180ed01ea 0x714305841f1336) (w 0x145c49b40dd9426 0x3b44ed854701ba 0x107c4cd81650006 0xb4c4d581c50c16)) (q (w 0x284c4bd819101ea 0x1f9a06ec9051412 0x1b7c13f8b9b0662 0x13dc21b917d0922) (w 0x199c44b88bb1042 0x193c332864b0d0e 0x16720edc7ed0d4a 0x23d4198809120c2))) (q (q (w 0x1fc455490690572 0x1d7446a88cf106a 0xa1c77586690916 0x4142a381db1436) (w 0x266c0b281570006 0x26ac10e860b083e 0x1a9420881c50872 0x103409380270042)) (q (w 0xdfc0c680030386 0x182c20f899b02ca 0x49e0e282d31356 0x20d41e78ded0ab9) (w 0x17143c1888d17de 0x182c0908deb0422 0x76c093893683b7 0x59450f89db01da)))) (q (q (q (w 0x26ac20f899b0006 0x3740e282d30c16 0x25ec504819101ea 0x2e9c1d140dd920a) (w 0x49e54580dc81eb 0x64606e8625219d 0x76e111826b0c7d 0x264c2068cf31639)) (q (w 0x245c7e5811d0bde 0x49c06e8003020a 0x634093819085a7 0x37606e876705a6) (w 0x107c35d8ccb0f45 0x59e2478166824f 0x311c23f808108c5 0x256a0c8ce571236))) (q (q (w 0x47448b810502ae 0x3c544d542d39412 0x16044398b19103e 0x7142a3860b05a6) (w 0x48c49b8a0901ba 0xc4c9811d122e 0x2cdc4d542d3920a 0x41448b8fcb2266)) (q (w 0x14e221bc9050006 0x20fc1fc8baf21d6 0x1e14236845c8877 0x2aa453781650aca) (w 0x22144418c731c6e 0x43c6f582110b8a 0x107c29089370242 0x10dc04a843b1356))))))) (q (q (q (q (q (q (w 0x151c0c88a130c16 0x25744ed8003020a 0x241450480dd038a 0x437449b419185a6) (w 0x64408e89170246 0x264c001810501ba 0x1bec83842d3920a 0xc082840d0722)) (q (w 0x64221bc2d30322 0x10dc7e580dd1e8a 0xe48282d30006 0x3c4206ec6170c79) (w 0x1bfc1d541918a4a 0xc0482442d38de2 0x16c221bc64b1cba 0x105c3ae41c18382))) (q (q (w 0x54437f86b70762 0x160424581570cfe 0x1c345228a6f1736 0x17bc70e443b8c16) (w 0x11763b388430d4a 0x3c7a248c6690afd 0x35b40e545178276 0x3c2344521975e)) (q (w 0x452229cc0150032 0x1b3c3a5455d82e6 0x66c03284b10d9a 0x2a6c446871b0f86) (w 0x1d3a2b3c6b70c5e 0x1d8436589ef1a5e 0xfec2b385b307da 0x178c2fa8f5c8acf)))) (q (q (q (w 0x16763868653165a 0x10442dec4751175 0x175433c85670d96 0x159e3b089ef07f6) (w 0x56c038906f1699 0x66c5108389212a 0x1f0c3c888d3032a 0x122c5cd887317ae)) (q (w 0x284c12e856713b6 0x1d8450f899312f6 0x37c42ea83fb0b3a 0x182c10b870d0006) (w 0x1d2c35682da8acf 0x3ae4356888a85b7 0xb6e16d876113de 0x122c16d907907f5))) (q (q (w 0xc2c08b9b02ae 0xa8479545cf8c16 0xb6c1e583fb0882 0x20d43e1819502ae) (w 0x1bdc37f85cf10e6 0x85c38680030ace 0x173e38a89368acf 0x18ca2f1c7151411)) (q (w 0x416c44488451f0a 0xc9c1c682e71026 0x284c1ed825d1116 0x199450f899312f6) (w 0x25ec1ed8c8e8c73 0x66c38a863f9326 0x1c3443988350f86 0x1c5431c4657842e))))) (q (q (q (q (w 0x16045cd815702be 0x1c342b385cf0cae 0x3b622b3c60b042e 0x261c4b6888d04ba) (w 0x16cc2fa862f13ce 0x16140ab8d008cdb 0xadc4b146778916 0x1e44223819b070e)) (q (w 0x19dc43988350f86 0xa841e586ff02a2 0xfb43298df10d86 0x18ca33bc2170e1a) (w 0x371486284d31b52 0x204c53787c11112 0x284c12e8389101a 0x1c5450f899312f6))) (q (q (w 0x1bac372845f0a9a 0x1c3430585670d8f 0x55c16d4567842e 0x16cc37b86ff1c6e) (w 0x182c2ce86530baa 0x65216dc0030e1a 0x20ac3dc84410d36 0x37c415086ff0876)) (q (w 0x85c16d83cb07f6 0xf7c0e942db8e1a 0x29bc7728c770142 0x223444185010fb2) (w 0x20da050c62f1536 0x18cc15b84f912ee 0x1f0c44484470336 0x85c46a88d3106a)))) (q (q (q (w 0x1d5c2808836856f 0x194c1e582b71b76 0x2842d985b90b92 0x16045cd815b02be) (w 0x199416d85cf0cae 0x286386860b042e 0x182c10b866d0ced 0x1c4431c42b78006)) (q (w 0x16045cd815702be 0x1b9c15b85cf0cae 0x1c3430582170142 0x1bdc1fd874e8143) (w 0x54433f86c30d96 0x51c4ee82a3093a 0x1d8438685f5026a 0x55c0af8638856f))) (q (q (w 0x173c32b85811736 0x2843b089ef056e 0x1c343058567042e 0x85c30586c70006) (w 0x18fc2e740a18e1a 0x1f0441682230336 0x8141c688131656 0x9743298af50796)) (q (w 0x264c4bd8a130bce 0x178c3b38f9f13de 0x28638680030142 0x245a15bc71512b9) (w 0x1c3415b80a10e2a 0x1d5c6e28ba28143 0x23542698dbb1476 0xade22f86e5111a)))))) (q (q (q (q (q (w 0x26aa16dc25d18f1 0x286050845f96fa 0x55c2b3ca5f0329 0x56c6e783888b3b) (w 0x56c2b345cf86d2 0x155c64945678a9e 0xe3413188aa8bc7 0x1c3438b4639a112)) (q (w 0x195e82d84408c7f 0xc4f7864b1559 0x1acc01e8e2c8cdb 0x19de325847b172a) (w 0x10de35284371e79 0x2860508fdf0cd9 0xe22336c76517d1 0x220c3c88a6f15f2))) (q (q (w 0x155c592469b911a 0x1ec84e46b3826a 0x1b1e151849d030a 0x66c3e1888d1641) (w 0x1a6c86588f48d9f 0x9746b8863300e6 0x1e0636186e08d37 0x1e4e04d835f1a66)) (q (w 0x18bc1e585b30ca5 0x1f0c595888d071a 0x23d23dfc70d0f76 0x146c3df90c50f26) (w 0x974305895d0d36 0x10bc1af90ac8d37 0x85410588f5126e 0x3aec509869b040a)))) (q (q (q (w 0x1a6e4bd89171326 0x31fc3c9c03d0af5 0x1da434d47bf890e 0x3f7c4d580a11382) (w 0x34cc22487808d37 0x1c3429e8af50ca6 0x27bc4ae876b0bce 0x9ac31e47818006)) (q (w 0x28243b58a9119b6 0x1e0450447e79382 0x179c3f347819382 0x26ac34d87808fcf) (w 0x1152050c0a11fbe 0x1a6e20383ed0692 0x222c1fd86ad0e9d 0x94412783ac8f03))) (q (q (w 0x1fc67c986328fdf 0x2b3a3fcc3630761 0x33d41fd48218a02 0x1c343f7888a908b) (w 0x29c0a381e8912f 0x7d47b380e09153 0x30c10041f58372 0x17ac7ae48b98c3a)) (q (w 0xbfc22c49078bb6 0x2bf44f742ff88a6 0x1fe24adc0031237 0x2fbc1c387f9882e) (w 0x270449b860b07b6 0x266e14d870d1612 0x28ac1c387f90881 0x1c3441a8afd1382))))) (q (q (q (q (w 0x223464147f98536 0x1cf43a187f91457 0x312c2d981571336 0x1f0c515473d8bea) (w 0x17d4625873d032a 0xc1413e473d8b66 0x284a3a1c2c12036 0x43643c182630d4a)) (q (w 0xe1c35681cb061e 0xd8c1bb874f0712 0x287c38683b10356 0x6ae4e0895d13b6) (w 0xd8418686eb17d5 0x234445d8ba50162 0x233433d875b0a1e 0x24dc37b871b0e52))) (q (q (w 0x1ab487583db0e9e 0x43d4219860b064e 0x56c0af81ab082e 0x257414d870d02ae) (w 0xada0d5c9c1042e 0x182c2c082b78a9a 0x1f0c522830d9382 0x85c0d581950f72)) (q (w 0x199439e863f1382 0x15fa0d5c0a112b6 0x17c445d4361958e 0x105c193473d8bbe) (w 0xd8c375859d0762 0xc7c0e5459d870e 0x1c34305859c8ff3 0x18fc4e082170536)))) (q (q (q (w 0x6ae05081ab0796 0xa6c33282b70875 0x270410b860b1382 0x6ac40687910c7e) (w 0x1c5c50441ab8142 0x264a0d5c70d0356 0x6ae22f81ab15fa 0x22ea15bc7631611)) (q (w 0x117e37c87291aea 0x1d24721852b0f4d 0x25ac184835116b2 0x257414d870d0ca6) (w 0x7c4002459d856e 0x27bc2f3859d15ea 0x381a0f8c003056e 0x1d9c0f842b780ca))) (q (q (w 0x7c47cf89aa83e3 0x2c220d5c0a10356 0x2bac80d41f18eca 0x3f5c1d48f8906ee) (w 0x257414d870d085e 0x19b44d541f183e2 0x28605081ab03e2 0x1adc0a88a5918c5)) (q (w 0x1b9451d8757082e 0x2914386860b0876 0x17bc49441ab94de 0x3747ae41f18bce) (w 0x29c11181f481bb 0xf3c1ef87fa83eb 0xf4c1f287fa8877 0x35d437c8e2a8b3b))))))))) (q (q (q (q (q (q (q (q (w 0xd9c1c3463f8d56 0x1a0c37f8f6a8ca7 0x28ec24586b7082e 0x29bc2c08585158a) (w 0x15fa341c70d148a 0x1d7451d86b719ca 0x1c3438b89168e93 0x1f92050c0a11202)) (q (w 0x318456247638a9e 0x1e9e4fd8f5b0ecb 0x27723f2c135102d 0x3e7c4e04817826a) (w 0xa741ae82c2919b 0x22a43f288750587 0xe1c1c483cb04aa 0x23b44968b2b0bea))) (q (q (w 0x3c54746802d1032 0x8140cb806506ca 0x21324adc161032a 0x95445487e50586) (w 0x17d41c383890796 0x160421287628587 0x161c5228f7b1eb6 0x111a3b1c1610732)) (q (w 0x25ae1ec838d05d2 0x18ec25b847504d5 0x7c44f788f50a7e 0x256c4f2499b9f3e) (w 0x3a3401680031336 0x84c102819700ca 0x256e0508161032a 0x266e3dc8a471e29)))) (q (q (q (w 0x256e050816112b6 0x5845228a6f0f4d 0xb0c47147a78c16 0x1941028c4b042a) (w 0x1ee44068197032a 0x26cc46689b70f4e 0xd94001816112b6 0x1f9c4f742c38142)) (q (w 0xc312876b17d2 0x1da414447e78872 0x1f944ee8d8b150a 0x23d420385f51152) (w 0x8141058215126e 0x27bc4ae8161032a 0xa263f38a090006 0xa24454c7a70f71))) (q (q (w 0xb0c33687e71412 0x22a474642898142 0x19b471089811316 0x58414489930e0a) (w 0x405c50942898142 0xd9440c8b2b0cee 0xb0e4bd800313de 0x3a3233bc1611e2a)) (q (w 0x270433b8a091336 0xa240508b7d02c2 0xfd61fa8d5a8cef 0x105c54882ff08ae) (w 0x189421c82c32056 0xc4f785e70ed6 0x153c61f42c392ba 0x161c30584230b02))))) (q (q (q (q (w 0xd941d082850732 0x2cac5238a452056 0x287c0b087bb0f72 0x24dc3b48352850b) (w 0x65460b820b11ea 0x25ec1618a09050a 0x284144816112ba 0x28633b866d0cee)) (q (w 0x2844c986652005 0x14602885848143 0x2fa4050c0a1122d 0x15d2050c0a10ec2) (w 0x17d41f68df10dfa 0xa164d08953125a 0x1bec38d82592085 0x29145378dd10dee))) (q (q (w 0x88c57a42598e36 0x28408a89370bce 0x28408a8105050a 0x5400c8462850b) (w 0xa262438481099a 0x2112161c2a107d9 0x3743558b2d203a 0x24a40f882232222)) (q (w 0xa144ce89e51296 0x37605081150006 0x225a0f8c3450e85 0x1a0c3a68157081e) (w 0x93c161425984b2 0x3dac18f86e0850b 0x220c319851b14b2 0xa141f686c304b2)))) (q (q (q (w 0x24dc4e085f5042e 0x28408a89ab12ba 0xc4f780dd0c16 0x3743b38a0881bb) (w 0xfec365874e84b3 0x1be437e91250cf6 0x257449b85f5164a 0x4144d5870d0536)) (q (w 0xa1600189ef022a 0x3b92161d05b0f65 0x1f0c280819900d6 0x29bc1868585158a) (w 0x270410b860b148a 0x21e46d98ef4861b 0x18cc035877710ae 0x220c0cc8c170c5e))) (q (q (w 0xc397830d0f72 0x270410b89db0c16 0x17542de8578861b 0x1e0420886f70df2) (w 0x225c16a86ad081e 0x55c2fa895d0e1a 0x199449b897b061a 0x42408c8115020a)) (q (w 0x9644f782851356 0x376050800301ba 0x17d43a686f91649 0xc4f78937080e) (w 0x3740508115020a 0x315206ec0dd0ed2 0x3744c9425982be 0x387414b81f081bb)))))) (q (q (q (q (q (w 0x7c63b3845d07da 0x76a142c1611f0d 0x1d34596872922c6 0x284c12e83850796) (w 0x1d9c0f8897b086e 0x2f5c46a82851412 0x206440e881f1656 0x24dc4e085f51e2a)) (q (w 0xd9408a895d13de 0x2844c981610006 0x95c12340dd81ba 0x3d7c3a041f184ba) (w 0x27bc49b84070bea 0x28400181150ed2 0x1443b140a181ba 0x14652281611eb6))) (q (q (w 0x2d72050c0a11325 0x107c78a8e93174e 0x106c6f640dd8c16 0x282123c4470882) (w 0xd940f840a196fa 0x620f8c3990b0e 0x11d42bc428596ae 0xc7e2a68580861b)) (q (w 0x1ebc09443538c1e 0x43c2094cf410eee 0x28448b4437843e 0xa045e1445d96fa) (w 0x2f40704481884a 0x138c2858014890f 0x1d9c2f38af48a17 0x22b2336c2290b7b)))) (q (q (q (w 0x41644f646778ffa 0x11ec7988eac8e83 0x47c76b47438d4a 0x177c2aa85728ec7) (w 0x1ebe2d888ba8f03 0x1f9e0ca8c371cf9 0x2cac5228a65070d 0x284a422c7bb0f72)) (q (w 0x21140ca48798d0a 0x17d411082fe908b 0x22a608a884485ff 0x22b637987010751) (w 0x405a466c161182d 0x3ec1be494b901a 0x2e6a1bec7030af2 0x1bdc67e495b8dd6))) (q (q (w 0x112e225819a9337 0x532515c5270969 0x32a48154a3381ee 0x292626684669477) (w 0xbfa290cfc70a41 0x10ec80742ff880e 0x297e199844494bb 0x391220eca5d083a)) (q (w 0x409c2ba81a10aae 0x5cc0b6846294bb 0x17d48138a5d0af6 0x108452f4a5d827a) (w 0x394183802e94bf 0x18bc20b8bc4805f 0xc1e1a581ca81cb 0x12da536c20b14b5))))) (q (q (q (q (w 0xa8c7b54a8b8122 0x2a9e6ae893c952f 0x87c6c38d190c91 0x175e7f885d6955b) (w 0x3512561c07120a9 0x1c46424ac780e2 0x29bc52287f0959f 0xf7c19b84468fe3)) (q (w 0x1604027883695ab 0x14a48664aeb8afe 0x9c0944af98a6a 0x2c6e0b190629633) (w 0x1e1252ec21d14b9 0x6c258ec1190212 0x11ec25841b18a52 0x1b14064832e8a53))) (q (q (w 0x2c8622e8910865f 0x15347ed86691735 0x15342488fda965b 0x155c09b85749663) (w 0x9341298b94966f 0x18fe2f3863e9673 0x15e25b80570959 0x2d5e3fd848f0f05)) (q (w 0x159a5acc22f15e9 0x14cc0074b5d8212 0x123c2c24b9b8a4e 0x153c7e44ba382be) (w 0x2f1607681288a9f 0x2fda5f5c761229d 0x372608c3db0422 0x1e344004c4382c2)))) (q (q (q (w 0x123c51e4c47867e 0x38e2624c15f00d6 0x182c0b086951d26 0x84410c88d88d2b) (w 0x111c55989ec91b3 0x25ca559c21107b6 0x22c8324c558dde 0x318e2a9858a98af)) (q (w 0x34fa63ccf43143d 0x421c45f4c838d82 0x323e0c483aa990b 0x2e7c2b44ca9882e) (w 0x334e08e81949997 0x31e64d38c7913f1 0x33962e583e917f5 0x1b247ff4cf38416))) (q (q (w 0x340616a84c10a66 0x31aa68bc6f10e2d 0x34961f182110b96 0x37a2697c2812081) (w 0x16fc0944d3f8d3a 0x3d043be884f214a 0x35163b68a0a8253 0x232456b86291705)) (q (w 0x351e406879114de 0x3e541e283570395 0x2bc445c80c303f6 0xa921e2c23f0a56) (w 0x354e33d867900c2 0x17441c38b6d0e71 0x356a39cc3e90246 0x2ee44658cef07e2))))))) (q (q (q (q (q (q (w 0x48c74b8d3c9773 0x34f62ed800499df 0x26ac1b2916f1e29 0x35b603083b09abb) (w 0x1d4269ec6151a79 0x2562202c6ad080a 0x11243a849598c32 0x79401b80b28893)) (q (w 0x36ac845403783ce 0x5400c800f08c6 0x1aac2248e429b67 0x1dac6d985eb19b6) (w 0x8bc66f4449899a 0x1dac69e844899b7 0x66c012856e8893 0x2aa444687c30236))) (q (q (w 0x60c2314db9910a 0x840ca41838316 0xf447f040218332 0xd5c0744dcf87c2) (w 0x11c6d14dd18a82 0x379e51c81950336 0x15ec2bb85a70bfd 0x381e04888de9be3)) (q (w 0x244045816d1101 0x6a40d18e511c2b 0x168621785a09c3b 0x320e38584951905) (w 0x31fa6d7c3e71b5d 0x1052710c2771a16 0x16dc25f4415837a 0x11c01289d69c57)))) (q (q (q (w 0x6540cd856f0ad2 0x38e619a8da89c5b 0x390e37a87010b15 0x395e23284670b15) (w 0x39a64cf80031339 0xe4274bc76d1611 0xdfc1e583e315ce 0x3b661098c9c9d77)) (q (w 0x138e26084e31ff5 0x319251dc3651475 0x19fa772c5d10a8e 0x2fda77ac24f04a6) (w 0x9741ee89ed1a8e 0x27626a3c41f06ca 0xb84126825105ae 0x1c2470487ee85af))) (q (q (w 0x4c006801710aa 0x19246a3896085c3 0x33ac59e876112a6 0x4c00680170e32) (w 0xb5c0018ec293b3 0x93400982510726 0xb8216bcad1129e 0xb5c43b884d13b2)) (q (w 0x5c006801312ba 0x19ec3658be893b3 0x93432f824f0e0a 0xa3c3f0470584a6) (w 0x1e445f08d61206a 0x1cd44648835103e 0xb8420f871d06ca 0x25841ee870510ba))))) (q (q (q (q (w 0x255432f869d0d4a 0x251c129824d13b2 0x21dc568894f109a 0x34009895d05ae) (w 0x3972129c8fb002e 0x21c430942d78d4a 0x184e2f68f0685c3 0xd94088812502d1)) (q (w 0x1f86088906a8e0b 0x2dea438c54b0ad1 0x179466c487796da 0x24f42008aa691f7) (w 0x27743008252928f 0x4c006801712ab 0x107c6e9885493b3 0x4c0068251002e))) (q (q (w 0x2152128c417049e 0x17a42bd4aa78d2a 0x2fa61178a8c967b 0x18f266cc4e50c79) (w 0x84c7cb463d8bb2 0x62421783b09a8f 0x62421e4d618e1e 0x2d0e0bb8b429e0f)) (q (w 0x3c461b283dd1da5 0x1e0a6d3c4651b4d 0x43ea795c10b0236 0x41408b839107fe) (w 0x114c59484589e63 0x3cee2f4857288b3 0x3cf63b985432079 0x214a7a2c1410aed)))) (q (q (q (w 0xe427a3c12f027e 0x2244294f5d8286 0x1ec2434f6580fa 0x1b9c3758cb69ecf) (w 0x32721c5c78f0716 0x293c86b478f8432 0xfa46774c9d9656 0x1bec39f8390996f)) (q (w 0x33be2e98b048e7f 0xb5417c83051f61 0x31ee1438c7a9ed7 0x3cca3c9c0410f25) (w 0x8dc6c44f7b88f6 0x2edc61b81989b13 0x3dec7564c3782c2 0x3e161ee8bf69ef7))) (q (q (w 0x3a7c3c5530aed 0xe327c9c5f30bc2 0x383a7cbc11507d2 0x13ec2914e0f8aae) (w 0x111a7cfc6350c5e 0x3cba7d9c3e3041a 0x187c1444fc98c2a 0x3f6e24c908a9faf)) (q (w 0x15d27a2c47d1e89 0x4f459e4fdd8bc2 0x3f7e2f4863a967b 0x337637386eb19b9) (w 0xba617582e90719 0xd94104811517f1 0x2b5c28187589fcb 0x4340268a6f0252)))))) (q (q (q (q (q (w 0x3b4c2e9882b004e 0x31ac2208f8517f2 0x3f9438e836516d6 0x26b2094c3e3083e) (w 0x4148424ff195fa 0x40260488f34a007 0x17fa805c6af22d1 0x2b4a807c4c10992)) (q (w 0x394c54d4ad38c16 0x36ac249800e9ca7 0x142427290be9b57 0x2b9c2ba45098b4a) (w 0x40562b085b30b96 0x255e4ab8bb115ad 0x40625d8c76d15e9 0x24144ca5019894a))) (q (q (w 0x406e29d8e1a932b 0x38640c381811cad 0x395e004814c9c33 0x384a5dec3591779) (w 0x18aa80ec5c30a8e 0x407e2e18bb39766 0x34ba811ca8f08a9 0x10946c9502d86d6)) (q (w 0x18044c94d938846 0x40f61e58ad2a073 0x2a3a473c8e71469 0x2f2c11088cb0692) (w 0x182c0b088e69797 0x38d62998e34a083 0x13661a48d3309b1 0x1c0a821c51d0c55)))) (q (q (q (w 0x1a9c79045ab8b56 0x12ae255857aa093 0x7f271dc70f1c75 0x364a82cc1890442) (w 0x33ac4c94d93883e 0x5dc79750619316 0x1c1c63150638e0e 0x1c24776897e98c7)) (q (w 0x28a45825065932a 0x264c57e897ea0d7 0x182c5e88eeca0db 0x41470e4bd18b66) (w 0x3344678aa90ad2 0x146c5e840cd8a8e 0x26044c9899520c2 0x17e25e8d06d2072))) (q (q (w 0x1394264850718c6 0x85c83188fea0db 0x33543758c1aa0df 0x1c7420f907f073e) (w 0x3e1c4c38e771b32 0x293c5378e8d020a 0x220c41a881f0f86 0x260c31a888d110a)) (q (w 0x129c2cb85b30a36 0x162c24c898f02ae 0x23fc0c4897f0b4e 0x26048378f2f20c6) (w 0x41b485f87072072 0x41843128bd11312 0x14244c989950e5e 0x18346f3450989ca))))) (q (q (q (q (w 0x1d322d3c5c518ba 0x13624c1c74f0d96 0xa422d44d98ed2 0x8ac060802e8053) (w 0x22c722402f868e 0x11e405784f4868f 0x263e10f8f06815f 0x3aca5e8cae71791)) (q (w 0x125c2944c5d8946 0x5046a045298102 0xd60a080349a83 0x8f611e835f01d1) (w 0x11925a0c13d1681 0x318c76e846101ee 0x6f60de8d4e98c7 0x23ea722c3170ff5))) (q (q (w 0x4472b48fb8ee6 0x15cc82985b09caf 0x3b762f091709d67 0x154c7428c631629) (w 0x414e20f90689e0f 0x2f9a672c71d19c9 0x1e440918b9f973e 0x41864428aa9111a)) (q (w 0x418e23e81831b99 0x1fc2834c177150d 0xbec3fc47f18c16 0x14d47b342fb877e) (w 0xec402c81f88a6b 0x3e2a1d8c377036e 0x23c87347f98422 0x1c3424e90929ecf)))) (q (q (q (w 0x3e2e3258e58893b 0x34a2836c3bf107d 0x3f607e906d01fe 0xf1c41f80f71a51) (w 0x1c3407e87030786 0x307a07ec3710c96 0x72c13a865f0612 0x3f400b864b0542)) (q (w 0xdc407b83ac81ff 0xe521e1c70d01fe 0xc2613a865f0612 0xf0c1848d210395) (w 0x5c07e80ff0cf6 0x3f61b8864b0e1a 0x21344288bdf10e9 0x4c07fc84b10a6))) (q (q (w 0x17468a43c3801a 0x465c66880ff0cfe 0xf0c1b8864b0e1a 0x192c24e40ff81fa) (w 0xb5e12682d68787 0x182c2e18f3110d5 0x55c42f81c5218e 0x130c42984cb10ea)) (q (w 0x413c8cb84c71096 0x10bc54b8d292162 0xdc4325870d0872 0xa8c4ee41c581fa) (w 0x1c348cb8cd10cfe 0xf1e07e83710c96 0x3fc1e3848b1de9 0x3fe0e2870d0e5e)))))))) (q (q (q (q (q (q (w 0x4020e2c2d712c1 0x33d45d781cb12e6 0x3e7487a83710e1a 0x61444541018c96) (w 0x4048cb8f8b10a2 0x3f432580ff038a 0xa8c8cb846481ff 0x1c3433d8679049e)) (q (w 0x118a080c0fd0c96 0xc24330803f093a 0x3f41b8864b04ea 0x2c2484580fe838b) (w 0x1194231865d0d96 0x40407e864b0786 0x257207fc64b232e 0x93432f86cb1612))) (q (q (w 0x3fe325810101fe 0x9dc3308c7f08c5 0x19ec33c82a308ca 0x3fc59c80fd0c96) (w 0x1b3425641018e1a 0x465c23d84650cba 0x3fc59c8101093a 0x424a07fc0fd0c96)) (q (w 0x3a080c70d0946 0x93e23184850d82 0x9dc3658b0913b9 0x219412786610cba) (w 0x3bd415081c50396 0xdc4386867f0cf2 0x192c07f810101fa 0xe5207ec0ff0932)))) (q (q (q (w 0x309207fc2750816 0x242a080c429185a 0x19720e2c9090006 0x151c65b424f8512) (w 0x27bc00189fc8513 0x15cc2f08e568547 0x168a16bc5550aee 0x2ca2184c5490b76)) (q (w 0xcf47d943c386ee 0x10a623a8f2c878f 0x1cec18984d51609 0x39dc6cc84470882) (w 0x128e1d9911c893b 0x188a2d1c11512bd 0x1df2365c4c1098a 0x1cd2366cac704b2))) (q (q (w 0x1c0e1f0843f05de 0x1cee51a83191575 0x22ea41fcfbb0ad5 0x10fa432c5d90bca) (w 0x222e20f83e318d2 0x151c0b08bd90745 0x25860db81fe92bf 0x2862483c5e7120d)) (q (w 0xdec0de49738c36 0xdee11688b8837b 0x388245cc0531c29 0x6242d04a198296) (w 0x2f663878dd28b43 0x2c7a080c42d0201 0x1da417f4b1f8ed2 0x30963858e1885ff))))) (q (q (q (q (w 0x128a63fc42f20b1 0x1a3c33b44a38d1a 0x10f610f843c8cef 0x36ca5dcc7731771) (w 0x13ac27144cd899a 0x13ae19e853089c7 0x1a6a298c1090b9d 0x18741e245cf8ed2)) (q (w 0xb3e1678e38878b 0x3fd234dc1171dc9 0x3d0438242cf859e 0x12766ca849c8e0b) (w 0x435464e869d1e49 0xf74527846b0ac6 0x1dcc1208e788ac7 0x15a46ca802899eb))) (q (q (w 0x11dc82440298aca 0x1894870863a9b67 0x19ec18e8d529ba7 0x337465b467b8dbe) (w 0x6ee1bc81ba996f 0x90467a85a515e9 0x124455d4cdd8ee6 0x354e1f088868923)) (q (w 0x12fa014d05f0051 0x58482a836f0d22 0xb446f4815f02b6 0x415425f868d0d26) (w 0x332423b84cc85a3 0x34721b7cfdb1906 0x166439b469185aa 0xc4f34cc98e3e)))) (q (q (q (w 0x1db47de4d1d93ea 0x38660ae910a9c2b 0x13d2710c19b0332 0x29f271cc0b10d5e) (w 0x11fc3304a7d87d2 0x39e609f83969cef 0x41fa29ac0ab0a69 0x35ce104841f1ae6)) (q (w 0x19ea772c1351e19 0x1c2c33c826f094e 0x129e7908e5d0c96 0x65a33dc20d1da9) (w 0x34ba72ec0710236 0xdac373839b0e06 0x33645464d2f86da 0x34bc1d14cd98c36))) (q (q (w 0xe642c3841f073e 0x18f630b863c9a5f 0x351276ad1390949 0x38026a2c7190c4a) (w 0x2852274c4ad09d2 0xb9479a4e018d0a 0x3bd62f48e9885cb 0x16c60dc85dd0b61)) (q (w 0x3c362aa85d91cd5 0x414a790c6731589 0x22343f84f25906a 0x289a798c7b90f86) (w 0x2a46e84f9d95fa 0x3ece6a28a269ba3 0x270a7cecf9d1359 0x18045134fbb8c02)))))) (q (q (q (q (q (w 0x3f6e81a86869f7b 0x2e127facb7d144d 0x414c6f588f721c6 0x235446988351112) (w 0x287477586690eba 0x44bc48c81571fea 0x282c3059133083e 0x25f45138fbb1f66)) (q (w 0x22c8464b859f3a 0x4ec70889389bd7 0x3e767d98a0b020a 0x282c06e81571ea5) (w 0x2e127facb851f66 0x3a2449c50499ea6 0x5bc85a8e370b8a 0x3fd44d6904902ae))) (q (q (w 0x151c3b789c30c16 0x2e1448c8fb31416 0x3a265138719144e 0x38447fac21d1271) (w 0x282c0ab81a5020a 0x3fd2708c9191f66 0x270c7088e370b8a 0x3a2430580950c02)) (q (w 0x289c7d98a0b0a8e 0x42f2708c919170a 0x23da744c20519c6 0x83c01e89c3177a) (w 0x3a2449c81530422 0x2545e48f532066 0xdfc48c8e11040a 0x15847d98a0b170a)))) (q (q (q (w 0x296c893900482a7 0x85c08e854702c2 0x282c4ef8a231fe2 0x3eec0a98a271f66) (w 0x25448c4153944e 0x2e147de89c32266 0x289c7f88fb31416 0x17148a3893891ef)) (q (w 0xeb420b82992002 0x2e147d98a0b1462 0x54c4ca83710e12 0x45824efc105144e) (w 0x38dc2e28939028a 0x182c2a389df02ae 0x3ef44e18217132a 0x289c0a98fb31416))) (q (q (w 0x2d544a4916093bf 0x54c4ca870913be 0x42d24efcb85144e 0xe645aa894902de) (w 0x1c244ef89191f3a 0x2e144ca8fbd1386 0x24624efca2702a6 0x277c4d691331f3a)) (q (w 0x282c5138153132a 0x296e7de89c31f66 0x9bc1368ed51bc1 0x2ef68948c4f1ed2) (w 0x84471b81570349 0x2ef478f89390b8a 0x26b4899891914b6 0x270c30588f713be))))) (q (q (q (q (w 0x2e140a989951f7a 0x151c7d98a0b144e 0x21420a9c57d0ac2 0x23de4a68e271ca2) (w 0x23da4efcfb31415 0x37aa47bc9430286 0x50c0d28eb7129a 0x403c80c8df09287)) (q (w 0x1894813847d16fa 0x42f40ce817313be 0x23dc10e814302ee 0xcc7cc419d944e) (w 0x250a47bc1431a82 0x4bc668419d833a 0x24d24a1c371027e 0x1b4c6e049358dd6))) (q (q (w 0x25365688a268da7 0x2d9252dc17b1e6d 0x25344ff4b6586e2 0x6760ce89f102a6) (w 0x25360ca8ac30335 0xcdc1f086a11861 0xc2c27986b49587 0x13ce305873a8617)) (q (w 0x363a5c2c15f1e55 0x182c4df4bbd842e 0xf441b58ed29793 0x2914640839e9863) (w 0x120c2bd4c4f948e 0x1ffc44e86888907 0xc1e1ab83069903 0x2ff2670c22319c1)))) (q (q (q (w 0x17444454bfd8a1e 0x35062e88c6a9117 0x384a6f5c21d1ea5 0x1f342a4830901de) (w 0xf441f0905b19aa 0x1fe41f98f77110a 0x3be38e862f17f6 0x17e2184cf2511a9)) (q (w 0x2e522fcc4c10992 0x37c637e8f330066 0x265457e8bc912fd 0x33ac4c58ad11312) (w 0x1d2708d0391302 0x2a561f08337152a 0x1fc2744cad914bd 0x3b5641588331112))) (q (w 0x122c48f86811965 0x1c743058bdf0ff2 0x384447f90391302 0x2b444c48987132a) (w 0x3c7e3278ceb1316 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8412530502476195242009),(1,16979255381),(2,140752589668572),(3,1805979735667294212),(5,954862087519273109),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(16,1261025489527685125),(20,4650222659586080175621638772194707298239266894),(22,10330469431197724491796),(23,62871669760841434258440337),(26,990909026278645893),(27,544755279439118145865691381904),(36,1117016417478754461),(37,1117010918779699332),(40,1022569303526504009374862876676),(43,13960249479),(44,113260906021007),(58,14020088513049668362285),(77,1139516821214609553),(80,9335092931777203462169),(82,1860038327513047062),(86,127008492937429),(87,8707854109071897763973),(93,1130528863346401448),(98,837764099563708551),(101,67102983767830900373586054),(102,115760550875334794290061397),(103,1265541735216627734),(108,136354877710377),(110,3579060199205053571094),(111,6457112614906776092808),(114,7047205728644210851872),(119,170158797820741759823898041300432494010400),(121,12544200348019135275027),(122,1724912745834659862),(126,127008962437301),(127,9335083925129450070164),(128,8449478085502700003490),(137,14942159953224739758086),(147,3800452653286959759407),(148,37782842865465004040388637),(149,207993875794555023565875363844),(168,130857387475110),(169,138546787311701),(170,1031423831812808851),(179,255041944849045820856086970372),(180,51509329287318229683920247373133037572),(193,7932987261437885997188),(200,123709823770784),(206,138550613057660),(213,15238051037014467027031),(216,932341890627543176),(221,8080498149338322731155),(222,118210050556051),(224,9224371956933029675195),(226,1139528367697231896),(228,11806335077677747380245),(229,102266259734690),(230,136349240819719),(237,77380403053827703516528797),(238,62870636581021727692275848),(248,421967749017621098016838501415330152333316),(250,68007870329103000978653317),(286,7674714813513627435144),(290,3456759802112509794809503356636015011421011972),(291,122113314174702019414401056),(292,12544348973408069525524),(293,216060880781411),(295,8707894651365021622478),(296,1108003716772405311),(297,12886237208),(300,10330568516987066195975),(303,14647012062339038109700),(306,10773348923201055662084),(309,136354543165644),(316,810742502202318980),(317,1026915284316102788),(318,1026919682631049348),(321,2150190453584401461496005454520324),(322,75566055071188231870718099),(324,4612077878327770497053),(328,11363433067675876753413),(337,139104865665236),(338,819750800968704134),(339,1035923583082487942),(340,1035927981531652230),(342,1072075721353374567144484126761),(344,12544348966810663755801),(345,114362498097287),(346,7674638251220450508936),(347,1445730799080120340),(353,1000352269719303060980098236441),(359,2150158271677774314969489882955825),(360,37729248325347791434723999827214144285145443786756),(361,124807321936022),(363,8080633278769633886343),(365,250079908047615781915729231880),(367,4612122914324849532953),(368,262472306053458114634320543810),(369,140753462198417),(370,9445746390018014052488),(372,1387137825576951828),(376,6247705145133938837241673724141572),(378,3579060199205053530137),(381,105016045478050),(383,1139527816666431645),(387,102266460979345),(388,14130642845363190702097),(389,138554371768461),(390,990909030104408212),(397,124825649438156246720233486),(399,1540282755714834454),(403,28412155116929533650141204),(404,8302021209458690121872),(407,932349588282925222),(412,4612100385331395133472),(416,32038895664264827462058000),(419,950348592085876873),(425,188022595969046),(432,4501501001627026997318),(439,127008962781399),(445,1013423728363749521),(446,41543364900656515875497789603230171316),(448,37782695435645196773670965),(449,1866130252360779871084523250941964),(453,37782326446705681499455508),(467,104465886920854),(471,2892057),(472,4989982851225372839189438702731408),(475,262462330902642123870004674578),(477,155039394127890),(478,126035017979635242799349786),(481,860288146155643045),(482,68009715035036669172654216),(483,11806479192864413949969),(502,9445872497402972487837),(503,10330559509787811454981),(505,4501442454832206561312),(506,1139516821281841314),(509,1139514621251829917),(514,1153060607593291949),(520,1139540462795194525),(522,76169411036720840517574803),(526,1000352269719158940293994381341),(532,14295867528),(539,76472675441733133644497041),(541,14905446628856040898589),(542,67102135271651103778979985),(548,9335065929424517562561),(549,18135842811238431282331656),(550,702645111263600673),(556,9445602263833949544608),(557,32040223973969267557703684),(558,1139537711398584407),(559,1139548711078764750),(560,1121518367436087446),(561,887298196832829572),(562,896305396087570564),(563,950348591616016516),(564,124804368744580),(568,693271812246240726328182636550),(569,3689691126247949647876),(576,1396146124611772457),(577,990909029768396933),(579,7674566190327542120583),(580,1026937276964839556),(584,115465033909150088096833618),(590,517282369375186869726752533728843304239136),(591,127008023109777),(593,32945590051500394952376348),(594,1035945575865442438),(595,71939794170730649237242037),(597,990909030036832393),(607,15053020595190753755202),(609,923326993851793540),(611,932334193106534532),(613,986377388634980484),(614,1013429777355882700),(617,1585320401457225760),(620,1139536612759576738),(625,1035940627458949294),(628,1026942225304125638),(629,2398355975300804952081),(633,1720443783642538031),(644,121510062096436),(645,1076480171736342663),(646,1108003719927685270),(649,1139540463332327612),(651,815247201408360601),(656,9445872497403442348194),(660,8449568166842706763911),(662,1117016417277452433),(664,3209972179399069605907),(666,923325895078453383),(668,124809201172684),(679,1540282755445891091),(680,15052948535398095282194),(686,810732055700734004),(687,28412155116929533650272276),(689,1032511208379248949119349596181),(691,3468379716618840866835),(707,1491011),(710,122060220711062),(713,123709488226454),(717,12986944727088527310875),(718,14905446626656480772125),(720,118210453495986),(721,10330415388002196004872),(723,479174070493839378320782074830749304037396),(725,9076816020391130185906),(727,130302598054029),(728,9224385468831423414429),(734,139103322153120),(743,76472675527316920062967965),(746,135255434215631),(747,2515281262251981731506388558430236),(753,7859114702455671259283),(764,1135030266232471759),(765,8265145769249046364316),(766,1135030266232471708),(768,2040001),(777,1013431975707672733),(787,959372835784401053),(792,2629943),(796,51177428023221085793878941840464576518),(798,1153045214363558048),(799,139103322153165),(804,756685010740740136),(806,15436906723),(809,1387141674538803220),(810,4021840609817492029444),(811,122113314174702019414425632),(819,139103590695117),(822,139103322153113),(827,4095636594410358423596),(829,11806208975237504278545),(830,14021056788617746849869),(832,1026937276561793160),(833,124830114095222513684111382),(837,37782732329121247551463465),(840,1135012671898640540),(842,3800466176181140906009),(843,2535576054278599099717986134999084),(844,25994340200031293565616132),(845,37782141979249549630447638),(849,1639370194458083372),(856,1139536613564719249),(857,139102516387987),(858,1135037413527748780),(863,1648378493358686254),(867,127005875118215),(868,131407076245678),(869,123160269340877),(870,8052809885368284702762095335383058),(871,29319661219429147002175496),(873,1040455773166641329),(886,1927607717301207090),(897,114859759342613973703311405),(898,6287759928510736227634058669236230),(905,3468280652822214918176),(906,16980582646),(915,136899398647832),(924,37783433354946639397535773),(925,210015110283311),(926,1139547059999383758),(927,1157564209300938900),(928,250083535267882063511752671273),(929,139103590588564),(932,7748727293939270622022410609287230),(937,127008023117960),(945,11363649242107862032389),(946,945889561694426729069674815510),(952,16711950529),(955,1751936540138848260),(956,8191210140627708854419),(957,136354878750761),(958,1787965337157812228),(959,4612100396326377136148),(960,139102919499972),(961,1823994134176776196),(962,1842008532686258180),(963,959366236768223379),(964,15385147558008749203476),(965,1878069770868924493),(966,1751958533056086060),(967,11806353092076122742801),(968,3547445),(969,120960574595205),(970,19948751844240868136501252),(971,2150079032935904588249800676261892),(972,1927609368179474524),(975,1153060608197230779),(976,3350799),(977,11437445232199360462895),(978,3481873),(979,15238050989730165088281),(980,4612122919274463871008),(981,1769972931565568044),(982,1139542110049312935),(983,619044981234851520566003335322),(984,1585320401255530525),(985,11806353092076257017881),(986,17614238560735380151424580822902341649),(987,3350807),(990,3449113),(991,1031448574247477381),(992,3514649),(993,3547417),(994,4340851632354503067912448912916500),(995,3219739),(998,3318043),(999,3350811),(1001,3416349),(1003,3514653),(1004,3547421),(1005,3318049),(1007,3252517),(1008,14647097636781151133702),(1009,140752992198832),(1010,8117526762517664342163),(1011,18135916674775919785852948),(1013,3449129),(1014,16644784337),(1015,135252212474006),(1016,15238595925285077114912),(1017,14352044320389790793794),(1018,14499618272979467206722),(1019,1783483730447679532),(1020,4612235510914549817373),(1021,1819512527466643500),(1022,1842030525603495980),(1023,14942340130748496445506),(1027,11252991316006586122306),(1028,124826092304153396034289690),(1029,1878068121400131634),(1031,1873533183275270176),(1032,3579082729299831734292),(1034,15348127941031868137489),(1035,9150544413602230616196),(1037,3449143),(1039,3547447),(1040,2251609936497299083896645445173292),(1041,3456759802610970293228846808983953707041439748),(1042,1026918033095172228),(1044,9335174033409303806120),(1050,3547457),(1051,32040297760945562395926534),(1052,37782916796576829731733536),(1053,262474421489161483201370275844),(1054,7674638256168252850309),(1055,25692699239116721896062996),(1056,3252585),(1057,16980418723),(1058,232759023736076107084845989908),(1059,2990417),(1060,17613609744135223638407868587557593094),(1061,954843394345042004),(1062,864771401797632064),(1063,14610298737421724516418),(1064,1134987379439861884),(1065,963850593599782998),(1066,819735405523927094),(1069,1783469987894755344),(1070,1035908187637710950),(1071,684627416702812184),(1073,1878051627853299732),(1074,1117016417478811854),(1075,1531274456545517588),(1077,3468402264857574031380),(1079,1108007568553975958),(1080,1531274456545263635),(1082,1008886589873487968),(1083,1391681010844213277),(1084,136354743509033),(1085,569517103277352646072343863432),(1086,123314344738325600836091970),(1087,100615851286676),(1088,657604719426961424),(1091,11806208974138261053457),(1092,3514721),(1093,4612068860133533679645),(1095,127008693756039),(1096,3416421),(1097,2398355975300804935697),(1098,3383655),(1099,127005875339414),(1101,9335065928322052685958),(1108,232759023736076107085114449942),(1109,51177427936563469212387987540404125700),(1110,116011228913830),(1111,51177427936563469212387987541813526534),(1112,1860053722890649650),(1113,125908377272456),(1114,125909182619784),(1115,8412530547011919970441),(1116,84122774085648),(1117,136354073264332),(1118,125909181988997),(1120,130855843242033),(1121,1116993323170717828),(1125,1153027620096721056),(1126,84628386433217748785111057),(1132,702640713217089569),(1133,26297272815874931079487513),(1139,4612109404625277739030),(1147,959366236701008005),(1149,1013427027905618080),(1154,2072825),(1155,1139534415615606868),(1162,623989487689469876103349305497),(1165,14228578388),(1170,88515182559248),(1171,7859069664260307075112),(1178,11437445242095434915881),(1183,9076798001593970114583),(1184,959366238378991749),(1185,74356280534699279129976981),(1187,139101174259764),(1188,824258248953725061),(1189,15200572009439448866836),(1190,1012719580152844817852717539348),(1192,7121289985950399873177),(1194,734167012603887640),(1195,54407417829810946884247607),(1196,1153045214430683343),(1197,1540284404713701427),(1199,26297272838396777641328665),(1200,8191210155471317213326),(1205,96725429056282854917668884),(1208,136900472733736),(1209,123709488275639),(1212,959372834039341206),(1217,1139548160719028412),(1218,55314555042511816999641128),(1223,67103315912816914985099409),(1224,29319919527907518755242016),(1226,136901278269492),(1228,62871706577752443885592712),(1229,1153060608197550268),(1236,8215069155850231684807248299835396),(1240,8264843959344669401113),(1247,4612109404625479065625),(1251,532369531816794499237045960839),(1253,103366241173637),(1255,1026924081684324520),(1256,125351238328361),(1257,14899929223),(1259,32039670540121858879045636),(1260,1335320),(1262,136349240836228),(1263,16912449632),(1264,27808430103891370167156756),(1270,11363649245956354228265),(1277,12618009843414642122777),(1283,135802303979684),(1288,1035945575865442471),(1292,125908377051269),(1296,10330568516986596392967),(1298,1396149973305188390),(1300,12618036870511105556559),(1301,13893157000),(1302,309514329740841444447195701270),(1303,99517413433477),(1304,1107989974220185750),(1305,6641530511650326749316),(1306,210015110283326),(1307,1540282755446382614),(1308,12544240884268098854917),(1309,26296424243129542303227924),(1310,28412966809682178847457288),(1311,108313439240333),(1312,11363577188362316300313),(1313,11363577188362450542617),(1314,3383639),(1315,3383607),(1316,65894242622850078675615876),(1317,18740379584583234373206036),(1318,25691961310803128658108438),(1319,3416445),(1320,990912328840544404),(1321,37783433354953239219109920),(1322,37783433323428041827393568),(1323,3579091735398031007769),(1324,130857387319462),(1325,118208238657671),(1326,1139527814586015897),(1327,1441187618040913952),(1328,1589822349669490710),(1329,1544786353395785750),(1330,1540282755446104086),(1331,138003474981012),(1332,1396149973036736534),(1333,864796143829500051),(1334,84628386433217747979804692),(1335,3383679),(1336,3137917),(1337,4612122919272450531357),(1338,6936791011218812985484),(1339,954847243776589908),(1340,117112082432133),(1341,117112082702469),(1342,11363757328498918924313),(1343,194071185047614),(1344,1067469668241670228),(1345,123707340300424),(1346,106115691282594),(1347,106113140965512),(1348,990909030104211609),(1349,114362363879569),(1350,1153045214095081632),(1351,869298643609600157),(1352,136350247157824),(1353,2531613),(1354,37783433323410446352719904),(1355,1040435979809603719),(1356,29319919505397767626555414),(1357,4501501003276764282912),(1358,4058720597062372016160),(1359,4501428928088392564768),(1360,3449141),(1361,689133215487361088),(1362,31132976094333447778410525),(1363,3691760066859960709648300724723737),(1364,3416405),(1365,29319919527918515348176916),(1366,62870636630565721706995752),(1367,29319919527919614859722784),(1368,1720442134777831503),(1369,250093206785087918140614320157),(1370,11400380605617169367072),(1371,1878030185027371028),(1372,127008023134358),(1373,210015110414430),(1374,1927609368179343420),(1375,3449173),(1376,1866192158128120523177374324523020),(1377,37782658519626953905217568),(1378,14094852763866106617878),(1379,10330361346456203501573),(1380,29319587432472643843104788),(1381,120960574963917),(1382,210015110414398),(1383,10330415394599735599109),(1384,2040023),(1385,4612122918174616682528),(1386,11806208965891655467037),(1387,1720443783441031223),(1388,3137857),(1389,15101116552),(1390,4058707070319363227680),(1391,4501500985682430394400),(1392,689133215487098908),(1393,7010469897823791005838),(1394,1445688469291827220),(1395,689132662241525788),(1396,135802303979668),(1397,6936846558568276579038940627583052),(1398,120960574922900),(1399,1441187618577842208),(1400,936844940499099784),(1401,8191061518541202309262),(1402,140752589652128),(1403,11363577185613537116185),(1404,981899629007347752),(1405,6198795141428650868776),(1406,2039991),(1407,1116976830227316788),(1408,1153060608197492924),(1409,1153060608666992819),(1410,262470492037476332793191841836),(1411,17181909207),(1412,17181909175),(1413,103366241001619),(1414,117110606307475),(1415,968383332164452484),(1416,1107986125593690175),(1417,240186059803931909357631078412),(1418,120960709206164),(1419,1013428127954239645),(1420,25388807397082652290990086),(1421,14647106643980540108804),(1422,15089733919008555704326),(1423,1139536612759666850),(1424,9334863232799689334808),(1425,707149264069992583),(1426,1139527817807241364),(1427,13758939272),(1428,105015844151461),(1429,3416373),(1430,14094852760018017280087),(1431,2793781),(1432,14094852760017815953495),(1433,135254360342663),(1434,117111746961555),(1435,120960574726291),(1436,15369674915),(1437,3514709),(1438,1013427027301343385),(1439,1031448024155627655),(1440,8301994186211859808392),(1441,123709488152729),(1442,210013231210558),(1443,1153060608801546448),(1444,139104194699489),(1445,116010759012502),(1446,210013029646387),(1447,7010483406423381401742),(1448,9445872500154973159629),(1449,15384967400829514850324),(1450,1107986125795016852),(1451,17614360247762339142214889415664353284),(1452,140752589652161),(1453,1153060609405452476),(1454,3468379728164182761491),(1455,1860038328989499414),(1456,84122774044758),(1457,703187724824897537175839735820),(1458,968374537346662550),(1459,118208439959606),(1460,106114214838408),(1461,2398346975799809458208),(1462,3121461),(1463,4612122896731656658969),(1464,4612122897831369613337),(1465,1391681012522254396),(1466,37783433282875301464145940),(1467,11806353092076122857501),(1468,2398346975800010735636),(1469,1711436584387518493),(1470,2040039),(1471,117111746961556),(1472,720660063086346385),(1473,208915598639164),(1474,122406949352292283289100309),(1475,4612235516961863745596),(1476,37782326356633689086378022),(1477,1396151622304153638),(1478,2398324455052759318560),(1479,2398346975800010784800),(1480,4612235510912603635741),(1481,720662262310830213),(1482,125909249728676),(1483,4612100396326712680473),(1484,1445724208050700348),(1485,14631444613),(1486,140744938332241),(1487,841892317581220102634742194196),(1488,274854729019115366590001463342),(1489,12618036868861837647879),(1490,3449175),(1491,3137847),(1492,4501428926438655279142),(1493,60147527905544420282515464),(1494,1711498158918287452),(1495,1139514621721690274),(1496,136904298954912),(1497,37783433305411993916276796),(1498,37783433305410893599178784),(1499,1387141674270367780),(1500,1013416031178473632),(1501,100617461989524),(1502,106390084249001693230407705),(1503,139102919516317),(1504,614084758006532751171349880980),(1505,1396149973036736550),(1506,25388475337674377253666820),(1507,9482657902458339401864),(1508,4612122915424361177113),(1509,140750441693341),(1510,1031424932129742981),(1511,32947139744644019507281964),(1512,6235720156972484821020),(1513,136349710696585),(1514,3121495),(1515,3514711),(1516,968378385771675814),(1517,1116971878934913049),(1518,3579051193653321211912),(1519,4612122915425703477313),(1520,1396151622304178214),(1521,1153051260939264175),(1522,67102135271651103980306574),(1523,12544222866021097578525),(1524,1153045214095081665),(1525,17249050688),(1526,1013416031312691357),(1527,29319919527907518889558048),(1528,1026904284836732952),(1529,864775251229179968),(1530,37783433354935644885319712),(1531,19647332235247982129479712),(1532,19647332235247982129446932),(1533,37783433305411993916112928),(1534,77380550641284494938177735),(1535,1544788004811014176),(1536,1445724208050831420),(1537,37783433354935644281241632),(1538,28412966863738020437475350),(1539,851279847053607069),(1540,1035953268821663768),(1541,3121493),(1542,567044848352607465658708041748),(1543,114860497212360430753120276),(1544,29318849481636657039179805),(1545,14020088513049668583493),(1546,14942340134597927993410),(1547,10330613552982870114321),(1548,130855843790957),(1549,15385147574503101579341),(1550,1531305793096949828),(1551,103366375415972),(1552,15237573608719084118071),(1553,14610298741271156064322),(1554,1040453574143000708),(1555,869298093987987519),(1556,475423382946137693177195593753),(1557,37783433354950489835978772),(1558,869298644079460514),(1559,1153027620096721041),(1560,37781330218942360132517910),(1561,1711436584052219964),(1562,15385147560759206117436),(1563,215419702752330945951726510088),(1564,99517749108884),(1565,11363577184513824161817),(1566,71333560125763489279221905),(1567,3457034751261902909926668778704163414525231110),(1568,1860038327513047078),(1569,3579060199205053571097),(1570,29319845686869884097691656),(1571,32038674262801896899411984),(1572,31133308234798268361678855),(1573,864776896871931929),(1574,18740379517029239962648584),(1575,15237402456538739040278),(1576,1265558230038773780),(1577,869298094457880736),(1578,9335183031809378451618),(1579,117108257243269),(1580,3800421137435417001991),(1581,1540284404713824326),(1582,1040449725516660871),(1583,12987070831177568067609),(1584,127001042673703),(1585,75263823593770421912248452),(1586,27808430166941764950343700),(1587,4058720593213074628633),(1588,176480005619772),(1589,4612100385331260874784),(1590,10330424401798990340103),(1591,2629913),(1592,1445673074249875476),(1593,3579082729299630407712),(1594,1139547059999326365),(1595,115456917238169915588354092),(1596,7181353014),(1597,11437445226701668032534),(1598,117112081981461),(1599,8191322748762079862938),(1600,32040297760945562395885608),(1601,127008962699471),(1602,25569353822),(1603,62870636653085369849487502),(1604,1878069769794920477),(1605,7674624745369370738828),(1606,1031445275242373253),(1607,1108003718585311410),(1608,963862685744357416),(1609,7748434238013413949587),(1610,117110270566547),(1611,15790975927630359339028),(1612,1445708812874547232),(1613,29319845686888028522807328),(1614,15385147558008749203492),(1615,8117553784115428565140),(1616,84122707042440),(1617,86321931665556),(1618,76169411045732989051043988),(1619,9150584977888808198276),(1620,1108003718115508287),(1621,19647332212727234408218646),(1622,1013430876867526816),(1623,4612068869480255070237),(1624,11806479192864883712025),(1625,92919269892244),(1626,68725181423645),(1627,4612172453921891459101),(1628,1153027619626958993),(1629,6715317487940734992405),(1630,12544348967910376710169),(1631,1153060604975915181),(1632,4612068869480053448724),(1633,1035953273653952553),(1634,983009018435182895615164186628),(1635,16712122593),(1636,1711436584253612092),(1637,102770058275970783923052564),(1638,1117010917370028164),(1639,64079746868077093224218708),(1640,74356280534697629862477956),(1641,10330559516384881221654),(1642,33551491928950896100589612),(1643,91819959591047),(1644,1153045214095057056),(1645,1153045214095073473),(1646,123709756547225),(1647,1153045214095073440),(1648,1153045213625295005),(1649,87971467567237),(1650,4612122919271846379549),(1651,87971199107205),(1652,117111142907997),(1653,2040033),(1654,12987070831177568526368),(1655,20771337599841348607198328976205774877),(1656,2150158270771006118239079124811820),(1657,37783433305411991298613273),(1658,123709957873817),(1659,9224227824150620029085),(1660,103366240837765),(1661,8117414171977224265876),(1662,1153060609606852796),(1663,841874186793285181288087199826),(1664,126457595928741),(1665,959382182505652377),(1666,636364051456599911014700556424),(1667,1535796200598241372),(1668,124807187701924),(1669,124806717800596),(1670,633894821650741259777816928425),(1671,12987070831176427241489),(1672,1013430327111630998),(1673,127008962699430),(1674,1040432131183132807),(1675,2040035),(1676,936845490254913671),(1677,14020088513048594579485),(1678,1139536064413335652),(1679,1031423832416747653),(1680,1108016912255041711),(1681,1107986125795221654),(1682,563003284097785885),(1683,1040435979809603759),(1684,1040435979809628310),(1685,8301827554674377588872),(1686,1071978770998018193),(1687,63144820938417279697267733924419911684),(1688,6494006103054195196039),(1689,1139516821281816738),(1690,1121500773102297223),(1691,15369781453),(1692,1153045214429700129),(1693,7859128224801036189853),(1694,1153060607929049303),(1695,14020592917858610585653),(1696,37782068102216657152507933),(1697,100616052613268),(1698,138555177050236),(1699,10330469437794794242065),(1700,9297978754048064987190),(1701,1121500773102297238),(1702,76473265944715673285705885),(1703,968371786755506323),(1704,118209647976595),(1705,11806479192864682352657),(1706,25994340335139282386731012),(1707,12986944723789791100945),(1708,12987070831177568362525),(1709,106115355779234),(1710,74960115813791545119973398),(1711,436899197338763296),(1712,968380035039117478),(1713,1396149973036507155),(1714,1117010918041362486),(1715,990909030104211613),(1716,1585320401255964704),(1717,29319919527918514005606420),(1718,74356280566225577106915463),(1719,138000857333908),(1720,29319919473846178935898120),(1721,36876296074709370749034521),(1722,139102516822221),(1723,8523395679381877997718),(1724,136354408882380),(1725,9150693064279865262230),(1726,1139547059596730551),(1727,1139536614907093149),(1728,981897982156210240),(1729,1720545485649223727),(1730,123707340300436),(1731,7674638256169058181253),(1732,62569032400989367489888392),(1733,779215654804922503),(1734,9297978721614351212598),(1735,12987070831176964505632),(1736,208924121587772),(1737,32038858784290777862602780),(1738,208915598762076),(1739,118211393142934),(1740,1711436584052072507),(1741,1711436584052023325),(1742,959366236432547868),(1743,136353871487108),(1744,210014908588079),(1745,6896281739058667973788143892611076),(1746,210013029539887),(1747,609131486839668140328570896516),(1748,32039854998555396720312336),(1749,981902929958592674),(1750,940931148534558564588571697184),(1751,11363757328498919055401),(1752,9150305720622888706064),(1753,15504023757),(1754,2398346975800010866710),(1755,118211795656837),(1756,13023815693936053395461),(1757,25636462686),(1758,210013029621815),(1759,63472786966907651102848931733105393708),(1760,130857387704535),(1761,108864805675144),(1762,14094897806459651350560),(1763,1441220604597854240),(1764,13758505093),(1765,959370086870941849),(1766,127008023158934),(1767,2535563672459985595237813312790574),(1768,779210707002597512),(1769,8302034753246813429788),(1770,1720442134375030846),(1771,495449840583925815),(1772,76170591758968490734878868),(1773,4624914339080907636745215457599633),(1774,135254360342735),(1775,932341890627543180),(1776,1026937276561686660),(1777,136348636086288),(1778,269902968788186869195566759980),(1779,56497869158021764166160151371535556628),(1780,14020088513050138124341),(1781,92919269892246),(1782,14905446628855839596585),(1783,118211594346631),(1784,69218862436280206116585609),(1785,981902380337037398),(1786,1153027620096893104),(1787,9150521906049991196817),(1788,13288743047),(1789,140752589545632),(1790,208919893876828),(1791,13960265861),(1792,1135032458745274409),(1793,36875705778900111823470621),(1794,19647332235236435579551764),(1795,810732054760554512),(1796,84122774044726),(1797,1035953271506206761),(1798,255035295425001063863829135382),(1799,117111143178387),(1800,136901277679641),(1801,29319919527918515347783700),(1802,1121520017038639249),(1803,112713230590085),(1804,123615801299356177391607829),(1805,936844940499099788),(1806,87971199090704),(1807,136903559659574),(1808,1012719580079057849254460727304),(1809,16980582583),(1810,1035950524204638342),(1811,99516540985477),(1812,756688860172288040),(1813,1010196854899879905402200621122),(1814,56497869158019043824780075127055523860),(1815,1153060609606852828),(1816,114852565098902885036040252),(1817,125907840303268),(1818,140752857964720),(1819,29319919527919614859411478),(1820,8117504253867792375965),(1821,999917328870596761),(1822,815239503753126021),(1823,7010550965915685666961),(1824,968382783818088601),(1825,122060220711091),(1826,14905469169393964777511),(1827,10738671751),(1828,10268844167),(1829,6678478047391455019048),(1830,66796730625444760787353622),(1831,529889116310689490254967406624),(1832,87971199090823),(1833,33249039131141550303870998),(1834,309514329740872988338164072470),(1835,810733705035423879),(1836,125909249466541),(1837,139103321694361),(1838,10330559509787341668357),(1839,1108003720128938134),(1840,6678478045741919027240),(1841,7859128219301800099880),(1842,136904298971296),(1843,120960709206212),(1844,1139528367697477686),(1845,125908847075538),(1846,140753327890608),(1847,1031424932129906845),(1848,1031423832416821381),(1849,29319919527921814218211350),(1850,4612122917624860639254),(1851,125909249327237),(1852,846776246755074181),(1853,12617964804669589348377),(1854,1387141674270367764),(1855,1396151622304153622),(1856,18135842874288826065534996),(1857,15385147561308760498229),(1858,120960574963845),(1859,3579051193653321211926),(1860,1724914394565255200),(1861,12986944727638283100185),(1862,10330613566177009647636),(1863,41407996965785061592080406),(1864,12544222866020157857817),(1865,12654903331561725681686),(1866,7563957791726800871560),(1867,16711950519),(1868,120960574529669),(1869,11806353092075787296797),(1870,1013431976714698897),(1871,15827743311141397766173),(1872,139103322226908),(1873,123709958095008),(1874,4612068860134003310621),(1875,1711436584052072477),(1876,139103590686896),(1877,5903665252851260727429),(1878,125908377288852),(1879,11363577188362316300317),(1880,106113140965524),(1881,41542878107970445532528149560772698246),(1882,8449626707038980866180),(1883,92919001432212),(1884,9335178530960543547549),(1885,54710461067571678857928765),(1886,123709823836317),(1887,127008962683044),(1888,129757741752484),(1889,815235655193903188),(1890,84122707067025),(1891,36875853429412795251048468),(1892,1400686560898859058),(1893,139104932782273),(1894,11843246591219194896409),(1895,117112082899092),(1896,237502900961340),(1897,19647332235249081641074710),(1898,1445708812538994720),(1899,11363649242107861958661),(1900,11806208974137992618001),(1901,1108007568553951367),(1902,8080633258976881049740),(1903,9076838537839242788999),(1904,16711950551),(1905,139103590695076),(1906,120960574529683),(1907,3136189716049103593478),(1908,17181909203),(1909,31133418915278655752429609),(1910,14093875475599671697463),(1911,139102651064525),(1912,1139527817807241369),(1913,1139528917520195737),(1914,123709353599109),(1915,11363757329598631878676),(1916,13893140616),(1917,720660063086346375),(1918,14430101639),(1919,1720497661591167031),(1920,8191286718314249896071),(1921,11806479192865823236121),(1922,15101255815),(1923,9187478468785342161058),(1924,125908376821907),(1925,968373436022988947),(1926,125909182669013),(1927,125909182128261),(1928,37781330218940160975044630),(1929,1013431975909367965),(1930,1396151622304178198),(1931,11437373174605322559513),(1932,140751381332143),(1933,127008022667411),(1934,8412530547010913353876),(1935,75263454501238769762213940),(1936,945889556972060246200029601814),(1937,125908511531215),(1939,11806353092076257116189),(1940,135254628819094),(1941,14942245541958624911366),(1942,13758922888),(1943,1108007568822427798),(1944,1265564827444174880),(1945,8449559153044570308740),(1946,15101100168),(1948,100616052613255),(1949,1013427028241186973),(1950,123709823656081),(1951,7932955736241568268438),(1952,67),(1953,16711868599),(1954,117112082473093),(1955,7896021699202881994838),(1956,123708212846745),(1957,959366238378950809),(1958,108312164221061),(1959,58035486812987758201766036),(1960,1116972981131706408),(1962,96718677692073663508422681),(1963,462804790350093481308189430282135533568004),(1964,67102504206532578171371670),(1965,15237433991081509568534),(1966,959370086871089305),(1967,139101979811997),(1968,8301958157414907936913),(1969,4612122903329062166566),(1970,7895967656007152246870),(1971,92919873872017),(1973,140752924811429),(1974,104465886945415),(1975,15053034108739421585474),(1976,262470492037476332793527459884),(1977,4612172460519766794272),(1978,28412966863738020437499911),(1979,4612181467719021535264),(1980,9150305720622889713796),(1981,8449568151446926557316),(1982,309516142797443911269879291952),(1983,7600914342913118437519),(1984,14020088513049064284205),(1985,123709354033357),(1986,37781330218939061262123040),(1987,118211795779732),(1988,136351724003460),(1989,127008962420909),(1990,1540340480276619286),(1991,139100368904339),(1992,136349710737540),(1993,995412629462950021),(1994,8301827550826086908040),(1995,11363757328497979400217),(1997,139102516584605),(1999,106397868775004646683181072),(2000,125908511531156),(2001,549495783079452719),(2002,1400686561704026167),(2003,9261373532570748764310),(2004,567044848352715553701045698645),(2005,1121513417351659673),(2006,1720443784515035223),(2007,4612122914324513988628),(2008,1153051262415405230),(2010,707149264069992584),(2011,1013406683718885509),(2012,123314344747336099095494722),(2015,1153045214564941984),(2016,1265563178176782358),(2017,28412966877236173258014740),(2018,56494056015493839418056447216622551044),(2019,1153060607593193645),(2020,1108009218089869462),(2021,1116978479696093205),(2022,1026920777511256105),(2023,968373436425642131),(2024,8301994206003068993669),(2025,1008890439305035872),(2026,462799306899207946952516221462738133770261),(2027,8449613206687674122437),(2028,122060220211335),(2029,108814761197036376934490153),(2030,986405430476644500),(2031,8302034749398522790045),(2032,262472003526792244406432153644),(2033,11363577188362718978073),(2034,19647332235249081842376729),(2035,1022438075987951764),(2036,1157562007659970644),(2037,1116979029519540358),(2038,8276094660117651752209828521984032),(2039,274842637694658682617046548484),(2040,138555176222774),(2041,262463237744553761983627837444),(2043,8412679160296561352741),(2044,96768365985945),(2045,8707899145068238733486),(2046,140752589545625),(2047,130855843766437),(2049,93092785694959711948185629),(2051,15369609380),(2052,123708212715665),(2053,140751247114413),(2054,1139516821416157346),(2055,1135030266232430748),(2056,122060220588179),(2057,1153060608197394608),(2058,64383048216109430539526196),(2059,11363649242107862130708),(2061,923334141616988300),(2062,37782510954693660795731988),(2063,37783433305411993446514748),(2064,119687567288493311217205314),(2065,633883637795466583818462560413),(2066,11363577191111095369757),(2067,120960574496901),(2068,1022421581635739802),(2069,11437373172956055117849),(2070,2150098842696874520912291057254404),(2071,12953264263),(2072,9076766458802244731033),(2073,87971199082632),(2074,11437445230550093045801),(2075,14020088513050138288205),(2076,12953485364),(2077,959354691828908165),(2078,6973432263148120498208),(2079,15237433991081509568537),(2080,4612122915424159850521),(2081,12986944728738600443921),(2082,15089914069593136472110),(2083,129757741858853),(2085,15385134050510213890067),(2086,720662262310944901),(2088,959354691829022867),(2089,11806353092075787198481),(2090,15089828501747556081668),(2091,12282175633),(2093,1819512527936544812),(2094,1153027619761291424),(2095,15385147574503235821645),(2096,13023838211936069525533),(2097,8523364153084907806882),(2098,945861454759803814366654505012),(2099,7748456756011550802067),(2100,118210453250184),(2101,3813571725788089097428966604677465285943738412),(2105,14094852772111974023247),(2106,139103322210457),(2107,12544240884268099321933),(2110,115461750888668854173417566),(2111,1720442135247331383),(2112,1139547060267884750),(2113,1711473419906539573),(2114,93091014645392451370721300),(2116,11363649248705133256724),(2122,11363487112520941248532),(2125,864790644996120640),(2127,210013029638203),(2132,139103590449316),(2135,1711436585126035507),(2140,1639370194458083389),(2141,2211045117290069552543043917684791),(2143,981897982156111924),(2144,104465886920839),(2145,14905446628856175190060),(2146,10330613552982870097937),(2148,1035947774888738918),(2150,981897982156013608),(2152,6308091860250353609142682482032660),(2153,59243416400319521383055493),(2154,14020088505352482988085),(2156,14905446628856040955950),(2157,6198808639032118452264),(2160,88520954478620),(2161,88520953921552),(2162,756693258352263196),(2164,10330320810210796642311),(2165,102266461036706),(2166,6862949995027451101320),(2167,783720904035377307),(2169,1031427681043259561),(2170,105015642783906),(2174,6678405983748827086872),(2176,1062184593820167800035664404501),(2180,1008906931979452512),(2181,15089819494548301324294),(2182,100617059377302),(2183,11363685274753373192237),(2185,14094753691269427855407),(2186,139105067114692),(2189,33248928320056223494045713),(2194,1108012517094187174),(2199,3579060210200840953878),(2201,3579060210200840953881),(2203,6678505071188846551193),(2204,1026937277165666436),(2205,2535563671855448907461402672087084),(2206,1873531533537984534),(2209,1035945575193837702),(2210,309514329408786528776199782420),(2213,20771398479259925756917312190813782062),(2216,17614299400537759427590288122937810964),(2218,135805055565988),(2219,135805055344773),(2220,4612122915425703395350),(2223,1035927981732978822),(2225,1117016417277452492),(2226,37782510945686460199043127),(2229,19647332235236435579535368),(2230,227807264501402406704774324244),(2233,3579082729299831341076),(2234,29319845718424220560728084),(2235,1540353673946374166),(2237,1139536614907412644),(2238,15503843494),(2248,9150305720623023947792),(2251,125909249466501)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2675589 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x182c2ae8deb12ad 0x2bf438b897f22ae 0x40e44c08f1f131a 0x26542e18e1111fe) (w 0x26244c38ceb1316 0x2b9c7da455d95a2 0x151c2b24957923e 0xc2477645658b86)) (q (w 0x8c42e180cc8613 0xc2446f8e0712ae 0x2bf438b897f20ca 0x262c81c8981132a) (w 0x247c70888ff19d6 0x3062066cad11312 0xf24399850f21d6 0x293c38e84b5217e))) (q (q (w 0x14242f081df03aa 0x40542ba88cf03de 0x1bd48328bd11d6e 0x4f45bf86ef0de6) (w 0x2542ae87170ac2 0x262c49e80cd12c6 0x40e44c0899519d6 0x384447f8ad11312)) (q (w 0x2b4c4c440cd923e 0x26041f1821115a2 0x265406685cb2072 0x3364c98ceb1316) (w 0x2d620eac4a30e6d 0x2a464541df8ee6 0xf262e58e8a83df 0x3c3c6808f4904f1)))) (q (q (q (w 0x18d2284d00708ee 0x12762e583e3093a 0x171c31584d50e65 0xd7c2a08d188abb) (w 0x237e108849c8c57 0x113a47fcd051859 0x273c6ad491f86be 0x24f61ad840109b2)) (q (w 0x3bda4abc767168d 0x30b406649638246 0x260629e8d0c92ff 0xd941ed8ab5070d) (w 0x176c2f58df2930f 0x100620080cc9313 0x27c24c5cda50681 0x76470d498d8b8a))) (q (q (w 0x7fe060821f03fe 0x2d524c9c76716a1 0x299476949958de6 0x273e10b8e930c16) (w 0x2a3a532c5e1193d 0x2ad610f81d91c7e 0x1d646f485031bc9 0x1e4453788c9146a)) (q (w 0x10c45474b47901a 0x14d610f853496a3 0x31725acc5e50905 0xdb48164bd182f6) (w 0x31761b88f4a985b 0x322e305907315d5 0x327e4ff815313e1 0x1ccc39b84f30945))))) (q (q (q (q (w 0x440446388d311ce 0x27ea251c60b10d6 0x170c2b44d058ce6 0x304e609856e9a1b) (w 0x3eba5c3c71d170d 0x170c8ba4d19823a 0x97c6114da5823a 0x36bc5b68f809bd7)) (q (w 0x30ac26a86a29b5f 0x4744354df39556 0x384619182a89c0f 0x2ada71fc6eb18c9) (w 0x334c8a287bb0dd6 0x335433b4ab7823a 0x3a4e305901c9d17 0xf5418c804f1fe5))) (q (q (w 0x44409283f307ce 0x1c745698f771c6e 0x151c3058e9318e6 0x1b941f94c738b86) (w 0x3e5a75bc60b1c6e 0x185c2d8487790ee 0x195626d86548b63 0x3bde1f485d116e5)) (q (w 0x12b2576c5e515d9 0x14540fc4f1f892e 0xda4825451583fa 0x3cde24c8dfe9e4b) (w 0x1ad27a4c1890b25 0x186428c44ef89de 0x1cc2d146b58926 0x3d2e1aa900a8b47)))) (q (q (q (w 0x11e623c808b1e69 0x3d4e32085a50c85 0x3da602a8053074d 0xe32313c6270199) (w 0x2a3c67d42f385e6 0xd2611083491ab6 0x135429188470d45 0x2cdc3c98466908f)) (q (w 0x67448c47938aea 0x9ce1398e7899f7 0x3e062e185cb1251 0x131a7cccdab0b29) (w 0x134c2eb4f9d8062 0x1a5e2e386969f5f 0x109e3d58827084d 0x9244308a6f1f59))) (q (q (w 0x2e944ad8384904f 0x3eb446a88d10f22 0x3ece1e68fe292b7 0x91e52f90d9048d) (w 0x3ed63178c9d1109 0x922601c71d1805 0x12140074fbb823a 0x3ef63738de8890b)) (q (w 0x27ca6a2cd451415 0x2db46f44ff58006 0x29fe53f862ea003 0x1612638cc710f65) (w 0x63c6154bff97fe 0x40162e1871d1ee6 0x6a2805c54f0d99 0x1ff24c2c1a3130a)))))) (q (q (q (q (q (w 0x3ef41c3501987c2 0x2cec3c888c71f7b 0x2e5a816c3dd10d2 0xc49550398b66) (w 0x1fe409550499252 0x840ca8a370dca 0x153c44687c31c6e 0x85c3178883148a)) (q (w 0x4ae2168d268043 0x1d02000c0010199 0x10b61b383cd0836 0x3b62693c20f19c9) (w 0x2302572c11d15ca 0x23066588de90d6e 0x2682825c601136d 0x14f4172504f95fa))) (q (q (w 0x41663fc892085cb 0xb7c08e91731369 0x209c4da50658b86 0x4012413c2df023a) (w 0x41944138aab173a 0x15f42e1811d0a8e 0xc6433b4b9d8c16 0x105c0c48d4aa00b)) (q (w 0x51466750658672 0x2b6451a4ccf9252 0x41b63058ad99eaa 0x2b4a773c04f1dcd) (w 0x9240a9506f87ba 0x332424e50718006 0xdd409b8394893b 0xee61dc8b049993)))) (q (q (q (w 0x684755807708cd 0xc7e302831ea0f3 0x1a6a83dc889192d 0xc0a989231896) (w 0x3c7c984828d37 0x293c4198dac8907 0x36b61f087bb0f82 0x12d2618c4191861)) (q (w 0x54625981510a16 0x2fe4013810d0d31 0x18044d9450b9822 0x422e1ee9164a10f) (w 0x922382c04d0e09 0xf74554912f1faa 0x161c7769165119e 0x9262e185470732))) (q (q (w 0x3c527eac3e322c9 0x2e0c464881f0e0a 0x42361ee841f1ec6 0xd941cf87050739) (w 0x423e67589b68e0b 0xe8a7facff513c9 0xe642c3839f185a 0x2d0e24c8b42873f)) (q (w 0x1a8a156c3650559 0x228c16583330e82 0x137c28187ff1742 0x1cd456b87590b32) (w 0x232446a8b831b22 0xe642c3871d055a 0x365a165c3dd06ca 0x15547ee459982ee))))) (q (q (q (q (w 0xb2e20f82ca8e83 0xb2a1c8c3910199 0x84456442cb8e5e 0x207c72e8d2e9593) (w 0x21cc41588bf0f72 0x107c0b08e7b189e 0x39741cf4c2d8a8e 0x29260078a48873f)) (q (w 0x25f2697c41f1d6d 0x85c6974d91a1b6 0x14c02e81509a5f 0x1766c8896680a7) (w 0x5464da83e31255 0x39c07082fd016d 0xbf60b08d2e816f 0x358c63683ef1fe5))) (q (q (w 0x207c3e18dc714be 0x107c1cc8587106a 0x292600a8a489a5f 0x364630285b91ce5) (w 0x6526cbc71d1721 0x2f244f141c98392 0xfbc8858cc49cbb 0x33161cc858718da)) (q (w 0x39ce085811b1ead 0x2fe22d3c20b0b4d 0x8bc66c4e7b879a 0x3d5e16f89e299b3) (w 0x3c527eec6011369 0x38c27d2c71d1f4a 0x16cc6354e318b8e 0x20b446487029fe7)))) (q (q (q (w 0x16ec5958791168e 0xe642c38a430b9a 0x2d1e20f871d07ba 0x2fd47c2869d208d) (w 0x2db473e4f8587ba 0x2db608a83e90e6a 0x411e1f3910f0e69 0x3b92848c6f30e2d)) (q (w 0x6042c750938bd2 0x40e431d455b8ab6 0xfa45b98a7ca073 0x107c78850978ba2) (w 0x291453784909e23 0x378284cc8610923 0xb1c13691391422 0x284604a8b7d1ff2))) (q (q (w 0x15d27fcc5f51d31 0x427639485df1d66 0x702850c3071079 0x3320e0c5590c3e) (w 0x10ac67b50a387fe 0x2f0a1ffc3ff06e6 0x372c066442b903e 0x5841058e5299ef)) (q (w 0x29b447e4dcb8c16 0x3ac2729c10515f6 0x4f45bf4eb182ee 0x8dc1af8998a14b) (w 0x26660da8514846f 0xe8a4e5c9cb0199 0x14f45f450a7851a 0x124c2cc4be98ee6))))))) (q (q (q (q (q (q (w 0x386670c84be8b33 0xfd622b83f508a5 0x1632229ca3904bd 0x47471650ab8302) (w 0x247402e8d40a15b 0x332858c72f12ce 0x1741ee90b38292 0x264a85ac9670e5e)) (q (w 0x7c3ca45378a6e 0x6540cd80f1008e 0x1f0c3ec8b6303a2 0x22246488c5e8f2b) (w 0x182462f49939066 0x1f0c6d68b05111a 0x58420c8e531b22 0x105c1898d3512ca))) (q (q (w 0x172c4c98441088e 0x398c47e891d089a 0x25a485a8afb0292 0x25bc300896712ee) (w 0x247220cc0cd0ac2 0x1c245aa499396fe 0x36b60ab816112ca 0x2b4420c90911d9d)) (q (w 0x1df2729c97d099e 0x57c0ad9021003e 0x6540cd8c5f16c6 0x325c3dd88850fae) (w 0x42de2e581150f12 0x1b446e8af91559 0x121a556c9690efa 0x35c46e80ab043e)))) (q (q (q (w 0x2ab481086330a36 0x133c4bb89690662 0x1940ad8045098a 0x8c51482d095f3) (w 0xe1c1c685b70dd6 0x29145958a4f0f12 0xb461ee882b105a 0xe1c17483670fed)) (q (w 0x2be4556888d0f22 0x3d5422383310626 0x13145be897505a2 0xf7410b90b7123a) (w 0x25dc267860112ce 0xba60ad804512d2 0x1bac1b3831320d5 0x25ac2db8f55088e))) (q (q (w 0x1e245228833070e 0x1eec3dc87c11656 0x66a556c21707ba 0x1924556819505d2) (w 0x2dfc0828147026a 0x25a410b90b7123a 0x133c5be897512ee 0x51e300896707ba)) (q (w 0x181430482ed0771 0x35645b181d10626 0x22143eb8441088e 0x172c3c48c97105a) (w 0x429448e42e987ba 0x133c4bb896905d2 0x51c47e860112ce 0x1804837896685db))))) (q (q (q (q (w 0x4144c985cb0773 0x41e2176c96f05da 0x120c7678ee51c52 0x247446e813d0be6) (w 0xbb410282110432 0x24ec729814711fa 0x1304300896712fa 0x51e568896f098a)) (q (w 0x3b12176c5631869 0x2c8c2528e171c52 0x84448e84c116fa 0x18044b3821911ba) (w 0x174569448395a2 0x170c3008e4b043a 0x25bc0a3896d12fa 0x1306066848315a2))) (q (q (w 0x40841b28c590fc1 0x55c0ba8e3712ca 0x68c2a3897712d2 0xf7465a877f21ca) (w 0x133c30089670982 0x25f42e18b7d12ea 0x2b444b7814712da 0x19c29144838906)) (q (w 0x1f0c4418199177a 0x1fd44398a4510b2 0x1824810877d0b06 0x38dc08d810b1076) (w 0x30a46d68c651cea 0x25a424188fd042e 0x133c300896712ee 0x170c2a38b7d12ea)))) (q (q (q (w 0x25bc0a3896d12fa 0x3244676448395a2 0x41c45548885042e 0x13064b7860112ce) (w 0x1f12262c13b0199 0x4144b785c30a8e 0x18261ee877e8ac7 0x84448e813b019a)) (q (w 0x41426088fd0ac6 0x51c4b685c30906 0x18044b3897d15a2 0x84424e8d58828f) (w 0x33409d891d00ba 0x22144638a290c12 0x2aa459d8835148a 0x170c838886910c2))) (q (q (w 0x25d44be89690a8e 0x414300896716fa 0x18d426b81d28907 0x1e2464b88850fae) (w 0x24742e5821105d2 0x25b457d90b5027a 0x25f44bb89690906 0xba6082860112ce)) (q (w 0x120e286861f2199 0x154c4938edb02f6 0x42c44b2449d92da 0x8442e190650ac7) (w 0x1743008967123a 0x1824066813b0c93 0x25bc383849d0b86 0x18044b3897d05d2)))))) (q (q (q (q (q (w 0x158a09dc105028e 0xba60c381891cc2 0x16342508e610c91 0xba479490cd0c42) (w 0x51c4be82df019a 0x259c09d88fd042e 0x1182174c7070c02 0x11862a987070906)) (q (w 0x398c4b28f110199 0x11840ab81870312 0x25b43008967042e 0x23f40a3897d05d2) (w 0x352c06641478276 0x343c3ca88c885d3 0x12ec416888511be 0x85c2e590b70f12))) (q (q (w 0x18d426b841888c3 0x25a42e5846103a6 0x25bc4b3821712ee 0x414260896d216a) (w 0x22343dd87d30c02 0x171c3c444618f86 0x2472241c7bb155a 0x10640a484b908c2)) (q (w 0x25dc4b48483019a 0x25bc4b38b7d12ea 0x414260896d216a 0x171c07241498c02) (w 0x1c7406684191a96 0xbbc800896a81cb 0x1234011895a8833 0x416c58286970f06)))) (q (q (q (w 0x171c16884470832 0x2b4c20d84210b6e 0x324438e80e520da 0x5840af815b12ca) (w 0x5240ca819b02ae 0x25bc260896d216a 0x2df44ba897712d2 0x18044b38217020a)) (q (w 0x25f409d88fd028e 0x4ee1ba80cc81cb 0x66a0a3d0910ae9 0xe1a0a4c217155a) (w 0x111c189896b19e2 0x16dc5fd42d18882 0x123c01043758e3e 0x16cc0a3402197fe))) (q (q (w 0x25f407285c312da 0x25bc4b2908b028f 0x3944c2897d15a2 0x2374102821711fa) (w 0x106630089670432 0x3340d18e3d1c51 0x237410280e50832 0x259c10b88fd0432)) (q (w 0x147c41c44198c02 0x417c44244618d3e 0x324438e80ef0c5e 0x2df44ba897712d2) (w 0x10644b7860112ce 0x3be4be8ad1028e 0x6a40d188f71c51 0xf74635449d819a))))) (q (q (q (q (w 0x350c4b2849d0943 0x70c300896721ca 0x10641dc449d92da 0x2b444b7897d028e) (w 0x36b464880208773 0x127447e83b9019a 0x18044b3896901de 0x2b444b78b7d12ea)) (q (w 0x10640a3897d01ca 0x180402e8e4e8043 0x2b4401081470832 0x1b9c5fc402192fa) (w 0x1761ed8b910422 0x1012072c14116b1 0x4544b540ef8ed2 0x386c1fd41478412))) (q (q (w 0x232460743b98156 0x1f640e9440590d2 0x332202c5d1080a 0x99c06644098812) (w 0xe3e1c780cc84cf 0x3321c9c3930199 0x28c40664419945e 0xfc61f880cc893b)) (q (w 0x3321fec3fd0199 0xe5406641438286 0xe5e1cb80cc872b 0x53225cca750199) (w 0x514066414d86fe 0x4ce09980cc828b 0x332097c12f0199 0x4fc0664137826e)))) (q (q (q (w 0x52e0a580cc827f 0x332136c26d0199 0xdcc066437186e2 0xfde1fb80cc86e7) (w 0x3321fcc3f90199 0x9d4066426f84de 0x9de13b80cc84eb 0x9f213cc37f04f1)) (q (w 0xdfc209427d86fe 0x103620680cc8827 0x332205c40b0199 0x307c06644c19512) (w 0x19265aa80cc8ac7 0x3323cacbc70199 0x2eec06647c5980e 0x20e667c80cc8fa7))) (q (q (w 0x33246ecd030199 0x30e406648df997e 0x23f665280cc91ef 0x33248ecbaf0199) (w 0x348c066492799fe 0x256e68f80cc9277 0x3324b2cd090199 0x359406649679a16)) (q (w 0x25b66a880cc92d3 0x33245bc8b70199 0x1eb4066497594f6 0x25de69d80cc8f5b) (w 0x3324becd9d0199 0x34d406649859972 0x28be71380cc9327 0x332518ce6f0199)))))))) (q (q (q (q (q (q (q (w 0x39c40664a759e16 0x2a2676180cc94f7 0x3324a0c9410199 0x1e1c0664aad9e3a) (w 0x2be61bf8f328f0f 0x33257dcdb70199 0x3f1c066415582aa 0x2d566bf80cc9647)) (q (w 0x3325accfab0199 0xdfc0054b639f9e 0x281e50380cc8017 0x3325d7cbcd0199) (w 0x43f40664bbb9a52 0x2f367a780cc978f 0x332585cb0b0199 0x2ba40664c07a1e6))) (q (q (w 0x303e89b80cc95d3 0x33260fd09b0199 0x3e3c0664c299f36 0x20a61bf88289873) (w 0x332648d1970199 0xdfc0504ca59eba 0xdf61bf837c8143 0x332590c37f1641)) (q (w 0x3aec06645218a42 0x286650c80cc9973 0x3ad25dccbb90199 0xdfc22e4cbf86fe) (w 0x28ce1bf8a3288bb 0x33259bcb370199 0x383c066473f8e7e 0x2c3658680cc99e3)))) (q (q (q (w 0x33205dc0bb0199 0x396406641018202 0x3fe07f80cc99f3 0x395a16bc37f05ad) (w 0x3f40664cff86fe 0x14261bf850881fb 0x332253c4a70199 0x6740664b6596ca)) (q (w 0x340e6b780cc833b 0x332684c37f1be1 0x25240664d0b9cf2 0x250e4a180cc9293) (w 0x33262ecc5d0199 0x3d1c0664cfb99f6 0x145e28b80cc9a3f 0x33247fc8ff0199))) (q (q (w 0x33240664995932a 0x9ce13980cc9993 0x332667cccf0199 0x24f406647938f26) (w 0xdfe1bf8f7a927b 0x332691cf8b0199 0x28440664d299ace 0x3361ff80cc9423)) (q (w 0x8c2b586eb1875 0x2df44f443ff804a 0xd947574d3593de 0x69c03f8d1e9a77) (w 0x192c73b4d1f8346 0x352e3c58b049a87 0x13d2170c50305c1 0xe3227ac0ab08ee))))) (q (q (q (q (w 0x5fc429450384ae 0x445467e4d51830a 0xa4608c82909acb 0x359e69a800313ed) (w 0x35be1b983f70729 0x25fa6bfc23b126d 0xf4480c402f805e 0x154435c8dd69b3b)) (q (w 0x1a842db84bf1046 0x1c7439a87371c62 0x3a6440b45518c8e 0x36b61208a2e902f) (w 0x20bc52287bd2015 0x2b5482d4db79056 0x1ffc4278db71e4e 0x17242dc860b0422))) (q (q (w 0x1df408985669be3 0x106c82d87f704b2 0x3c9c56a8a5f158e 0x8446f88ed51e62) (w 0x134c6df41138c16 0x3cc4537888d0f62 0x297c56a87b90f86 0x2b560838566958f)) (q (w 0x287c6db8ac70d99 0x3ef2563cad513b6 0x130a6dbcb2b149e 0x27726dfce99026a) (w 0x154c7c14df19dc2 0x385e7428a329c1f 0x62713c55310de 0x164c2c680171d66)))) (q (q (q (w 0x1bbc7428a33029a 0x52714ce0f0aa6 0x344624d85931a22 0x6430a8e291e5d) (w 0x4459b80f70b26 0x3a144ee40119c1e 0x4478285530e0e 0x3c1457d8df081ef)) (q (w 0x4430d80f71c4e 0x118c0bd8d108023 0x409c09889d90ae6 0x3de7078553031a) (w 0x3dc008853d162d 0x164a008c5530aea 0x17942ec80190302 0x3f647ce40f78022))) (q (q (w 0x131a2b8c571095e 0x124c2a9857114f2 0x3dc0088f0512ba 0x133430c8ee10a7a) (w 0x4600885d90bca 0x401c8aa8fc9001d 0x3de45e847f0066 0x15c62ed85eb1b55)) (q (w 0x29147ad87650b09 0x100458f45d994de 0x18561e58ff28bcb 0x63c3be84d3109d) (w 0xc0a946198232 0x1d9637a839282a7 0x360245ec3e91a35 0x28ae4a28dab1456)))))) (q (q (q (q (q (w 0x29e65958aa91995 0x2c5e03f817b0341 0x332e1b283db1da5 0xb74717827d21d9) (w 0x1c541f686ef05aa 0x85c5b5827f0ec2 0x214c0408a5d1216 0x253c35985f51ff2)) (q (w 0x26d41b28ceb13e6 0x278c57e899f0c02 0x1e142a889fe85bb 0x46416e8a47149e) (w 0x20b4147828d02b2 0x2fe4495896f1056 0x1a142208b6b1da6 0x27244fc82171fca))) (q (q (w 0x107c1b28b7d13ee 0x3fdc659892a85bb 0x2fdc147850b020a 0x27245b58ed317f2) (w 0x107c1b28b7d13ee 0x11f45b043ed9216 0x4f42a08ec51516 0x84410c892b11d6)) (q (w 0x27d416e890b07da 0xc1413c42dd93c6 0x455432e8577007a 0x1a8a182c6f10de6) (w 0xf7439b8de909be 0x25bc3458e1e87db 0x2df44fe450b93fa 0x142e285855193ee)))) (q (q (q (w 0x232a4a7cb9b096d 0xfd63b483f5201a 0x1e52465cceb13f9 0x23aa0aac1551eca) (w 0x3e1413f82191ece 0x232c4f983651ec6 0x5560aa871d083e 0x5523cad08d0c11)) (q (w 0x1e520aac9fd1a2e 0x1c5c4fe47958b86 0x2fde63484429517 0x23ac28b821902a2) (w 0x26d4198835d068a 0x145c2b08a108a2f 0x27f44da841f02aa 0x2ab228bc8cb13e6))) (q (q (w 0x278c0a1894116c2 0x55454586f50a2e 0x170c4f14517936a 0x1bcc4f98517202a) (w 0xb7228bc8cb1516 0x55428b83dd0f2a 0x27f446589f3031a 0x5564fe8719136a)) (q (w 0x27fc16ec90513f9 0x27fa0aac1550a2f 0x138c2444795920a 0x27f40aa8e1e89c7) (w 0x27f438c89fd0ede 0x250638c89fc82ab 0x142c24e841717ed 0x894475833d040a))))) (q (q (q (q (w 0x26d40a8815512de 0x87449585cb044e 0x27f438488cb13e6 0x8146354a1182ea) (w 0x28444cf85cb02a2 0x89c4da821d1256 0x145e28b88cb13e6 0x170c30483dd05d9)) (q (w 0x20a428589fe85db 0x27dc34289f50e2e 0x232c4f989fd16fa 0x2d820aac15512de) (w 0x55428b8d1f145e 0x178a0aac9fd1fba 0x8bc5dc450b8276 0x145e09e8eac845f))) (q (q (w 0x22ca2f1c287171d 0x20a67848b39068e 0x12cc27385071491 0x155437e847b0cba) (w 0x20a47848b39068e 0x12b403f846489cf 0x25465f4507896e 0x2ce423284690966)) (q (w 0x3d1423d88dd1e12 0x1b64163482989ce 0xc1438b48b38e32 0x3d1428388dd1166) (w 0x1842738b391e12 0xc1623d807f0966 0x80c4e0841700b9 0x24dc5048105150e)))) (q (q (q (w 0x17c02d8305144e 0x12cc2d285a90bbe 0x2374414807f002a 0x39ac2728ead0a2e) (w 0x3d1428385270a7a 0x2ce423d8f0909ce 0x14e4352824e80bb 0xfa4569424f8bfe)) (q (w 0x24dc4fe820b060b 0x1c6448b8a271412 0x14f402e865d0daa 0x182c69344e788f6) (w 0x1c44513893711ea 0x30da283c5410daa 0x24dc4d5820b07d2 0x1c5c1d68917144e))) (q (q (w 0x141c76082550576 0x268215dc06500ba 0xfa410389b718d6 0x23b4486860115fa) (w 0xaec5048a0b125a 0x150429e805d1516 0x3ec2c684e70de2 0xc40a680971466)) (q (w 0x15542d285df1d5a 0x14f42a08527049e 0x11ec25984ad09ca 0x93a103c5b300ba) (w 0x3c8c23d8eef0f02 0x139e31b81fa8577 0x25a283c7731301 0x34241218ead0062))))))) (q (q (q (q (q (q (w 0x11ec71285070c82 0x1dcc45a853d00ba 0xc46848eac812f 0x9e2283c47b011a) (w 0x6244d54517857a 0x289c49b871d16da 0x1a7436a8b07122e 0x12dc8aa866310de)) (q (w 0x17423d8031007a 0x2dc44d540319f42 0x245c5138a09126e 0xc42328c632022) (w 0x447d0805d1672 0x401c12a88768063 0x4415d85a50bfe 0x245c51389371412))) (q (q (w 0xaec01885890e2e 0xc6103805d0022 0x1b7c464869d21a9 0x9e47cb82bd0f22) (w 0x143c04b8fff1382 0x12942548507201e 0x81c2d9847b2286 0x24dc02e89170062)) (q (w 0x2b4a15dca2704aa 0x12544328a090416 0x16cc51383e90576 0x24dc02e8917040e) (w 0x1b7a15dc03113fa 0x143c8a18fff0a2e 0x1cf405087ed007a 0xaec3c087430d4a)))) (q (q (q (w 0x17448b820708f6 0x300a01ec03113fa 0x139c370869d0662 0x28cc07c89c10412) (w 0x143c7568465012e 0x12a42838511201e 0x38942528a270dfa 0x42a45ca86632286)) (q (w 0x245c49b803d1d7e 0x81c02e847b1672 0x1d8436d403d8062 0x143c675900f0d4a) (w 0x2df48a184a50952 0x11ec1038031007a 0x34dc45a85fe8063 0x1d0c1bf86fd0102))) (q (q (w 0x2467f82d71d5a 0xc602e847b0062 0x1bf42ab87bf0299 0x11ec01885730af6) (w 0x3be400a403180ba 0x2be42338d370102 0x323477286fd0aaa 0xc423d8b390ae6)) (q (w 0x119c2938528807b 0x2ce42ab8a4915f2 0x149c78f409788f6 0x1c644ee40a1802a) (w 0x12b432e86d5040f 0x3ab409a846508d2 0x17840508b39012e 0x11ec018803d0be6))))) (q (q (q (q (w 0x25c283894e812f 0x11ec018803d0bc2 0x28464884c68063 0x3ab43a086fd1492) (w 0x33c459c90b316fe 0x93a01ec47b0062 0x119c25685730a7a 0x2ce423284c3098e)) (q (w 0xf423d803119e2 0x2842998056812f 0xc450c847b012e 0x28644a8674812f) (w 0x82c31a83af14d9 0x24dc48b8a091356 0xf4668805d1516 0x16cc75681051e1a))) (q (q (w 0x3b6c37f80570a36 0x2ce450c84cb0de2 0xc42b985a519e2 0x1c5c04b855508f6) (w 0x82c367424f8de2 0x2a2c49b89171412 0x414786803d00ba 0x15cc2d28edb0a36)) (q (w 0x3ab402b86f10e2e 0x93c25980650aaa 0x2ce450c80970996 0x93e23d803119e2) (w 0x82c48b80731889 0x245c50488f512f6 0x9bc36a8719126e 0x15041278b950cba)))) (q (q (q (w 0x4142d980570a36 0x15542658ead0ae6 0xf450c80971e1a 0x11ec59c803119e2) (w 0x1554524403180ba 0x5843f3403d8aae 0x25e1988cb080af 0x198a127c05f1ad9)) (q (w 0x14215dc6a904ea 0x58481f89fb1e42 0x1465378a450c16 0xaf63a28be31239) (w 0x15a16bc6c50dbd 0xdfe10583e9022a 0x2b4a1d7c2cf088d 0x172c18244658b96))) (q (q (w 0x11a65b78a26860b 0x1ef436681071299 0x29143058ac4820f 0xa0c1c4447b94de) (w 0x14f47ef4283855e 0x18641c342af8446 0x139e13a83948953 0x3c02283cc2714d1)) (q (w 0x24144bd4187830e 0x143c01089708a1f 0x2904206402192f6 0x1d5c83e86e70796) (w 0x1d9c30d80048a1f 0x29c0a281e88a23 0x14a608e87048a2f 0x14e611186031cc9)))))) (q (q (q (q (q (w 0xe522c4c3db16f1 0xc9428c45a584ee 0x18e06380628bff 0x38b231bcecd16ed) (w 0x54a33ac56f09a2 0x30741ca42498492 0x2aa452780288d9f 0x3272014c1530a8e)) (q (w 0xf7486a8c350cb2 0x144232cca4f0b86 0xf2c1c845ef8bde 0x35406b84468db7) (w 0x45c104916c81ab 0x1c160a985d10a8e 0x1bac3728ef72049 0x1d0e64b8b3b0ada))) (q (q (w 0x11223a2c76b19b5 0x11263b5874519b2 0x112622487710545 0x112622485e703bd) (w 0x43223a2c6850041 0xa8a3b5c8bb16fa 0x1a1469a45bd8b7a 0x2b3c3c182468ee3)) (q (w 0x2c2c4e589dc8f03 0xdc44ae910d0f8a 0x5144a447bf9eda 0x27723dfc7bf1f12) (w 0x1e6010808500f2 0x62c14f84351e7d 0x1f9e63e8736853f 0x3ffa414cc070041)))) (q (q (q (w 0x5743bb48958a82 0x36344ce48b382b2 0x289c2e18d34916b 0x24e246ec66516fa) (w 0x38ca4a7cf81131a 0x2b8a242c00f090a 0x16610e851500b2 0x1d8432f86f70e95)) (q (w 0x1c4225474b8d4a 0x11bc6f5496f8232 0x3a024b8ce0508da 0x48c3a1497b823a) (w 0x26060aa890a8e87 0x41d24c6c7671ff9 0x410a4c4c98d1312 0x4fc758498d8c1a))) (q (q (w 0x28665cd84ae9423 0x552164c2c90041 0x428c1cb4a119422 0x29a637f83909483) (w 0xe4a137c26f0041 0x9ca545c12f0276 0x9dc685427387fa 0x296c5b189dc958b)) (q (w 0x24ea57cc22715c7 0x5ec4ee4b3982fa 0x284457c4b6182e2 0xd7c4a84a1182aa) (w 0x5545688a1095f3 0xa061408caa9423 0x36c22b2c56502a5 0x3a4c8b98205041e))))) (q (q (q (q (w 0x2d5c33b4b6d8b86 0xbdc1d985010632 0xfcc54d8aaf15a6 0x1c742a385c31ee6) (w 0x22e447f4aaf8c16 0x261428d8af91702 0x83c0e388f5203e 0x257450f8227155e)) (q (w 0x484305871d13b6 0x802087cb6d021e 0xbc85086cb1f22 0xfc48518a110afa) (w 0x89c4ae897f0182 0x83c2e5903c805f 0x289c8518a11126e 0x146c5d941c78802))) (q (q (w 0x172c0e388f5005e 0x289c49b8a850e3a 0xf2c20090a307fa 0x2844305862512ba) (w 0x71e7c88b80805f 0x71c082907115fd 0x105c3ad88cf1552 0x2544227871d04e6)) (q (w 0x89c3b4835f144e 0x25744c28a110c16 0x33dc15141c7805e 0xfc6508857d044e) (w 0x3de21fec22719ed 0xd6c4a846cb844e 0x1d6e1cb824d04ce 0x24dc6ad80bb0199)))) (q (q (q (w 0x9cc5628951021e 0x28441cb824d0eb6 0xff44f783f1033a 0x48455740bb9412) (w 0x2c2c49b820f16da 0x27bc05d86cb01d6 0xfc41fe88f5033a 0x3d0450f8a09038e)) (q (w 0xe4205dc6011422 0x9043b9845906e6 0x3e4205dc3970176 0x9040d18dad0c02) (w 0x18040178a08819b 0x8ba017c0cd0176 0x3a4a05dc18d13b2 0x89c31588f5041e))) (q (q (w 0x414504893713ba 0xbc09784c5027e 0x28440a980bb0c02 0xbe017860115fe) (w 0x39f203ec07d0041 0x2ee5958a4f0fce 0x82066c05d1345 0x2da4010410f858a)) (q (w 0x3bbc84e8daa8243 0x1ff20e3c49b0aa6 0x1104223841b066e 0x1d32107ca5f208a) (w 0x2ed2139c73d08be 0x2f12162c5cb0416 0x84400d4027804e 0x26c4486401b90ea))))))))) (q (q (q (q (q (q (q (q (w 0x151c66043f1889a 0x11661028f3887fb 0x131c2658e971175 0x94c09f812f0986) (w 0x10e422c8d85031a 0x3da447b90f488b3 0x83449646cb86e2 0x24ec60788d911da)) (q (w 0x67c04180330eca 0x6341298205027e 0x20e0ba84590872 0x2654365906710e9) (w 0x63412984c5033e 0x1f9e38486488eb7 0x24b41068b8111d9 0x8140ba80830eb6))) (q (q (w 0x67245cc4590872 0x27947fa89f307fa 0x254618189c691ff 0x22e40978e490035) (w 0x1d6c496820d11da 0x5d422c8439040a 0x2ca44a8475b8106 0x247487a84330ac6)) (q (w 0x4124387829f093a 0x4264838429f86e2 0x296c49585470c16 0x34544988ae7020a) (w 0xa7c0ce84c506e2 0x50c09788d90036 0x6341298205098a 0x20c0ba84590872)))) (q (q (q (w 0x24446c401b8422 0x1d6c00d8205033e 0x419c440419d82ea 0x26540ce8b810d96) (w 0x1d6c10c801b033e 0x10e40c68253040a 0x78200dc08302ea 0x20e053883903ea)) (q (w 0x67646b821711d9 0x78610982191219 0x21d42b18b291a61 0x51409987c50152) (w 0xeb449d90f50866 0x282438482e90fce 0x158a0fac37112a6 0x2a46c58d31104a))) (q (q (w 0x5145e387c51462 0x1f9c1d6893b21ea 0x94c48b870905d2 0x10e41b881f5042e) (w 0x7840ce81c3040a 0x37c1d441f58036 0x29c87a87c50066 0xce47b83910726)) (q (w 0x245c5e3885f0e12 0x37e0e1837104a6 0x442438481450065 0x37c10b89531412) (w 0x6740fa818502fe 0x81421c837103c2 0x14fc41e40338036 0x33ac7c440df8182))))) (q (q (q (q (w 0x37e18e80df03eb 0x256c05388b701c1 0x3e2429687bf028a 0x22b437787090b62) (w 0x10d406080df0752 0x51404140df86e2 0x2572041c7c503ea 0x37c04180e199d6)) (q (w 0x243a041c033040a 0x217c4ad89490e8a 0x24440c2817f178e 0x6c1b8891716fa) (w 0x33ac47a40df8386 0xcc04180df0426 0x23bc14c87448107 0x5140998a311102))) (q (q (w 0x23c43f783ad21ea 0x2df438482e90fce 0x20c1b8821311ea 0x845188bf081bf) (w 0xeb45e3829921ea 0x1c2417487e71222 0x37c129891716fa 0x70c00d843906e2)) (q (w 0x3a5c01940df8106 0x9ac055848683eb 0x7bc87a843d1ed2 0xa7e2a1895d017a) (w 0x16c470d80ab1175 0x1efc37786f3054e 0x12745dd83a706f6 0x2772174c29f0a86)))) (q (q (q (w 0x43d43e284191616 0x257414f82e9086a 0xcc04180df03ea 0x82448b4033840a) (w 0xcc57e8083926e 0x153c3be401b8036 0x6d409981e48067 0x7d630089dc81bf)) (q (w 0x2572070c0e108c5 0xba6429846315a2 0x251218ec95508c5 0x21743008afd154e) (w 0xba4070887516fa 0x3864ee8463063a 0x21d2174cad113b9 0x215434a831d99d6))) (q (q (w 0x25745be8afd10ba 0x94c4a282e910a6 0x94c300895c84a7 0x131c48288ba84a7) (w 0x214412984c30996 0x116600c8a4885d3 0x333a00bc01704a5 0x1cb40e0425392fa)) (q (w 0x118e0c48d508383 0x672243ccbd02a5 0x2f7c0a9419d83c2 0x14b64218b1e83c3) (w 0x18aa365c2311d55 0x5fc833462b8456 0x1d167dd81528e5b 0x24f23adce9302a5)))))) (q (q (q (q (q (w 0x149435a47bf928e 0x8de29d82368a4b 0x54a29dc7611ac9 0x33b40a943818702) (w 0x1f9e82f81528d6b 0x1e4a3f7d01d02a5 0x34850424d849a 0x20963468bce8f27)) (q (w 0x32e241cc02f183d 0x1a3c5d0484387ba 0x1a363468de490a3 0x2ad2440c41f139d) (w 0xf746db48ad96a2 0x22e64938afe916f 0xec246bc60b2201 0x31cc0a943b18866))) (q (q (w 0x236638e91128867 0xaf2477ca6b1925 0x96c0f842bd8e8e 0x1d1e08e915083e3) (w 0xffa493c21718e1 0xfa43a143ff8236 0x231c2a38e9e8e87 0x22f60a9871d117a)) (q (w 0x821a6c34d0041 0xd44010434f869e 0x9a6134802086a3 0x82133c2670041) (w 0xd6401043438686 0xd6e1ad802086b3 0x821aec35d0041 0x23c0104345868a)))) (q (q (q (w 0x24e0498020811f 0x8204ac0950041 0x21401040898112 0x2060408020810b) (w 0x82136c26d0041 0xa5401042938526 0xa5e14b8020852b 0x8214ec29d0041)) (q (w 0x9c4010429b8536 0x236046802084e3 0x8214cc2990041 0xafc01042c18582) (w 0x861638020857f 0xa9a152c2ab0549 0xaac13d42a78556 0x9e6155827884f7))) (q (q (w 0x169a155c217158d 0xf7424142c7822e 0x169e13786608907 0x26ca330c0931b85) (w 0x215249dc9b900ba 0x21d44268bc915fa 0x214c103876d0ede 0x81e4ee82e915a2)) (q (w 0x92249ec3711949 0x215442989459faa 0x212c2e18afd15a2 0x1c643b68875122a) (w 0x2134174872f01c2 0x132c26184670c02 0x119e0c689dd13b2 0xba416f86011099))))) (q (q (q (q (w 0x277418e846710be 0x9446d388548987 0xf74174833918d6 0x2c1c3b7884d042e) (w 0x399c2d9870705d2 0x3e1c0a68f3b10ea 0x130c425855301c2 0x9464ee846710be)) (q (w 0x2a3a261c29b074d 0x2d9c1d3844f0526 0x132e1cc8189085e 0x27742bb876d1dd1) (w 0x53623380e1029a 0x5343b68ee91e75 0x115a0a6c9dd01c2 0x354c32b445786b6))) (q (q (w 0x7d442646578426 0x1c5c3848aa683eb 0x2df442e846710be 0x214c0a6887503ea) (w 0xc720a6c9dd04a2 0xba4300884d05be 0x119c42f814d1096 0x41436d414d93ba)) (q (w 0x81c42f41f595a6 0x3684623420788ce 0xd7411c8d2a84a3 0xc47004239814e) (w 0x65c011838885d3 0x254010431d8232 0x212e04a810e8db7 0x81a426c70f2061)))) (q (q (q (w 0x21c43c148538532 0x1bc46bd48559e56 0x367c331865f08ee 0x355242ec66308fe) (w 0x66c1b480470046 0x334c521838d070e 0xc1e5840d023a 0x27021b4c7910f86)) (q (w 0x3554521840116ee 0x7c3c888350006 0x1f640e880f103a6 0x11c49b85c50796) (w 0xda47e581950336 0x11ca1b4c7c3031a 0x1f2c0d984bd1b46 0x1e0788047000e))) (q (q (w 0xb34316851d0145 0x13744eb80071846 0x204c59d8e9117ce 0x1ddc3be8a430f36) (w 0x1eec0cd80471aaa 0x3c408e906114f2 0x74c5498a42800f 0x66c02380071aaa)) (q (w 0x3c408e8a790f76 0xe0c3758ac0800f 0x7e0118025003e 0x1f5455f8aa1173d) (w 0x66c00f800703a2 0x1e08e8a790f76 0xc5c6f3860d0ebd 0x2a842408bc305e2))))))) (q (q (q (q (q (q (w 0x1f545238a6f157e 0xb36212811d0fa2 0x2f0c1ad827f057d 0x109440d82f18902) (w 0xf6c4e087830b3a 0x1af43af438384aa 0x3a4426e90ad1846 0x21a440f82f088e7)) (q (w 0x9541c188d108e6 0x1df408e819b00ca 0x27043c1859d084a 0x2cec23942f187b6) (w 0xe0e406881314de 0x10941c182f10711 0x4743be87830b3a 0x2aa446a847285e3))) (q (q (w 0x27da1c1c819103e 0x2df450e89bb1d96 0xe0c5e1828d05e2 0xd941f4815307b6) (w 0xf4c1f287f7084a 0x2f0c18b875e85e3 0x21a4430881f14de 0x12f425d859f215a)) (q (w 0xb3417881cf0366 0x1fdc21287c9023a 0x18b2166c3d307ca 0x1e7461180a301a2) (w 0x28c26b86348147 0x2aa43ec8885039e 0x1b941dd856910d2 0xf9408e819b059a)))) (q (q (q (w 0x308c3af40a38f92 0x91423686e5062e 0xe247488be71786 0x2cac5548a4714de) (w 0x109405187bb0f72 0x97c45987f70fba 0x4740ac815d06ca 0x26f2051c3e507a6)) (q (w 0x91650f81cf8c02 0x28e2166cdcd01b1 0xbc61b28763165e 0x28e10580a3000d) (w 0x1b94537888d1b89 0x1ee43e183e51ee2 0x25ec5268c6508da 0xbc405189e119a6))) (q (q (w 0xc5e105811706ca 0xe0e5be86011375 0xe261a883450395 0x43521ddcbeb1601) (w 0xa6472043d38b86 0x5f40d28feb0936 0xf7473e43e5812a 0x12ee04a84b488e7)) (q (w 0x17d45928def102d 0x42cc52044bd8aa6 0x16760448fd089bb 0x40cc0d38179040d) (w 0x167c7b482068b3f 0x105c37f87488c5b 0x1a0c0ab83a7075a 0x29bc522870d0536))))) (q (q (q (q (w 0x1b9603e82068d07 0x1d2614c818b074d 0x1d7e57d8cf110e9 0x19341bc85ab1b55) (w 0x418c2c788751cbe 0x254c23e84750306 0x60e2a98def0e1e 0x81a2d5cf931d31)) (q (w 0x3172326c17302da 0x60c3af476384da 0x1d7e03e8aa28307 0xe223bbcd0104f1) (w 0x1e6e426802106ee 0x35023cec4771e59 0x40ec2cf47cb87c6 0x335c13882068b3f))) (q (q (w 0x81401082c92066 0xd947be8f850662 0x197a3e8c41f0e3a 0x60a3eac2c90dae) (w 0x60e2a98def0062 0xafc071830304f9 0x37e41ae805b00c2 0xa9a02dc0090a82)) (q (w 0xde41d683ab0646 0x1fc045887502de 0x81a071c70916fa 0x17d40d48e51006a) (w 0x24b4870813d0d66 0x2de41ee83db1416 0x24b201ac601136e 0xc0e08284c511fe)))) (q (q (q (w 0xc8e164915f021d 0xe9c1d683c30041 0x1f761a882c88787 0x6d40db80c5040d) (w 0xc8a062c1fd0402 0x450c7a6804102ea 0x2545be857d0012 0x18436c84b4902f)) (q (w 0x43c1648afd0646 0x1b6638c809516fa 0x279437887d102a5 0x2734137805d0e2e) (w 0x18044db8b7d1406 0xc0a3e8c6d9012a 0x840d282f904fa 0x44e4252806100be))) (q (q (w 0x18044db8b7d1bc2 0x69202fc6d9012a 0xd2030c1431fa6 0x391c0d28205020a) (w 0xbe401082a902e6 0x17c030827d05aa 0x2545be89a10fa2 0x2bf42be88170db2)) (q (w 0x40d40a18302806b 0x23b433d882b148e 0x6940d390e1044a 0x11fc661405f883e) (w 0x17c7e981732286 0x15f438b87091342 0x18044db8b7d1406 0x43840d1405f806a)))))) (q (q (q (q (q (w 0x27947be888b025e 0x3f4c3428a0100ba 0xcf438c87611416 0x22c4d088ed040e) (w 0x17c03f80e30122 0x26dc5be8a03139a 0x81a01ac0350c02 0x1f4a02fc17902de)) (q (w 0xd4504406184de 0x1fe14d8020806b 0x1602071c3d50ca5 0x28920b7c58309fe) (w 0x5ce19b8ded2186 0x12720bcc4df1049 0x9b4133910921ea 0xff4496427d92a6))) (q (q (w 0x2041e1810e85f3 0xbec16043038532 0x1aec56643c38752 0x182c5d144a58842) (w 0x34009801689ff 0x4e13482be801b 0x5e04082990241 0x1540e582670591)) (q (w 0xa5c8924055852a 0x17ac2ed84cc8b07 0xaf44cd8ee2899b 0x9e22edc00d04de) (w 0x9bc33145eb8082 0x3c3c59f82068ca7 0x8ee11d90228cf7 0x81a36cc0550581)))) (q (q (q (w 0x3e00c8015001e 0x190431e80158c3a 0x2240a6401991f6 0x99c2b1414d80fa) (w 0xa640c58b648c7b 0x102e205863c8317 0x288a31ec03513e5 0x2241034641a106)) (q (w 0x35bc1a286d90592 0x9bc54584c5181e 0x205e061800e8fa3 0x6bc390836b0779) (w 0xcfc40187c70f56 0xef61198b92835f 0x22da390c53d1959 0x434a3d5c0e3104a))) (q (q (w 0x99c3ee47c788fe 0x11ac37f86ce8fbb 0x343232fc6630cbe 0x170c5548a4f1866) (w 0x9041728ada8d9f 0x18f44864803812a 0x21361388d429037 0x5b60d4816d0299)) (q (w 0x3a242fc373071d 0xd3e10f80a9069e 0x1f1a273c40909cd 0x21c613b87c7810e) (w 0x21d61b6854b1161 0x2402316cce70c59 0x1272459c997005e 0x136c41248fb82fa))))) (q (q (q (q (w 0x170c1e98c351b32 0x3a3226dc3dd149e 0x161c3c18f2b02b2 0xf7415648ff8732) (w 0x24560578278855b 0xafa4a3c5df001d 0x9c4164494984de 0x5042334951811a)) (q (w 0x254e04a842888cf 0x13942558dbf1465 0x12cc2568053011a 0x3423a84991b9a) (w 0x12ae217874880a7 0x87c74a881701cd 0xfd2256c35d01cf 0x3a259c00d044e))) (q (q (w 0xd7474a80e70a5e 0x1a3c83f8c7889cb 0x11ac71c468f8d26 0x1d2684f8fe28d27) (w 0x3b8a40bc2931a65 0x6dc02c45138a26 0x2556119844e80b3 0x18840ec901b001d)) (q (w 0x10d4060898f03f2 0x87c0c483fb081e 0x2f92060c00d177e 0x14bc06181ef0c42) (w 0x766006821f0312 0x1834314820f1f71 0xc6618c842683f3 0x245a1b3c3671cf5)))) (q (q (q (w 0x116a1f2cf4307ca 0x147462343fb8056 0x183454e812715ba 0x1e444b54127883e) (w 0x20cc168440f906a 0xb463dd87c11656 0x107c22086310a51 0x2354188842a8a53)) (q (w 0x183435e875d15ba 0x2efc2724311883e 0x81410c88f5011e 0x49e66a81268857) (w 0x245a272c6fb0e9d 0xfea215c2170856 0x2cac5a9838d2112 0x378c07388f487f7))) (q (q (w 0x111c443833101cf 0x2c1482283fb105a 0x287c2e085b51f72 0x14be3f6811d13b6) (w 0x18a614c80eb040d 0x2c1482283fb101d 0xd9c2e085b51f72 0xcc419a80e68c63)) (q (w 0x1aac05740e78fda 0x11ac2588dab161e 0x5ac4eb80eb0ad6 0x66c032804707fe) (w 0x20bc5958aa90f7a 0x39c3d98927105a 0x287c2be8bbf0fda 0x1edc006811d0856)))))))) (q (q (q (q (q (q (q (w 0x287c2e085b31f72 0x3ae1f2839913b6 0x2de20b5cbbf01cd 0x49c34443ff8a52) (w 0x16d48228b05113e 0xd944ed8a1f0b82 0x15f41ff83cd07b2 0x20ac0b58444824f)) (q (w 0x227434487a3148e 0x107c09383110ffe 0x17042da89ab06ca 0x49e21589db143e) (w 0x2b7428e83d9188d 0x183435c8a9d064e 0x23d2188c3670c62 0xffe3f68de3095a))) (q (q (w 0x13946aa862917b1 0x1b43e1836919a6 0x18cc6b8888d00ce 0x1aac05783ff0a3a) (w 0x14bc27b860d1176 0x105c20d8bbf0fda 0x16cc21589db0afa 0x49c1f2811d0732)) (q (w 0xc9c822889e86d3 0x18c4188860d0d12 0x10ac4ed8a1f06d2 0xc4609383e5023a) (w 0x183435e816b15b9 0x49c188842101d6 0x19da075cad10856 0x1b541394127862a)))) (q (q (q (w 0xf2c3f685270822 0x2c3c4d58b79096a 0x12f477281051ea2 0x16cc0068b151ff2) (w 0x27bc7798917042e 0x1c1c38a40eb81d6 0x1a9436f40eb81d6 0x35e40e3804a82d7)) (q (w 0x342a98eef1d0a 0x4c45e8820684e7 0x9cc4f743118aa6 0x3ac2d989370b8a) (w 0x4646f540eb95a2 0x107c5bc8f1115b2 0x328a1b4c21707ba 0x325410343e5827a))) (q (q (w 0xda44d58def0857 0x3a646cf83e5122e 0x171c4ed8a1f0b66 0x27bc2a985cb126e) (w 0x3ae0758a270b86 0x3aa1f2c0bb119d 0xddc1d540eb95a2 0x12b600690f50396)) (q (w 0x3a645098d9f0599 0xb364f789370062 0x3774294c61f001d 0x154c7838e6708ea) (w 0x2452297c00d0e0e 0x401c35386299c72 0x14cc34289e708ee 0x300a299c621001e))))) (q (q (q (q (w 0x2bc474869d067a 0x81c6d58dc91736 0x14cc4e9855b0b1a 0xda44ce81891e52) (w 0x253c69a89eb138a 0x1c1c39782170a5e 0x170c2e585c7059a 0x14be00685b301d6)) (q (w 0x14ce498813d1221 0x156e487813d125d 0x156c318c6211fad 0x399c58a85330d0a) (w 0x14ce0068b7d1e0e 0x34d448d868b1169 0x172c166852f0a66 0x3ac2d9872f0b86))) (q (q (w 0xd94052894a859b 0x284c08289ab02ae 0xc458a84bd1b9a 0x289c07585b30c06) (w 0x2b450d8937059a 0xc443c44bd9436 0x12f607584bd0a5f 0x63458a8e171b99)) (q (w 0x286a299c1c30aa6 0x12f4299855b8a5e 0x81a25ec0eb0b66 0x14d405781e7036a) (w 0x87c45d86ab0156 0x3a055c541177e 0x2be3528db30822 0xf646b884210f69)))) (q (q (q (w 0x2b940398893085a 0x97408e8217067a 0x87c1dc800e83cf 0x2efc3f6849f0156) (w 0x210442743b9801a 0x79c6b886870a3a 0x287c1dc88f500e6 0x286c08e821713b6)) (q (w 0xee46a388f483cf 0x79c0fc882f0f7a 0x17042da89db143e 0x286c2e28937023a) (w 0xb3451384bd13de 0x401a0f3c5b301d6 0x143a1dcc4770c52 0x2cac3a4909519aa))) (q (q (w 0x83c415882d14de 0xee445d84f71f72 0x16cc3428a130d4a 0x2efc3f6811d042e) (w 0x287c4ed85b50b82 0x27bc0f385c5126e 0x3ac1668a27097a 0xa0c05c831a841f)) (q (w 0x37b4582905b00d6 0x2b3c0cd8d4719aa 0x1ef43d08fb3212a 0x20b44178fb91656) (w 0x7e43068c151056 0x276c50f80eb041e 0x4742e085b5042e 0x2e60f384bd13de)))))) (q (q (q (q (q (w 0x18c471d85e31355 0x1a1450982110aa6 0x289c779893707b6 0x3a142b983111436) (w 0x16cc4f785530aea 0x2e448b82cd01d6 0x2ae41a3875283cf 0x3c6c5df81770fda)) (q (w 0x2e448b82cd144e 0x286c0f385c5126e 0xee443c41f9801a 0x16643f6800f0d56) (w 0x289c07585b3177e 0x24dc05c8917059a 0x2e60fc81e70b8a 0x1bdc77185eb0cb9))) (q (q (w 0x2e2075c6a51c5e 0x1d8407540b995a2 0x351c6378ed881d7 0x7e63428b4683cf) (w 0x27ba107c2b70881 0x3af450442838022 0xade56885b30172 0x15647e486ef0b61)) (q (w 0x34f44ac800e859b 0xa0a188c7670a6e 0x24dc1888a270ba2 0x2e450482b70c36) (w 0x357205cc5b315a2 0x270a141c15702fa 0x26cc15bc9b70b86 0x88454285ce8623)))) (q (q (q (w 0x2c12077c00d01de 0xf9c281431b87ce 0x88421884548773 0xbfe00682fe885b) (w 0x10c65428d790189 0x11de56885b304e5 0x8040ab80cf19a5 0x127e1b2827f064a)) (q (w 0x370452686fd127d 0x1c2c30186b70eaa 0x2a421844bd8932 0x24dc2d980ee8153) (w 0x282423b89ef0b8a 0x3be05c8ad11382 0x6d43f28b5103f9 0x10c600682210302))) (q (q (w 0x3a642188b0f0b19 0x3d442144477801a 0x367c23b8d79166a 0x22b40f144779d32) (w 0x88409a81b50fca 0x8842654503801a 0x16cc23b89ee8997 0x172c49b80b91382)) (q (w 0x143e5048a270b86 0x81c06c870b1dbd 0xc450985531d32 0x170c4f785cb126e) (w 0x2b2c6bc45338b66 0x27bc28785530a66 0x28240778a270b86 0xdf2287cad10b66))))) (q (q (q (q (w 0x1bec37f8d7909da 0x40c21881e30dea 0x60464a81b5037a 0x16cc110850f026a) (w 0x172c49b80b91382 0x289c2e189ef0aa6 0x3be5688a0901de 0x2fb20ddc1bb1b55)) (q (w 0x17446bf437d801a 0x4429e89ef0c86 0x1dcc2248a270b66 0x33ac07780b91382) (w 0x16b445d40b981de 0x265a077c50d0b1e 0x28c0ca44319612 0x13b64468db90f86))) (q (q (w 0xc5c051854918c9 0x28e08a820b05e2 0xbc608a820b09d9 0x9a6134808d0591) (w 0x367c05380851b11 0xd6411080c30402 0x8060c08594810b 0x6241a683430959)) (q (w 0xc5e4d5870f0996 0x2b46bc861f00a5 0x1fb46ff804a80a7 0x35e42ef81c70687) (w 0x71e0068eef04e6 0x18d4509851b2025 0x276c178820b0146 0x27bc2be80b9143e)))) (q (q (q (w 0x2fac49b835b038e 0xd9449b84690872 0xe9c40b84508147 0x9a40e54273801a) (w 0xde41bb8293040e 0x12ac21785a1074e 0x26ac006835b0312 0x28e48b8a090146)) (q (w 0x2a1435687e31f61 0x2efc21684551176 0x2fac203835b0442 0x340518f5f0872) (w 0xbc614c83ac84d3 0x3a1a6cb731cf9 0xd0a1acc5f30bc2 0x11dc2f985e11b56))) (q (q (w 0x127c1974343801a 0x348778036865f 0x4e0468012806f 0x4c6cf8999040d) (w 0xcbc01b81870552 0x35e44f783990bf2 0x9942368c148027 0x2adc4f08a2d003a)) (q (w 0x287c05c81571b3e 0x214009403793b6 0x35e40fe81b91176 0x4e1a1822106b6) (w 0x28b43178db904bd 0x23d46f1834e810b 0x36e46c78d0f0a36 0x105c5428a4b04be))))))) (q (q (q (q (w 0x21460a84cf0026 0x1fec1e589db006e 0x3e8c1f387f70fbe 0x1c741a683d51436) (w 0x287c51380b91412 0x4e006834313de 0x6e41a781811eb1 0x378c2a08df70c3e)) (q (w 0x4c10a88f507fe 0x9a41ad8a09122e 0x4e00680a30442 0xde110835b089d) (w 0x1654467854510c5 0x292c25e81570eb2 0x1264385871d0f52 0x61c20b8036830f))) (q (q (w 0x1c741a683cb1af2 0x27bc51380b91412 0x1fec60a8084806f 0x180c0c340858fee) (w 0x133c04284250f52 0xf544ed8a1f006e 0x282438e834d07ce 0xde4f78a270172)) (q (w 0x37dc2ac861f0401 0x85447a83ff0a82 0x1c2c0298499006e 0xd6c50489170026) (w 0x27ba009c2690146 0x245c009811d0686 0x124c50c40138146 0x16ac046847d0992)))) (q (q (q (w 0x28c0098316806f 0x14e08a85888027 0x22146dc8aa91f89 0x270410b8052810b) (w 0x289c3018ce480a7 0x1c3c0c48d7d10de 0x14c4d589c1042e 0x1e4420788aa80a7)) (q (w 0x21a41898047003e 0x3c9c2238cd30336 0x20b43dd84fb0cea 0x418453c862f0c6a) (w 0x287c05c805313de 0x27041ed821713b6 0x71c513401f822a 0x270410b80b90942))) (q (q (w 0x4d459a81ba808f 0x37bc66682070b22 0xdc02389ab0e1e 0x3400f89370aa6) (w 0xac26889d6806f 0x2bdc2b4856f0c6a 0x1f0c5958aa9111a 0x1eca015c11d0f76)) (q (w 0x213c073851f1932 0x66c036825f0fee 0x57430683ff0056 0xd9c6b583d9177e) (w 0x107c5bc8d5f149a 0x85c4ed8a1f0172 0xae16f8a27023a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8412152194057900466201),(1,16979255381),(2,140752589668572),(3,1182071540368354799847419608234572676480573463),(5,954848893111279669),(6,163),(7,14631420108),(8,15101255893),(9,74961665925832063668625448),(10,123710025187532),(11,106115154108456),(12,9445746392767397372064),(13,100609676443681),(15,74961333780803162265067545),(16,96768164429864),(19,25388807397082652425232390),(20,1032478868691268590847188967502),(21,41210428976139669092133485350058524697),(22,10330469431197724491796),(23,12953264180),(24,1876181),(25,983027757818548724374880436228),(26,123155570753623),(27,614083247107530622526701240345),(30,117112150016204),(36,1117016417478754461),(37,1117010918779699332),(40,124825169935404168776982532),(42,56221544618184409658851368),(43,26296350433634148407255060),(44,57430876266165912873386128),(45,8412368394333375078440),(46,15369674905),(47,100615582834820),(48,1031424929914322984),(49,7637843850511506276487),(58,14020088513049668362285),(60,1116972981668618280),(62,84121834545192),(63,1040432131048800296),(64,9195020328),(65,1116978479695929377),(66,58654051508644327711525137538003165190),(68,84121834528808),(70,9195003944),(71,84122371432488),(73,9731907624),(74,10268778536),(75,11806713413031996661785),(77,1139516821214609553),(80,15237506057474526461990),(82,1860038327513047062),(84,337595835126047128337256183302092657631364),(85,626472621396754305722191421585),(86,127008492937429),(87,9335092958718863048861),(91,515044717463179285298995593348),(92,14429167669),(93,1032506375812097156255091974197),(96,9335020879133048807569),(98,549702807765550169408197017732),(101,67102983767830900373586054),(102,959366786456518710),(103,1265541735216627734),(106,11806281034482084618249),(108,136354877710377),(110,3579060199205053571094),(111,8117414157133615882292),(112,108311694327940),(113,1387177408666705940),(114,1013427027905290373),(117,76473745600619275146928169),(119,74962477582580656228229270),(121,12544200348019135275027),(122,1724912745834659862),(123,8449622213886458642565),(126,127008962437172),(127,9335083923479846879284),(128,8449478085502699847732),(131,8539907198078586317027548869140505),(135,91270472073256),(137,17614238568164833406926900441416704025),(144,106114013265960),(147,4095636594410358448172),(148,37782842865465004040388637),(149,1040437629077045423),(151,84122639949876),(153,86321663205428),(155,117107988783156),(157,12013690932),(159,84122639835188),(161,117108257234996),(162,86321663090740),(163,96725429056282854917644313),(164,1393940871747516479141375800033539079272562696),(165,117107988668468),(166,689131016530862120),(168,7896071240446439505981),(169,8322211925),(170,14362550358),(179,255041944849045820856086970372),(180,51509329287318229683920247373133037572),(181,1139541562978074800),(182,5903647237353104646184),(183,1540278906820091926),(185,1000349247404609903721594560550),(188,4021840619162602684460),(193,8265109736052033847348),(197,968374534258720808),(200,123709823770784),(206,1008889889078911009),(213,15238051037014467027031),(215,312047864740300751804156605257785244309436035540074512),(216,932341890627543176),(222,118210050556051),(224,120960977658043),(226,1139528367697231896),(228,6491064347700458010627545504096278),(229,102266259734690),(230,136349240819719),(231,16710983744),(234,63140865403074276630440289066939695132),(236,968387731620339857),(237,77380403053827703516528797),(238,62870636581021727692275848),(239,15101296833),(240,436896998315573313),(243,2398346968101550194705),(247,7674624745370176069774),(248,51509734987502575441508606129801043986),(250,440744436496541064323414622229),(252,20771337624601056345520557229577936921),(255,67103057689934427164221585),(259,9798992004),(263,41408107677786795868889108),(279,123708011462708),(283,923344037020311688),(284,8301741978034516303912),(285,633893309312767016789217656989),(286,7674714813513627435144),(290,876608),(291,122113314174702018944639008),(292,3579060210200840953884),(293,216060880781411),(294,8117526749872475127860),(295,9076694405056833142919),(296,945823066162499755558559875088),(297,671110017394835484),(300,10330568516987066195975),(303,14647012062339038109700),(307,95118829191208),(309,136354543165644),(310,90718635196456),(311,125905154768936),(312,125905155432488),(313,633901771793504323041865416744),(314,125905692565556),(315,125905155432500),(316,774709854475821097),(317,1026915284114505769),(318,74357202871894164084523048),(320,160950945486661509220533534742),(321,614083244893736679500568502301),(322,75566055071188231870718099),(324,4612077878327770497053),(328,11363433067675876794373),(329,100617059360808),(330,96218475716648),(331,127005338427432),(332,100616522227752),(333,127005875298344),(334,127004801294376),(335,614086268315130932480848306311),(337,139104865665236),(338,819750800901324841),(339,1035923583015108649),(340,1035927981531652230),(341,8052730660229118212312928069328921),(342,130870831952070099880812585),(343,123709958037661),(344,12544348966810663755801),(345,114362498097287),(346,7674638251220450508936),(347,9298167925025503092800),(349,125907236134964),(350,76472712488368409553420340),(351,792724804889280552),(352,96768164659240),(353,1000352269719303060980098236441),(354,37783433305404295186980889),(355,7140250064340820585500926894383129),(356,96768030212136),(357,4612145421327199019049),(358,1013430327111295126),(359,2150158271677774314969489882955825),(360,382494994515688989014953727337641728540692),(361,124807321936022),(363,1062963875161702575),(365,250079908047615781915729231880),(366,16980295766),(367,4612122914324849532953),(368,274854728797776962301364633666),(369,140753462198417),(370,1153045213020946568),(372,1135024212408066089),(374,126038965866614135877804085),(376,9076622340863510503464),(377,11363685274753373151252),(378,3579060199205053530137),(380,554644290318933745518697259028),(381,105016045478050),(382,3579082729298489434137),(383,139102516682909),(385,1107986123714519080),(386,4612122915423555682333),(387,102266460979345),(388,37782510923156366763040785),(389,138554371768461),(390,990909030104408212),(392,9298167936027263213632),(396,33551602492314600683782188),(397,20771337592410081520240228794521526318),(398,93097618525725993520513029),(399,1540284404982276118),(401,8486322019207656554536),(403,28412155116929533650141204),(404,8302021209458690121872),(412,4612100385331395133472),(416,32038895664264827462058000),(418,11879702568),(419,950348592085876873),(420,8117436684477937197204),(422,37783433282875301598502932),(423,7674624743720103247912),(424,11879686184),(425,188022595969046),(428,121510330744989),(429,12953460776),(430,11879456808),(432,4501501001627026997318),(436,2535563673064042631638959589335065),(439,127008962781399),(440,12282388532),(441,12550823988),(442,4612122919274396745760),(445,1013423728363749521),(446,123708011634845),(447,37782510923150869070585881),(448,3763572688035064102965),(449,16710942784),(452,102266460979240),(453,37782326446705681499455508),(455,103366039732276),(456,103366039601204),(457,97867541938228),(458,846774597487591476),(459,103365100077108),(463,51513264173823492832552645276297535510),(467,104465886920854),(471,435579043755362817560307727573784619073568),(472,609128765908023778923515134096),(475,262462330902642123870004674578),(476,11363757328498583478292),(477,1139536614571606080),(478,869281050014056581),(481,609123627825693949460714111016),(482,68009715035036669172654216),(483,11806479192864413949969),(484,12987070831176628543513),(489,114852565035850290759737397),(498,948326453140691297561951526965),(502,940944446718709452740103675948),(503,10330559509787811454981),(504,1008892088639037473),(505,4501442454832206561312),(506,139101174251680),(507,103916399468596),(508,139100906020916),(509,567608602120696844904411353793161001803796),(510,4612077878328575631380),(511,1117012564891729936),(512,139101174472756),(514,37782068079683264107937804),(516,103915459944500),(517,1139511322648936488),(518,139100905775156),(519,15975173130948329078804),(520,1139540462795194525),(521,9298023808194401632309),(522,76169411036720840517574803),(524,95118292983860),(526,1000352269719158940293994381341),(531,32038895686787773938122796),(532,14295867528),(533,959367336481046660),(536,1153058406689931318),(537,32040113279997874037760032),(539,76472675441733133644497041),(541,14905446628856040898589),(542,67102135271651103778979985),(548,16980385985),(549,18135842811238431282331656),(550,702645111263600673),(553,8052958442405198745915195285250071),(555,1153027620230922280),(556,119860929085644),(557,32040223973969267557703684),(558,1139537709519003701),(559,1139548711078764750),(560,309515538777373061912037949457),(561,100615448461398),(562,4612122915424025444381),(563,959350843269857414),(568,693271812246240726328182636550),(569,11363757335096324431892),(572,123708816695429),(573,1860047125753815062),(576,1396146124611772457),(577,382498151756759435198178190410558245904404),(578,1031444175261040773),(579,1531271707766267929),(580,1026937276964839556),(584,15237573611468668723282),(590,1107989974219931700),(592,4612100385330925314080),(593,11419342031400631746601832842664817802642496626710),(594,1720443784045010991),(595,71939794170730649237241908),(596,2157984204184902108055627590249609728241708569649328832518),(598,1107986125325435030),(601,16980123801),(604,6936696433976699617332),(605,114362498097192),(607,15053020595190753755202),(608,990909030103982132),(609,1040435979809374248),(610,86321931657268),(611,932334193106534532),(614,1139534415615680718),(617,1585320401457225760),(620,1139536612759576738),(621,8458074319959292453412463599534124),(622,959372834509135924),(625,69521647298010223811608708),(626,1139540462862303411),(627,8449410521610939695156),(628,1026942225304125638),(629,2398355975300804952081),(631,1135037413527888044),(633,1720443783642538031),(634,71335072956955161271705745),(639,12618036870511105089543),(641,66498779261061054690648209),(643,767581161964500669508966850582),(644,8486533721929878282293),(645,7859020123015071555636),(648,139103322210519),(649,9335115476717939425444),(650,932349587209011350),(651,66497856775238581174181940),(656,9445872497402972487732),(658,1071980420802404494),(660,122609976590540),(662,139103590424764),(663,136353736876073),(664,3209972179399069605907),(667,139103322226893),(668,136904298438751),(669,1139547610291929276),(679,1540282755445891091),(680,14362132566),(685,136354878627881),(686,114860939934234693262360653),(687,28412155116929533650272276),(689,103366375276596),(690,1531277205459083332),(691,3468379716618840866835),(696,9335065932723656384674),(705,1108012517094187048),(707,1491011),(708,2398324456700952944660),(710,122060220711062),(713,123709488226454),(716,14430101657),(717,12986944727088527310875),(718,8301994206003068969000),(719,959367336682528904),(720,118210453495986),(721,10330415394599534272529),(722,8449455560355388366900),(723,1031448572635545640),(725,117111814070405),(727,130302598054029),(728,1126023616599310493),(734,1139547060267827360),(746,135255434215631),(747,2515281262251981731506388558430236),(748,15238050988080897646614),(749,633901773121809521683376537640),(754,1139536612759453748),(759,139103322169501),(765,8265145769249046364316),(766,1135030266232471708),(767,71939277558301698171461799),(768,2040001),(772,4612100396326712680468),(777,1013431975707672733),(778,8154312129633034100768),(780,32154218092820564943392167222132992806042644660230),(787,959372835784204340),(789,12953198727),(790,7010586994712637522066),(795,240186059804080545189710766105),(796,51177428023221085793878941840464576518),(798,123159664861280),(799,139103322153165),(800,1711506409751666741),(804,1107986123714625588),(806,10268893316),(809,1062975419294580776),(810,490947339595644932),(811,1000352270420319868178512683025),(812,126035128835760413234176053),(815,841870561786871402707760619572),(816,108864805675048),(819,139103590695117),(822,139103322153113),(826,56497869158019043824793587025449263124),(829,1031448024155627666),(830,14021056788617746849869),(832,1026937276561793160),(833,15238051037009635106856),(837,37782732329121247551463465),(838,32946918338680239438708780),(839,210013902258241),(840,1135012671898640540),(841,8117504253866248740933),(842,3800466176181140906009),(843,309518561313305554164122075180),(844,25994340200031293565616132),(845,475416126771611206299850842134),(849,1639370194458083372),(856,1139536613564719249),(857,139102516387987),(858,12986944728738264948768),(863,1648378493358686254),(867,127005875118215),(868,131407076245678),(869,707149264204210309),(870,8052809885368284702762095335383058),(871,15385147560759206051860),(873,1040455773166641329),(876,56221544604673610776739880),(877,96768164569128),(882,689131016531509288),(886,1927607717301207090),(897,114859759342613973703311405),(898,3210116310531607601177),(905,3468280652822214918176),(906,16980582646),(912,123709823836320),(915,136899398647832),(918,945856537599049875),(924,37783433354946639397535773),(925,210015110283311),(926,1139547059999383758),(927,1157564209300668468),(928,120410818715796),(929,37782326446710080351412253),(930,12544222867120810532889),(931,2150183032292206961375767593132057),(933,1139547610291863716),(937,127008023117960),(941,436896998315261972),(943,5645379300722706219048),(945,7859137218253643218984),(946,135800693096500),(949,119860593524838),(952,116555011227689),(955,8486425602548572790825),(956,8191210140627708854419),(957,136354878750761),(958,1787965337157812228),(959,4612100396326377136148),(960,435607954788752551007933974169184330989574),(961,1823994134176776196),(962,1842008532686258180),(963,959351393092788276),(964,15385147558008749203476),(965,1878069770868924493),(966,1751958533056086060),(967,11806353092076122742801),(968,3547445),(969,7674683292164526555269),(970,136903559970902),(971,2150079032935904588249800676261892),(972,1927609368179474524),(973,64986515060303904690470952),(974,15369609352),(975,1153060608197230779),(978,3481873),(979,15238050989730165088281),(980,4612122919274463871008),(981,69292256571961900360634815544434196500),(982,1139542110049198132),(983,619044981234851520566003335322),(984,1585320401255530525),(985,11806353092076257017881),(990,3449113),(991,139101174374452),(992,3514649),(993,3547417),(994,851275997957562420),(995,8449347462419459481733),(997,4612068860133533548573),(998,3318043),(999,3350811),(1000,8449338455220539523112),(1001,100616321007668),(1002,9482657902457198280744),(1003,3514653),(1004,3547421),(1005,3318049),(1006,95116883034152),(1008,14647097636781151133702),(1010,8117526762517664342163),(1011,1878068120661958733),(1013,3449129),(1014,16644784337),(1015,3579091736499086163988),(1016,15238595925285077114912),(1017,14352044320389790793794),(1018,14499618272979467206722),(1019,1783483730447679532),(1020,4612235510914549817373),(1021,1819512527466643500),(1022,1842030525603495980),(1023,14942340130748496445506),(1025,1153045212618235944),(1027,11252991316006586122306),(1028,124826092304153396034289690),(1029,1878068121400131634),(1032,3579082729299831734292),(1034,15348127941031868137489),(1037,123159664394264),(1039,3547447),(1040,2251609936497299083896645445173292),(1041,3456759802610970293228846808983953707041439748),(1042,4021840609816753848364),(1043,529896369865665727575628357657),(1044,1031427681042202664),(1050,3547457),(1051,32040297760945562395926534),(1052,87971198402612),(1053,262474421489161483201370275844),(1054,7674638256168252850309),(1055,25692699239116721896062996),(1056,3252585),(1057,6567730009708702474301),(1058,232759023736076107084845989908),(1059,4021840612566875078672),(1060,17613609744135223638407868587557593094),(1061,91270472212520),(1062,127008962027560),(1063,14610298737421724516418),(1064,33551455035463848864268334),(1065,824250550828695592),(1066,1002834193910409017964586123268),(1069,1783469987894755344),(1070,9150648035980508545188),(1071,103366643712052),(1074,1117016417478811854),(1075,1531274456545517588),(1077,3468402264857574031380),(1080,8449315932274064138292),(1082,15237560097920403300371),(1083,4612122896730717134873),(1084,136354743509033),(1085,569517103277352646072343863432),(1086,123314344738325600836091970),(1087,100615851286676),(1088,29319661151890547767713814),(1091,11806208974138261053457),(1092,3514721),(1093,4612068860133533679645),(1095,127008693756039),(1096,3416421),(1097,2398355975300804935697),(1098,130853494890641),(1099,127005875339414),(1101,9335065928322052685958),(1108,232759023736076107085114449942),(1111,51177427936563469212387987541813526534),(1112,1860053722890649650),(1113,819690320177823768),(1114,9298113876332685008950),(1115,15385147566805177770004),(1116,102767844941436704780861492),(1117,136354073264332),(1118,436896998315434013),(1120,63144820685877512273553139284926767129),(1121,1116993323170717828),(1125,15101247574),(1126,84628386433217748785111057),(1131,129661205300309603727384597),(1132,14094753692918695297071),(1133,26297272815874931079487513),(1134,1135034113918247005),(1135,1153060604707446836),(1139,4612109404625277739030),(1143,519992851986641166471959576723),(1147,97868145918004),(1149,9076766462650870865972),(1150,76169411045731338307141684),(1151,8215069165220513699564082417418244),(1154,2072825),(1155,1139534415615606868),(1165,14228578388),(1166,1139514621251829812),(1167,869299194304921745),(1170,88515182559248),(1178,11437445242095434915881),(1181,864775247806234688),(1182,959370087005102132),(1184,17181622358),(1185,74356280534688833165500468),(1186,37782510945686461541261367),(1187,1139532216055480524),(1188,8449401510561984184360),(1190,1012719580152844817852717539348),(1192,125905893629992),(1193,117111746928680),(1194,7121298999746992775321),(1195,1139541562978214096),(1199,26297272838396777641328665),(1200,8191210155471317213326),(1201,11363757346091440709661),(1202,124807187562548),(1203,124805576818740),(1204,1117010918040322100),(1205,96725429056282854917668884),(1206,118208037281844),(1207,18135842833758628912242693),(1208,79327843672023878054033827887398684921245696941826068),(1209,123709488275639),(1210,117112082309172),(1211,7859114711802325475380),(1212,959372834039341206),(1215,869298643609600052),(1216,14362001432),(1217,1139548160719028412),(1219,160950945486684027767822196756),(1220,1139534415145410646),(1221,945818230016526465818733936656),(1222,1585320401323024401),(1223,67103315912816914985099409),(1224,29319919527907518755242016),(1225,1121500773101920308),(1226,950360136756658228),(1236,8215069155850231684807248299835396),(1247,4612109404625479065625),(1253,103366039478324),(1256,125351238328361),(1257,14899929223),(1262,136349240836228),(1263,16912449632),(1270,11363649245956354228265),(1277,12618009843414642122777),(1283,135802303840308),(1296,10330568516986596392967),(1300,12618036870511105556559),(1301,8043748802220321210432),(1303,87971198967860),(1304,1031424931592904756),(1306,210015110283326),(1307,1540282755446382614),(1308,12544240884268098854917),(1309,26296424243129542303227924),(1310,28412966809682178847457288),(1311,108313439240333),(1313,11363577188362450542617),(1314,3383639),(1315,3383607),(1319,3416445),(1320,990912328840544404),(1321,37783433354953239219109920),(1322,37783433323428041827393568),(1323,3579091735398031007769),(1324,130857387319462),(1326,1139527814586015897),(1327,1441187618040913952),(1328,1589822349669490710),(1329,1544786353395785750),(1330,8080633274370245238932),(1331,138003474981012),(1332,124807187431476),(1334,84628386433217747979804692),(1335,3383679),(1336,3137917),(1337,4612122919272450531357),(1338,968358592548855860),(1339,954847243776589908),(1340,15384998935372755279892),(1341,1031422181739896884),(1342,11363757328498918924313),(1343,4058720597063177322528),(1344,1067469668241670228),(1345,123707340300424),(1346,106115691282594),(1347,106113140965512),(1348,689132665597231156),(1349,90170222338100),(1350,1153045214095081632),(1351,869298643609600157),(1352,136350247157824),(1354,37783433323410446352719904),(1355,1040435979809603719),(1356,29319919505397767626555414),(1357,4501501003276764282912),(1359,4501428928088392564768),(1362,31132976094333447778410525),(1364,3416405),(1365,29319919527918515348176916),(1366,8412517022467934552116),(1368,1720442134777831503),(1369,250093206785087918140614320157),(1372,127008023134358),(1373,210015110414430),(1374,1927609368179343420),(1375,3449173),(1377,37782658519626953905217568),(1380,29319587432472646057697300),(1382,210015110414398),(1384,2040023),(1385,4612122918174616682528),(1386,3468379716619109343251),(1387,1720443783441031223),(1388,37782510954681564624494617),(1391,4501500985682430394400),(1392,689133215487098908),(1393,9150553422451021217844),(1395,689132662241525788),(1396,135802303709236),(1397,6936846558568276579038940627583052),(1398,123709353992340),(1399,1441187618577842208),(1400,936844940499099784),(1401,8191061518541202309262),(1402,140752589652128),(1405,118211795263540),(1406,2039991),(1407,1116976830227316788),(1409,1153060608666992819),(1410,262470492037476332793191841836),(1411,17181909207),(1413,103364630306868),(1414,117110606028852),(1415,968383332164452484),(1416,1107986125593690175),(1417,240186059803931909357631078412),(1418,120960709206164),(1419,968361891083747463),(1420,25388807397082652290990086),(1421,14647106643980540108804),(1422,15089733919008555704326),(1424,9334737104521325355032),(1425,1153060607593127988),(1427,13758939272),(1429,3416373),(1430,14094852760018017280087),(1432,14094852760017815953495),(1433,135254360342663),(1435,120960574447668),(1436,9076766458802043297844),(1437,3514709),(1438,1013427027301343385),(1439,1031448024155627655),(1440,8301994186211859808392),(1441,127008694263961),(1442,210013231210558),(1444,139104194699489),(1445,116010759012502),(1446,210013029646387),(1447,7010483406423381401742),(1450,1139536614906896436),(1452,1121513416210718772),(1453,1153060609405452476),(1454,3468379728164182761491),(1455,1860038328989499414),(1456,1117010915356762244),(1457,968361891083739188),(1458,968374536339898420),(1461,2398346975799809458208),(1466,37783433282875301464145940),(1467,11806353092076122857501),(1468,2398346975800010735636),(1469,1711436584387518493),(1470,2040039),(1471,117111746961556),(1473,208915598639164),(1474,122406949352292283289100309),(1475,563009333357953084),(1476,37782326356633689086378022),(1477,1396151622304153638),(1478,2398324455052759318560),(1480,4612235510912603635741),(1483,4612100396326712680473),(1484,1445724208050700348),(1486,633883333165579118374440837145),(1489,12618036868861837647879),(1490,3449175),(1491,3137847),(1492,4501428926438655279142),(1493,60147527905544420282515464),(1494,1711498158918287452),(1495,1031424930250530868),(1496,136904298954912),(1498,37783433305410893599178784),(1499,1387141674270367780),(1502,106390084249001693230407705),(1503,139102919516317),(1504,614084758006532751171349880980),(1507,5608481308422950846488),(1508,4612122915424361177113),(1509,140750441693341),(1510,58035486799474759088373812),(1513,136349710696585),(1514,3121495),(1515,3514711),(1517,1116971878934913049),(1518,3579051193653321211912),(1520,1396151622304178214),(1524,15101255873),(1525,17249050688),(1527,29319919527907518889558048),(1529,864775251229179968),(1530,37783433354935644885319712),(1533,37783433305411993916112928),(1534,77380550641284494938177735),(1535,29319919527919614054105110),(1536,1445724208050831420),(1537,4612172442924828983328),(1538,28412966863738020437475350),(1540,1035953268821663768),(1541,3121493),(1542,567044848352607465658708041748),(1544,29318849481636657039179805),(1545,940937193163791765516623454228),(1546,14942340134597927993410),(1547,10330613552982870114321),(1548,130855843790957),(1549,15385147574503101579341),(1552,15237573608719084118071),(1553,14610298741271156064322),(1554,1040453574143000708),(1556,139102516387892),(1557,37783433354950489835978772),(1558,2535563670042060142010111933882393),(1559,1153027620096721041),(1560,4611978784842451255318),(1564,139098758209588),(1565,11363577184513824161817),(1566,71333560125763489279221905),(1567,3457034751261902909926668778704163414525231110),(1568,1860038327513047078),(1569,3579060199205053571097),(1572,31133308234798268361678855),(1573,864776896871931929),(1574,18740379517029239962648584),(1575,15237402456538739040278),(1576,1265558230038773780),(1577,869298094457880736),(1578,9335183031809378451618),(1579,117108257243269),(1580,3800421137435417001991),(1581,1540284404713824326),(1582,959367336950964276),(1583,12987070831177568067609),(1584,127001042673703),(1586,27808430166941764950343700),(1587,4058720593213074628633),(1589,4612100385331260874784),(1590,10330424401798990340103),(1591,2629913),(1594,1139547059999326365),(1595,115456917238169915588354092),(1596,7181353014),(1597,11437445226701668032534),(1599,8191322748762079862938),(1600,32040297760945562395885608),(1601,127008962699471),(1602,25569353822),(1603,62870636653085369849487502),(1604,1878069769794920477),(1605,63477573692331231921579323170702901324),(1607,1108003718585311410),(1608,125909249073204),(1609,7748434238013413949587),(1610,117110270566547),(1611,15790975927630359339028),(1613,29319845686888028522807328),(1615,138552828133500),(1616,84122707042440),(1617,86321931665556),(1619,9150584977888808198276),(1620,1108003718115508287),(1621,19647332212727234408218646),(1623,4612068869480255070237),(1626,68725181423645),(1627,4612172453921891459101),(1629,6715317487940734992405),(1632,4612068869480053448724),(1634,1012754948353597334298070089753),(1635,16712122593),(1636,959370085729984564),(1637,19647332212729982784610326),(1638,1117010917370028164),(1641,10330559516384881221654),(1642,33551491928950896100589612),(1646,123709756547225),(1647,1153045214095073440),(1648,1153045213625295005),(1649,87971467567237),(1650,4612122919271846379549),(1651,87971199107205),(1652,117111142907997),(1653,2040033),(1654,12987070831177568526368),(1655,20771337599841348607198328976205774877),(1657,37783433305411991298613273),(1658,123709957873817),(1660,125909249400884),(1661,138546787024920),(1662,1153060609606852796),(1665,137999716352052),(1666,846784538363160590171068751897),(1667,1535796200598241372),(1671,12987070831176427241489),(1673,127008962699430),(1675,2040035),(1676,4612122914324513988633),(1678,1139536064413335652),(1680,1108016912255041711),(1681,127008962355252),(1682,563003284097785885),(1683,4612122919271846354961),(1684,990909030104014900),(1686,1071978770998018193),(1687,71947000835528008480213431446415867929),(1689,1139516821281816738),(1690,14227914836),(1691,15369781453),(1692,1153045214429700129),(1693,11363577188362450542621),(1695,14020592917858610585653),(1696,37782068102216657152507933),(1698,138555176222816),(1700,9297978754048064987190),(1701,567611759361745005446402918074190282473516),(1702,76473265944715673285705885),(1703,968371786755506323),(1706,25994340335139282386731012),(1707,12986944723789791100945),(1708,12987070831177568362525),(1709,106115355779234),(1711,436899197338763296),(1712,968380035039117478),(1713,1396149973036507155),(1715,1139537163924963430),(1716,1585320401255964704),(1717,29319919527918514005606420),(1719,842263300809064500),(1720,29319919473846178935898120),(1721,36876296074709370749034521),(1722,139102516822221),(1723,8523395679381877997718),(1724,136354408882380),(1729,1720545485649223727),(1731,7674638256169058181253),(1736,3579078225696647258134),(1737,32038858784290777862602780),(1738,208915598762076),(1739,563003284097843229),(1741,1711436584052023325),(1742,15089999660526313381934),(1743,136353871487108),(1745,6896281739058667973788143892611076),(1746,37782510923167361879416857),(1748,32039854998555396720312336),(1749,981902929958592674),(1751,37783433282871452972195881),(1753,15504023757),(1754,2398346975800010866710),(1756,13023815693936053395461),(1757,25636462686),(1758,210013029621815),(1760,130857387704535),(1762,14094897806459651350560),(1763,1441220604597854240),(1765,33249039122131600122552345),(1766,127008023158934),(1767,2535563672459985595237813312790574),(1768,779210707002597512),(1769,8302034753246813429788),(1770,1720442134375030846),(1771,495449840583925815),(1772,76170591758968490734878868),(1773,4624914339080907636745215457599633),(1774,135254360342735),(1775,932341890627543180),(1776,1026937276561686660),(1777,136348636086288),(1782,14905446628855839596585),(1785,495471897899022131086467946101031225884692),(1786,1153027620096893104),(1787,9150521906049991196817),(1789,140752589545632),(1790,208919893876828),(1791,13960265861),(1793,36875705778900111823470621),(1795,28413151353713248545480726),(1796,84122774044726),(1797,1035953271506206761),(1798,255035295425001063863829135382),(1800,1035932929870848134),(1801,29319919527918515347783700),(1802,1121520017038639249),(1804,17614096571487847502513097820594167829),(1805,936844940499099788),(1806,87971199090704),(1807,136903559659574),(1808,1012719580079057849254460727304),(1809,16980582583),(1813,1010196854899879905402200621122),(1815,1153060609606852828),(1818,140752857964720),(1819,29319919527919614859411478),(1823,27808430027330176501858324),(1825,122060220711091),(1826,14905469169393964777511),(1827,10738671751),(1828,10268844167),(1830,66796730625444760787353622),(1834,309514329740872988338164072470),(1837,139103321694361),(1838,529902414494705246778178330649),(1842,136904298971296),(1844,1139528367697477686),(1846,140753327890608),(1849,462804790350093481308189430282136003452934),(1850,4612122917624860639254),(1854,1387141674270367764),(1855,1396151622304153622),(1857,15385147561308760498229),(1858,120960574963845),(1859,3579051193653321211926),(1860,1724914394565255200),(1861,274849892430330135542183084076),(1863,41407996965785061592080406),(1864,12544222866020157857817),(1866,7563957791726800871560),(1868,120960574529669),(1869,11806353092075787296797),(1870,1013431976714698897),(1872,139103322226908),(1873,123709958095008),(1874,4612068860134003310621),(1875,1711436584052072477),(1876,139103590686896),(1880,118210453250196),(1883,3579082729298287919126),(1884,9335178530960543547549),(1886,123709823836317),(1890,84122707067025),(1891,36875853429412795251048468),(1892,1400686560898859058),(1896,237502900961340),(1898,1445708812538994720),(1899,11363649242107861958661),(1900,11806208974137992618001),(1902,8080633258976881049740),(1904,16711950551),(1905,139103590695076),(1906,120960574529683),(1907,3136266277794537988117),(1909,31133418915278655752429609),(1910,14093875475599671697463),(1911,139102651064525),(1912,1139527817807241369),(1914,123709353599109),(1917,720660063086346375),(1918,14430101639),(1919,1720497661591167031),(1921,11806479192865823236121),(1922,15101255815),(1927,125909182128261),(1928,4611978782643293782038),(1929,1013431975909367965),(1930,1396151622304178198),(1931,11437373174605322559513),(1932,140751381332143),(1933,127008022667411),(1938,15385134050510213914643),(1940,135254628819094),(1941,14942245541958624911366),(1944,1265564827444174880),(1946,15101100168),(1947,127008023117957),(1950,123709823656081),(1952,67),(1954,117112082473093),(1956,123709488226487),(1957,140751247253677),(1960,1116972981131706408),(1961,1153045214363517088),(1963,529902414494705247877689942041),(1965,15237433991081509568534),(1968,8301958157414907936913),(1972,104465886683271),(1973,140752924811429),(1975,15053034108739421585474),(1976,262470492037476332793527459884),(1977,4612172460519766794272),(1978,28412966863738020437499911),(1979,4612181467719021535264),(1982,309516142797443911269879291952),(1983,7600914342913118437519),(1985,123709354033357),(1988,136351724003460),(1990,1540340480276619286),(1992,136349710737540),(1994,8301827550826086908040),(1996,609133602755144512689226924182),(1999,106397868775004646683181072),(2001,549495783079452719),(2002,4612181450124217982998),(2003,9261373532570748764310),(2004,567044848352715553701045698645),(2006,1720443784515035223),(2007,3925099952609621029030692009547774545323360284),(2008,1153051262415405230),(2009,11363577191111498047513),(2010,309514329740872973494287368224),(2011,1013406683718885509),(2015,1153045214564941984),(2016,1265563178176782358),(2017,28412966877236173258014740),(2020,1108009218089869462),(2021,1116978479696093205),(2022,1026920777511256105),(2026,37782510945686460199002141),(2029,108814761197036376934490153),(2030,136903559659584),(2031,8302034749398522790045),(2032,262472003526792244406432153644),(2035,1022438075987951764),(2036,1157562007659970644),(2037,1116979029519540358),(2038,8276094660117651752209828521984032),(2039,274842637694658682617046548484),(2040,138555176222774),(2044,139102516387973),(2045,8707899145068238733486),(2049,93092785694959711948185629),(2050,4095636594410694066220),(2051,15369609380),(2052,123708212715665),(2056,122060220588179),(2058,64383048216109430539526196),(2059,11363649242107862130708),(2063,37783433305411993446514748),(2067,120960574496901),(2068,1022421581635739802),(2069,11437373172956055117849),(2070,12581242467601325924372),(2071,12953264263),(2073,87971199082632),(2075,14020088513050138288205),(2076,4564091869069114695291177919750169),(2078,6973432263148120498208),(2080,4612122915424159850521),(2083,114859316620756203868667949),(2084,1139528367697264668),(2085,136904230830144),(2086,720662262310944901),(2087,136904230830134),(2088,959354691829022867),(2089,11806353092075787198481),(2090,15089828501747556081668),(2091,12282175633),(2092,450657327019078901515644575798),(2093,1819512527936544812),(2094,1153027619761291424),(2100,118210453250184),(2104,1531277205459083284),(2105,14094852772111974023247),(2107,12544240884268099321933),(2109,13023964316573926596628),(2111,1720442135247331383),(2112,1139547060267884750),(2114,93091014645392451370721300),(2115,136903425425472),(2119,136902083346496),(2121,123709353599123),(2123,37783433251346255580471321),(2129,106115556941876),(2130,117111746961561),(2131,11437445230550092996630),(2132,139103590449316),(2133,122060220711059),(2135,1711436585126035507),(2137,117108525670452),(2140,1639370194458083389),(2141,2211045117290069552543043917684791),(2144,104465886920839),(2146,10330613552982870097937),(2152,6308091860250353609142682482032660),(2161,88520953921552),(2164,10330320810210796642311),(2170,105015642783906),(2180,1008906931979452512),(2189,33248928320056223494045713),(2201,3579060210200840953881),(2205,2535563671855448907461402672087084),(2206,1873531533537984534),(2213,20771398479259925756917312190813782062),(2220,4612122915425703395350),(2225,1117016417277452492),(2226,37782510945686460199043127),(2229,19647332235236435579535368),(2233,3579082729299831341076),(2235,1540353673946374166),(2237,1139536614907412644),(2238,15503843494),(2248,9150305720623023947792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2675589 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x134460a82cf0585 0x18bc31a8d69131a 0x22344b58fb30ade 0x1f0c5958aa91066) (w 0x47410b87bb0f82 0x103c60a82c2808f 0x21a428f80d7106a 0x214079862f0c6a)) (q (w 0x66c033806d1aaa 0x2efc1ff804719a6 0x276c50f80b90afa 0xb7c513811d042e) (w 0x270401b89ef0056 0x282448b801f126e 0x1eec66940138026 0x82c08e8a79000e))) (q (q (w 0x2aa44339016800f 0x2b406c402b9656 0x3bbc0188a131af2 0x21dc51340378026) (w 0xc4509825d006e 0x4c5048917126e 0x11e0068c2e806f 0x30fa029c5071355)) (q (w 0x14c1b2815d02b2 0x245c4ed8a1f1356 0x37742d58d9e810b 0x1a1450d870b1b9a) (w 0x4c0188a130aa6 0xac40a4037806e 0x14b40238a1311ea 0x287c2be80070796)))) (q (q (q (w 0x270405c811d13b6 0x282465a8a2717d6 0xdc4f78013122e 0x1c21c801e800f) (w 0x3a003c9171412 0x8841fa401f9e52 0x18343464047801a 0x33b431a8d6909a2)) (q (w 0x293c446856f0e66 0x1c743dd87c31552 0x3a46c380a88147 0x1942a0835f046e) (w 0x43140cd815711ea 0x34110811d19a6 0x1eec01580a28153 0x4744ed80b90152))) (q (q (w 0x1952054cd1907ce 0x15bc39986eb0522 0x2cac5548a4f0ad2 0x21047ed40ad823a) (w 0x120422787f7082e 0x3664e08a1f1356 0x1adc1a083130eb9 0x95413c88950572)) (q (w 0x8dc803827f00ca 0xde43018d791ac2 0x1fa446780d918fe 0x2e450980ad1032) (w 0x289c38e8917143e 0x6d41108d87008e 0x15044e0835f1bee 0x2cec22940ad91ea))))) (q (q (q (q (w 0x21424088130fee 0x276c50f89ab00a6 0x245c08e802b1032 0x1944c582b880a7) (w 0x35e46b0823704fe 0x14c63f83790c06 0x97401587e9119e 0xd7c6fb81b5015a)) (q (w 0x2a410a88f50a82 0x34641ea83e70796 0x2e41108047144e 0x4745048013143e) (w 0x24dc48b803713de 0x2aa023c9c1000e 0x3040ec805398ea 0x2de40f389ab11ea))) (q (q (w 0x30ec12a885c810b 0x2aa42b486eb0a8a 0x2a608e80b91656 0x97c02981d91355) (w 0x334c86287f711ea 0x20b43dd8a5f07de 0xf641e589db143e 0xb7c5138085079a)) (q (w 0x2a2042c11d042e 0x2140158a130d4a 0x2e416f8a27023a 0x27bc0038937008e) (w 0x4c5048917006e 0x164c16688ba800f 0x164c7e4800e8027 0xde00681ca8057)))) (q (q (q (w 0x1f12023c00d1509 0x344bf4085801a 0x2ae0068a8e8153 0x2472056c00d1a65) (w 0x3444d40c1801a 0x39e00684c681b3 0x25da04dc00d0135 0x346ad40e9801a)) (q (w 0x4d60068daa81e7 0x43d20acc00d1a99 0x3462a4187801a 0x6ee006843c8373) (w 0x29720e3c00d086d 0x3429041cb801a 0x80600683c483b3 0x309211bc00d131d))) (q (q (w 0x340804265801a 0x9a600683468203 0xbea148c00d09b1 0x3418342c3801a) (w 0xbee0068942859b 0x3e62183c00d1795 0x341a44317801a 0x8be006822e865f)) (q (w 0x15c21a0c00d0bc9 0x3415e4343801a 0xd1e0068b0e857b 0x1f42062c00d0189) (w 0x3411d4349801a 0xd9e006879a8477 0x1b621bbc00d0711 0x341e14379801a)))))) (q (q (q (q (q (w 0x3600680548713 0x1563b9824320b9 0x90e0038be91381 0x12dc331853f0b5d) (w 0x23423f82710086 0x199c37e8ca684e3 0x1c3c666802b0c36 0x440058271000e)) (q (w 0x107c4c3400b800e 0x3aa400583311356 0x245c00889ef023a 0x1c1218083126e) (w 0x3a841a184e88017 0x4429e800b0c36 0x1c3c647400b800e 0x425c4d5841706c6))) (q (q (w 0x1c7425082718672 0x20c0058a2707b6 0x1c00889ef126e 0x2e05c8243122e) (w 0x2c1e1c5ef000d 0x3d240248ebc878b 0xf7438e834d1356 0x2e400583c5144e)) (q (w 0x444f7811d0486 0x26aa005c917000e 0xc8455286c91e92 0x3aa41b789571436) (w 0x2c00889ef0486 0xdbe003853d126e 0x55c24c861b1aed 0x2f8478a8a1b04fe)))) (q (q (q (w 0x2c00382430d0a 0xfd68408510878b 0x291c1e289ab1e92 0xdbc5099085101a) (w 0x1c00889ef023a 0x90c49b800b122e 0x1c7409482708017 0x27bc48b8a1f0172)) (q (w 0xf6c04180070022 0x2c5138243126e 0x4a138c3c30017 0x26ac30d8f130312) (w 0x289c1ee871d069a 0x474005853d04e2 0x1c121801113de 0x41a2003c0b9122e))) (q (q (w 0x2e00389c1012a 0x89c8178ce7040d 0x2c445a6424382ee 0x8442c4427186c6) (w 0x43408f816886df 0x291c1b7811f86ca 0x2ddc5b5882b051e 0x6344ed857d083e)) (q (w 0x8441b283db000e 0x47c2394169926e 0x2324147881f0f22 0xf6c20f8b831712) (w 0x32d4513411f86ca 0x31ec0ab8202851f 0x38bc52385a90bf6 0xcac69d8729101a))))) (q (q (q (q (w 0x38d41e587ed065a 0x14b437186dd1f62 0x1a1450982910d4a 0x24dc3b4852f13de) (w 0x2c4d58a1b1382 0xc469d89ee8523 0x1a144648a130f22 0xa4451383e916f6)) (q (w 0x2c50d89371356 0x3ec75842919412 0x1c14885a10486 0xd4436f40fb9382) (w 0xa4c25686c90d5e 0x16640bb809506ce 0x22c3bb42438e1e 0x21e4148c79d200e))) (q (q (w 0x1fb445d82430657 0x5a44d5870f1e52 0x286c00381770b32 0x1d4a07dca0901f6) (w 0x3ca455c87ed04d2 0x5a678d870b02ee 0x21e207dc00701f6 0x337c45d88030a12)) (q (w 0x1c1208cdd0ee6 0xfd2121ca1b01f6 0x24dc00382830b26 0x9a607d801113de) (w 0x25479a846b0e85 0x27bc49b80070172 0x9a451380fb0022 0xac2848a12865b)))) (q (q (q (w 0x1e44387832d210a 0x2e0c08f88c91356 0xf6c1418269144e 0x2e42be82431382) (w 0x48c003818d13b6 0x3ec00889ef126e 0x3cdc4ee402b9436 0x14f40158f1b111e)) (q (w 0x532015c00701f6 0x2e60d381a3025a 0x1a1402582911425 0x5dc826812d068e) (w 0x27041198a1b0016 0x21e207dc0070056 0x32c37f8d791a6e 0x2c5c4ee81b51a9e))) (q (q (w 0x166482680fb1d8a 0xac4e0823302ee 0x2e50d80070016 0x4b41a38b270095) (w 0x8740bb81a3209a 0x12ea065c0070056 0x32a07dc5270926 0xd1a065c007012a)) (q (w 0x8c481984b519c6 0x414c47a80910a82 0xa1c5c58a471056 0x47e003802b06ca) (w 0x1664794832b1175 0x26ac387800702fa 0x282400580cb023e 0x184c009400b9436))))))) (q (q (q (q (q (q (w 0x2c11a81770c36 0x1c0b480070056 0x2e77e80e6800f 0xd3405d818f2279) (w 0xd9438e84a1083e 0x2bf44ce401387ba 0xf741568ed08057 0x21d443040cb883e)) (q (w 0xe642c388550efa 0x1e568800681cf 0x287208fc3570375 0x2792096c9e905be) (w 0xb2c50e418f972e 0x423a134c9a50487 0xabc50442838c02 0x3a72148c6030c16))) (q (q (w 0x1cec21342ad84d6 0xabe3078a6f146a 0x22a2196c4830329 0x116a1a6c21707b6) (w 0x21b40cb802502de 0x40b445b856b0f76 0x16ec2e68547023a 0x208a0b7c153172e)) (q (w 0x411c18e86711e4a 0x1c741b283a11b7a 0x9ca1b3cabb149e 0x113a139c35b17d6) (w 0xec21b7c2210156 0xd7c07981b70a2a 0x1421d0c221085e 0x1eec3dc8b2b1dae)))) (q (q (q (w 0x26ac1b2811514da 0xc6a1e1c00713fa 0x85402b8e7514aa 0x276c26484f707fe) (w 0x245c4d58161143e 0x2c1218dc00713fa 0x39d452a83e71e62 0x1c740b08057032a)) (q (w 0x410421184250c16 0x15042818df680af 0xd6402b821511ea 0xd6c50f89db0636) (w 0x182c38e80311426 0x289c8208423084a 0x245c00389fd05fe 0x2f5c5d143c59356))) (q (q (w 0x1fec4118783103a 0x14445f880d208e 0x1c741b281190212 0x410421184250c16) (w 0x2bc41858ffa80a3 0x23d46f18541056a 0xc6c02b83c5042a 0x182c212842300a2)) (q (w 0x287c4ed871d2082 0x245c4d5800713fa 0xc4509835b1436 0x24dc17f8a270442) (w 0x245c0188a130786 0x36940a942b59382 0xc443c82b485ff 0x245c4d582ff13de))))) (q (q (q (q (w 0xad650d800713fa 0x663b9853d0031 0x20347df8a4522ed 0xf2c78c8a430092) (w 0x1dcc0b084550476 0xd94144893706b6 0x1c4fe801913de 0x8ee2248a27122e)) (q (w 0x40ac3238e831031 0x151c11d84170e8e 0x287c4ed801913de 0x1c4d5891713fa) (w 0x24da11dc449144e 0x20641838b2b14fa 0x1dcc513823b18f6 0xad45048a910892))) (q (q (w 0x5841b289c11436 0x1c4fe89171356 0xad62a08df68477 0x8541ac88f50fca) (w 0x39f402b831b0796 0xdfc49b8a1f13b6 0xbfc4f780311426 0x108c212860b0e3a)) (q (w 0x245c00389fd2082 0x854874431b9356 0x299457880aa8787 0x23d41ff8de30a82) (w 0x41408487830786 0xc7482387fb0636 0x1e9c45f87b9101a 0x1c7482084250846)))) (q (q (q (w 0xd9450f89db06b6 0x88417f89ef02c2 0x289c4d5837f126e 0x1c4fe891708ba) (w 0x23d41e5891e8637 0x1ee44068c1713da 0xc6c82087a7082e 0x24dc01882211426)) (q (w 0xd9417f837f13de 0x289c48b89ab02c2 0xc6e00389fd08ba 0x27bc1448307126d) (w 0x282454887730032 0x8ec22e8a270636 0x1c4fe89ab06ca 0x23409040199382))) (q (q (w 0x2b47c4823b8526 0x2b64e0842f04e6 0xf2c0568465144d 0x10bc00389fd08a2) (w 0x2b649b89c106b6 0x2b43b48305144d 0x644e089370416 0x2b600389fd122e)) (q (w 0x32541b7823b040d 0x5c1ad842f015a 0x24da056c0191382 0x1c4f789fd117a) (w 0x8846fe844e8477 0x1d1459d88c70476 0x2b44f781530b86 0x245c00389fd06b6)))))) (q (q (q (q (q (w 0x2b64e08019085e 0x2b211dc2b511e9 0x166c25f42738ab6 0x74c42384e103a2) (w 0x32dc34283e9129a 0x22143ec85c30416 0xee43e190c51552 0x4740a988690f22)) (q (w 0x1d144308a451452 0x157466a42898a8e 0x188c38e8fad0b2e 0x6d428a81fd0c06) (w 0x24dc6c38df71f12 0x15041af822b0512 0x43141dc80e311ea 0x1e445378885118e))) (q (q (w 0x21845548b3b0f86 0x4740a9874510d2 0x286c056827313de 0x642178a1f13b6) (w 0x27f448b86251382 0x2347c440ad800e 0x10bc1ad84c300fe 0x29bc1578c8a80ff)) (q (w 0xf541f386eb148a 0x431422582db0f72 0x85452a807304ba 0xda0fec60b0e3a) (w 0x1b7c36086c31782 0x7a43f681b70616 0x7a60188a6503ca 0x1b0c1508a590255)))) (q (q (q (w 0xf9c80240ab8156 0x1ea454d84f707aa 0x7a42d9835915a6 0x287c10a81fd020a) (w 0x1fc11086650732 0x24dc05580311426 0x289c38e860b19e6 0x1c4fe891708ba)) (q (w 0x8ec4e08019015a 0x182c6798937192a 0x117451380190e3a 0x1c4fe8917015a) (w 0x8540398baa8257 0x6dc814867902ae 0x3cc36883a111ea 0xc1c055812b06be))) (q (q (w 0x33cc49b870d085e 0x1174513871d0c16 0x1fc00389fd122e 0x1fe4e08019015a) (w 0x13e426a82af106d 0x218402783d507ce 0x381c68c8aab1856 0x4742a387450702)) (q (w 0x182c03f89ef11ba 0x199422e8a270e3a 0x1c4fe8a1f015a 0x13e00c8399122e) (w 0x1dcc0ef8dfb10c9 0xd7c2d188f480ff 0x21a434e87c31cda 0x289c3b98487196e))))) (q (q (q (q (w 0x1c4fe85470892 0xdf449b40ab922e 0x115c03f89ef0156 0x13c5048a910ee6) (w 0x664e08019085e 0x29bc23d84f310a1 0xcb2027c7b91e62 0x51c677407f842e)) (q (w 0x183c3088b8311b2 0x1ee45378a4f07ba 0x45407187c11066 0x74a055c7bb1656) (w 0x213c2e98c970fae 0x2b61ee860f0c22 0x1ff2071c1611e21 0x371c2238f6f05de))) (q (q (w 0x20cc5c18735094a 0x1ee43e08a4f14de 0x6ba095c71d0f76 0x2cac5278109208e) (w 0x3e9440c8a3b062a 0x58478b841f1b6a 0x51e38e83dd06ca 0x20cc4b5863902f1)) (q (w 0x1f045958789116e 0x5e61ee819b0f76 0x5fc7c480790471 0x1cec12e87aa80f3) (w 0x29bc1dc838d09be 0x1ee45958789116e 0x6ea0d7c3dd0f76 0x179c75041b78c2e)))) (q (q (q (w 0x27c05641d38546 0x1b482a877d097e 0x2ac0cd86110c1e 0x27e0ad815f022a) (w 0xab405b80c310c9 0x11f404f88f5045a 0xb44f78f350852 0x66c032853d196a)) (q (w 0x28240e98a270156 0x276c50f86030c16 0x640418937022a 0xb600389fd122e) (w 0x27f451382910545 0x1eec1fd905a813f 0x2ae08e819b22d6 0x20fa056c3dd05a1))) (q (q (w 0x65482a8023004a 0x4741ee80ab015a 0x173425f87ff0a8e 0x40e44f74023972e) (w 0x14f430182231fbe 0xb404f860b1412 0x6448b800713fa 0x12fc2e38460804b)) (q (w 0xeba016c067163a 0x18cc26987f10f62 0x204c5958889105a 0x108420d8639101a) (w 0x284c04fc3db064e 0x287c4ed82a30062 0xd340af81150106 0x27f400c8937004a)))))))) (q (q (q (q (q (q (q (w 0x3562055c917000e 0x2ac51385cb20f6 0x45400c83db004a 0x9aa055c917126e) (w 0xa8c056c1d30c7e 0x2ac5048007016f 0x23244608aba83a7 0x2cac3c88a6f105a)) (q (w 0xc45098639101a 0xc9c2108cb513de 0x14f450f89db0e3a 0x74c51380ab1412) (w 0x20c08a884502be 0x6449b83db004a 0x2ae48b800713fa 0x3542eb859707fd))) (q (q (w 0x134c31787f10f02 0x2224416819b0c66 0x20344098b2b0f82 0xc9c0af84210c72) (w 0x70c50f89db108a 0xc450981530156 0x6410b85670546 0x1c4fe8a27122e)) (q (w 0x2cc42eb4115804a 0x2914537888d0c5e 0x147428f87b90f86 0x85c0a98d710336) (w 0x77e1ae8df683a7 0x35c40e9851b11ea 0x70c64a8217004a 0xa8c05589db143e)))) (q (q (q (w 0x117450d86951356 0x6400389fd144e 0x21241ff41d3922e 0x18bc2eb8597168a) (w 0x29bc44684ff09a6 0x1ee43e18f31148a 0x54c0e18a1f13b6 0x1aec88d41fd842e)) (q (w 0x1df43c187f720b6 0x15040ef423980da 0x57c11c88f503bf 0x159c0e981fd032a) (w 0xf341ec8025042e 0x276c50f8c95022a 0x1a544d582a30156 0x27f4513845d1436))) (q (q (w 0x1a1448b8019000e 0xa8c0188a131436 0x1c4fe8a2708ba 0x1d9c31f81da822b) (w 0x17d408a8a090a7a 0x2ac0038a270546 0x1fc403a8e8a822b 0x29bc44488c91576)) (q (w 0x18e440688130f22 0x1c74210841b14aa 0xdd450f89db15b2 0x9410b884502be) (w 0x284c00389fd07ba 0x6416f89ef0062 0xbca0e9c917022a 0xcec4168c031656))))) (q (q (q (q (w 0x1df43c187f70cae 0x6da036c3dd00da 0x23d429e83ff069e 0x1fdc1738896836f) (w 0xe9c14f877d054e 0x23d457881b700e2 0x57c0bc806500da 0x276c422856702ae)) (q (w 0x1c4fe853d143e 0x74c50480ab0446 0x108420b8b791356 0xf7448b83270836) (w 0x5e600c8025022a 0x23d46f18079036d 0x6de77a842a80f3 0x27bc5cb85b31d45))) (q (q (w 0x23d4111829f036e 0x26fc4d581790426 0x2824012800713fa 0x6448b80ab03a6) (w 0x1a9c27a41db822a 0x20fc349889683fb 0x284c342825d1436 0x16cc0ed826b03fa)) (q (w 0x6dc4f78547172e 0x88c29e83dd053e 0x26fc4d5807911ea 0x5e4109800713fa) (w 0x282408a8025122e 0x76e00c80ab03a6 0x21cc3c883b9115d 0x27bc2af8a370842)))) (q (q (q (w 0x6146fb81b70662 0x28840ed815702fe 0x26fc4d58079035e 0xf740558a1f13b6) (w 0x27f40e98a090a7a 0x23d408a8025000e 0x6448b81790426 0x2c7418f8fec80f3)) (q (w 0x3cc42478a45111a 0x66451e87b90f86 0x21cc41a80d4822b 0x151424585811532) (w 0x35603285790962 0x22ea031c49700c5 0x3e2414c80630e82 0x325423a847d01c2))) (q (q (w 0x1fb406a83fe81c3 0x19407085790aaa 0x9450f89db022a 0x27bc2fa8217020a) (w 0x26ac0558079023a 0x27f422e8a1b0d2a 0x35648b8019000e 0x5e6220888720b5)) (q (w 0x29bc4448b2d0c31 0x20ac4198ed5148a 0x8ea0bfc15f0212 0x5fc22381790662) (w 0x276c06a815f0f06 0x42408c8025143e 0x26ac0558c95042e 0x27f422e8a1b0d2a)))))) (q (q (q (q (q (w 0x4744f78019000e 0x8e206ac91700f2 0x15e42aa83ff00ce 0x287c4ed806501c2) (w 0xcd447a40e18bea 0x416c18787b3038e 0x5fc3be87830fee 0xf34070811502be)) (q (w 0x287c4ed80d507b2 0x42408c8105004a 0x4744f785f5042e 0x1a544d580ab00f2) (w 0x1c4fe845d1436 0x286c34289170032 0x27bc0188a1308ba 0x1c4fe8079023a))) (q (q (w 0x20ac32b40d5922e 0xa6c1e181ab0f06 0x287c4ed8a1b009e 0x13e5e489ab042e) (w 0x45454c851d0059 0x287c4ed804f1076 0xf741ba81090232 0x1c4fe871d14aa)) (q (w 0x284c0128019042e 0x1e408e89ef0062 0xb606a8a27122e 0x1e0c25f8ed50cad) (w 0x23d4016815f20aa 0x46450f89db03be 0x1c7452a83750212 0xc45098025042e)))) (q (q (q (w 0x26ac05583dd192a 0x6406a8a271792 0x4744f7800713fa 0x962016c91700f2) (w 0x416c58287831e62 0x108420d802d152a 0x1c7456c837514aa 0x85c06a8a2707ba)) (q (w 0x9400c8a1f13b6 0xc450981090232 0x245c03c811d13de 0x3f7a00cc00713fa) (w 0x14f4576822304d6 0x41405580191412 0x245c03c811d13de 0x3b646378c168033))) (q (q (w 0x6a40a08f90804b 0x254016c227150e 0x13e0038a270546 0x289c4e084b30031) (w 0x78c2018a3e80f3 0x6d42ab87e50af2 0x35601689ee8157 0x3864f78979126d)) (q (w 0x27f48ac860b1a4e 0x23d47c88019000e 0x456406a80910116 0x45600c800713fa) (w 0x22c7c8905113b9 0xb6113802d205e 0x22e4e0811500f1 0x2aa08ac14d033d))))) (q (q (q (q (w 0x4f40cf814d011e 0x170c2e589ef126e 0x2ae00c82270b66 0xe2a027c04f0031) (w 0x354055819f020a 0xb2412a8019044e 0x6404a804f06b6 0x13e04581571382)) (q (w 0x2ae2e185cb01c1 0x64513802d0545 0x7c41c240d5800e 0x3861b281631b7a) (w 0x316a016c02d0031 0xb44f790711dce 0x29bc55f873b01c2 0x231440f8791148a))) (q (q (w 0x2ac39b88c9117e 0x287c30580d50e3a 0x270400c800713fa 0x13e027808b02ae) (w 0x22e2798ba70901 0x113c1af805901e5 0x8cc2178175074e 0x105c13f8ba880b3)) (q (w 0xd6c04a89550042 0x13c1f489370796 0x27f430580191382 0xd9403c871d000e) (w 0x20943c88ed68157 0x30ac58d88690a3e 0x1f848b990711556 0x170c2198f750436)))) (q (q (q (w 0x276c01689ef0a8e 0xfa44e08019031a 0x1fdc1b2871d0c16 0x2ac04587fb0fb6) (w 0x287c1f3800713fa 0x22e027807907aa 0xf2c04580591355 0x13c03c83e9126e)) (q (w 0x1d72027c0191382 0x1c9453787831c8a 0x98c130810d009a 0x1c4c6658a9f1056) (w 0xf6c74d8c110b12 0x13620f83650422 0x254c01e84970565 0x1a142ea8a1a80b3))) (q (q (w 0x1fb402c90a5007a 0x1d044ee86f30dfa 0x4f47fc8ef10d66 0xc4509804d126e) (w 0x287c4ed8a270546 0x27f4305804f0032 0x5940134059800e 0x1e4406e8473070a)) (q (w 0x3bb453988d50492 0xd9420f805907ba 0x182c0278019031a 0x119a013c00713fa) (w 0x1e605e80598262 0x5d410e8c950229 0x35d43d7408b827a 0x2d2c22f81f303d6))))))) (q (q (q (q (q (q (w 0xa64031873d074e 0x4c469389dd144e 0x315c2cf81a5126e 0x86421989ef0116) (w 0x182c0278a1f13b6 0x5d404a800713fa 0x18e01389ab0032 0x5d40318ca111e9)) (q (w 0x6404a80271356 0x29143428aea80c7 0x3b5437585c90b72 0x1e3c55989911056) (w 0xf6c108860b067a 0x5040e6809e8117 0x23d476281050262 0x27bc0188a130116))) (q (q (w 0x287c4ed8211117a 0x18c00389fd0c16 0x26ac00c8175009e 0x2f4c0d04063804e) (w 0x5d44f78c95027a 0x3b9c30440ab843a 0x7841ee85c322b2 0x18c49b80ab02a6)) (q (w 0x26ac00c800713fa 0x136a013c04f004e 0x2214189833704ba 0x1ad45f789911f6a) (w 0x13e0a983dd0b86 0x18e72480590351 0x3e443af80590345 0x2704504859d0482)))) (q (q (q (w 0xa3a055c0270032 0x9c50489c10892 0x2ae49b80ab13de 0x2e47c880890779) (w 0x282400c89c10482 0x68a055c0ab004e 0xd740478f9500f2 0x219431d40798452)) (q (w 0x3e5403c81f70186 0x23d42a1835d011e 0x19b45138129041a 0x2ac4d58a1f0452) (w 0x1e600c80271412 0x9ac76e91630c75 0x17a411a80e50076 0x53201dc13d167a))) (q (q (w 0xec7c88b412126 0x24dc00c80271412 0x17443a1403b80f2 0x29bc77f8dd280f3) (w 0x11cc24b880d0092 0x282400c81051fd6 0x1b7a05ec937004e 0xcc435b8a4f1a7e)) (q (w 0x39fc6da8fa51032 0x1e405e81a302ae 0xf7438e803b13de 0x8a41728767144e) (w 0x12ec4d580ab06ca 0x25429e84b708d6 0xee0138a090032 0x9c50480951505))))) (q (q (q (q (w 0x7ea01dc0190076 0x2ae7f581d7018e 0xa8a02ac35f00a9 0x2d3c31640bd8bce) (w 0x5d421781a31efe 0x3568018a12818f 0x2ae09c8f910155 0x338c7f58f910345)) (q (w 0x9c50482351c8e 0x83409440e18032 0x401c7a5827881cb 0x2cec2b686511426) (w 0x258c39c8ec71026 0x11e42d985470246 0xb41358af513de 0x3944e08cf50ee6))) (q (q (w 0x27f401d8a1f06ca 0x1c7449b83e911ea 0x282411485bd144e 0xb60038019004e) (w 0x27042d98b99078d 0x39629e8cf50c76 0x27bc01880d515d9 0x111c4168b2b1912)) (q (w 0x31c4e0833d041a 0x26ac072826b0c3a 0x289c1f4871d005a 0xec00382290b7a) (w 0x23d40138a090032 0x105c3bc402d926e 0x20d40d0843f17a6 0x2ac4d588c902ea)))) (q (q (q (w 0xcf41ee80cb1706 0x374c4e085b30092 0x70c29e803b19ea 0x282472d8a27046a) (w 0xb2a055c019004e 0xcac50d40c79efa 0x9ac01d8feb111e 0x282401688f50156)) (q (w 0x104a06ac019004e 0x79437980b10762 0x2f4c0da872d03c6 0x31c4d580d50342) (w 0x27bc3b989c1067a 0x17b48528ce11f22 0x2ac135861d08f2 0x14f447a803b13b6))) (q (q (w 0xb472d8a27046a 0xb600c80271412 0x3cf411e84f104d5 0x2ae048853f19ea) (w 0x6a4552805913dd 0x2ac4e082cb1c92 0x16f451380910076 0x9c504802d047e)) (q (w 0x24dc4d580070032 0x1e423590088157 0x5d4100886513de 0x16f451380551382) (w 0x2440558007126e 0x9c504802d047e 0x10a44f740558032 0x284c12e8b750ba2)))))) (q (q (q (q (q (w 0x41402a82ad0f3a 0xfa405581750342 0x24429f803b126e 0x8fc2de8a270e3a) (w 0x640138a09005a 0x80a00cc0e1000e 0x2bf44d24027864a 0x24441bf8a1c805b)) (q (w 0x15604780628077 0x2832031c25b12dd 0x2c841c1805d009a 0x161c0038a171ace) (w 0x2df450e801916fa 0x15447140798032 0x246402e8a1480ab 0x8740b680b880bb))) (q (q (w 0x2467d7862e811f 0x2360468081040d 0x2402055c185040d 0x84c0a340b1819a) (w 0x5844df8f110c1e 0x3367ab89f2818f 0x29da06ac12d1405 0x38610e80b919c6)) (q (w 0x3962c081670afd 0x3f72086cafd134d 0x128208ac019000e 0x387c10b83690b8e) (w 0x643ca89f91392 0x2b5a091c007022a 0x20b446784411a72 0x107c00980bb0b66)))) (q (q (q (w 0x1c443798709133e 0x1c7409189f30eda 0x45400c879507ba 0x332009c00713c6) (w 0x643ca811519d6 0x4e0098561000e 0x2ee3b0876f1385 0x291423d8d051eb5)) (q (w 0x2ec38c40cd8c16 0x234c1b341158032 0x2f5c3dc880d103e 0x27ec066887310da) (w 0x62091cfa302c2 0x182c09141298e32 0x3b5c3cb41238e3a 0x203410a9047032e))) (q (q (w 0x15c24788bf0f72 0x48c7d180cd0846 0xd940b0904100a2 0xc457e89b9132e) (w 0x26cc4dd89bd0e3a 0x4a43b789b7135e 0x454009801916fa 0x62028c01919d6)) (q (w 0x2e744db40578c02 0x14402b801302a6 0x9c202bc01919d6 0x19bc53788b10e12) (w 0x209c4308157132e 0x45cc40882ff0c16 0x26dc4dd871d0ad2 0x15c3b6876f056e))))) (q (q (q (q (w 0xc0a98547023a 0x645be800700a2 0x159c03640518026 0x281446d80c680af) (w 0x1440a982df1342 0x310c6a2406d8026 0xec0634115935a 0x63450b8a03134a)) (q (w 0x1d843b6811516fa 0x6400980510252 0x171c02b81488077 0x106c21083dd15a6) (w 0xf202bc60b15b2 0x2c742ba84bf09ee 0x16c4708057020a 0x2341038429008a))) (q (q (w 0x171c0188e991dca 0x2b4c49083750b66 0x269c4d083050c16 0x1b42c380e3133a) (w 0x1d843b6811507ba 0x14400c80130252 0x31c4d0403b8076 0xec10b8209140a)) (q (w 0x1db43b08051022a 0x2bf400c80130252 0x2ac4167403b8032 0x2f5c41a88d3088e) (w 0x20ec54c858510e6 0x1c7403f81190212 0xf7456985c706ea 0x1463058ad90836)))) (q (q (q (w 0x1a144d980311371 0x18044dd899705fe 0xec009801916fa 0x9a202bc0190506) (w 0x16e00c8b7d120a 0x13c4ce80311f99 0x4c10b860b0d2a 0x1b601d805700b6)) (q (w 0x280203fc9051a89 0x16c67586850062 0x6401d805700da 0x27940fc818e818f) (w 0x31c6758a051342 0x15c02d806d00fe 0x91a02bc03b0032 0x16e25f87831daa))) (q (q (w 0x3a643c18045040d 0x24c464a85b320b6 0x18c7da8a9f152a 0x85c30588770a62) (w 0x9741ee871d1406 0x1c445068a1d0eda 0x18044dd80310e2a 0xec5be89d5142e)) (q (w 0x4c00c80570e12 0x26e4342803a80db 0x64300806d0062 0x647118056818f) (w 0x171c82a805a81c7 0xdd4031815b02be 0x85c1ee805115a6 0x38c17440518c16))))))))) (q (q (q (q (q (q (q (q (w 0x4c036803b00a2 0xc44e8405b818e 0x233c5278640818f 0x31c02d8dbb0e2a) (w 0x15c384803b0c16 0x64300806d0026 0xc46638a0080b7 0xec036805b0d0a)) (q (w 0x16e00c80570e12 0xf541f3878d10ad 0x1ae468c84d50a46 0x30ac55582150d76) (w 0x10cc2e188270e3a 0x26cc0a98547023a 0x1c12289bb135e 0x4c305805b16fa))) (q (q (w 0x3aa036c0190c02 0x37b417389910b66 0x271402889f120b6 0x645be89e913d6) (w 0x182c10b804f00b6 0x1b420d80130076 0x1b9c39184a8818f 0x2a7c5af8b2b1112)) (q (w 0x20ac41688331daa 0x18c3c18247018e 0x31245ae89c513d6 0x645be804f13d2) (w 0x182c036821700b6 0x9e2031c0130076 0x14ec3a5847f1ed6 0x27c47f480630796)))) (q (q (q (w 0x27a44f589c500a2 0x85c027805b16fa 0x4c036803b0c16 0x1a1468e40638032) (w 0x271402889f100c6 0x85c02789e913d6 0x2df4003860b00da 0x16c009803b0032)) (q (w 0x180466389b6809f 0x13c00c80570e12 0x1c2466389e480a3 0x13c02d801900ae) (w 0x1b61118e1480c7 0x2df406a893111e2 0x3304001805b0032 0x1dfc2d981e70a8e))) (q (q (w 0x54c08e805107ba 0x16e01d801300c6 0x184435c848d06c1 0xb9c46483ec818f) (w 0x44241c681bb0f22 0x3561ee801d04b6 0x20fc0b782570d45 0x12fc2a3845b20aa)) (q (w 0x16ec2e687f31142 0x54c08e83dd0efe 0x180c248880c81c7 0x38c12d80d5071a) (w 0x79c660892d11da 0x17343f988a10d0a 0x16ec2a3871d018e 0x54c08e83dd0efe))))) (q (q (q (q (w 0x6401182051762 0x16ec2d9804f00ae 0xec08e83dd0efe 0x1c74028805b018e) (w 0x4c031854702a6 0x24cc03688f28047 0x249470a4057940a 0x15c01189cd11ca)) (q (w 0x33040f3877f0b66 0x151c027803b0032 0x18c0a983dd023a 0x23a009c0510026) (w 0x81402a4023827a 0x8c4918ce51a4e 0x643b780bb1206 0x1c00989810c16))) (q (q (w 0xe1c58c8bb68077 0x8c490404f86ca 0xf7438e83e480a3 0xec38c405595ae) (w 0x182c4c0403b8032 0x17202dc0070026 0x241400c4063920a 0x134011893880db)) (q (w 0x3d0403689191446 0x6400980630076 0x13648289ac8047 0x64011806395fa) (w 0x1c5c37980548047 0x16c011803b0032 0x2bf43fc805080ab 0x8c02a87270e3a)))) (q (q (q (w 0x4c00c803b00b6 0x38453989288047 0x182c20f87191fd2 0x8c4d989090056) (w 0x4c4c080190c02 0x241448c4023800e 0x24ea01dc0190026 0x1804028c3830d0a)) (q (w 0x72c49840558032 0x645be8a1d00f2 0x1c00989810732 0x1d342fa892e80db) (w 0x3a6c02783cb19fa 0x291c38d8b2b1056 0x123c5d481631032 0x3bac20f80dd1716))) (q (q (w 0x1c009898106ca 0x643b08023050e 0xec02a806d0d0a 0x172027c02300b6) (w 0x16c036804f0d0a 0x13e00980230076 0x27a02ac0bb0861 0x3b140828059008a)) (q (w 0x8440458e0911c2 0x72c37989211e8a 0x2bf44d380b10e2a 0xec02a805b1e82) (w 0x6402786010046 0x3fc400380131302 0x240a01dc019009e 0x645be89110d16)))))) (q (q (q (q (q (w 0x180402880458026 0x2df4121404f8032 0x1cbc027868b0032 0xb65be802c809f) (w 0xb43428afd0161 0x4c00c803b009e 0x1adc171402d8046 0x414c3ae8a8111d2)) (q (w 0x207c41588d50d0a 0x1a2c5c58fe9148e 0x1c4c0860b083e 0x4c015828706ca) (w 0x26cc00c8b7d13d2 0x643008023005a 0x4c675881a8047 0x62016c0070032))) (q (q (w 0x8c016403b99d6 0x2afc23585648047 0x122c0ce88c50cc2 0x170c0f084331706) (w 0xf744898f411036 0x54c00c86011206 0x1c00989810046 0x392016c01919d6)) (q (w 0x18244368111024a 0x170c022860b05da 0x243c5be89110a8e 0x26040118153005a) (w 0x643008903000e 0x4c01d881b0026 0x302c1e94045800e 0x54c236869f0aca)))) (q (q (q (w 0x114342802c809f 0x4c00c8b7d1222 0x2b846718bf2805b 0x37ca022c923012a) (w 0x1fdc3fe87e1114a 0xa1c6d78ba90846 0x31647d18205008a 0x1c743058433117a)) (q (w 0xe0c57e899706ca 0x18042a38f41039e 0xb401a85c30032 0x1c009898102a6) (w 0x81421940458046 0xb47a080950352 0x54c2e18609020a 0x8c00380131302))) (q (q (w 0x1448b2810c80a3 0x54c1ee85c30032 0x1c00989810046 0x2df457e826880a3) (w 0x260401180030032 0x39202ac0070026 0x151c3058b8317aa 0x1824092811107ba)) (q (w 0x4c4c081530b86 0x14402a8023000e 0x54c2e180510196 0x8c00380131302) (w 0x26040168035008a 0x21aa022c0070026 0x2e40d48157020a 0x22f42198923040a))))) (q (q (q (q (w 0x18047a080950c16 0x1c4c081530b86 0x6400981cf0046 0x1a140224051805a) (w 0xd400c80510706 0x1c0098981005a 0x2694340887e80a3 0x22f48b2848b1262)) (q (w 0x15845be80950702 0x193c01680350b86 0x54c02883dd008a 0x1c00989810046) (w 0x1f8442d40558032 0x123c80f86090432 0x78430580c70866 0x170c2a38f410e3a))) (q (q (w 0x144027815307ba 0x8c022802d006a 0x321400380131302 0x170c02a860b1706) (w 0xb401a805107ba 0x4c4c0802302a6 0x415c134404f800e 0xc00c8b7d11e2)) (q (w 0x1c00989810046 0x20b43c78685005a 0x54c1ee804f0cb2 0x114016803500a2) (w 0x1c00989810046 0x97c3e440078076 0x662f889468027 0x81a011cc83015d)))) (q (q (q (w 0x8ac1af862b1b0e 0xee3108528805b 0x38aa016c5410059 0x153c0d640458b8e) (w 0x18142a6871f1012 0x16c4007404f948a 0x2bb40c88a67007a 0x1df201ec2230bd2)) (q (w 0x42ac103405182b6 0x11f409a86211dfa 0x2c542bb85df0032 0x26244ff40558aa6) (w 0x1bcc2d840598c7a 0x5dc2cc801e80b7 0x176339907e803f 0x192c3858d37003d))) (q (q (w 0x1567778054803f 0x3872036c077040d 0x5f43244077a1c6 0x1c2068eb880f3) (w 0x1c137917a8117 0x27e34a8a1c811f 0x2be00383f90f3d 0x142a058c007045d)) (q (w 0x367402240b9800e 0x32e00384dc8177 0x1e206ac4d50d19 0x1e6003870f0286) (w 0xb0408782c31ed1 0x440c140dd8532 0x2c1ac4011800e 0x1c2a98d2912da))))))) (q (q (q (q (q (q (w 0x2f1c28d8ac88017 0x1eb4097816b1212 0xd141bc82c1040e 0x3041fc8105007e) (w 0x194c4b2896708d6 0x9bc01886a51dc6 0x7041bb403f800e 0x25480382c9001e)) (q (w 0x386003826f01f6 0x22610380890645 0xc41a485fd01c1 0xfc48b80070c4a) (w 0x29d41a3403f9302 0x11fc5b080ef0b22 0x401c85486f10dfa 0x328a070c0071dc6))) (q (q (w 0x1c0bb80e3898a 0x107c38e8b91126e 0x1a4037869881cb 0x1fac1ce82b906da) (w 0x20ac4178cab148e 0x89447a9053067a 0x286c5718287040a 0x7c12a8277083e)) (q (w 0x1c0728cfb01c2 0x27f401f85871356 0x1e74515403f922e 0x245c01789c080d3) (w 0xfe003803f00df 0x3860a985c31289 0x1c67c86ff09cd 0x213414e820681cb)))) (q (q (q (w 0x27bc07089aa81d7 0x1c037803f0062 0x1be03d81dc807f 0x352077c805067d) (w 0x371431786350c0e 0x3ee2d2820681ab 0x289c352840d0a25 0xc44f785b30b86)) (q (w 0x197a084c00704de 0x1c5548a4f175a 0x94428f8e8a821b 0x2bbc5de907f1b06) (w 0x20b440c8885119e 0x1ea46af860d021a 0x107c1e583d107c2 0x1c74137821718d6))) (q (q (w 0x25947d4410d800e 0x2704851810f872e 0xc44f7871d021a 0x1c084826f143e) (w 0x3b8c37e885c8213 0x289c4fe81118d4a 0x27bc137810902a6 0x1ba084c0070062)) (q (w 0x23d41a580bf0fda 0x9d4103889302b2 0x1cfc1c78a7b020a 0x1d443a784e5083e) (w 0x1a942068c390822 0x27bc2d985c3144e 0x1cca037c0070062 0x223446488d501aa))))) (q (q (q (q (w 0x1c7463583e11a5e 0x1c08740bf842e 0x27bc32780be81ab 0x4240378a1f0062) (w 0x43e01f89ab0b0e 0x147c2758e191125 0xb34368879e822b 0x37dc09a80c30a32)) (q (w 0x45447a86b100a6 0x18bc31a86030c1a 0x27bc20f8d5f143e 0x10443f682170062) (w 0x14e003840d0d4a 0x2bbc63688ff02e5 0x36e441a881f0f86 0x286c1438053111a))) (q (q (w 0x85c50f89ef0046 0x30e40038031081a 0x43c0a98a2713fa 0x42401889ef00de) (w 0x1c01f85871356 0x170c1dd8a268047 0x14e01889ef0b66 0x293c39990b90e6d)) (q (w 0x12fc4518cc50f76 0x23d46878c23182a 0x18344fe896d005a 0x287c3178d690c16) (w 0x128a037c0070e3a 0x1c38e8a1f02c2 0x1bc0168bda821f 0x193c08789fd12da)))) (q (q (q (w 0x428c02981090386 0xc44f78a271382 0x24d450d406f800e 0x1adc34684a71836) (w 0x364c5a28acd1baa 0x1cdc4fe869d05ee 0x193c38e810f0e66 0x428c02981c3143e)) (q (w 0xc44f78a271382 0x2214527888d103e 0x8c037888314de 0x161c01f89ab0212) (w 0x428c2964053800e 0x8c4e08053000e 0x4340888a268047 0x287c01889ef04de))) (q (q (w 0x14e00382fd13fa 0x3c40d980710025 0x2f747438637076a 0x36a426b84d11626) (w 0x171431786350c1a 0x107c449820b1abe 0x10746b189a88027 0x36e441a881f0f86)) (q (w 0x287c0298013111a 0x27bc2e2841f0416 0x1c1a040138062 0x367c07c802680a7) (w 0x2040468e110552 0x25446bc864b12ce 0x401c60682c90582 0xc44f7826f06b6)))))) (q (q (q (q (q (w 0x9e0038053144e 0x36a459d84d50f31 0x1b3a037d0c50cea 0x17143dd80a307d6) (w 0x70401b40a38416 0x3fec35386a9001e 0x6c457882a51a26 0xd7c115862b0a82)) (q (w 0x66c862806511ea 0x270402985fd0416 0x6344f78fcb0026 0x161c01f89ab126e) (w 0x28c01886250046 0x14c513871d004e 0x4c4e085c50c9e 0x1d6c4fe85871356))) (q (q (w 0x8c7e589370416 0xc44f7803f031a 0x65471f80ce8027 0x9e0de82068047) (w 0x260201fcfe90e31 0xc401f815315a2 0x2543ea403f8026 0x1da029c00704de)) (q (w 0x14c1848d2515ce 0x2b4438b81550de2 0x421c01589090e32 0x14a015c0070062) (w 0x2402029c7191a2e 0x2604029890301c2 0x1fba029c01315a2 0x38441c820503ea)))) (q (q (q (w 0x33e00385c30c16 0x1fe470480e31241 0x33c459871d0c16 0x1c5c37886f51922) (w 0xfc0158ad102aa 0x14a2071c0070026 0x324410389d31dfa 0x3ea078c0071a6e)) (q (w 0x1bfc37e8b33178e 0x23e41e5896d01e2 0x1bf42c740f9800e 0x2b5c07881570c06) (w 0x207c537896d0746 0x3e439b88c9117e 0x1c74692841f11f2 0xa1c01585c30e0e))) (q (q (w 0x18044818b7d1222 0x3844c040f9800e 0x38c480890301f2 0x4c015860100a6) (w 0x1aa461e402b807e 0x2c1c34a8794807f 0xc469a89b31fd2 0x3a3c25b40538c02)) (q (w 0x198c79486d502ae 0x81c13b847f090a 0x3c437e8b331bba 0x2b443ca40e3800e) (w 0x39a2029c05302a6 0xc402989ad15a2 0x217a029c02b0026 0x397207cc00707ee))))) (q (q (q (q (w 0xc44d9803115a2 0x44cc4fc810c81f7 0x180407d8ad10b86 0x3654538868e8213) (w 0x4242e19133017e 0x2fe327860101f6 0x21ac1e588d71579 0x1c74305816101aa)) (q (w 0x170c1378ad1136a 0x22fa084c007137a 0x1cdc24587550142 0x187c1e5858b17f6) (w 0x9dc0a28485072a 0x19145998ddd040e 0x3c407186ff0dfa 0x286003871d12da))) (q (q (w 0x55c0328f2900d1 0x45c05180230336 0x170c32780a11246 0x9dc0a287c68047) (w 0x3c437e8b33040e 0x85462588e312da 0xa1c3838b070046 0x2fc4dd80fb0212)) (q (w 0x8e003860116fa 0x109445f81d5215d 0x182c82080cd180a 0x1a600381610e3a) (w 0x5842a3869b0386 0x4241438023136a 0x3ec2e180bf1376 0x352011c60116fa)))) (q (q (q (w 0x267c38e8ad30796 0x22d4009826f15a2 0x1c018899d0e5e 0x12dc04388e08143) (w 0xf2c36a8157004a 0x12141ca86631e52 0x81c13b814508fe 0x1bfc37e8b331bba)) (q (w 0x2c1c383896d01e2 0x1ba012c0070026 0x28c162860d0c0e 0x248465d8d490ff2) (w 0x634327871d004a 0x28439788b5134e 0x265c018899d042e 0x18042c380530046))) (q (q (w 0x1bb2012c02b0026 0xf843378421076e 0x1ea47bb810b11ae 0x182c3ad8ad303c2) (w 0x1c2a382170e3a 0x265c012899f00df 0x26744d389a5116a 0x161c01886010046)) (q (w 0x1cbc009802b16fa 0x1c438401380a6 0x960a987948047 0xae03d8087040d) (w 0xc44f28ceb13dd 0x1c20440538026 0x21e003838e80f7 0x1062050c0070725)))))))) (q (q (q (w 0x1c24e40a3800e 0x3560038390817f 0xe5a071c0070729 0x1c25c40fb800e) (w 0x43600390b28213 0x4da08ac007025d 0x1c09f4119800e 0x48e003814a823b)) (q (w 0xdc2092c0070275 0x1c1b94129800e 0x4be00383f6825b 0x9da098c00704e9) (w 0x1c2004137800e 0x4ee003840c8273 0x2bfa09ec0070981 0x1c2b1413f800e))) (q (q (w 0x51e00386488283 0x1f4a042c0070109 0x1c0544149800e 0x52e00388de8153) (w 0x23f20a6c00711ed 0x1c0604163800e 0x59600388b88183 0x25a20b3c00712cd)) (w 0x1c4b6416b800e 0x2db 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8412152194057900466201),(1,16979255381),(2,140752589668572),(3,53),(5,118211795460228),(6,6862981520772651450408),(7,14631420108),(8,118211795673184),(9,15369420897),(10,123710025187532),(11,106115154108456),(12,139103053717710),(13,100609676443681),(15,127008962699417),(16,96768164429864),(17,1031410636263923845),(18,136903559970901),(19,968376734155063428),(20,1032478868691268590847188967502),(21,9799082121),(22,106113409368209),(23,12953264180),(24,1876181),(25,983027757818548724374880436228),(26,123155570753623),(27,12483674284),(29,14967038156),(30,123709353599124),(31,69217939941437888223486097),(34,123315045764145496264917058),(35,12953575596),(36,1117016417478754461),(37,1117010918779699332),(38,136901412487222),(39,68627115231418841376800101055399690265),(40,119989097627472091896922116),(41,15369420884),(42,139102651064468),(43,9187469399455692980240),(44,963854441219096662),(45,1126035711629942941),(46,115456917242660869959508007),(47,100615582834820),(48,1031424929914322984),(49,16711122998),(52,170158299238536501342153612232138216931353),(54,689131017068421252),(55,20771337624602265529693684575968346137),(58,14020088513049668362285),(59,84122571866128),(60,118211795673241),(61,12684992669),(62,84121834545192),(63,16711123040),(64,9195020328),(65,1116978479695929377),(66,12685000861),(67,12617924772),(68,69519949981358469149671464),(69,1139548160517644445),(70,9799016488),(71,1139536614907412520),(72,479138177808791629520237438207410460426268),(73,9731907624),(74,10268778536),(75,11806713413031996661785),(77,139101174464657),(79,623991297609688927003646287897),(80,11946721428),(81,11611119749),(82,1860038327513047062),(84,12953559214),(85,100615448576132),(86,1139547060267827413),(87,140754468774075),(88,1843393),(91,139104865755350),(92,959353042360238227),(93,2535563673064669874981211669504046),(94,1139547060267884758),(95,135252682399894),(96,16980091054),(98,67102393526067036201074820),(99,549495785227173967),(101,117110941712541),(102,124825391341386642757984278),(103,53802844239540838971646007),(106,12617924756),(108,1139534415078260870),(110,851280945893924904),(111,8117414157133615882292),(112,436896998315532343),(113,103366039732372),(114,125905692500116),(115,67300219705311007441710630744751128580),(116,959364588843016244),(117,1040457419212341288),(119,14905189913230779416592),(120,125909249745042),(121,12953534641),(122,1724912745834659862),(123,8449622213886458642565),(124,12550701213),(125,12617810068),(126,127008962437172),(127,9335083923479846879284),(128,1031430430359216180),(131,8539907198078586317027548869140505),(132,846764701413171340),(134,14295474325),(135,41208603410721024644152232058401554457),(136,1139547060536271012),(137,17614238568164833406926900441416704025),(138,10268876947),(140,14295408787),(142,10268876933),(143,8191178624776166097041),(144,106114013265960),(145,14295408773),(146,1466515),(147,4095636594410358448172),(148,1499315),(149,46691668915620048168137602442616864800),(150,1532083),(151,12685107357),(152,15369347237),(153,86321663205428),(154,119861197504711),(155,15369281669),(156,16980123837),(157,16980091037),(158,120960574963865),(159,136349710721108),(160,12617965732),(161,117108257234996),(162,86321663090740),(163,135252212367508),(164,12282265748),(165,140754468348077),(166,11946795156),(168,7896071240446439505981),(169,8322211925),(170,14362550358),(172,9335115471767049961629),(177,9298023809293376258196),(178,12544902946952722751570),(179,15235055764),(180,136354945753241),(181,136353871831094),(182,14429692051),(195,12819292332),(197,968374534258720808),(206,1008889889078911009),(220,1139548709937668268),(221,8191178622027387027601),(226,1139528367697231896),(228,6491064347700458010627545504096278),(236,1153060607593136180),(239,1116979029049745448),(244,41875712476801352539819301823130607764),(247,7674624745370176069774),(255,67103057689934427164221585),(259,9798992004),(263,41408107677786795868889108),(283,8191322743263783526545),(293,216060880781411),(294,8117526749872475127860),(295,9076694405056833142919),(297,671110017394835484),(300,10330568516987066195975),(303,14647012062339038109700),(306,127008492937348),(307,95118829191208),(309,136354543165644),(310,90718635196456),(311,125905154768936),(317,1026915284114505769),(318,74357202871894164084523048),(320,160950945486661509220533534742),(322,75566055071188231870718099),(329,100617059360808),(330,96218475716648),(331,127005338427432),(332,100616522227752),(333,127005875298344),(334,127004801294376),(337,139104865665236),(338,819750800901324841),(339,1035923583015108649),(340,1035927981531652230),(341,8052730660229118212312928069328921),(342,9150598491436335333521),(344,12544348966810663755801),(345,114362498097287),(349,125907236134964),(350,9335047911177784369204),(351,792724804889280552),(352,96768164659240),(354,37783433305404295186980889),(355,7140250064340820585500926894383129),(356,96768030212136),(358,12483698833),(359,2150158271677774314969489882955825),(361,124807321936022),(363,1062963875161702575),(366,16980295766),(368,274854728797776962301364633666),(376,9076622340863510503464),(378,3579060199205053530137),(380,554644290318933745518697259028),(381,9076694401206528942132),(382,3579082729298489434137),(385,1107986123714519080),(388,37782510923156366763040785),(390,990909030104408212),(392,9298167936027263213632),(395,74357129242571351646634134),(396,33551602492314600683782188),(404,8302021209458690121872),(407,990898032773144724),(412,4612100385331395133472),(417,1139534415615680711),(418,11879702568),(419,118210855846020),(420,1031410636598706216),(424,11879686184),(425,188022595969046),(428,121510330744989),(429,12953460776),(430,11879456808),(443,12483698728),(444,6862981519123384008744),(445,1013423728363749521),(452,74355911599816155940028456),(463,51513264173823492832552645276297535510),(467,104465886920854),(475,262462330902642123870004674578),(483,11806479192864413949969),(484,12987070831176628543513),(503,10330559509787811454981),(504,1008892088639037473),(505,4501442454832206561312),(510,4612077878328575631380),(511,1117012564891729936),(514,37782068079683264107937804),(517,1139511322648936488),(520,1139540462795194525),(522,76169411036720840517574803),(541,14905446628856040898589),(550,702645111263600673),(556,119860929085644),(557,32040223973969267557703684),(561,100615448461398),(568,693271812246240726328182636550),(578,1031444175261040773),(580,1026937276964839556),(594,1720443784045010991),(595,71939794170730649237241908),(607,15053020595190753755202),(610,86321931657268),(614,1139534415615680718),(617,1585320401457225760),(625,69521647298010223811608708),(626,1139540462862303411),(627,8449410521610939695156),(629,2398355975300804952081),(631,1135037413527888044),(651,66497856775238581174181940),(658,1071980420802404494),(667,139103322226893),(668,136904298438751),(679,1540282755445891091),(680,14362132566),(705,1108012517094187048),(707,1491011),(710,122060220711062),(713,123709488226454),(723,1031448572635545640),(728,1126023616599310493),(746,135255434215631),(748,15238050988080897646614),(749,633901773121809521683376537640),(767,71939277558301698171461799),(768,2040001),(777,1013431975707672733),(778,8154312129633034100768),(787,959372835784204340),(795,240186059804080545189710766105),(798,123159664861280),(806,10268893316),(826,56497869158019043824793587025449263124),(829,1031448024155627666),(830,14021056788617746849869),(832,1026937276561793160),(833,15238051037009635106856),(840,1135012671898640540),(843,309518561313305554164122075180),(858,12986944728738264948768),(863,1648378493358686254),(867,127005875118215),(869,707149264204210309),(870,8052809885368284702762095335383058),(871,15385147560759206051860),(873,1040455773166641329),(877,96768164569128),(882,689131016531509288),(897,114859759342613973703311405),(898,3210116310531607601177),(906,16980582646),(912,123709823836320),(918,945856537599049875),(925,210015110283311),(928,120410818715796),(937,127008023117960),(941,436896998315261972),(945,7859137218253643218984),(946,135800693096500),(949,119860593524838),(952,116555011227689),(957,136354878750761),(958,1787965337157812228),(961,1823994134176776196),(962,1842008532686258180),(963,959351393092788276),(965,1878069770868924493),(966,1751958533056086060),(969,7674683292164526555269),(970,136903559970902),(978,3481873),(980,4612122919274463871008),(984,1585320401255530525),(990,3449113),(991,139101174374452),(992,3514649),(993,3547417),(997,4612068860133533548573),(998,3318043),(999,3350811),(1004,3547421),(1006,95116883034152),(1011,1878068120661958733),(1014,16644784337),(1015,3579091736499086163988),(1018,14499618272979467206722),(1019,1783483730447679532),(1020,4612235510914549817373),(1021,1819512527466643500),(1022,1842030525603495980),(1027,11252991316006586122306),(1029,1878068121400131634),(1037,123159664394264),(1039,3547447),(1040,2251609936497299083896645445173292),(1044,1031427681042202664),(1050,3547457),(1052,87971198402612),(1054,7674638256168252850309),(1056,3252585),(1057,6567730009708702474301),(1061,91270472212520),(1063,14610298737421724516418),(1065,824250550828695592),(1074,1117016417478811854),(1084,136354743509033),(1085,569517103277352646072343863432),(1086,123314344738325600836091970),(1088,29319661151890547767713814),(1092,3514721),(1093,4612068860133533679645),(1096,3416421),(1097,2398355975300804935697),(1114,9298113876332685008950),(1121,1116993323170717828),(1125,15101247574),(1126,84628386433217748785111057),(1139,4612109404625277739030),(1143,519992851986641166471959576723),(1149,9076766462650870865972),(1154,2072825),(1155,1139534415615606868),(1165,14228578388),(1167,869299194304921745),(1182,959370087005102132),(1184,17181622358),(1188,8449401510561984184360),(1193,117111746928680),(1199,26297272838396777641328665),(1200,8191210155471317213326),(1208,79327843672023878054033827887398684921245696941826068),(1209,123709488275639),(1210,117112082309172),(1216,14362001432),(1217,1139548160719028412),(1224,29319919527907518755242016),(1225,1121500773101920308),(1226,950360136756658228),(1247,4612109404625479065625),(1253,103366039478324),(1257,14899929223),(1263,16912449632),(1283,135802303840308),(1303,87971198967860),(1304,1031424931592904756),(1306,210015110283326),(1307,1540282755446382614),(1308,12544240884268098854917),(1314,3383639),(1315,3383607),(1319,3416445),(1320,990912328840544404),(1321,37783433354953239219109920),(1322,37783433323428041827393568),(1323,3579091735398031007769),(1327,1441187618040913952),(1328,1589822349669490710),(1329,1544786353395785750),(1330,8080633274370245238932),(1332,124807187431476),(1335,3383679),(1341,1031422181739896884),(1343,4058720597063177322528),(1348,689132665597231156),(1349,90170222338100),(1350,1153045214095081632),(1354,37783433323410446352719904),(1355,1040435979809603719),(1356,29319919505397767626555414),(1357,4501501003276764282912),(1359,4501428928088392564768),(1364,3416405),(1366,8412517022467934552116),(1368,1720442134777831503),(1375,3449173),(1377,37782658519626953905217568),(1382,210015110414398),(1384,2040023),(1385,4612122918174616682528),(1386,3468379716619109343251),(1387,1720443783441031223),(1391,4501500985682430394400),(1396,135802303709236),(1398,123709353992340),(1399,1441187618577842208),(1401,8191061518541202309262),(1405,118211795263540),(1406,2039991),(1409,1153060608666992819),(1410,262470492037476332793191841836),(1413,103364630306868),(1414,117110606028852),(1416,1107986125593690175),(1425,1153060607593127988),(1427,13758939272),(1435,120960574447668),(1436,9076766458802043297844),(1439,1031448024155627655),(1441,127008694263961),(1442,210013231210558),(1444,139104194699489),(1450,1139536614906896436),(1452,1121513416210718772),(1453,1153060609405452476),(1456,1117010915356762244),(1457,968361891083739188),(1458,968374536339898420),(1467,11806353092076122857501),(1470,2040039),(1471,117111746961556),(1473,208915598639164),(1474,122406949352292283289100309),(1475,563009333357953084),(1477,1396151622304153638),(1478,2398324455052759318560),(1480,4612235510912603635741),(1490,3449175),(1495,1031424930250530868),(1498,37783433305410893599178784),(1502,106390084249001693230407705),(1503,139102919516317),(1507,5608481308422950846488),(1508,4612122915424361177113),(1510,58035486799474759088373812),(1513,136349710696585),(1524,15101255873),(1530,37783433354935644885319712),(1533,37783433305411993916112928),(1534,77380550641284494938177735),(1535,29319919527919614054105110),(1536,1445724208050831420),(1540,1035953268821663768),(1545,940937193163791765516623454228),(1546,14942340134597927993410),(1548,130855843790957),(1549,15385147574503101579341),(1552,15237573608719084118071),(1553,14610298741271156064322),(1556,139102516387892),(1558,2535563670042060142010111933882393),(1560,4611978784842451255318),(1568,1860038327513047078),(1573,864776896871931929),(1574,18740379517029239962648584),(1575,15237402456538739040278),(1576,1265558230038773780),(1577,869298094457880736),(1579,117108257243269),(1582,959367336950964276),(1583,12987070831177568067609),(1584,127001042673703),(1586,27808430166941764950343700),(1587,4058720593213074628633),(1589,4612100385331260874784),(1595,115456917238169915588354092),(1596,7181353014),(1600,32040297760945562395885608),(1601,127008962699471),(1603,62870636653085369849487502),(1607,1108003718585311410),(1609,7748434238013413949587),(1610,117110270566547),(1613,29319845686888028522807328),(1615,138552828133500),(1620,1108003718115508287),(1621,19647332212727234408218646),(1623,4612068869480255070237),(1632,4612068869480053448724),(1636,959370085729984564),(1638,1117010917370028164),(1642,33551491928950896100589612),(1651,87971199107205),(1652,117111142907997),(1653,2040033),(1654,12987070831177568526368),(1661,138546787024920),(1665,137999716352052),(1667,1535796200598241372),(1680,1108016912255041711),(1681,127008962355252),(1684,990909030104014900),(1686,1071978770998018193),(1690,14227914836),(1691,15369781453),(1696,37782068102216657152507933),(1701,567611759361745005446402918074190282473516),(1707,12986944723789791100945),(1711,436899197338763296),(1713,1396149973036507155),(1717,29319919527918514005606420),(1719,842263300809064500),(1721,36876296074709370749034521),(1724,136354408882380),(1729,1720545485649223727),(1736,3579078225696647258134),(1739,563003284097843229),(1741,1711436584052023325),(1743,136353871487108),(1745,6896281739058667973788143892611076),(1748,32039854998555396720312336),(1753,15504023757),(1756,13023815693936053395461),(1760,130857387704535),(1765,33249039122131600122552345),(1767,2535563672459985595237813312790574),(1768,779210707002597512),(1771,495449840583925815),(1772,76170591758968490734878868),(1773,4624914339080907636745215457599633),(1775,932341890627543180),(1776,1026937276561686660),(1777,136348636086288),(1786,1153027620096893104),(1787,9150521906049991196817),(1789,140752589545632),(1791,13960265861),(1793,36875705778900111823470621),(1797,1035953271506206761),(1798,255035295425001063863829135382),(1801,29319919527918515347783700),(1805,936844940499099788),(1807,136903559659574),(1808,1012719580079057849254460727304),(1819,29319919527919614859411478),(1825,122060220711091),(1827,10738671751),(1830,66796730625444760787353622),(1834,309514329740872988338164072470),(1842,136904298971296),(1849,462804790350093481308189430282136003452934),(1850,4612122917624860639254),(1855,1396151622304153622),(1858,120960574963845),(1859,3579051193653321211926),(1860,1724914394565255200),(1864,12544222866020157857817),(1866,7563957791726800871560),(1874,4612068860134003310621),(1875,1711436584052072477),(1876,139103590686896),(1883,3579082729298287919126),(1890,84122707067025),(1892,1400686560898859058),(1898,1445708812538994720),(1900,11806208974137992618001),(1904,16711950551),(1905,139103590695076),(1911,139102651064525),(1917,720660063086346375),(1921,11806479192865823236121),(1922,15101255815),(1927,125909182128261),(1940,135254628819094),(1941,14942245541958624911366),(1944,1265564827444174880),(1956,123709488226487),(1960,1116972981131706408),(1961,1153045214363517088),(1968,8301958157414907936913),(1972,104465886683271),(1975,15053034108739421585474),(1976,262470492037476332793527459884),(1977,4612172460519766794272),(1979,4612181467719021535264),(1985,123709354033357),(1988,136351724003460),(1990,1540340480276619286),(1992,136349710737540),(1999,106397868775004646683181072),(2003,9261373532570748764310),(2006,1720443784515035223),(2011,1013406683718885509),(2016,1265563178176782358),(2017,28412966877236173258014740),(2021,1116978479696093205),(2026,37782510945686460199002141),(2032,262472003526792244406432153644),(2035,1022438075987951764),(2039,274842637694658682617046548484),(2056,122060220588179),(2058,64383048216109430539526196),(2067,120960574496901),(2075,14020088513050138288205),(2078,6973432263148120498208),(2084,1139528367697264668),(2085,136904230830144),(2087,136904230830134),(2092,450657327019078901515644575798),(2093,1819512527936544812),(2105,14094852772111974023247),(2107,12544240884268099321933),(2111,1720442135247331383),(2129,106115556941876),(2131,11437445230550092996630),(2141,2211045117290069552543043917684791),(2144,104465886920839),(2152,6308091860250353609142682482032660),(2205,2535563671855448907461402672087084),(2213,20771398479259925756917312190813782062),(2238,15503843494),(2248,9150305720623023947792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2675589 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25d20b7c007076d 0x1c0004173800e 0x3a600380e88003 0x28ba0bcc0071325) (w 0x1c4e5417f800e 0x63e0038a308307 0x2ab20c8c00714f5 0x1c3c34197800e)) (q (w 0x6a60038afa8337 0x2d520d5c0071645 0x1c5ac41ad800e 0x6c60038b62835f) (w 0x2eba0dbc007140d 0x1c5e341bd800e 0x71e0038bcc8383 0x2c2a0e5c00715d1))) (q (q (w 0x1c41c41cd800e 0x74e00381d8839f 0x40520eac007166d 0x1c58641d7800e) (w 0x406003810083b3 0x3f207fc00701fd 0x1c25340fd800e 0x7760038b6483b7)) (q (w 0xbea0f0c0071a05 0x1c62e41e3800e 0x79e0038cfa83cb 0x33220f5c0071329) (w 0x1c12941f1800e 0x7d6003824c83e7 0x348a0fbc0070f7d 0x1c31341f9800e)))) (q (q (q (w 0x7f60038d2883f7 0x4ca100c0071851 0x1c5444133800e 0x83600384c48407) (w 0x428a0a1c0070285 0x1c0a24211800e 0x8660038516828b 0xaf210dc0071add)) (q (w 0x1c15d4227800e 0x8be00387648457 0x9ba119c0070b4d 0x1c0174239800e) (w 0x8ee0038a68805f 0x37a11ec00704d9 0x1c00d40df800e 0x8fe00382668037))) (q (q (w 0x2a2a120c0071671 0x1c1a44243800e 0x91e0038828848b 0x24f2030c00700c1) (w 0x1c2054249800e 0x94600387dc849b 0xde2129c00704f9 0x1c2ed4257800e)) (q (w 0x62e003818a84b7 0x3212ec0070ec5 0x1c273400d800e 0x98e003894884c3) (w 0x222003c00711f5 0x99e11c8243167e 0x49408a80ff006d 0x2d2433d80af0642))))) (q (q (q (q (w 0x282407fc7671d52 0x14c0a9805915a2 0x245a02cc1e70026 0x24340e282699dc2) (w 0x79c009803100b2 0x7165688a0880b3 0xff44e0426d9036 0x33ac1338981126e)) (q (w 0x4b4050810504da 0x22403e82c906ee 0x4c01782450486 0x3c203ec2390cca) (w 0x245a078c6ff024a 0x1f4133c90d19d6 0x1f602c80530026 0x4642136c01304d9))) (q (q (w 0x222c635833d040a 0x5b449b85d107c6 0x19ec08a81711382 0x1b2137cee1005e) (w 0x1b610681a10d96 0x42457980c90109 0x34dc059826b001e 0xca40da81030dfa)) (q (w 0x3bec7628207024a 0x33ac11a820d01ca 0x3b12059cf0f0c9a 0x231447a8abf02ca) (w 0xf8c4458b83067a 0x193405989370ba2 0x26042a38f0f19d6 0x16403e826d04de)))) (q (q (q (w 0x33ac4e0405980a6 0xbc136805900fb 0x68a02cc01304ce 0x5fc3268207022a) (w 0x7c40d40c99c8e 0x1640098a03121a 0x39607f81e6803f 0x7e40ed86c3006d)) (q (w 0x3fc072891081ff 0x1a943b382dd015e 0x1212072c1e702a6 0x186c7948265026e) (w 0x286c3858c8302ee 0x11ac65740ff9dc2 0x151c1228233126e 0x81a081cceb0c96))) (q (q (w 0x1bcc1068f911926 0x92c61041098dea 0x184435f8127114e 0x22fc5378a35159a) (w 0x222c5c18333066e 0x2cc49b85d107c6 0x151c327841f0206 0x14c07280ff1302)) (q (w 0x7c67580591436 0x7c0178ceb1382 0x24445be8916803f 0x71200fc059003e) (w 0x24c0ce40538026 0xb04032827f189a 0x3e41bb841f0592 0x1660b0818d0472)))))) (q (q (q (q (q (w 0x43445548c1b1ce5 0xe8c063848f1032 0x58420f871d185a 0x24b402c82870a8e) (w 0x28142c3864f0e0a 0x4c4f28b7d1406 0x944f9904b0062 0xc44f28a0900a6)) (q (w 0x96a029c01f0026 0x1d9c04789070a56 0x1f2a02cc03113e2 0xda047c9370106) (w 0x2d24754814b0642 0x3b845138767015e 0x2ce0a28206815f 0x5b410380f10321))) (q (q (w 0xc44f7808f1e0a 0x6340298ee1015e 0x4d46ff40af803e 0x1c8430982070bba) (w 0x5b430d853d1e0a 0xcc470640e58446 0x16469a8ea9083e 0x41240b080030412)) (q (w 0xc464f81ad05ba 0x4ac3f38dce80b3 0x3c6308871d0f76 0x19410d837704c5) (w 0x3c40ca8199020a 0x58411c827f051a 0x1f9c73940f1937e 0x123c40c90d11552)))) (q (q (q (w 0x3fe0b0895f0746 0x23d46f1835d04c5 0x3fc13f80f10426 0x287c38e841f0c9e) (w 0x26fc308818d011e 0x86a078c03113de 0xa5c07580370266 0x12431d40eb8472)) (q (w 0x286c0fc80eb22fa 0x26fc301822301e2 0x33ac4f789fd011e 0x6342c380310a7a) (w 0x7c02980af00b2 0x8141988caa81d7 0x180c35b8e650dc2 0x207c46a8ad7159a))) (q (q (w 0x1db414381610746 0x107c4f78d3513c6 0xa1c07f40f18a7a 0x1dac377805a81ff) (w 0x1a1a02dd17d0cfe 0x20643f387f51132 0x36cc02d827f0746 0x184407f8a1b0c96)) (q (w 0x30b44df848b0c1e 0x287c4fe808f02c2 0x107c0c685870c9e 0xc407580f10e3a) (w 0x7c02980af00b2 0x16c46fd800e80b7 0x52047c76d0446 0x14f41028e651ea6))))) (q (q (q (q (w 0x350449540158eda 0x10e400a808f02a2 0xa42d98056802b 0x26fc40c80ff0c1e) (w 0x1c141d180c709d6 0xa1c00a81610a8e 0x24c200ac71d083e 0x27dc38289bf0a72)) (q (w 0x1bc43798d37002a 0x2df43b687110dde 0xc432780f100b6 0x2bc02c80130b0e) (w 0x56075801f00a6 0x14c00a80b100f9 0x268467589aa802b 0xa8a009c013002a))) (q (q (w 0x80a00acc9f004a 0x8e4018890901ba 0x7e0098061048e 0x1bc4012c2930711) (w 0xc44f88ee30182 0x4c12382390252 0x289c01280c08053 0x4c12382390252)) (q (w 0x54009870f15a2 0x81a00ac0310052 0x4c11c81bd0486 0x4c0c58917004b) (w 0x33040e0402995a2 0x26042a380dd004a 0x91c11c801f0052 0x540098061020a)))) (q (q (q (w 0xc456889ee803f 0x4c018891a8053 0xdc1df8c8e80a7 0x2afc2b7846b0456) (w 0x4141e58b83118a 0x21449b85d100c2 0x4a411c83890526 0x2b4400982470e1e)) (q (w 0x282202bc053002a 0x18408289fd0eb6 0x116a02cc0130036 0x2afc6d48e910132) (w 0x181c20288c509ae 0x27244958b8309f6 0x170c5da8bfb18f2 0xf2c1cc864f0eb6))) (q (q (w 0x6c0308105048e 0x15c029801f0026 0x27ca00fc0150e3a 0x184082801f05f2) (w 0x1c241c48293010a 0x54029805700b2 0x4c12381290472 0x6440998206803f)) (q (w 0x16600980610252 0x16402dccc1126d 0x8e44fe854701ba 0x4c0308105048e) (w 0x33ac0298057002a 0xa4c1604015803e 0x26cc00fc35b0152 0x4c12382390062))))))) (q (q (q (q (q (q (w 0x312c3ad407d802a 0x7c4da89b71206 0x8e406e802500b2 0x4c0308105048e) (w 0x9602b807d002a 0x8e4675801f1381 0x9400a8013048e 0x7e01889ee802b)) (q (w 0x218444186750c69 0x61c1d540258f72 0x4a40c481110262 0x15e51380130e1e) (w 0x3c1407b9011040d 0x24da02cc1890c36 0x51c20b820d1d4a 0x6c0de88c3000e))) (q (q (w 0x4c02b80290e1e 0x8dc098803e80c3 0x4c198833d11ea 0x19f466a403f802a) (w 0x2aa45278889177a 0x111456f882d1066 0xf2c1f083d1007e 0x357c19c89370c06)) (q (w 0x276c00d8b9107e6 0x170c03089170e3a 0x3f450d802900ae 0x4a45888a090026) (w 0xa600981890e1e 0x4c0148f4900b1 0x4141308fca8053 0x38a01fc0130252)))) (q (q (q (w 0xa202bc137028a 0xf2c06a402995a2 0xa44fe4059820a 0x18457e801280c3) (w 0x170c02c8bfa80c3 0x4c094860b0eb6 0x16a02cc1530e3a 0x51a03ec105041a)) (q (w 0xe9c15386910212 0x5340cf81871ed2 0x230c114807d01aa 0x3f409480590c7a) (w 0xa400d8439002a 0x6f42a3800302a6 0x18402989170026 0xa62e1806e8007))) (q (q (w 0xe6450d8a1f1412 0x54c001801301fa 0x312029c061003e 0x3f2c02d408f8446) (w 0x4c094805680b7 0x23d41ab8df680af 0xfc13088930266 0x4c0948417030e)) (q (w 0x3b6201fc18d002a 0x23d41e5869d1802 0x51401180570cc6 0x9aa011c13708fe) (w 0x15e04782d31a6e 0x15a00ac0230029 0xfc00a8f89031e 0x1c74029805b0a7a))))) (q (q (q (q (w 0x54c001818d0026 0x2bf4030801f0a8e 0xbc4e040038026 0x27f200ac9170006) (w 0x4c1cc89c102d6 0xc4e0401f8006 0x23d4108891e8007 0x8141058215126e)) (q (w 0x540588a0900b2 0x4c0018101003e 0x4c57e803113de 0x4e2ea800e8007) (w 0x560d489d3040d 0x10a005c1a90015 0x193405a823d08fa 0x694128821d044a))) (q (q (w 0x50c04a89530192 0x46401d8014803f 0x289a011c0551dde 0x2c01189371b2e) (w 0x27f44f789ab083e 0x81a005ca091382 0x9ea011c1d90306 0x48c10340318306)) (q (w 0x8f4050403b8232 0x51a021c123007f 0x10c66682070232 0x1e448b80010316) (w 0x2c094870f13de 0x30401140538006 0x61c1d382930532 0x27f2011c129049a)))) (q (q (q (w 0x444f9405380a6 0x2e005805313ca 0x45408e83470d01 0x460018095034a) (w 0xc096803101f1 0x59c36987528063 0x47411e80890592 0x440bd817116c2)) (q (w 0x5a450d4011812a 0x284c2b080110d0a 0x460058003122e 0x13943558d79062d) (w 0x662029c6f50e02 0x1ee4319844501ae 0x107c0528a611056 0xa540104055842e))) (q (q (w 0x3e9a02bc159068a 0x1224355874f0dde 0x14c0c183470962 0x1fb40b6808d0276) (w 0x352a02cc003177e 0x2ef464d8885066a 0x17dc2444061842e 0x367c1a380590962)) (q (w 0x2efc3f6816d011a 0x35c71040798006 0x22246ab8635097e 0x2e2c5c6881d0f82) (w 0xddc1b182bf04fe 0x8f40a2821b01c6 0x81a044c13b00f2 0x9440c186ab00ae)))))) (q (q (q (q (q (w 0x55c02c80531af2 0x2efc04683ff00aa 0x3a029c13b02da 0x1aac15481350bfe) (w 0x1bec27282bf1306 0x199410d80e306ee 0x1fb4004823d028a 0x2efc03c8689011a)) (q (w 0x180c611884102da 0x1704513813b00a6 0x161c2b085b30b86 0x3fba029c9ab143e) (w 0x29bc62084451b06 0x42c0ae8835103e 0x15444688831b72 0x107c3178a7f1ad6))) (q (q (w 0x33543444057842e 0x308c167884115be 0xf841e880610a3e 0x85c6af871d18d6) (w 0x16602b860d083e 0x183402c8089144d 0x77c47a80570c06 0x1584029816d011a)) (q (w 0x357c5098a1f0b0e 0x26ac20f8a09042e 0x36e46ab40538006 0xf3c21d8b050f06) (w 0x18da02bc5c5042e 0x107c52b821712e2 0x5742368e8680c3 0xf7c1e78057160a)))) (q (q (q (w 0x1ef444482c680af 0x20b441788331552 0x15c400833e80f3 0x1e42228d830f1a) (w 0x358c03083cf07be 0x18340128a4714de 0x24dc7e585c514ae 0x410b8d5f00a6)) (q (w 0x282420f8011031a 0x2c4d58a1f1426 0x73a008c0030b0e 0x444e04025840a) (w 0x51c0f1858c8023 0x28c0c340538e1e 0x6240b683ab040e 0x15e0c5870f0252))) (q (q (w 0x7ac4778bd30349 0x904003817d041a 0x35aa030c70f122e 0x14c0a38603020a) (w 0x1c3c003841702fa 0x245c03089370b8a 0x1ea2003c9c10036 0x4a465440538b86)) (q (w 0x34c07740618e1e 0x135c22184a5182a 0x10145da882d119e 0x289c38e83e30d9e) (w 0xa6c173824d1436 0x6241d581dd030e 0x3f2c2e2806114ae 0x6340008057126e))))) (q (q (q (q (w 0x276c504801b000e 0x4a43878c791382 0xc00580110732 0x11c227400793fa) (w 0x1142005c2110442 0x4609c835b0ed2 0x48202bc23d01f5 0x376203cc081052a)) (q (w 0xd6c0054089837e 0x48c02b408f847e 0x23c0654057840e 0x28c12b8206811f) (w 0x5b400582d9047e 0x76402b400b86b6 0x4140ab814680af 0x20414e81208153))) (q (q (w 0x160c0138036815f 0x3ec11d823f047a 0x293c60940278e16 0x6040a740b59552) (w 0x1bfc37e81830b2a 0xfac04e8404818b 0x1ab45818086813b 0x1da40088047047e)) (q (w 0x4cc05940118272 0xd1c5938d78808f 0x560d48f51002a 0x5408c80890335) (w 0x2c2a981a91b3e 0x23d40338192802b 0x28e42a080e704be 0x2aa436f87fb0fee)))) (q (q (q (w 0x1ba421184250f86 0x221434e86a10d6e 0x3ddc70987a9111a 0x287c4ed8c5f1ee6) (w 0x172c1058a130e3a 0x138c25840678006 0x20424d80af00f2 0x26001835b0012)) (q (w 0x12646e080c5004d 0x1aec35b8a1b0e16 0x276c7b88b05159a 0xa2c1d24027943e) (w 0x97c3758b051ee2 0x368c6cd8c2307d6 0x1e2c3678a390562 0x233c40f8aa9149e))) (q (q (w 0x183430385cb11aa 0x1a7c6838e9080f3 0x97a043c5cb08da 0x19ac20283a50132) (w 0x9c566836b07ae 0x146c04e80091ee2 0x206444283c91f3e 0x172c10580b50d12)) (q (w 0x308c42080790c06 0x1c7404387f510b2 0x19c30686071426 0xd6c49b89ef1f96) (w 0x276c50f802f122e 0x97c0c940098006 0x36a406880990f76 0xf2c16284050d9e)))))))) (q (q (q (q (q (q (q (w 0x181c3068c230012 0xd6c50f89db00ce 0x27bc0438fcb0416 0xbc48b871d126e) (w 0x2c00a80031426 0x40b58a09144e 0xbc48b89fd1412 0x1c0088003000e)) (q (w 0xbc50489170002 0x14a003c003000e 0x279c50a8217083e 0x1a004c0031372) (w 0x18540fe400b95a2 0x43438b86f30396 0x5544858795042e 0x21ec74a8dda802b))) (q (q (w 0x87c1ae8541004f 0x734046805911d6 0x278c2e18c6b0796 0x27e44e48b7d002a) (w 0x1e540aa890b042e 0x387c001800713ea 0x56003800b136a 0x51c1d682990075)) (q (w 0x14e094804308c6 0x6cc069841b0885 0x7446d4854b0f9e 0x45c15884bf080a) (w 0x1ec402989e3010e 0x2ddc4cf8709058a 0x29bc55f88891562 0x231446388350fb2)))) (q (q (q (w 0x172c5c188c9117e 0x24ac226871d02a2 0x15444fa89f91216 0x26d44e4879502aa) (w 0xc00380150016 0x1c56889f2802b 0x1e0038601002a 0x1c0aa80011215)) (q (w 0x6001800b13e6 0x54c4f7801f122d 0x2ff400740078002 0x2544a987ed096a) (w 0x2e0a187410006 0x2c49b85cb1fa9 0x245c4f7872f0002 0x1cbc3ba89c101c2))) (q (q (w 0x201a003c001000e 0xcfc269835309fa 0xc545308a630c66 0x85c440805505d6) (w 0x270417a8c67083e 0xe642c3860b143e 0x1e000800702c2 0x26ac12e805f0045)) (q (w 0x79c0a9891713de 0x1b6a005c0070002 0x212a00ac293068a 0x66c4294053847a) (w 0x3a40e383c1074e 0x53402f8015006e 0x4a40a1825d0492 0x1a840b7880a802b))))) (q (q (q (q (w 0x38dc07688850d76 0x1ad47bb8f730f52 0x27bc2a385c30eb6 0x1c743058647002a) (w 0x6c5098917143e 0x5600189c11356 0x1c341d680531185 0x4a400a8a1b0536)) (q (w 0x400589171356 0x10d41d3400b800e 0xa6486040158526 0x20436b802080a7) (w 0x3040e980570e9e 0x15f401182a280ab 0x1cac02a40238002 0x7540464037806e))) (q (q (w 0xde01b83450042 0x4a40218f890045 0x26ac000857d0546 0x7d2011c007144e) (w 0x4a405080210102 0x2b4c2d983450526 0x43407480d50796 0x286a02ac1290002)) (q (w 0x33b403788830d06 0x24dc02a89ef0b86 0x27044d582170ff2 0x2c011871d143e) (w 0x1e000860b000e 0x1c005c90503cd 0x15604f89c28047 0x2df40008023120a)))) (q (q (q (w 0x241464f4023800e 0x1c011806280b3 0x13bc29382d68047 0x7f40a6834506b2) (w 0x17e001810d01d2 0x18e2e581d711f1 0x293c00f8ea711f1 0x43058ad7119e)) (q (w 0x1cbc37a805f00c6 0x2b4a00fc7170de6 0x1bcc1e581d7004a 0x240c0a187170396) (w 0x8c0038001003e 0xfac35c8f70803f 0x172c5698dcb1d6e 0x312c4918e7514aa))) (q (q (w 0xe642c3871d0c16 0x2f244dc89bd02c2 0x1bd402f40258006 0x9402fc7170de6) (w 0x400f8bc91376 0x8c397800716fa 0x55c7c68de0803f 0x8341178197047a)) (q (w 0x18e00186f5012a 0x24a2033c0e11211 0x18c38b407981c2 0x23445d2806700f2) (w 0x1c743058ad70ff2 0x20637a80ce80c7 0x18c48189b30e2e 0xe6c03440638002)))))) (q (q (q (q (q (w 0x70c436880b11ce 0x191c0128547146e 0x244dd89b30622 0x430581611792) (w 0x18c004c71d0e5e 0x8c0038b7d003e 0x2bf402f9058803f 0x9638e860b0e5e)) (q (w 0x94031cafd132d 0x7c01180070002 0x248410e80c8804b 0x1c743fc8afd1202) (w 0x18e03180698c16 0x26744d288b500dd 0x279a037c72f134e 0xc5078a0d0052))) (q (q (w 0xddc6908c188053 0xf2c0978085170e 0x61418140878252 0x146c04380d503e6) (w 0x28d446988890c66 0x1c2409480010c16 0x21406a40879252 0x5e41d480470526)) (q (w 0x4a44948087082e 0x2a471b40878e12 0x182c2a385c30eb6 0x1bc38480870113) (w 0x2df430587f9042e 0x21e00080630e3a 0xd742a08093004d 0x814625821511c6)))) (q (q (q (w 0x265c4d987090112 0x42be8063010e 0x7c012800316fa 0x9ea003c0070046) (w 0x89c15280e305aa 0x1254293801f8566 0x15d40b9801922fa 0x8e00186f30dea)) (q (w 0x1bf42aa84750025 0x7a009c13d0af6 0x175429386ff1bfe 0x4c00c917d092a) (w 0x1a1450d80030046 0x4fc00183991426 0x3932009c00102a6 0x315c813854502ae))) (q (q (w 0x7940a6827b02e6 0x4c4d581290036 0x79c4e08917027e 0x40a980070c16) (w 0x72449b40138006 0xbf420f882b0f72 0x289c0528201042e 0x6630581611382)) (q (w 0x54c04886cd109d 0x21e200fc21709a6 0x44c4c840238006 0x85c305833707be) (w 0x108420d87f6804b 0x1aac2ea8458804f 0x3a140458fe714a2 0x1c3413d81b90082))))) (q (q (q (q (w 0x4a409d80e30bea 0xc3400740878006 0x22c37b86f90baa 0x17d404386ad0822) (w 0x380a043c70d0276 0x2d1400f408b8e4a 0x3b5453787bd1112 0x297c415882f1066)) (q (w 0x182c56a808b0fee 0x940138025042e 0x287c4ed860b0556 0x8c0438a1a803f) (w 0x400f8937021a 0x644e08a271356 0x27bc00380010026 0x1b2009c00102a6))) (q (q (w 0x239c11881570172 0x4fc184841f11ea 0x1fe449b8561122e 0x33a200cc71d0c16) (w 0x210c13d8ad30082 0x4a400d81e5029a 0x245c09f80191356 0x270400185610002)) (q (w 0x196a00cc013000e 0x15fc03886e908e2 0x18cc27c82550efa 0x38c3fb82590a9e) (w 0x22445d28889160a 0xf2c1e887310f86 0x233c46888d30b6e 0x28d43d48a9f11aa)))) (q (q (q (w 0x2a543058a550ac2 0x220a00fc71d042e 0x335434b862f009e 0x7402840238c16) (w 0x13f410382591532 0x31dc54b8f310a02 0x276c7d680231436 0x4a410b8a9514aa)) (q (w 0x284c3fc8bc91356 0x96001871d0c16 0x23d410386c71435 0x11428e801d0d0a) (w 0x153c31786330f06 0x1f0c5d2888904b2 0x9446a88d111a6 0x1fdc3fe87cd192a))) (q (q (w 0x7c20b841b20b6 0x85c54a8a1f13b6 0x4345e489ab0252 0x182c50987f9126e) (w 0x1cea00ec0030e3a 0x85c00e801f9d12 0x644e080010c16 0x2f4a00cc013000e)) (q (w 0x5d40f5819f0e5a 0x1fe44d58937043a 0x245c2a380e100fa 0x1c74000860b13de) (w 0x1ea45c2905a803b 0x170c561875b1c6e 0x284c4f782170a8e 0x270400e89db143e))))))) (q (q (q (q (q (q (w 0x430580130032 0x2c009c003000e 0x1c541e58b5a8017 0x15444085b30ec2) (w 0x1345be816105fa 0x4c000800b15fa 0x2c48289c28017 0x72c38b400b8026)) (q (w 0xc040b9827a8033 0x1c5c0d780190de6 0x2df460480030286 0x6600980070006) (w 0x1c743d480bb153d 0x1140118a9a803b 0x106c82d87fd0f9a 0x2a5400784f7003a))) (q (q (w 0x4345bf874114aa 0x268c4d389a50386 0x2f2438e858720b2 0xc3058217003e) (w 0x640008b7d15fa 0x382c0058013000e 0xc0098b7d000e 0x3e2be80588017)) (q (w 0x19c03c820d00ed 0x1c7430587f90612 0x4c005800f00d2 0x1dc200cc001000e) (w 0x1bc01487090112 0x2df40008bc9042e 0x1c000800f0032 0x18a007c00b0026)))) (q (q (q (w 0x26cc48187170102 0x9ec01c8e1a8033 0x52406a814d010a 0x61a00ec0030252) (w 0x11c01581791ba2 0x238c2a0801d0266 0x2241028c4b042a 0x6400489970e12)) (q (w 0x3c48289b31386 0x1c0098b7d0016 0x4451340078002 0x2e001877a8013) (w 0x289c09c809b11e9 0x2c2ec87b9119a 0xbc48b860b02c2 0x1da40fb8df48017))) (q (q (w 0x2c4d58a270272 0x2600080070012 0x2082005c02f122d 0x2a6c5ff83b307d6) (w 0x364472a8a550f52 0x1c74305820b0b96 0x3c0478936801f 0x2c0b08a1f1426)) (q (w 0x2400083990b0e 0x15a008c003000e 0x5c10585cb207a 0x2c04789ab126e) (w 0x2400080070022 0x4e00580068023 0x39d456990bb14a5 0x161c38e860b14aa))))) (q (q (q (q (w 0x3343dc40178732 0x7a447a8a1b119a 0x58406f832f005a 0x6608682110442) (w 0x7c464380a704f5 0xd7c01680c31bbe 0x13dc00b821511ea 0x1fb400c85b306b2)) (q (w 0x299430588e70e5e 0x24dc08682110442 0x58450f8a13001e 0x4c00183990b0e) (w 0x440048001000e 0xecc1f583188023 0x172c5698a9b0f52 0x26ac0fd89370416))) (q (q (w 0x1c74008800b143e 0x1c21c860b0012 0x170c08740118002 0x287c50989ef001e) (w 0xc1cc81610b0e 0x3f2c10587ee801f 0xd540184013926e 0x884629835b01e6)) (q (w 0x26ac4f780130422 0x44004800b001e 0xbc21c80010c16 0x1e0038601000e) (w 0x26003807f1411 0x29bc627805d0745 0x1c40d8161148e 0x2e20f80010afa)))) (q (q (q (w 0x354010812d0019 0xf2c082806500ae 0x11040ca81990662 0x15f440d816115de) (w 0x1c4db841f0002 0x3402f83f0801b 0x20ac000872f006a 0x2df4501800b0f72)) (q (w 0x2438e8007136e 0x2df45018a010d0a 0x28248278003000e 0x174c8a54009800e) (w 0x18040038a08801b 0x41dc7f040098012 0x54c50289cd2276 0x244f280010a8e))) (q (q (w 0x3e00180071402 0x1c742a38ec91cfd 0x58400489e502a6 0x4003857d1036) (w 0x129414680f48023 0x1c0c008836b001e 0x31c41588bf10c2 0x26dc00589bf083e)) (q (w 0x2df450186470c02 0x15f440d81611412 0x54c38e8a010a8e 0x4003800913ca) (w 0x11c496400b8006 0x50408280dd1982 0x282438482530292 0x151c4db800b1342)))))) (q (q (q (q (q (w 0x400489e502a6 0x2df45018685000e 0xc0038a011412 0x60038a090c02) (w 0x52003c10d0079 0x10c0748c950156 0x33ac00040098252 0x1b92005c0031426)) (q (w 0x5dc0d881a719ce 0x286a007c0010452 0x477086851686 0x2604134800f0016) (w 0xec06c400f8002 0x30436285248023 0x164c721818303da 0x14dc26683430096))) (q (q (w 0x14f4546861b000a 0x18944ef87671dc2 0x277c3b389410002 0xe7a002c0010c4a) (w 0x207c3e18a4f0e06 0x4e46a88cf106a 0x200bc69f206d 0x16fc170401981ca)) (q (w 0x31ac6b98a9f0ba6 0x189404183e3083e 0x287c38e818d0002 0x764d5893713b6) (w 0x27bc2e880610671 0x20c1f1801d12e6 0x6449b8be91382 0x14007818d0002)))) (q (q (q (w 0x446580011dc2 0x8a40648916800b 0x2a7a007c001122e 0x30c46358bf5001a) (w 0x1449b808307c6 0x1c7420f89db143e 0x1c000400d8016 0xe8c6308acc8033)) (q (w 0x765238a6f189e 0x20ac00c8f03126d 0x2b3200cca1b003a 0x29bc62783a30ce6) (w 0x1aec6b94021948e 0x1c49b800d07c6 0x140b0818d0002 0x107c0b080190e3a))) (q (q (w 0x19ac334895e8033 0x3f8440f90a68047 0x8c83f8dd711aa 0x8445f8075002e) (w 0x1c7420f81610c8e 0x144df85470016 0x22fc00b8c808043 0x183c0108a1b003a)) (q (w 0xda00bc9bf0c22 0x6ac0e98011052a 0x277c05e82a30ece 0x462be80010c4a) (w 0x66002800f0032 0xf8c06a810d126d 0x10540cd401d8796 0x15c01d8207029a))))) (q (q (q (q (w 0x83c15f40218086 0x58c11f8351020a 0xa640298417030e 0x740048f890042) (w 0x26ac094801b0086 0x4421c872f0032 0x5a004c005001e 0x287c0058161083e)) (q (w 0x27bc008871d13b6 0x5e00780050012 0x3ec05f823d1f11 0x6602980470396) (w 0x21400a803f1f11 0x4a40298019008e 0x3e241788046802b 0x1ec05181b701f6))) (q (q (w 0x4a400a8187047e 0x151c02d80171356 0x440c6800913de 0x2702004c005001e) (w 0x400480118162 0x3419982808013 0xa12006c41f0106 0x1ec7b0827b03c2)) (q (w 0x37dc09980df036a 0xc02482231f6e 0xd5c04280308007 0x34b4001834b059a) (w 0x41fc47a86030d6e 0x4c27589bf0916 0x1c4f78c2d0a7a 0x2dc513871d001a)))) (q (q (q (w 0x242be8001083e 0x26ac0b0818d143e 0x40088005001e 0x13f428280da8007) (w 0x174c25f8fe10eae 0x293c3d287370b7e 0x20ac416883114de 0x1c74039833d078e)) (q (w 0x93a006c7fd07c6 0x3e0c257803b0de6 0xab40158aed08ea 0x20f2008c12903aa) (w 0x23247c48835012e 0x21945c180c306f6 0x23d411680110b66 0x105c210841b001a))) (q (q (w 0x3dbc083884e801b 0x1844307869f105e 0x2a7c5fa83390882 0xf8c005871d000a) (w 0x1c741f18a95001a 0x1c0568937144e 0x142be800b0a7a 0x3c4ed8a1f0012)) (q (w 0x405889c10036 0x41cc43e40078006 0x291453787e7146a 0x57c415882d0f0a) (w 0x13ac222811b0216 0x1c742a3833d1126 0x964019400d82a6 0x1f0c5d287f707de))))))))) (q (q (q (w 0x2a7c46a88d107a2 0x54c38e801f146a 0x3e2408f8df68023 0x7fa009c21901be) (w 0x3e2200ac085086a 0x61c0dd89610f26 0x4c02480c303de 0x23d40088603002a)) (q (w 0x6c4ed8a1f001a 0x6342a3805b0446 0x14f405889c102a6 0x3f040cc400d8002) (w 0x11bc62883ee8023 0x57c0ad8f2b0f06 0x1ac79540138a8e 0x3caa008c0111f86))) (q (q (w 0x1f9c63287bb04b2 0x443088fe12276 0x108420d905b0026 0x54c38e8a950a8e) (w 0x2a54006800b000a 0x1c4f781530e3a 0xc05889c10036 0x2450f89db001e)) (w 0x33ac002800b0002 0x2 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h52 h58 h59 h60 h63 h64 h79 h92 h100 h108 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2675589 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3545,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z775 79),Z4133,(R u79 Z775 79),(R u79 Z775 79)⟩,Z1539,Z2381⟩,⟨⟨(R u100 Z177 100),Z3756,(R u100 Z177 100),(R u100 Z177 100)⟩,Z941,Z1755,(R Z2645 u116 116)⟩,⟨⟨(R u65 Z450 65),Z3924,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1107 85),(R u37 Z1970 37),(R u121 Z2944 121)⟩,⟨⟨(R u79 Z551 79),Z4035,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1294,(R (R Z2193 u44 44) u59 59),Z3323⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z806 79),(R Z4157 u60 60),(R u79 Z806 79),(R u79 Z806 79)⟩,(R u63 Z1562 63),(R u79 Z2426 79)⟩,⟨⟨Z264,Z3810,Z264,Z264⟩,Z980,Z1809,Z2771⟩,⟨⟨Z477,Z3945,Z477,Z477⟩,(R u85 Z1159 85),(R (R Z2032 u36 36) u56 56),(R u57 Z3112 57)⟩,⟨⟨(R Z613 u108 108),Z4056,(R Z613 u108 108),(R Z613 u108 108)⟩,(R (R Z1365 u28 28) u59 59),(R u37 Z2296 37),Z3390⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3642,(R u65 Z71 65),(R u65 Z71 65)⟩,Z822,(R (R Z1629 u28 28) u64 64),(R Z2486 u108 108)⟩,⟨⟨(R u79 Z334 79),Z3874,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R Z1037 u92 92) u116 116),(R u101 Z1889 101),(R u120 Z2838 120)⟩,⟨⟨Z500,Z3986,Z500,Z500⟩,(R Z1206 u56 56),(R u120 (R u100 Z2056 100) 120),Z3192⟩,⟨⟨(R u79 Z660 79),(R Z4076 u60 60),(R u79 Z660 79),(R u79 Z660 79)⟩,(R u85 Z1481 85),Z2340,Z3437⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3707,(R u65 Z130 65),(R u65 Z130 65)⟩,Z901,(R u37 (R u1 Z1678 1) 37),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z401,Z3902,Z401,Z401⟩,(R u85 Z1069 85),(R u37 Z1915 37),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z522,Z4014,Z522,Z522⟩,Z1229,Z2117,(R u120 Z3301 120)⟩,⟨⟨Z718,Z4100,Z718,Z718⟩,Z1515,Z2362,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3557,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z789,(R Z4138 u60 60),Z789,Z789⟩,Z1543,Z2387⟩,⟨⟨Z181,Z3762,Z181,Z181⟩,Z946,Z1763,(R (R (R u52 (R Z2672 u36 36) 52) u56 56) u60 60)⟩,⟨⟨Z462,Z3929,Z462,Z462⟩,(R u85 Z1111 85),(R u101 Z1986 101),(R u121 Z3029 121)⟩,⟨⟨(R u79 Z557 79),Z4040,(R u79 Z557 79),(R u79 Z557 79)⟩,(R (R Z1312 u28 28) u58 58),Z2213,Z3331⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u79 Z810 79),Z1580,Z2439⟩,⟨⟨Z287,Z3821,Z287,Z287⟩,Z988,(R u100 Z1851 100),(R u120 Z2792 120)⟩,⟨⟨Z481,Z3950,Z481,Z481⟩,(R u85 Z1169 85),(R u100 Z2044 100),(R u121 Z3137 121)⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4060,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,(R Z1389 u92 92),(R u101 Z2311 101),Z3399⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 (R u1 Z847 1) 21),Z1646,Z2511⟩,⟨⟨(R u79 Z346 79),Z3879,(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R Z1041 u92 92) u116 116),(R u101 Z1895 101),(R Z2858 u127 127)⟩,⟨⟨Z504,Z3992,Z504,Z504⟩,(R u120 Z1217 120),(R u57 Z2070 57),(R Z3205 u122 122)⟩,⟨⟨Z684,Z4083,Z684,Z684⟩,Z1496,Z2344,Z3445⟩⟩,⟨⟨⟨Z147,Z3715,Z147,Z147⟩,Z921,(R u101 (R u65 Z1704 65) 101),(R u52 Z2600 52)⟩,⟨⟨Z405,Z3907,Z405,Z405⟩,(R u21 Z1077 21),(R u101 Z1936 101),(R u57 Z2926 57)⟩,⟨⟨(R Z534 u15 15),Z4020,(R Z534 u15 15),(R Z534 u15 15)⟩,(R u57 Z1245 57),(R (R Z2140 u44 44) u58 58),(R u120 Z3305 120)⟩,⟨⟨Z723,Z4117,Z723,Z723⟩,Z1519,Z2368,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z793,Z4143,Z793,Z793⟩,Z1547,(R u63 Z2399 63)⟩,⟨⟨(R u100 Z185 100),Z3776,(R u100 Z185 100),(R u100 Z185 100)⟩,Z959,(R Z1788 u36 36),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z469,Z3933,Z469,Z469⟩,(R u21 Z1130 21),(R u101 Z1997 101),(R (R (R Z3099 u108 108) u116 116) u122 122)⟩,⟨⟨Z567,Z4045,Z567,Z567⟩,(R (R Z1337 u92 92) u122 122),(R Z2220 u108 108),Z3339⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3617,(R u65 Z63 65),(R u65 Z63 65)⟩,Z814,(R u79 Z1587 79),(R Z2459 u64 64)⟩,⟨⟨Z293,Z3833,Z293,Z293⟩,(R u52 Z996 52),(R (R u100 Z1867 100) u116 116),Z2796⟩,⟨⟨Z489,Z3954,Z489,Z489⟩,Z1182,(R u100 Z2048 100),Z3178⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4066,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,Z1393,Z2325,Z3417⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3666,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 (R u65 Z873 65) 85),(R Z1654 u92 92),Z2547⟩,⟨⟨Z366,Z3883,Z366,Z366⟩,(R u21 Z1057 21),(R u37 Z1906 37),(R u120 Z2894 120)⟩,⟨⟨Z508,Z3999,Z508,Z508⟩,(R u120 Z1221 120),Z2086,(R Z3210 u122 122)⟩,⟨⟨Z694,Z4087,Z694,Z694⟩,Z1504,Z2348,Z3451⟩⟩,⟨⟨⟨Z155,Z3722,Z155,Z155⟩,Z925,(R Z1734 u36 36),Z2607⟩,⟨⟨(R u1 Z417 1),Z3911,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1081 21),(R u101 Z1940 101),(R u121 Z2936 121)⟩,⟨⟨Z542,Z4025,Z542,Z542⟩,(R u121 Z1265 121),Z2161,Z3309⟩,⟨⟨(R u79 Z757 79),Z4122,(R u79 Z757 79),(R u79 Z757 79)⟩,Z1527,Z2372,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3574,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z797,Z4149,Z797,Z797⟩,Z1554,Z2413⟩,⟨⟨Z258,Z3794,Z258,Z258⟩,Z970,(R u100 Z1799 100),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z473,Z3938,Z473,Z473⟩,(R u21 Z1144 21),Z2009,(R (R (R (R Z3104 u92 92) u108 108) u116 116) u122 122)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4051,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1341,(R u37 Z2278 37),Z3359⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,(R u65 Z67 65),(R u65 Z67 65)⟩,Z818,Z1606,(R Z2482 u108 108)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z3861,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R Z1010 u28 28),(R u37 Z1873 37),(R u63 Z2823 63)⟩,⟨⟨Z496,Z3959,Z496,Z496⟩,Z1194,Z2052,(R Z3183 u58 58)⟩,⟨⟨(R u79 Z648 79),Z4071,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u21 Z1461 21),Z2333,Z3432⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3690,(R u65 Z126 65),(R u65 Z126 65)⟩,Z896,(R Z1658 u92 92),Z2560⟩,⟨⟨Z374,Z3896,Z374,Z374⟩,(R u85 Z1062 85),(R u37 Z1910 37),(R u120 Z2905 120)⟩,⟨⟨Z515,Z4008,Z515,Z515⟩,Z1225,(R u121 Z2102 121),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z705,Z4092,Z705,Z705⟩,Z1511,Z2356,Z3458⟩⟩,⟨⟨⟨Z173,Z3742,Z173,Z173⟩,Z930,(R u100 Z1751 100),(R Z2641 u116 116)⟩,⟨⟨(R u65 Z437 65),Z3918,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1103 85),(R u37 Z1959 37),(R u121 Z2940 121)⟩,⟨⟨Z546,Z4029,Z546,Z546⟩,(R u121 Z1277 121),(R Z2168 u122 122),Z3318⟩,⟨⟨(R u79 Z771 79),Z4127,(R u79 Z771 79),(R u79 Z771 79)⟩,Z1533,Z2376,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3546,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z776 79),Z4134,(R u79 Z776 79),(R u79 Z776 79)⟩,Z1540,Z2382⟩,⟨⟨Z178,Z3758,Z178,Z178⟩,Z943,Z1756,Z2646⟩,⟨⟨Z455,Z3925,Z455,Z455⟩,(R u85 Z1108 85),(R u37 Z1972 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z554,Z4036,Z554,Z554⟩,(R Z1309 u28 28),(R (R Z2194 u44 44) u59 59),Z3325⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3598,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z807 79),Z4158,(R u79 Z807 79),(R u79 Z807 79)⟩,(R u63 Z1566 63),(R Z2429 u127 127)⟩,⟨⟨(R Z270 u5 5),Z3816,(R Z270 u5 5),(R Z270 u5 5)⟩,Z982,Z1811,(R Z2776 u56 56)⟩,⟨⟨Z478,Z3946,Z478,Z478⟩,(R u85 Z1166 85),(R (R Z2034 u36 36) u56 56),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4057,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,(R (R Z1366 u28 28) u59 59),Z2299,Z3394⟩⟩,⟨⟨⟨Z87,Z3644,Z87,Z87⟩,Z823,(R Z1630 u64 64),(R Z2487 u108 108)⟩,⟨⟨(R u79 Z335 79),Z3875,(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1038 u116 116),(R u101 Z1890 101),(R u120 Z2839 120)⟩,⟨⟨Z501,Z3987,Z501,Z501⟩,Z1213,(R u120 Z2057 120),Z3198⟩,⟨⟨Z671,Z4077,Z671,Z671⟩,(R u85 Z1482 85),Z2341,Z3439⟩⟩,⟨⟨⟨Z139,Z3708,Z139,Z139⟩,Z903,(R u101 (R u65 Z1692 65) 101),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z402,Z3903,Z402,Z402⟩,(R u85 Z1073 85),(R u101 Z1932 101),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z528,Z4017,Z528,Z528⟩,Z1235,Z2135,Z3302⟩,⟨⟨Z719,Z4114,Z719,Z719⟩,Z1516,Z2365,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3560,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z790,Z4139,Z790,Z790⟩,Z1544,(R u63 Z2388 63)⟩,⟨⟨(R u100 Z182 100),Z3763,(R u100 Z182 100),(R u100 Z182 100)⟩,Z953,Z1765,Z2700⟩,⟨⟨Z463,Z3930,Z463,Z463⟩,(R u85 Z1112 85),(R u101 Z1987 101),(R u121 Z3039 121)⟩,⟨⟨Z558,Z4041,Z558,Z558⟩,(R Z1313 u58 58),(R Z2217 u108 108),Z3333⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u79 Z811 79),(R u79 Z1582 79),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z288,Z3823,Z288,Z288⟩,Z989,(R u100 Z1857 100),(R u120 Z2793 120)⟩,⟨⟨Z484,Z3951,Z484,Z484⟩,(R u85 Z1170 85),(R u120 Z2045 120),(R u121 Z3138 121)⟩,⟨⟨Z618,(R Z4062 u60 60),Z618,Z618⟩,(R Z1390 u92 92),(R u101 Z2316 101),Z3403⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3661,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 (R u1 Z849 1) 21),Z1647,(R u121 Z2516 121)⟩,⟨⟨(R Z349 u69 69),Z3880,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1044 21),(R u101 Z1898 101),(R u120 Z2887 120)⟩,⟨⟨Z505,Z3996,Z505,Z505⟩,(R u120 Z1218 120),(R u57 Z2074 57),(R Z3206 u122 122)⟩,⟨⟨Z690,Z4084,Z690,Z690⟩,Z1500,Z2345,Z3446⟩⟩,⟨⟨⟨Z149,Z3716,Z149,Z149⟩,Z922,Z1712,(R u52 Z2601 52)⟩,⟨⟨Z406,Z3908,Z406,Z406⟩,(R u21 Z1078 21),(R u101 Z1937 101),(R u57 Z2928 57)⟩,⟨⟨(R Z538 u15 15),Z4021,(R Z538 u15 15),(R Z538 u15 15)⟩,(R u57 Z1248 57),(R (R Z2141 u44 44) u58 58),Z3306⟩,⟨⟨(R u79 Z753 79),Z4118,(R u79 Z753 79),(R u79 Z753 79)⟩,Z1520,Z2369,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3569,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z794,(R Z4145 u60 60),Z794,Z794⟩,Z1548,(R Z2404 u15 15)⟩,⟨⟨(R u100 Z186 100),Z3778,(R u100 Z186 100),(R u100 Z186 100)⟩,Z967,(R u100 Z1796 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z470,Z3934,Z470,Z470⟩,(R u21 Z1131 21),(R u101 Z1998 101),(R (R (R Z3100 u92 92) u116 116) u122 122)⟩,⟨⟨(R Z587 u44 44),(R Z4047 u60 60),(R Z587 u44 44),(R Z587 u44 44)⟩,(R (R Z1338 u92 92) u122 122),(R Z2221 u108 108),Z3341⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3618,(R u65 Z64 65),(R u65 Z64 65)⟩,Z815,(R u79 Z1591 79),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z296 u69 69),Z3835,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u52 Z999 52),(R (R (R u100 Z1868 100) u108 108) u116 116),Z2797⟩,⟨⟨Z491,Z3955,Z491,Z491⟩,Z1187,(R u120 (R u100 Z2049 100) 120),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4068,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,(R u21 Z1449 21),Z2329,Z3424⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3668,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 (R u65 Z875 65) 85),(R Z1655 u92 92),(R u52 Z2553 52)⟩,⟨⟨Z369,Z3885,Z369,Z369⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1907 37),(R u120 Z2895 120)⟩,⟨⟨Z510,Z4000,Z510,Z510⟩,Z1222,(R u121 Z2093 121),(R u63 Z3227 63)⟩,⟨⟨Z697,Z4088,Z697,Z697⟩,Z1506,Z2349,Z3452⟩⟩,⟨⟨⟨Z158,Z3724,Z158,Z158⟩,Z926,(R Z1735 u36 36),Z2613⟩,⟨⟨(R u1 Z421 1),Z3912,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u21 Z1083 21),(R u101 Z1941 101),(R u121 Z2937 121)⟩,⟨⟨(R u79 Z543 79),Z4026,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u121 Z1268 121),(R (R Z2164 u108 108) u122 122),(R u120 Z3310 120)⟩,⟨⟨(R u79 Z760 79),Z4124,(R u79 Z760 79),(R u79 Z760 79)⟩,Z1529,Z2373,Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3575,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z798 u15 15),(R Z4151 u60 60),(R Z798 u15 15),(R Z798 u15 15)⟩,(R u63 Z1557 63),(R u79 Z2415 79)⟩,⟨⟨Z259,Z3795,Z259,Z259⟩,Z971,(R u100 Z1800 100),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z474,Z3942,Z474,Z474⟩,Z1154,Z2011,Z3105⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4052,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1352,(R u37 Z2285 37),Z3372⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3635,(R u65 Z68 65),(R u65 Z68 65)⟩,Z819,Z1609,(R Z2483 u108 108)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3866,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1018,(R u37 Z1875 37),(R u63 Z2824 63)⟩,⟨⟨Z497,Z3982,Z497,Z497⟩,Z1196,(R u120 Z2053 120),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z651,Z4072,Z651,Z651⟩,(R u21 Z1467 21),Z2335,Z3433⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3691,(R u65 Z127 65),(R u65 Z127 65)⟩,Z897,(R u37 (R u1 Z1666 1) 37),(R Z2566 u58 58)⟩,⟨⟨Z378,Z3899,Z378,Z378⟩,(R u85 Z1064 85),(R u37 Z1911 37),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z516,(R Z4011 u60 60),Z516,Z516⟩,(R u120 Z1226 120),(R u121 Z2106 121),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z706,(R Z4097 u60 60),Z706,Z706⟩,Z1512,Z2358,Z3473⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3746,(R u100 Z174 100),(R u100 Z174 100)⟩,Z932,(R u100 Z1752 100),(R Z2642 u116 116)⟩,⟨⟨(R u65 Z440 65),Z3921,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1104 85),(R u37 Z1960 37),(R u121 Z2941 121)⟩,⟨⟨Z547,(R Z4031 u60 60),Z547,Z547⟩,(R u121 Z1280 121),(R (R Z2169 u108 108) u122 122),Z3319⟩,⟨⟨(R u79 Z772 79),Z4128,(R u79 Z772 79),(R u79 Z772 79)⟩,Z1536,Z2377,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3550,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z777,Z4135,Z777,Z777⟩,Z1541,Z2383⟩,⟨⟨Z179,Z3759,Z179,Z179⟩,Z944,Z1757,(R u52 Z2651 52)⟩,⟨⟨Z459,Z3926,Z459,Z459⟩,(R u85 Z1109 85),(R u37 Z1974 37),(R u121 Z3027 121)⟩,⟨⟨(R u79 Z555 79),Z4037,(R u79 Z555 79),(R u79 Z555 79)⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2195 u44 44) u59 59),Z3327⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3602,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z808 79),Z4159,(R u79 Z808 79),(R u79 Z808 79)⟩,(R u63 Z1571 63),Z2435⟩,⟨⟨(R Z272 u5 5),Z3817,(R Z272 u5 5),(R Z272 u5 5)⟩,Z983,Z1817,(R u120 Z2790 120)⟩,⟨⟨Z479,Z3947,Z479,Z479⟩,(R u85 Z1167 85),(R u100 Z2042 100),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4058,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,(R Z1367 u59 59),(R u101 Z2304 101),Z3395⟩⟩,⟨⟨⟨Z88,Z3645,Z88,Z88⟩,(R u21 (R u1 Z836 1) 21),(R (R Z1631 u28 28) u64 64),Z2488⟩,⟨⟨(R u79 Z343 79),Z3876,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1039 u92 92) u116 116),(R u101 Z1891 101),(R u120 Z2842 120)⟩,⟨⟨Z502,Z3988,Z502,Z502⟩,(R u120 Z1215 120),Z2064,Z3200⟩,⟨⟨Z681,Z4081,Z681,Z681⟩,(R u85 Z1487 85),Z2342,Z3441⟩⟩,⟨⟨⟨Z141,Z3710,Z141,Z141⟩,Z906,(R u101 (R u65 Z1698 65) 101),Z2594⟩,⟨⟨Z403,Z3904,Z403,Z403⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1933 101),(R u57 Z2924 57)⟩,⟨⟨Z532,Z4018,Z532,Z532⟩,(R u57 Z1239 57),(R (R Z2138 u44 44) u58 58),Z3303⟩,⟨⟨Z720,Z4115,Z720,Z720⟩,Z1517,Z2366,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z791,Z4141,Z791,Z791⟩,Z1545,(R u63 Z2390 63)⟩,⟨⟨(R u100 Z183 100),Z3764,(R u100 Z183 100),(R u100 Z183 100)⟩,Z954,Z1782,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z465,Z3931,Z465,Z465⟩,Z1128,(R u101 Z1995 101),(R u121 Z3040 121)⟩,⟨⟨Z565,Z4042,Z565,Z565⟩,(R (R Z1314 u28 28) u58 58),(R Z2218 u108 108),Z3334⟩⟩,⟨⟨⟨Z61,Z3615,Z61,Z61⟩,(R u79 Z812 79),Z1584,(R Z2457 u44 44)⟩,⟨⟨Z289,Z3825,Z289,Z289⟩,Z990,(R (R (R u100 Z1865 100) u108 108) u116 116),(R u120 Z2794 120)⟩,⟨⟨Z486,Z3952,Z486,Z486⟩,(R u85 Z1171 85),Z2046,(R u121 Z3150 121)⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4063,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,(R Z1391 u92 92),(R u101 Z2317 101),Z3408⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3663,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 (R u65 Z862 65) 85),Z1648,Z2537⟩,⟨⟨Z353,Z3881,Z353,Z353⟩,(R u21 Z1046 21),(R u101 (R Z1904 u69 69) 101),(R u120 Z2888 120)⟩,⟨⟨Z506,Z3997,Z506,Z506⟩,Z1219,(R u57 Z2076 57),(R Z3207 u122 122)⟩,⟨⟨Z691,Z4085,Z691,Z691⟩,Z1501,Z2346,Z3447⟩⟩,⟨⟨⟨Z152,Z3718,Z152,Z152⟩,Z923,Z1729,(R u52 Z2604 52)⟩,⟨⟨(R u1 Z408 1),Z3909,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1079 21),(R u101 Z1938 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u79 Z539 79),Z4023,(R u79 Z539 79),(R u79 Z539 79)⟩,(R u57 Z1251 57),(R Z2142 u58 58),(R u120 Z3307 120)⟩,⟨⟨(R u79 Z755 79),Z4119,(R u79 Z755 79),(R u79 Z755 79)⟩,Z1521,Z2370,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3570,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z795,Z4146,Z795,Z795⟩,Z1550,Z2409⟩,⟨⟨(R u100 Z187 100),Z3784,(R u100 Z187 100),(R u100 Z187 100)⟩,Z968,(R u100 Z1797 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z471,Z3935,Z471,Z471⟩,(R u21 Z1133 21),(R u101 Z1999 101),(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4048,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R Z1339 u122 122),Z2222,Z3351⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R u65 Z65 65),(R u65 Z65 65)⟩,Z816,(R u79 Z1596 79),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R Z297 u69 69),Z3840,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u52 Z1005 52),(R (R (R u100 Z1869 100) u108 108) u116 116),Z2804⟩,⟨⟨Z492,Z3956,Z492,Z492⟩,Z1190,(R u100 Z2050 100),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u79 Z645 79),Z4069,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u21 Z1455 21),Z2330,Z3427⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3670,(R u65 Z117 65),(R u65 Z117 65)⟩,Z883,Z1656,(R u52 Z2554 52)⟩,⟨⟨Z371,Z3886,Z371,Z371⟩,(R u85 Z1060 85),(R u37 Z1908 37),(R u120 Z2899 120)⟩,⟨⟨Z511,Z4002,Z511,Z511⟩,(R u120 Z1223 120),(R u121 Z2096 121),(R u63 Z3231 63)⟩,⟨⟨Z701,Z4089,Z701,Z701⟩,Z1507,Z2353,Z3454⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3733,(R Z164 u36 36),(R Z164 u36 36)⟩,Z927,(R u100 Z1749 100),(R Z2620 u59 59)⟩,⟨⟨Z429,(R Z3915 u60 60),Z429,Z429⟩,(R u21 Z1084 21),Z1957,(R u121 Z2938 121)⟩,⟨⟨(R u79 Z544 79),Z4027,(R u79 Z544 79),(R u79 Z544 79)⟩,(R u121 Z1271 121),(R (R Z2166 u108 108) u122 122),(R Z3313 u127 127)⟩,⟨⟨(R u79 Z761 79),Z4125,(R u79 Z761 79),(R u79 Z761 79)⟩,Z1530,Z2374,Z3519⟩⟩⟩,⟨⟨⟨⟨Z35,Z3578,Z35,Z35⟩,⟨(R u79 Z804 79),Z4152,(R u79 Z804 79),(R u79 Z804 79)⟩,Z1558,(R u79 Z2417 79)⟩,⟨⟨Z261,Z3799,Z261,Z261⟩,Z972,(R u100 Z1801 100),Z2753⟩,⟨⟨Z475,Z3943,Z475,Z475⟩,(R u85 Z1156 85),Z2020,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z596,Z4054,Z596,Z596⟩,(R (R Z1363 u28 28) u59 59),(R u37 Z2287 37),Z3375⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3639,(R u65 Z69 65),(R u65 Z69 65)⟩,Z820,(R Z1627 u28 28),(R Z2484 u108 108)⟩,⟨⟨(R u79 Z331 79),Z3868,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1027,(R u37 Z1879 37),(R u63 Z2826 63)⟩,⟨⟨Z498,Z3984,Z498,Z498⟩,Z1199,(R u120 (R u100 Z2054 100) 120),Z3187⟩,⟨⟨(R u79 Z656 79),Z4073,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1470,Z2336,Z3434⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3694,(R u65 Z128 65),(R u65 Z128 65)⟩,Z898,(R u37 (R u1 Z1672 1) 37),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z379,Z3900,Z379,Z379⟩,(R u85 Z1066 85),(R u37 Z1912 37),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z520,(R Z4012 u60 60),Z520,Z520⟩,(R u120 Z1227 120),(R u121 Z2109 121),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z708,(R Z4098 u60 60),Z708,Z708⟩,Z1513,Z2359,Z3488⟩⟩,⟨⟨⟨Z175,Z3749,Z175,Z175⟩,Z934,(R u100 Z1753 100),(R Z2643 u116 116)⟩,⟨⟨(R u65 Z441 65),Z3922,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1105 85),(R u37 Z1961 37),(R u121 Z2942 121)⟩,⟨⟨Z548,Z4032,Z548,Z548⟩,Z1282,Z2170,Z3321⟩,⟨⟨(R u79 Z773 79),(R Z4130 u60 60),(R u79 Z773 79),(R u79 Z773 79)⟩,Z1537,Z2378,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3551,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z788,Z4136,Z788,Z788⟩,Z1542,(R u63 Z2385 63)⟩,⟨⟨(R u100 Z180 100),Z3760,(R u100 Z180 100),(R u100 Z180 100)⟩,Z945,Z1758,(R (R (R u52 (R Z2668 u36 36) 52) u56 56) u60 60)⟩,⟨⟨Z460,Z3927,Z460,Z460⟩,(R u85 Z1110 85),(R u101 Z1985 101),(R u121 Z3028 121)⟩,⟨⟨(R u79 Z556 79),Z4039,(R u79 Z556 79),(R u79 Z556 79)⟩,(R (R Z1311 u28 28) u58 58),(R Z2196 u59 59),Z3328⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3608,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z809 79),(R Z4165 u60 60),(R u79 Z809 79),(R u79 Z809 79)⟩,(R Z1574 u15 15),Z2437⟩,⟨⟨Z284,Z3820,Z284,Z284⟩,Z985,(R u100 Z1845 100),(R u120 Z2791 120)⟩,⟨⟨Z480,Z3948,Z480,Z480⟩,(R u85 Z1168 85),(R u120 (R u100 Z2043 100) 120),(R u57 Z3124 57)⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4059,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,(R Z1388 u92 92),(R u101 Z2307 101),Z3397⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3649,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 (R u1 Z842 1) 21),(R (R Z1632 u28 28) u64 64),(R u57 Z2490 57)⟩,⟨⟨(R u79 Z344 79),Z3878,(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R Z1040 u92 92) u116 116),(R u101 Z1894 101),Z2851⟩,⟨⟨Z503,Z3991,Z503,Z503⟩,Z1216,(R u57 Z2067 57),Z3204⟩,⟨⟨Z683,Z4082,Z683,Z683⟩,(R u85 Z1488 85),Z2343,Z3443⟩⟩,⟨⟨⟨Z146,Z3713,Z146,Z146⟩,Z920,(R u101 (R u65 Z1703 65) 101),(R u52 Z2598 52)⟩,⟨⟨Z404,Z3905,Z404,Z404⟩,Z1076,(R u101 Z1934 101),(R u57 Z2925 57)⟩,⟨⟨(R Z533 u15 15),Z4019,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u57 Z1242 57),(R Z2139 u44 44),(R u120 Z3304 120)⟩,⟨⟨Z721,Z4116,Z721,Z721⟩,Z1518,Z2367,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z792,Z4142,Z792,Z792⟩,Z1546,(R u63 Z2394 63)⟩,⟨⟨Z184,Z3767,Z184,Z184⟩,Z956,Z1785,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z466,Z3932,Z466,Z466⟩,Z1129,(R u101 Z1996 101),(R u121 Z3041 121)⟩,⟨⟨Z566,Z4043,Z566,Z566⟩,(R (R Z1336 u92 92) u122 122),(R Z2219 u108 108),Z3337⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u79 Z813 79),(R u79 Z1585 79),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z291,Z3830,Z291,Z291⟩,Z992,(R (R u100 Z1866 100) u108 108),(R u120 Z2795 120)⟩,⟨⟨Z488,Z3953,Z488,Z488⟩,Z1180,(R u120 Z2047 120),Z3158⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4065,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,(R Z1392 u92 92),(R u101 Z2320 101),Z3412⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3665,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 (R u65 Z868 65) 85),(R Z1653 u92 92),Z2541⟩,⟨⟨Z365,Z3882,Z365,Z365⟩,(R u21 Z1052 21),Z1905,(R u120 Z2893 120)⟩,⟨⟨Z507,Z3998,Z507,Z507⟩,Z1220,(R u57 Z2080 57),(R Z3209 u122 122)⟩,⟨⟨Z693,Z4086,Z693,Z693⟩,Z1503,Z2347,Z3449⟩⟩,⟨⟨⟨Z153,Z3719,Z153,Z153⟩,Z924,Z1732,Z2606⟩,⟨⟨(R u1 Z411 1),Z3910,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1080 21),(R u101 Z1939 101),(R u121 Z2935 121)⟩,⟨⟨Z541,Z4024,Z541,Z541⟩,Z1256,(R (R Z2143 u44 44) u58 58),(R u120 Z3308 120)⟩,⟨⟨(R u79 Z756 79),(R Z4121 u60 60),(R u79 Z756 79),(R u79 Z756 79)⟩,Z1525,Z2371,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3572,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z796,Z4148,Z796,Z796⟩,Z1553,(R u79 Z2412 79)⟩,⟨⟨Z188,Z3793,Z188,Z188⟩,Z969,(R u100 Z1798 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z472,(R Z3937 u60 60),Z472,Z472⟩,(R u21 Z1142 21),(R u101 Z2000 101),(R (R (R (R Z3102 u92 92) u108 108) u116 116) u122 122)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4050,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R (R Z1340 u92 92) u122 122),Z2276,Z3353⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R u65 Z66 65),(R u65 Z66 65)⟩,Z817,(R Z1601 u127 127),Z2477⟩,⟨⟨(R Z298 u69 69),Z3854,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u52 Z1008 52),(R (R (R u100 Z1870 100) u108 108) u116 116),Z2806⟩,⟨⟨Z495,(R Z3958 u60 60),Z495,Z495⟩,Z1193,(R u120 Z2051 120),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u79 Z647 79),Z4070,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u21 Z1458 21),Z2332,Z3430⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3689,(R u65 Z118 65),(R u65 Z118 65)⟩,Z894,(R Z1657 u92 92),(R u52 Z2557 52)⟩,⟨⟨Z372,Z3895,Z372,Z372⟩,(R u85 Z1061 85),(R u37 Z1909 37),(R u120 Z2900 120)⟩,⟨⟨Z512,Z4004,Z512,Z512⟩,(R u120 Z1224 120),(R u121 Z2100 121),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z704,Z4090,Z704,Z704⟩,Z1510,Z2354,Z3456⟩⟩,⟨⟨⟨Z172,Z3735,Z172,Z172⟩,Z929,(R u100 Z1750 100),Z2637⟩,⟨⟨(R u65 Z434 65),Z3916,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1085 21),Z1958,(R u121 Z2939 121)⟩,⟨⟨(R u79 Z545 79),Z4028,(R u79 Z545 79),(R u79 Z545 79)⟩,(R u121 Z1274 121),(R (R Z2167 u108 108) u122 122),Z3317⟩,⟨⟨(R u79 Z768 79),Z4126,(R u79 Z768 79),(R u79 Z768 79)⟩,Z1532,Z2375,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3579,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z805 79),(R Z4156 u60 60),(R u79 Z805 79),(R u79 Z805 79)⟩,(R u63 Z1560 63),(R u79 Z2421 79)⟩,⟨⟨Z262,Z3800,Z262,Z262⟩,Z979,Z1808,Z2770⟩,⟨⟨Z476,Z3944,Z476,Z476⟩,(R u85 Z1157 85),Z2026,(R u57 Z3111 57)⟩,⟨⟨(R Z612 u92 92),Z4055,(R Z612 u92 92),(R Z612 u92 92)⟩,(R (R Z1364 u28 28) u59 59),(R u37 Z2291 37),Z3384⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,(R u65 Z70 65),(R u65 Z70 65)⟩,Z821,(R (R Z1628 u28 28) u64 64),Z2485⟩,⟨⟨Z332,Z3873,Z332,Z332⟩,(R Z1036 u92 92),(R u37 (R Z1888 u5 5) 37),(R Z2829 u56 56)⟩,⟨⟨Z499,Z3985,Z499,Z499⟩,(R Z1205 u56 56),(R u100 Z2055 100),Z3188⟩,⟨⟨(R u79 Z657 79),Z4074,(R u79 Z657 79),(R u79 Z657 79)⟩,(R u85 Z1475 85),Z2339,Z3436⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3706,(R u65 Z129 65),(R u65 Z129 65)⟩,Z899,(R u37 (R u1 Z1677 1) 37),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z400,Z3901,Z400,Z400⟩,(R u85 Z1068 85),(R u37 Z1913 37),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z521,Z4013,Z521,Z521⟩,(R u120 Z1228 120),Z2112,(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z713,Z4099,Z713,Z713⟩,Z1514,Z2361,Z3491⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3752,(R u100 Z176 100),(R u100 Z176 100)⟩,Z936,(R u100 Z1754 100),(R Z2644 u116 116)⟩,⟨⟨(R u65 Z447 65),Z3923,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1106 85),(R u37 Z1969 37),(R u121 Z2943 121)⟩,⟨⟨(R u79 Z550 79),Z4034,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1288,(R (R Z2191 u44 44) u59 59),Z3322⟩,⟨⟨(R u79 Z774 79),Z4131,(R u79 Z774 79),(R u79 Z774 79)⟩,Z1538,Z2379,Z3536⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
