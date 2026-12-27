import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 4228358203) (lf 1044962122311188646) (lf 3391869)) (node (lf 46731190509587) (lf 125908377182341) (lf 140203773452495) (lf 14362632278)) (node (lf 125906229469349) (lf 14832738501) (lf 139105067180221) (lf 125357748158536)) (node (lf 15906218149) (lf 14564384981) (lf 3359031) (lf 15906218149))) (node (node (lf 2483200005) (lf 12685058221) (lf 136904835899593) (lf 13422362640)) (node (lf 30238650327047) (lf 113812943986823) (lf 132507192074449) (lf 126455112319016)) (node (lf 56628540137479) (lf 5436465225) (lf 141304359002353) (lf 15772336214)) (node (lf 8781505959783715618958) (lf 8389369933) (lf 3490121) (lf 8781505959783715618958))) (node (node (lf 13355786375) (lf 1144019321196298414) (lf 1941613) (lf 15301640220)) (node (lf 1777813) (lf 1477220814650114056) (lf 1859795) (lf 12214362166)) (node (lf 26940786647049) (lf 14430150867) (lf 3350935) (lf 16107044971)) (node (lf 12148170899) (lf 1040463) (lf 3408225) (lf 12148170899))) (node (node (lf 15944059559941) (lf 1613893) (lf 9298240007368016167084) (lf 15301640222)) (node (lf 319523) (lf 12175328519692063703106) (lf 17114833147) (lf 14362894422)) (node (lf 1532077) (lf 990910679573217428) (lf 3326245) (lf 1532077)) (node (lf 846776247694688404) (lf 128108474179749) (lf 3539303) (lf 846776247694688404)))) (node (node (node (lf 1597573) (lf 9224227824150620029082) (lf 136904835916005) (lf 3506557)) (node (lf 46732801187861) (lf 8412670172895966150788) (lf 9372026984762366017710) (lf 16107462768)) (node (lf 125905692565637) (lf 15906480269) (lf 1153060609606779068) (lf 16644636744)) (node (lf 3288719399) (lf 14564368585) (lf 3522871) (lf 3288719399))) (node (node (lf 11074117765) (lf 1135011022429913260) (lf 136905372803241) (lf 16107044880)) (node (lf 12282159251) (lf 127008023109831) (lf 9445818464106941382832) (lf 100067638165556)) (node (lf 127005338443943) (lf 5436416017) (lf 17249067249) (lf 139652339056726)) (node (lf 11879702697) (lf 139103053766869) (lf 3342667) (lf 11879702697))) (node (node (lf 13355901063) (lf 1548465) (lf 68727060930605) (lf 16912449564)) (node (lf 17044376608787) (lf 110514274869385) (lf 141303956185305) (lf 117659958689846)) (node (lf 92919941079177) (lf 14430134419) (lf 3514795) (lf 17046683755)) (node (lf 29140480991253) (lf 761937) (lf 3539297) (lf 29140480991253))) (node (node (lf 13691617421) (lf 46734143692805) (lf 1957999) (lf 16107044894)) (node (lf 1859747) (lf 1925325) (lf 17114816699) (lf 15436636262)) (node (lf 1532067) (lf 1761367) (lf 3457321) (lf 1532067)) (node (lf 11437260579666835947558) (lf 1062975421309026468) (lf 3375473) (lf 11437260579666835947558)))) (node (node (node (lf 1335443) (lf 68723570860061) (lf 132506789404873) (lf 3408255)) (node (lf 14295408787) (lf 56630687899719) (lf 62129856946225) (lf 17046683683)) (node (lf 8412526037914533249156) (lf 647239) (lf 1720444884832075838) (lf 125358553464916)) (node (lf 7449600047) (lf 14832853147) (lf 3227973) (lf 7449600047))) (node (node (lf 7231862348606289805445) (lf 69823216672815) (lf 9150666052579048063144) (lf 1335324)) (node (lf 14429905047) (lf 8486466157489772093634) (lf 1007667) (lf 117659824472116)) (node (lf 127005875364007) (lf 132505178579145) (lf 17249018097) (lf 131956697071716)) (node (lf 132503030833321) (lf 138553297944780) (lf 3473749) (lf 132503030833321))) (node (node (lf 40133315338247) (lf 565315) (lf 139104396091621) (lf 11274616862)) (node (lf 14631002258) (lf 128107132035269) (lf 16712007896) (lf 16644489270)) (node (lf 792726454291169416) (lf 1531274456545771540) (lf 3178765) (lf 139654083887216)) (node (lf 11363446580124630417428) (lf 15504023779) (lf 3457381) (lf 11363446580124630417428))) (node (node (lf 10134659219) (lf 117111747322053) (lf 69826572574767) (lf 11275624488)) (node (lf 55528894341157) (lf 1794243) (lf 68727732019293) (lf 2031683)) (node (lf 7315267629) (lf 118211661586583) (lf 3309867) (lf 7315267629)) (node (lf 100617327796375) (lf 1612349146651181094) (lf 3482023) (lf 100617327796375)))) (node (node (node (lf 1409359877) (lf 68723570745373) (lf 128108608430249) (lf 245776)) (node (lf 14295670933) (lf 56630687883271) (lf 132507192107241) (lf 13087604776)) (node (lf 56628003282983) (lf 16040730831) (lf 140754603163838) (lf 139652204838996)) (node (lf 12819226791) (lf 68725718605909) (lf 3375433) (lf 12819226791))) (node (node (lf 4765048839) (lf 17114325175) (lf 876643) (lf 1597468)) (node (lf 1237141) (lf 1646665) (lf 1666398938913718322) (lf 131953475846196)) (node (lf 8486322024707362447522) (lf 5839167571) (lf 3252619) (lf 131956831289446)) (node (lf 3691421747) (lf 745503) (lf 3408215) (lf 3691421747))) (node (node (lf 13490004103) (lf 1614019) (lf 132507057627309) (lf 1597470)) (node (lf 10478164998020038557708) (lf 7969930299079227113608) (lf 8389615707) (lf 13423370312)) (node (lf 1044931881915941000) (lf 121510330785941) (lf 3440925) (lf 1044931881915941000)) (node (lf 103915996881045) (lf 1603340847750594596) (lf 3408231) (lf 103915996881045))) (node (node (lf 14161207443) (lf 125907571875973) (lf 132507192058031) (lf 1597603)) (node (lf 99517413531813) (lf 7315496973) (lf 1711436586065559612) (lf 17046683715)) (node (lf 12685025453) (lf 118761685827734) (lf 3424565) (lf 12685025453)) (node (lf 100617260679318) (lf 128108608413863) (lf 3252619) (lf 100617260679318))))) (node (node (node (node (lf 1106053) (lf 12819341499) (lf 1071984270166769830) (lf 3416479)) (node (lf 46732801122323) (lf 7822338331541218279556) (lf 140203773452463) (lf 15302156388)) (node (lf 125905424130181) (lf 15906480325) (lf 141304224522429) (lf 126457259802696)) (node (lf 15906349229) (lf 136903762043081) (lf 3408183) (lf 15906349229))) (node (node (lf 4630683653) (lf 16980091061) (lf 136904835899561) (lf 14227767312)) (node (lf 47832447049751) (lf 127008023060679) (lf 141303419347121) (lf 131952670539816)) (node (lf 88858040197222780681601030) (lf 5436448841) (lf 17249067261) (lf 131955757547606)) (node (lf 1450033) (lf 8389369885) (lf 3162443) (lf 1450033))) (node (node (lf 10134610055) (lf 1564861) (lf 68727060930661) (lf 15435874332)) (node (lf 14563844233) (lf 1477224663142154248) (lf 1859763) (lf 13087719478)) (node (lf 10920724719606218145828) (lf 14698586323) (lf 3416479) (lf 2031723)) (node (lf 12550856883) (lf 647199) (lf 3440993) (lf 12550856883))) (node (node (lf 24740957921293) (lf 46734412161093) (lf 8855504637150434525356) (lf 15435874334)) (node (lf 1351843) (lf 1695949) (lf 16980599003) (lf 15301640259)) (node (lf 1433763) (lf 972894631594852500) (lf 3227943) (lf 1433763)) (node (lf 103366241058964) (lf 1062977070778040516) (lf 3178861) (lf 103366241058964)))) (node (node (node (lf 1204359) (lf 1548349) (lf 128108608659657) (lf 3539325)) (node (lf 46732801122309) (lf 1630279) (lf 8855513644349823500462) (lf 2031651)) (node (lf 125906229436549) (lf 8707854109071898083468) (lf 1139548160517701820) (lf 138551887888456)) (node (lf 4228259887) (lf 16711885013) (lf 3350935) (lf 4228259887))) (node (node (lf 11074183301) (lf 1564735) (lf 132506789159081) (lf 2031632)) (node (lf 14429642899) (lf 118211393151111) (lf 9445818463007429755056) (lf 12080144436)) (node (lf 100616656707719) (lf 62127843385361) (lf 141304224751857) (lf 126459138850916)) (node (lf 132503030849705) (lf 139103053717709) (lf 3375445) (lf 132503030849705))) (node (node (lf 13356032135) (lf 2105533) (lf 68726792429645) (lf 17046683676)) (node (lf 32437673631771) (lf 128107132035271) (lf 140754200363224) (lf 125356540198966)) (node (lf 128104447402149) (lf 8043744303020015894674) (lf 3547567) (lf 17047576702)) (node (lf 33538930286613) (lf 23623073872) (lf 3375461) (lf 33538930286613))) (node (node (lf 25840603766799) (lf 55531042086981) (lf 69826572574823) (lf 2031646)) (node (lf 1351717) (lf 1695939) (lf 16846119099) (lf 1925187)) (node (lf 1053944579064430754) (lf 5839052823) (lf 3522857) (lf 1053944579064430754)) (node (lf 11437260579666835947542) (lf 1062977070777794724) (lf 3408241) (lf 11437260579666835947542)))) (node (node (node (lf 1597587) (lf 33538661785629) (lf 132506789404841) (lf 3441023)) (node (lf 117110136283283) (lf 47833655336967) (lf 1657386792662171728) (lf 17046986878)) (node (lf 8412526040113556504708) (lf 7449731143) (lf 140204578824383) (lf 131955623329876)) (node (lf 11879702695) (lf 14698569883) (lf 3293509) (lf 11879702695))) (node (node (lf 4764803079) (lf 12819325111) (lf 8855486620552901755048) (lf 11274616860)) (node (lf 118209782145171) (lf 7896134315035445444742) (lf 811091) (lf 125356405981236)) (node (lf 127005338427527) (lf 114912791199944) (lf 3162371) (lf 16644866148)) (node (lf 16174686381) (lf 138553297895628) (lf 3490133) (lf 16174686381))) (node (node (lf 40134925950983) (lf 581699) (lf 132507057823949) (lf 12080021534)) (node (lf 14631256219) (lf 119310502109321) (lf 140754200363224) (lf 138550679928886)) (node (lf 1044931881915957412) (lf 1531270608053633044) (lf 3522833) (lf 16913465468)) (node (lf 11363464594523139899412) (lf 1876069) (lf 3506533) (lf 11363464594523139899412))) (node (node (lf 10403094675) (lf 125907840344261) (lf 110621361574202983892762670) (lf 12080930868)) (node (lf 55528894275589) (lf 1925339) (lf 68726792364093) (lf 2031811)) (node (lf 3020201997) (lf 118761685926086) (lf 3326251) (lf 3020201997)) (node (lf 105015642742935) (lf 1612345298024710182) (lf 3359091) (lf 105015642742935)))) (node (node (node (lf 2483101701) (lf 12685107381) (lf 136905372803301) (lf 1335312)) (node (lf 117110136283269) (lf 98530627489893313900199942) (lf 141303419363565) (lf 109962437656616)) (node (lf 30239321546759) (lf 16040714439) (lf 140754603065534) (lf 125358687682646)) (node (lf 16040452263) (lf 51133398294557) (lf 3408201) (lf 16040452263))) (node (node (lf 79187223900077411688054791) (lf 17114325167) (lf 1941739) (lf 13422362652)) (node (lf 14563860629) (lf 40136939708425) (lf 2056419) (lf 16644472884)) (node (lf 8486285992611741450374) (lf 6107603027) (lf 3260675) (lf 16644882534)) (node (lf 3557187603) (lf 712783) (lf 3490135) (lf 3557187603))) (node (node (lf 11342520453) (lf 1630403) (lf 139104127590605) (lf 13422362654)) (node (lf 34636696870935) (lf 8560262138234951729288) (lf 8389615675) (lf 14227767363)) (node (lf 10994736881380318609442) (lf 117112149942421) (lf 3490077) (lf 10994736881380318609442)) (node (lf 103366241173668) (lf 1603336999258325028) (lf 3424615) (lf 103366241173668))) (node (node (lf 14161240211) (lf 125908377247941) (lf 140203907735759) (lf 13423108168)) (node (lf 95119098552453) (lf 14027432133) (lf 14020088513050138345532) (lf 17047249022)) (node (lf 15906250925) (lf 118211594469526) (lf 3473717) (lf 15906250925)) (node (lf 104465886920854) (lf 131407143297191) (lf 3449251) (lf 104465886920854))))) (node (node (node (node (lf 1204357) (lf 16845873339) (lf 1071983720075411622) (lf 3441021)) (node (lf 29139004465157) (lf 8412634141899923931268) (lf 131407143362735) (lf 15436374118)) (node (lf 99517413499013) (lf 15906611405) (lf 1153060609606910172) (lf 13422649416)) (node (lf 15906218125) (lf 14564384969) (lf 3473719) (lf 15906218125))) (node (node (lf 11074084997) (lf 16980091053) (lf 128108474212521) (lf 14362001424)) (node (lf 47832446984199) (lf 118210990497927) (lf 9445818464107210014896) (lf 16644374568)) (node (lf 100617059377319) (lf 7583965261) (lf 141304358969585) (lf 16644751446)) (node (lf 62125695688745) (lf 51132995575837) (lf 3244363) (lf 62125695688745))) (node (node (lf 13355835527) (lf 17248542909) (lf 62129722662989) (lf 876572)) (node (lf 1777801) (lf 1477224663142137864) (lf 1728691) (lf 109963377180726)) (node (lf 10920724715757726105608) (lf 14295916691) (lf 3449251) (lf 2031851)) (node (lf 12282388627) (lf 1040415) (lf 3473761) (lf 12282388627))) (node (node (lf 42333143965709) (lf 55530505183301) (lf 9298240007368015970476) (lf 876574)) (node (lf 1368227) (lf 1679555) (lf 16980598971) (lf 15302418532)) (node (lf 1532079) (lf 990909030104334484) (lf 3375401) (lf 1532079)) (node (lf 1499191) (lf 1062977070778040484) (lf 3285391) (lf 1499191)))) (node (node (node (lf 1335431) (lf 33539064504349) (lf 128108608659625) (lf 3359103)) (node (lf 10182836931262867980292) (lf 47834058006599) (lf 9372026984762365821102) (lf 2031779)) (node (lf 6641602578041397330052) (lf 5436465223) (lf 1153060608667254972) (lf 139651399532616)) (node (lf 7449485359) (lf 16711885001) (lf 3547567) (lf 7449485359))) (node (node (lf 13221666949) (lf 34638576148511) (lf 136904835670185) (lf 17046683664)) (node (lf 12282159239) (lf 127007486173319) (lf 1007715) (lf 13087703092)) (node (lf 127005875314855) (lf 7583965201) (lf 17249050873) (lf 15301697636)) (node (lf 16174686383) (lf 121510666338508) (lf 3391829) (lf 16174686383))) (node (node (lf 7305658333200028598407) (lf 2105521) (lf 68726792429613) (lf 286750)) (node (lf 50029859676187) (lf 119310502125705) (lf 17181909224) (lf 126456051843126)) (node (lf 128104984289445) (lf 1744981) (lf 3383707) (lf 16644964464)) (node (lf 11363464596172608782372) (lf 1859683) (lf 3391845) (lf 11363464596172608782372))) (node (node (lf 10035389090457605734408) (lf 55531042021381) (lf 62129856897103) (lf 16912449566)) (node (lf 55528894308389) (lf 1794255) (lf 9372081034554964132026) (lf 16107044931)) (node (lf 1417261) (lf 1540278906820018198) (lf 3162411) (lf 1417261)) (node (lf 11437233557518980268054) (lf 1892455) (lf 3441009) (lf 11437233557518980268054)))) (node (node (node (lf 873787397950718084) (lf 68723570810925) (lf 136904835915977) (lf 3506559)) (node (lf 12147925125) (lf 56629748359175) (lf 1657386792661942320) (lf 100066832859176)) (node (lf 1368103) (lf 909391) (lf 140754603163886) (lf 16644735060)) (node (lf 12819243183) (lf 1126020867820241050) (lf 3342661) (lf 12819243183))) (node (node (lf 2617434119) (lf 17114325179) (lf 893035) (lf 12080021532)) (node (lf 118209782145159) (lf 8486430125394151096454) (lf 811059) (lf 126455917625396)) (node (lf 127005875298439) (lf 131955422773452) (lf 3187075) (lf 138553766936676)) (node (lf 16174686377) (lf 745559) (lf 3539285) (lf 16174686377))) (node (node (lf 40134926016521) (lf 680003) (lf 132507057823917) (lf 12214255646)) (node (lf 33537050976269) (lf 128106595131529) (lf 2056315) (lf 139650191573046)) (node (lf 1044928033423917192) (lf 12544200348022960848916) (lf 3178773) (lf 17047683198)) (node (lf 11363464596172608667668) (lf 59930162520101) (lf 3539301) (lf 11363464596172608667668))) (node (node (lf 14161191059) (lf 125908377215173) (lf 140203907735783) (lf 12215148598)) (node (lf 88253503491431971867082756) (lf 1053962173398220994) (lf 1711436586065690716) (lf 16912449603)) (node (lf 7315234829) (lf 118761685926038) (lf 3375413) (lf 7315234829)) (node (lf 104465887019174) (lf 1612349146650951718) (lf 3391859) (lf 104465887019174)))) (node (node (node (lf 4630585349) (lf 16980091067) (lf 132506789388489) (lf 12080021520)) (node (lf 1237015) (lf 118211393167559) (lf 132507192107217) (lf 116559507521576)) (node (lf 56628540153895) (lf 1071971074416623758) (lf 140204511707326) (lf 126458199326806)) (node (lf 16040583343) (lf 8389369941) (lf 3424585) (lf 16040583343))) (node (node (lf 10134560903) (lf 140200551866551) (lf 1958123) (lf 14227767324)) (node (lf 1777815) (lf 1477224663142154308) (lf 2056403) (lf 138550545711156)) (node (lf 8486322024707295297670) (lf 5704933395) (lf 3293443) (lf 138553901154406)) (node (lf 12282405043) (lf 1040471) (lf 3318163) (lf 12282405043))) (node (node (lf 13490004101) (lf 1728707) (lf 139104127590573) (lf 14227767326)) (node (lf 2080595991) (lf 8560262142083443769480) (lf 8523833403) (lf 14228676692)) (node (lf 1433773) (lf 121510599237829) (lf 3522845) (lf 1433773)) (node (lf 103366241173652) (lf 1603340847750348836) (lf 3457383) (lf 103366241173652))) (node (node (lf 7748434236364146507923) (lf 117111747289221) (lf 140203907735727) (lf 14228414548)) (node (lf 125905692598437) (lf 14832771277) (lf 1711436585126035516) (lf 116561655005256)) (node (lf 12684992677) (lf 119311441764553) (lf 3506485) (lf 12684992677)) (node (lf 855784546461073558) (lf 1071984270166999238) (lf 3187075) (lf 855784546461073558))))) (node (node (node (node (lf 1335429) (lf 16845889723) (lf 132506789404901) (lf 3473789)) (node (lf 46731190509573) (lf 8412670170696942895236) (lf 9372026984762366017742) (lf 1925283)) (node (lf 125906229502117) (lf 14832738445) (lf 1153060609606910140) (lf 131954818023496)) (node (lf 1433647) (lf 16711885015) (lf 3506487) (lf 1433647))) (node (node (lf 13221568645) (lf 139100905971885) (lf 136905372803273) (lf 1925136)) (node (lf 10256777031044682629126) (lf 127007083520135) (lf 9445818464107209818288) (lf 139649252048936)) (node (lf 96218610196615) (lf 7583965257) (lf 17249067257) (lf 138552827412566)) (node (lf 62125695639569) (lf 68725718556701) (lf 3293515) (lf 62125695639569))) (node (node (lf 11208417415) (lf 2105535) (lf 68727060930637) (lf 2031644)) (node (lf 118757323341960) (lf 128106595147973) (lf 137454121795762) (lf 116560447045686)) (node (lf 10920724719606218145800) (lf 14698602707) (lf 3482023) (lf 16913358972)) (node (lf 1482805) (lf 8523538463) (lf 3514795) (lf 1482805))) (node (node (lf 9887797121270329483268) (lf 55531042054213) (lf 9298226494919463764140) (lf 1925150)) (node (lf 1466531) (lf 1794253) (lf 17114816731) (lf 15435874371)) (node (lf 1925295) (lf 990910679573102740) (lf 3408169) (lf 1925295)) (node (lf 31339772698647) (lf 1044961022799544484) (lf 3342703) (lf 31339772698647)))) (node (node (node (lf 1597575) (lf 68723570860085) (lf 136905372803303) (lf 3383707)) (node (lf 12147925139) (lf 56630151028807) (lf 1974385) (lf 16912769148)) (node (lf 8412490009117514285188) (lf 7449747535) (lf 2089087) (lf 117661971955796)) (node (lf 7449468967) (lf 16846135515) (lf 3178821) (lf 7449468967))) (node (node (lf 13221798021) (lf 69823216705591) (lf 9150666052579048063176) (lf 245788)) (node (lf 14429642887) (lf 127008023044231) (lf 1007699) (lf 109963242962996)) (node (lf 127004935774343) (lf 132505178595529) (lf 17249050865) (lf 15772450916)) (node (lf 11879686313) (lf 138553297944788) (lf 3424597) (lf 11879686313))) (node (node (lf 1122313) (lf 140750240579760) (lf 110016824881924623630434348) (lf 1335326)) (node (lf 12483518610) (lf 128106595147913) (lf 17181909208) (lf 131953610063926)) (node (lf 128104447385737) (lf 1531274456545771588) (lf 3522823) (lf 138554572243056)) (node (lf 11363464596172608782356) (lf 6913040483) (lf 3424613) (lf 11363464596172608782356))) (node (node (lf 1543675923) (lf 97926090784102505085681668) (lf 62129856897071) (lf 17046683678)) (node (lf 55528088969221) (lf 1925327) (lf 2072701) (lf 16107724912)) (node (lf 4094042157) (lf 119311441649815) (lf 3244331) (lf 4094042157)) (node (lf 11437260579116744491030) (lf 1612349146651181126) (lf 3457393) (lf 11437260579116744491030)))) (node (node (node (lf 1089541) (lf 68723570810909) (lf 136904835915945) (lf 3539327)) (node (lf 14295408773) (lf 56630687948871) (lf 1657386792527724592) (lf 11274838056)) (node (lf 30239724216359) (lf 14027448519) (lf 1153061709118554302) (lf 138552693194836)) (node (lf 16040468655) (lf 1810525) (lf 3227975) (lf 16040468655))) (node (node (lf 4764917767) (lf 12819292335) (lf 909419) (lf 12214255644)) (node (lf 963870385950048390) (lf 8486466157489704943750) (lf 679987) (lf 12080472116)) (node (lf 6715398561535624495238) (lf 1728595) (lf 3227907) (lf 139653278580836)) (node (lf 1466419) (lf 1040475) (lf 3359063) (lf 1466419))) (node (node (lf 11342520455) (lf 811075) (lf 139104396091565) (lf 548894)) (node (lf 10478164998020038606868) (lf 8560262142083443769540) (lf 8523849851) (lf 13422362691)) (node (lf 1044931881915957384) (lf 1531274456545656852) (lf 3277079) (lf 139654889193596)) (node (lf 99517816152213) (lf 1603340847750594628) (lf 3359079) (lf 99517816152213))) (node (node (lf 12013723795) (lf 117111478853765) (lf 132507192058063) (lf 1335363)) (node (lf 88255274378863047984037892) (lf 7315497029) (lf 1711436586065690684) (lf 16913031292)) (node (lf 11879686309) (lf 972895731106496662) (lf 3391797) (lf 11879686309)) (node (lf 104465887019158) (lf 131407277777095) (lf 3539315) (lf 104465887019158)))) (node (node (node (lf 2483134469) (lf 139100906021045) (lf 132506789388457) (lf 1597456)) (node (lf 47832446984211) (lf 127007486189767) (lf 132507192107185) (lf 117659019165736)) (node (lf 56628540203047) (lf 1712209) (lf 141304359002361) (lf 14362173526)) (node (lf 16040452239) (lf 6241820701) (lf 3457353) (lf 16040452239))) (node (node (lf 11208302727) (lf 140200551833775) (lf 2056427) (lf 14362001436)) (node (lf 1220745) (lf 12101424440460528091144) (lf 2056371) (lf 139650057355316)) (node (lf 1384489) (lf 6107586579) (lf 3326211) (lf 139653412798566)) (node (lf 12550840499) (lf 712735) (lf 3375457) (lf 12550840499))) (node (node (lf 13490266249) (lf 1859779) (lf 130307497500845) (lf 14362001438)) (node (lf 303139) (lf 8560262142083443753096) (lf 8255135803) (lf 14362001475)) (node (lf 1417379) (lf 990910679573217476) (lf 3227941) (lf 1417379)) (node (lf 99517749035156) (lf 130307766132901) (lf 3506535) (lf 99517749035156))) (node (node (lf 1220629) (lf 125907840311429) (lf 132507191861423) (lf 14362001443)) (node (lf 99517145063557) (lf 15906513101) (lf 141304224768189) (lf 117661166649416)) (node (lf 11611185293) (lf 136903762043093) (lf 3522869) (lf 11611185293)) (node (lf 31339772813353) (lf 1071984270166999206) (lf 3375485) (lf 31339772813353))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd3a3acc1bd03ed 0x18142d884f5095e 0x173c2e885450a8e 0x151e221826707ba) (w 0x8d611a823b02d5 0x17ac3adc6030b99 0x1d7e30785b68ebb 0x18023b0c60f0b01)) (q (w 0x1d962e087638c06 0x14423b3c4c307fd 0xb4142476988d6 0x14141af836108a2) (w 0x7aa3b5c34309c6 0x14123b6c0a30372 0xce41a8476f89c2 0x1836307860c8ee3))) (q (q (w 0x1dce04d827706c5 0x13d43bac7630bd5 0xe3437e47778926 0xe2438a46fd8716) (w 0x142237ec6fd0e12 0xd823bcc4e10a46 0x183c2d5477b8132 0x14b43ab477d8b6e)) (q (w 0x88c3bc477f8a4e 0x15342f984b88f03 0x1e0e2fd85788be7 0x1dfc3a985230ea9) (w 0x1e1e21684d28f0b 0xf6a3c4c6d10d8a 0x1e2434a478b8966 0x1e2630185ac8d2b)))) (q (q (q (w 0x10941f1478d8b82 0x1e4615184008f1f 0x16ba3c9c2a306ed 0x9c41af47958bf6) (w 0x1e5e270850684e3 0x5aa3ccc2a506f1 0xe3435d479b835e 0x16040f4479d8d5e)) (q (w 0x175c30785e88f3f 0x1e8e228850c8f43 0x156a3d2c4bf0a0d 0x26438c455b8a92) (w 0x16f42d347a78d7e 0x169e0ad82e10ae2 0x1ea621e847d02d5 0x13423d5c12b03f1))) (q (q (w 0xa9400a47ad885a 0x56c2a085728f5f 0x1ec61a083608ae7 0x88c07c8235049d) (w 0x1ed625a83da8f67 0xb723dbc1bd03b9 0x5aa17dc2db05f6 0x180c2bb417782ee)) (q (w 0x1a3437980148aef 0x16cc2e3857c8de7 0x1eee1a981d10f73 0x1ef61c2838d0e49) (w 0x1ef438483870dfd 0x17442f885b08f7f 0x1f0e1ed83530f83 0x7ea3c6c78d0795))))) (q (q (q (q (w 0x8f40b547c5824a 0x1f1e3c68356847b 0x13323e4c5c70b65 0x96c3d747cb8a3e) (w 0x1f360da81588f5f 0x1f3e07180e502a9 0x172c2ebc60f0bad 0x1f4e26281f88fa3)) (q (w 0x56a3eac24703ed 0x196400a45718ae2 0x2bc05586598c9e 0xe8c06c47d78cbe) (w 0x39c0fc86748fb3 0x2a400a47db81ca 0x1f7637d86d5015a 0x18123c1c7830c09))) (q (q (w 0x1e0c27c47df8bf6 0x1f861d184f88f07 0x11923f1c5270e31 0x9d41f347e58606) (w 0x13ae27584c68fcf 0x85c1d187830399 0x1fa625b81ce8f07 0x170c3f5c5fb0b39)) (q (w 0x14523f7c2c30fdb 0x17e429b47f189c2 0x1fd6000856f0fe7 0xf8c1f3818108c9) (w 0x87c113816a8fef 0x43f985a48ff3 0x1d9427c47f385c2 0xa043fb47fb8796)))) (q (q (q (w 0x1ffe0de81de8ffb 0x20062d686030b35 0xf92401c45b07c5 0x6e40f4480588b6) (w 0x202607683da900f 0x1f229fc5410a7d 0x17f42d1407d8382 0x1f922a0c2e10aa2)) (q (w 0x5641f3817b0946 0xf5a251c10107ca 0x16b42e6834f0966 0x171c2dd45518a86) (w 0x70c0b545878b0e 0xe7c04483508b77 0x1d963b283ca8b9b 0x1f9636584430d9d))) (q (q (w 0x5aa405c3270795 0x161c0f644e989d2 0x16862e385a08b0f 0x18122e3c267069d) (w 0x13d41ab880d8f2a 0xf941f3844104c2 0x13e42578350901f 0x15142a486050b66)) (q (w 0x22a2c5790afa 0x1e7a29bc5390a6e 0x200415f45398a9a 0xbfc23342bf86ae) (w 0x1c1a2a6c4a50952 0x13aa2bcc7010886 0x99c35944eb868e 0x99c362479f8d5e)))))) (q (q (q (q (q (w 0x16ec0fb48118d96 0xa1a2ddc0e50262 0x6f40ed4287805e 0x1876194861c9027) (w 0x16222b5c54b0ad5 0x4a40b545898a96 0x152e2a5857e902b 0x204a2bfc7f502b5)) (q (w 0x15140e747f5820e 0x15be2b7815a8a8b 0xb8240bc4ad07ad 0x86c0b545a58b4a) (w 0xd3c25784f89033 0x150e2a185ad0c02 0x17142f7c5f10bdd 0x206e1e584970c03))) (q (q (w 0x99c1e587ed0579 0x99c15e47ed864e 0x207e01581dc903b 0x167a410c17d03b9) (w 0xcb4310459f8be2 0x208e22e83e48c43 0x14ce29a85330001 0xdb229ac5f10ad1)) (q (w 0x10fc27445698b0e 0x161e270851689d3 0x7b2412c39f0c7d 0xf1432e48278372) (w 0x20ae14083e69053 0x5122a4c5490c11 0x12c427c482d81da 0x714263482f839e)))) (q (q (q (w 0x15f44174831868a 0xe2c26848338c12 0x20de29684cc906b 0x159241cc38709a1) (w 0x13422c0c5810c1e 0xe34269483b871a 0x20fe051866e907b 0x151610b80890a89)) (q (w 0x21061ce83a30c79 0xdd2421c44309e9 0xfe441c48458682 0x21263048842908f) (w 0x19ba425c3bd0d7d 0x213e1de884d877e 0x2062428c3c50cbd 0x214439448198442))) (q (q (w 0x211c42ac84f10a7 0xfe426648478a4e 0xc0c1f24847908e 0x20341a7485787ce) (w 0xd8a42cc26709fa 0xe9c2a2485b8682 0x183e30785ca8a8b 0x74442ec4b507b1)) (q (w 0x12a417f84a490bf 0x218e1bf84d090c3 0x169a432c3a706a1 0x184a433c0cb019a) (w 0xf4420048698bf6 0x120c0b5486b8812 0x21be40082c490db 0x204a3efc7df0b9d))))) (q (q (q (q (w 0x206240fc1bd103e 0x17623a3c2230e8e 0x12c0fc48718c06 0xc6c24648738092) (w 0x21de25983f290eb 0x134243cc3d107fd 0x17ec2f6487b882a 0x7dc0cc813a8bdb)) (q (w 0xdb243ec4c50fa6 0xce414887710efa 0xd5440684fa8ee3 0x173e2fd85ce90ff) (w 0x141a440c7c107ad 0x21a42ed48838882 0x17762f885dc90d3 0xd4a2d6c8710b59))) (q (q (w 0x21c615c83390f3e 0x1afa442c0b10fb5 0x1aca443c6d503fe 0x13da444c6cb03fe) (w 0xa2c202488b8886 0x17462f885d0911b 0x13422f8c39706cd 0x17b42ce488f8812)) (q (w 0x142425f81dc8b3b 0xd3c1a9839700fe 0x12fc44183dc8bdb 0x220e0f181dd01d6) (w 0x7d243bc87706d9 0x11c09b48918472 0x141a0f9c19903e6 0xa44383489388a2)))) (q (q (q (w 0x183c2db48958e46 0xa44133836d07b6 0x6540bb45b7879e 0x1fc432864682ef) (w 0x183e0208400832b 0x125a44bc09906c5 0x76a3bac4f50eea 0xcac16248998986)) (q (w 0x227626181de9137 0x145a44fc341112d 0x14fc0004197832e 0x36403188668a7f) (w 0x135c3ba48a181ae 0x228e02a82c48eeb 0x22963a881a70c59 0x17ec2ac80dd01ad))) (q (q (w 0x8fc11e40dd8b5e 0x15661d384f8847b 0x7d22d7c10b03bd 0x6640fc48a78336) (w 0xb0a0ccc1bd0eb2 0xcac23584950b3a 0xcae1e783f08587 0x77a2cec2a705b9)) (q (w 0xc05b48219042 0x81426348a9800a 0xa441e783f29157 0x188c0d38712915b) (w 0x176e2fd85da8c47 0x5aa2fdc1e51109 0x219210ec225043a 0x59411448af8112))))))) (q (q (q (q (q (q (w 0xf441fe416582ba 0x22c601383628453 0x15262d9854909f9 0x13a22d9c1ff0da1) (w 0x22ce28d851908fa 0x22d6014817f021d 0x22d20f9c0e503e5 0x39409c48b581c6)) (q (w 0x13b621f84ec8273 0xada243c43d090d 0x10f424542b784b6 0x122621e84888917) (w 0xad2158c25b0561 0x96c15942b584b6 0xd2e12e834a8567 0xa0a144c2590511))) (q (q (w 0x964142428384b2 0x4de0728136850b 0x4ea09ec0e50279 0x10f4246413b81ca) (w 0x118e21d8462891b 0x1182232c43b08c9 0x10ec23344618876 0x43e071810e88cf)) (q (w 0x442086c0e30219 0x38c089411181c6 0xa1e12c82868227 0x5da44fc381113d) (w 0x10f443a417781c6 0x113e21a844e90eb 0xa6a070c0e10245 0x37c07a412384a6)))) (q (q (q (w 0x9be128826e81eb 0x3da14dc43708e5 0x1a4c3ee40df81be 0x11ce178876a81ef) (w 0x23b5c0e30f65 0x14ec000453d8a7a 0xee2a7803a8003 0xb820adc56d02b5)) (q (w 0x16a4170453b8b46 0x153e2fa84b885c3 0x153a25cc5f70971 0x16342ae454f8c06) (w 0x154e2c685528abb 0x56a01dc58d0075 0x17f429d415b8bfa 0x157e2fc855e8a77))) (q (q (w 0x16422b1c5f90ac5 0x17e42cb456d8bf2 0x62f280008b1b 0x14f22c8c5bd0b25) (w 0x162c2b0453d8b7a 0xbae17580148ac3 0x5212ec25d0029 0x96c00a425984b2)) (q (w 0x97e12f801484b7 0x52172c2e50029 0x1a6400a42f185e2 0x164e37280148b17) (w 0x522cbc6d90029 0x1bdc00a45a38dba 0x16f637d80148b53 0x522f2c6ef0029))))) (q (q (q (q (w 0x1b0c00a45f58dc2 0x17e637480148bef 0x522fec6ad0029 0x18e400a46038c3e) (w 0x4e00982f4802b 0xbd230fc67905e9 0x3c17a40098012 0xbd6343861e801f)) (q (w 0x162a12fc0e904bd 0x1a0c2c9458b8ce2 0x165e33d85968b27 0x16a22d1c67d0b45) (w 0x1a4c2de45a98d1e 0x179634485e48b7b 0x17da2fac6810be9 0x1a142fc45f78cea))) (q (q (w 0x17f633985fc8bf3 0x52301c61b0c05 0x16ec0fd40158c62 0x11ce17384728b77) (w 0x217a251c4230945 0x3b41ee461b81da 0x3b43da81cc8c3f 0x2084012810e8c73)) (q (w 0x1d6c31c467583be 0x4c37946398aee 0x19e63a28009001e 0x152c2e7885d0399) (w 0x110c27b860b0c0a 0x4b4200468781da 0x1ab645480c68d33 0x85c45780dd0ee1)))) (q (q (q (w 0x3761d383390112 0x118c361c1830a11 0x1b7611e81f68db3 0x10d40b882f70b4d) (w 0x1ad2370c3d907b6 0x77a372c6af0522 0x1b6428246e981fe 0xf6236cc35f0606)) (q (w 0x734256857b0ba2 0x12c422180ed0d0e 0xac0ed46878d0e 0x163e2c7826e8057) (w 0x1d8c1ec84ad09e9 0xcec3f946ef8eb6 0xc9c16246f7867a 0x78c07583da8df7))) (q (q (w 0xd5c1a7807f0966 0x133a3d9c7890eb6 0x138428c47b586fe 0x11ac08e83f08fbb) (w 0x47419547f3879e 0x217e234851490bb 0xa1245bc30508c5 0x4741f948b9805e)) (q (w 0xc1618285089177 0x9c245ec29d06e5 0x3c2de42718756 0x1f7245fc74b0012) (w 0x11ac1f748c18a46 0x110c1eb48c3879e 0x95c37186f5118b 0xe7437748c784a2)))))) (q (q (q (q (q (w 0x136c27c48c98886 0x1e5a108c2111197 0x233e22b88cd8a46 0x10d429d85e3089d) (w 0x113e0b8844e8a77 0x8c137853f0b29 0x14843f8459584a2 0x234e0c581e891a3)) (q (w 0xcaa01bc03707e5 0x1eda0c4c18d0312 0xd401b432b8446 0x23561e783d6806f) (w 0x141246bc2a307f9 0xbc12c48d98882 0x2376010814491b7 0x24009800f0b25))) (q (q (w 0x88c347874691bf 0x100e23a84028e8f 0x144246dc0e311b5 0xc041d844dd89ba) (w 0x115c3cb48e186c6 0x4c12d48e3844e 0x11e409883fe91cb 0x2400785f491cf)) (q (w 0xdda474c7210026 0xdca475c2a5016a 0x23be15288ed8682 0x22ca3f7c7ef0795) (w 0xf5a459c529046a 0xc4c1f948f18fbe 0xc4e08e83cf10ba 0x23ce19783310cf1)))) (q (q (q (w 0xd841b183010509 0x141a47ac0050126 0xf143ab48f789ca 0x3c46d48f98cda) (w 0xc04004828491f7 0x178247ec36106c6 0xedc2d245e18b12 0x14e42b248ff8782)) (q (w 0x1d2c00988be8a73 0xd041bf8360917f 0x240e28f87969203 0x142422083970aa1) (w 0x125a482c4e11206 0x6b40b549078886 0x14543a549098366 0x38c0ed443f887e))) (q (q (w 0x10f421f490b81ce 0x238e4718234887f 0x150a486c4bf03bd 0x15422a1c7b30416) (w 0xf5a2a8c39d0886 0xa94472490f8eb6 0xa8c1bc48e5853a 0xbec14482da9223)) (q (w 0xb7417d83349227 0xb7401382d6922b 0xa2614482d6804f 0x7941b887db10f9) (w 0xae01581dc85bb 0x1fc41b8c19d0915 0xc1448147db8fba 0x21f61c784ec860b))))) (q (q (q (q (w 0x145a48bc34904b9 0xe742a3491988fa 0xc8418882bc9237 0x99422583d68623) (w 0xe601c812284cb 0x48e2e987c9069d 0xfba48ec12103d9 0x1b5a186c30f061a)) (q (w 0xc3e1298251057a 0xff248fc12503e9 0xffa490c4750822 0xad2491c3fd108e) (w 0xe1c26749258636 0xecc17383ae924f 0xece1df8650875f 0x134a494c09903b9))) (q (q (w 0x2740fd492b8a62 0x135c3bb492d822a 0x12cc43f492f88d6 0x1f241aa487f895a) (w 0x13ec1eb84af0ba6 0xfc307435590fe 0x183e22984aa89f7 0x1a9c498c527099d)) (q (w 0x133a499c651078a 0x2c41ba49358a5a 0x93c24f88cc926f 0x127e2c3847d043a) (w 0x1a7a499c9330d49 0xfec09d43b38766 0x161a49cc04b0336 0x1f4c1bb45878a46)))) (q (q (q (w 0xcb424b493b8162 0x24fe02c825c927b 0xdd24a0c42109a1 0xa3c1f749438692) (w 0x18041e5494588da 0xf840874601892a 0x1f7c27e4947805e 0xbc12581e29293)) (q (w 0xa4442f83ee9297 0x1d963b284fc90bf 0x1462087c821021d 0x2c40fb494d8a4e) (w 0x24cc1c386a4929f 0x41c1f243b38766 0x103c266493388aa 0x254e1e883e492a3))) (q (q (w 0xf8a4aac41b0999 0x255e220840907a2 0xdda453c19d114d 0x4d443549598682) (w 0x2576295895492b7 0x248a471c8e3093d 0x13324afc40907a2 0x5ec12749618812)) (q (w 0x23161e788c482f7 0x10844b1c38309a1 0x21ee1c1887a92cb 0xd4a4b3c2670f85) (w 0x2d44ac49699102 0x25ae1338356816b 0xd824b6c3cf07b1 0x1be24b7c35f005a)))))))) (q (q (q (q (q (q (q (w 0xe1c32b8931078a 0x7740e088da92e3 0x22ec34b497383c6 0x1bb420784290dce) (w 0x94412982bd064e 0x25d62ee859f04ae 0x1be24bbc38d099d 0x1bd24bcc3bd0a4e)) (q (w 0xef437c46f58a5a 0x25f63dc81ce92f7 0x195a4bfc47d0a35 0xff232bc6df077e) (w 0x78a14fc481053e 0x11d428a49818202 0x261604481ce9307 0x22ea4c3c1810219))) (q (q (w 0xd8a45dc25704a6 0x9c144498984ea 0x138411285068513 0x1054373445d88ba) (w 0x26362a585d49317 0x24d24c7c37f06e9 0xe2c49a4991870e 0xd8418083629327)) (q (w 0x23864708360932b 0x22ea4cbc527124d 0x266634b88c70fa2 0x266e1b9804906e9) (w 0x109c21689990dd9 0x26761a0899a9333 0x266a4cfc2ab06f1 0xf9a4d0c34106fe)))) (q (q (q (w 0x201640289a38506 0x124a4d2c04706ed 0x4324d3c3d70eba 0xdc428c445f88be) (w 0x10844cc43718a2a 0x26a61c687ac9333 0x7724d5c05702ad 0x225c1b384c50a06)) (q (w 0xd041be8270935b 0xd041c0837484e3 0x26c625e8508935f 0x266a4d9c47b0a35) (w 0x6e40e749b5897a 0x26413a8366839f 0x23de22888f6936f 0x11924cfc0af133d))) (q (q (w 0xd144c449b9830a 0x26f602e82d89377 0x103c4dfc8bb0dcd 0x270e1a3899a9383) (w 0x13424c5c9991315 0x26fc34b4999882e 0x1b6c3fc8904937f 0x231c1c587f10906)) (q (w 0x166c1de875b0df2 0x133c1c3830f0dbe 0x1bac33b86e30866 0x1b5c193848f04a2) (w 0xc3a33bc13f12ee 0x22ec2ef86eb8b42 0x19dc20486e71177 0x25dc36b83270d82))))) (q (q (q (q (w 0x1b5c19388ba8cef 0x174a45dc6c112ee 0x102437188090dd6 0x19dc35588bb0dce) (w 0x1b5c193825704a2 0x138442f467792ee 0x16643ad85d7118e 0xef418786f90b36)) (q (w 0x108c37389270dbe 0xc9c33b8697082e 0x133412b89770dae 0x26fa33bc97904af) (w 0x175c46384230812 0xc3c2cd85990eb6 0x19dc36f86c11072 0x1b7c4b186ab89de))) (q (q (w 0x1b04355898b0cee 0x262c26846ab89de 0x1aac19386d70706 0x19dc36f86c109de) (w 0xd261a487928cef 0x95e12b86770de9 0x19de21385311079 0x1b7a355c2570dda)) (q (w 0x14c4493893112f6 0x1332373c2570dda 0x95c37686eb8a62 0x16841e4830e8deb) (w 0x1b8c2d885df0b8e 0x1bd420d89751382 0x1b5c12b86ed04aa 0x1b9c1c586db0d56)))) (q (q (q (w 0x10a4266430f8d82 0x14c418786970d57 0x12a212bc2570dda 0xad41b9430f865e) (w 0x26541d882ed0953 0x1b0609781548d2f 0x1ec236bc389136d 0x1bc236dc0990702)) (q (w 0xd1c1ba425784ae 0xf9c4c383e28dc7 0x26ea376c4c10dcf 0x91c0fd46f58122) (w 0x217e29384cc8f63 0x21d245dc51f099d 0xe2c26748c78a4e 0xf5c1cb88d8920b))) (q (q (w 0x258e0e4854e91b3 0x13324bac40f1255 0x149426649778a56 0x25ee05889ae92f3) (w 0xdd24c3c23903f5 0x4b40fc47d38fa6 0x26be04c81de9317 0x25da0bdc17b0f2d)) (q (w 0x25c432b49b7881e 0x25061c689408caf 0x77a32bc6570de1 0x4324b8c101011e) (w 0xabc48b49bb82fe 0x76a48bc37906ea 0x1e6a4dfc101037e 0x6ac0ab479b8352)))))) (q (q (q (q (q (w 0x8c42d349c18252 0xbc08649c5845e 0xfcc0c780e0938f 0xf4434c40e187de) (w 0xd14049807c831f 0x24e1a3837280fb 0x1f8626b82170fc1 0x19320c7c40d031d)) (q (w 0x16da348c691078a 0x2542d745b78672 0x272e06089349393 0x247a4e6c3270fdd) (w 0xefc33f491f846e 0xfca326c64d124e 0x149c326467f8522 0x273e1c588968c9b))) (q (q (w 0x1ba2326c64d0d21 0x99c1ed409b8136 0x1ba61c487728d23 0x77a3b9c13110f1) (w 0x41c4114879898a 0xd041be898893a3 0x235e1e888d69313 0xa0a4bcc42912f1)) (q (w 0xe3449849d38606 0x1936326868a93ab 0xaca345c21b137d 0xc3a4ebc3ff0636) (w 0x103c41a430f88f6 0x276e23a892293b3 0x134a4eec7c10b8d 0x11f410e49df8716)))) (q (q (q (w 0x1496292895088fb 0xd224edc40f13b5 0xbc14143498156 0x1e4e1c2879293c3) (w 0x7da4f1c09711c1 0xc244dc49e58472 0x263e1a0898e9373 0x1bd222ec52308b9)) (q (w 0xe141a446f58712 0x270620989c08693 0x11ca41dc4151075 0x138418244738752) (w 0x1dae291876a860b 0x252a477c37d11dd 0x14a4471494b805a 0x127e291849e91c7))) (q (q (w 0x23d24b8c1c112e1 0x147c18248f5868a 0x20261e78808860b 0xd4a47dc01311f5) (w 0xdc2bf496392c6 0x7340c5820100de 0x201c0f6814303a2 0x6e42c4856b0a96)) (q (w 0x7320c5c64d023a 0x152c0c5814302de 0x5be08e81b90ad6 0x6240c885390285) (w 0x14f20c4c85d023a 0x7b4011803700de 0x1d6c3b081d107b6 0x6e42b385650aee))))) (q (q (q (q (w 0x3b41e781e504ae 0x742011c64d023a 0x6e42a5816f0032 0x12e2037c1e504ae) (w 0x14f413784d9067a 0xaec17b8491089e 0xf6c1ec86e1003a 0x50c019806f0baa)) (q (w 0x16442f18023028a 0x79412b857102b6 0xf3c08e83f30626 0x10dc07681b90312) (w 0x12e200ec64d10ba 0x12e2011c4df067e 0x15b426d826f0dee 0x193417b85a50a76))) (q (q (w 0x14cc19d858e82b7 0x56c26f80230972 0xbdc2488171003a 0x17541ed83d90576) (w 0xc4c0f2825700de 0xcc0a1885d086e 0xf3c08e83f3028a 0x21bc1a740238c9a)) (q (w 0x25da019c33904ce 0x16b4456406f8852 0x56e181850c828b 0xf6a0b7c30113c1) (w 0x21920b8c1d1131a 0x12c425b84f9101a 0xbc1f082848313 0x26444b89950317)))) (q (q (q (w 0x19d402b825c8323 0x80607184c5004a 0xf3c137c29107dd 0xbde39788de8577) (w 0x552189c4e1098d 0x16f219fc0570256 0xdb2227c0af0156 0x155404644918522)) (q (w 0x26ba046c64d0a66 0x1a5a087c099021e 0x22a40a888190252 0x31c470824905e6) (w 0x16c001800712de 0x3fc0f18223037a 0x26c26286e90132 0xc418380688973))) (q (q (w 0xf1c330430786ba 0x16842ef88ad0e6e 0x196a26fc291057a 0x14e63868533878a) (w 0x1cfc29dc3c50cc5 0xc7c429853909be 0x66c28b842f094e 0x206226fc1150252)) (q (w 0x9f423384df0e8a 0xc1c1b282610502 0x924125815102b2 0x12fc02d80070486) (w 0x3fc0f182230442 0x26c26286e90132 0x54204dc38b0702 0x10f440c879b0336))))))) (q (q (q (q (q (q (w 0x26e04d84b884fb 0x964183c3b106c9 0xd92233c2e505e2 0xefc39444b9850a) (w 0x110c1d1876489bf 0x191c39986fd064e 0x1c9a29cc74d0ea6 0x215229ec66d077e)) (q (w 0x90c12585558a2e 0x1314233805704fa 0x4040ef84bf01ce 0xe0404d809912e2) (w 0x129a2b2c21b0446 0xba4177843b0666 0x4bc093842f1032 0x924125815102b2))) (q (q (w 0x704233805704fa 0x2640ef80e7098a 0x88c1c583890136 0xe2c3a2427d8436) (w 0xcce1e2875485df 0xc6c15844a78cd6 0x15540cf804d07ee 0x12f412e81271356)) (q (w 0x11fc158804c87ef 0x146c42a404d833e 0x136093842f009a 0x26ac02689c10a71) (w 0xd341fb8467024e 0x82c1c583810712 0xbbc3cd88190446 0x9f4071821b0136)))) (q (q (q (w 0x2f412582430aca 0xe4425c404d8132 0xd1403e80d305ce 0xe2404d8099009a) (w 0x1362b280bd0436 0x38c04c820108cd 0x34e142830680fb 0x55a026c0c50099)) (q (w 0x1bca062c1a9018a 0x7740e0838b024e 0x120c28e419f8132 0x59c42a823510aa) (w 0x26c0cf80c5085e 0x26041c583810712 0x3e40ee84bf1216 0x31604c804d03c6))) (q (q (w 0x242c062874502d5 0x78c07c81dd037e 0x3161c58099009a 0xbcc21d850701a5) (w 0x8d442a40d385d2 0x26c0694167849e 0x77426284bf1302 0x14bc1d840d38132)) (q (w 0xbcc142836501a6 0x26041c4809b05d2 0x26402681dd098a 0x14a442a40d3818a) (w 0x34c0b380c50702 0x78c07c80c5036a 0xe0404c804d1216 0x3160938150809b))))) (q (q (q (q (w 0x8dc09280bd03f5 0x49e125890481a7 0x59e33583bf0e49 0x17c4d480c7015e) (w 0x26541b1828504b2 0x77448584c50382 0x25b20cfc0991302 0x1d3439d84431292)) (q (w 0xcca0d4c42b0832 0x6a40c884bd0a32 0x1ccc3a986470746 0x90c12581270cd6) (w 0x67c07582230416 0x646080809b009a 0x26c0ab89ab00f9 0x23d203ec1010446))) (q (q (w 0x4040ab807d00be 0x245203ec04d0492 0x23842a682ed056e 0x23d4055819b0252) (w 0x1d14379816b068a 0x31c125804709a6 0x644124807d0292 0x88404c80e30202)) (q (w 0x1340cf821b0446 0x3140b5407d8136 0x119c17980570f36 0x39c26281c111c2) (w 0x88c10d807d03be 0x26c04c819f0442 0xefc330404d809a 0x101421e886c80fb)))) (q (q (q (w 0x2400986028137 0x1fc2062c627001e 0x29404641298a3e 0x9a437b4149813e) (w 0x13cc223835106ae 0x1d6c30d41918c9a 0x7a401a80a6833f 0x12c1bc40a783d6)) (q (w 0x1041bc4047808e 0x1934433403d807a 0x80632688a08353 0x1bda000c64d0001) (w 0x193429f42498c9a 0xac6326853684fb 0x15ba174c64d0ae5 0x19342d342ef8c9a))) (q (q (w 0xc1e326859485e7 0x12aa199c64d1389 0x108c268431f863e 0xe2c1c08724868b) (w 0xe461c3870e86cb 0x235a1fbc38b0e25 0xd941c8443b8816 0x10b444a87388723)) (q (w 0x7e221ec429082e 0x10341ff44678ece 0x1a7a23fc3d1025a 0x125225cc71b01da) (w 0xf3c4b34495864e 0x14e613e82e08a6f 0xa36190828d0579 0x12d40e983d510fd)))))) (q (q (q (q (q (w 0x56e180815a8643 0x161a0e8c0ed03a1 0x39440a43d588fa 0x14fe262894e88fb) (w 0x15361dd83b50b49 0x15dc1d38089105d 0x8f428e45558ec6 0x159e0c280688acb)) (q (w 0xd9a2b6c2630a71 0x104159456f8712 0x15ce20383fe8ae3 0x201a0a3c581028d) (w 0x135c3b4457f823a 0x26841a084a88b03 0x163e22482f28953 0x16463a583c50ccd))) (q (q (w 0x7ea2cac28b1185 0xa4415e45a78162 0xf944e383e28b5b 0x178e20a88348bbf) (w 0x82c3a384d70ab1 0x2ac04880c68ab3 0xb4039825a8c4f 0xe6c1d285a480e7)) (q (w 0x2022046c2b1011a 0x29443b464d84ce 0x12c05a42998532 0x269205ac13b0272) (w 0x11bc17941398096 0x2d61bf80b48ccf 0x3b44b687d10039 0x110c3438215041e)))) (q (q (q (w 0x1a5e07581588ceb 0x1c8221fc3bd087d 0x164221fc43f124e 0x171a21fc43f0a4e) (w 0x9842f84591901a 0x1b8607681cc8be3 0xb141ed804f0d2d 0x3bc13683da8d2f)) (q (w 0xbbc08d82b081df 0x19fe08a867e85df 0xb2616782c907d5 0xac2167c4ad07e1) (w 0x48414c46e9814a 0x29c00085568533 0x29e13387b28003 0x1d122abc2670f15))) (q (q (w 0x2dc063443f887e 0x1bde2498740816f 0x46614b811905e5 0x5aa14bc1350801) (w 0x7e4119823701ca 0x14e237ec43f03ee 0xe6e043839b074a 0x100a1d2c01911b9)) (q (w 0x98c17044038822 0x2243174539869e 0x1c861df866c8e27 0xa61f480291375) (w 0x1b2c397c2391181 0x39c07281f48e8b 0xf4423a85728e8f 0x1d2e11c85188ae7))))) (q (q (q (q (w 0xe6a3b2c11d07e9 0xefc329439b8102 0xf4420383e28ed3 0x8d621f82348f17) (w 0x1daa0b5c43f02d5 0x10fc3fe476b887e 0x16ee21f85ba8fa3 0x1fda251c43f0945)) (q (w 0x10fc40c47f7887e 0x5de21f81768ffb 0x87211ec43f0479 0x10fc3fc421d887e) (w 0x1b7621f86dc8ff3 0x3a004c43f0011 0x10fc009400f887e 0x202621f88fc8027))) (q (q (w 0x238a406c43f1165 0x10fc24f4815887e 0x206621f8908893f 0x1e6a417c43f11c9) (w 0x10fc47d479b887e 0x159621f856490a7 0xf5223ec43f08f9 0x69424b43d5887e)) (q (w 0x17da0d2c4930536 0x88c0f1429b9122 0x219e3c485c6887f 0x1462436c77d0921) (w 0x38c0ef486f8496 0x39414d487781ce 0x440738007001a 0x1dac0df879a8537)))) (q (q (q (w 0x88c48581e303ba 0x21fe07e81588ed7 0x12fc0df87a90a39 0x38601b80e08f53) (w 0x73627c84b10399 0xf6a149c29306d9 0x294149436d879e 0xf7622183dc8527)) (q (w 0x6ae0d581b102d5 0x5aa0d8c1c51315 0x8240b548958466 0xe6c13e85389143) (w 0x22521cdc0870102 0x9a42b64539846e 0x11c623885108adb 0x2256097840d02a9))) (q (q (w 0x63e0c7887508fd 0x18da454c5630b49 0x1ffc33948b38112 0x275c20047ff81c6) (w 0xfac4dc80309187 0x23761df866a91af 0x1ff246fc4430d71 0x6f40ee88e3923e)) (q (w 0x1aca47dc07f11cb 0x108c35c86e50fda 0x1aac4d4879d082e 0x18d41cf8931099a) (w 0x23ec35d86bf0a4e 0x1aae03f87ff077a 0x26a41d387710b2d 0x1e7600a85f90b52))))))))) (q (q (q (q (q (q (q (q (w 0x49426b88910ea9 0x6f410587fd09f2 0x1f2430487b70d1a 0xcac3a983a710ca) (w 0x2b404a86f28657 0xce4323832b00e2 0x1ff429c87c48657 0x3e437e47ed8442)) (q (w 0xcac3f6c7ed1026 0x238a195c1bd0d1a 0x105c3ce47ff837a 0x207c05d893509a2) (w 0x239403880ad0ffe 0x133a3cec09d0656 0x1d1c48582450176 0x916195879d10ee))) (q (q (w 0x9140fc80e50fd9 0x21c2122c6ab037a 0x203a0a2c6b3028a 0xfcc195c4ad079a) (w 0x1e761cf87708e8f 0x1abc3ce892d0289 0x105c211842d0d6a 0x1afc11c8527099a)) (q (w 0x91435d8635077a 0x105c26641458d56 0x18d623c83fe848b 0x1aae2e383270f19) (w 0x171a3c6c39f0c8d 0xe6a3cec33910da 0x208c0b5439b8526 0xc0618082828fdb)))) (q (q (q (w 0x1fe44df88990fd9 0x1fb60aa81590326 0x13e2407c09f0ad9 0x205c42145918b22) (w 0xf4c36787e5102f 0xef44bc86d48fcb 0x1f242e886090fca 0x20441ce85c70b62)) (q (w 0x51419c86d30d8a 0x180a3f2c3d311ba 0xca421e815900ae 0x5c00d80330582) (w 0x15840b580f502f2 0xf6c17982e1030e 0x136c221844d0896 0x164442c84ad09b2))) (q (q (w 0x77c10581bf0382 0x4fc1b4887703c6 0x174446e814504ae 0xa3419c85c70b62) (w 0x99c1ce85430b36 0x56402b85bc802f 0x5e621489790356 0x1ce402b84170d81)) (q (w 0x17cc1e781790bca 0x242c0ed81b7037e 0x16ac2c888430416 0x5e62e387c90c12) (w 0x1ce20c3c9790c59 0x5540c385e5025e 0xa4421e84d10186 0x6c01982c10652))))) (q (q (q (q (w 0x110c226856101ea 0xf5c13283db05c2 0x2540bc84ad09b2 0x4fc1b48017011e) (w 0x174446e814504ae 0xa3419c85c70b62 0x99c1ce85430b36 0x6e21486ea802f)) (q (w 0x1ce407ac41710bd 0xf6c1e7801b0ea2 0x174400b80eb0a8e 0x99c1ce85c70b62) (w 0x1dda00bc8dd0672 0x105c49184690c42 0x17fc2f983cf0e06 0x9f20bcc20b09fa))) (q (q (w 0x61e1dd82e10532 0x61c0d5c0f50e05 0x9ac0bc84d9030f 0x21941a780870102) (w 0x18143af85d70f2a 0x82c0db84fd0bfe 0xce40f1889d03be 0x25e42bc8707073e)) (q (w 0x304498417987a6 0x173c4b681aa8533 0x6ae1cf88430c0a 0x21c040826b030d) (w 0x174c3e48865069e 0x6ac25684d907b2 0x3ac46485b90bb2 0x1c1c2bc829902f2)))) (q (q (q (w 0x1c3431d8979073e 0x95c19c83bd002e 0x1f941e988dd028a 0x16c02b85a8802f) (w 0x124401081488103 0x1d6c3af835307b6 0xaf42cd85990f12 0x8619c83cf0522)) (q (w 0x1d5c4bc86ab0e9d 0x1c2c324839f077a 0x5e46e8339002e 0xc0c266853108c9) (w 0x22741f383e50306 0x21e08084231302 0x1b3408a82910e8d 0x15c2eb889502aa))) (q (q (w 0x25443285f70b56 0x25c41d3808700fe 0x1b2c31b84230202 0x21920a4c3390d8a) (w 0xeec3c4875f0736 0xf2c2e085bf076a 0x1cc419383a70672 0x19041de873712f2)) (q (w 0x61e04381798e02 0x17044bc880b0e61 0x21941de87890e6e 0xce43808641074e) (w 0x55433f873e8357 0xa662de8057112a 0x1c32181c42310bd 0x175c19583030532)))))) (q (q (q (q (q (w 0xef41ce83510b56 0x23c04a81ab0846 0x95c19c818700fe 0x51446e80170292) (w 0x61c0808178830f 0x23740a282570292 0xf342514149802e 0x16ac2eb84cd07e6)) (q (w 0x1cf4148839f06a2 0x1fc04a85a9112a 0x55408a8649010e 0x108c08089710102) (w 0x5c0a4870b0e6a 0x23744d488dd0672 0x2064e5843e802f 0x124415e83b5101d))) (q (q (w 0xce414982910776 0x52620b8836810f 0x5e644187c10bd9 0x171c18880190119) (w 0x174c2d087c90582 0x16dc1ed809f014a 0xce41e782910a6e 0x14b40bc401984ce)) (q (w 0x237419c82670446 0x118c481408d802e 0x48c1ed40a5860a 0x61e1df865a8247) (w 0xef439f408d811a 0x61c19c85370292 0x198a0a4c06f014a 0x7640a441ab877e)))) (q (q (q (w 0x3e4075808d00fe 0x1f446e80170102 0x4043e787ec8103 0x15c12f8804811b) (w 0x4044b8808d00b6 0x23741a680810846 0x5e46e89a9002e 0xf9c1f2802d13a5)) (q (w 0x11bc08f83f08103 0x526223858e811b 0x1ae435a8327010d 0x76635d8429082e) (w 0x276c23484950d71 0x68c0c9813d1246 0x1ae214cc15502b2 0x6448d86b513b6))) (q (q (w 0x22b435a40198d76 0x55414c8115025e 0x13c30e8032825f 0x64075812e8067) (w 0x175c1de86bf0d76 0x16c42cf81d90bde 0xce42e385ab0ebe 0xcc0a282570d52)) (q (w 0xf5a00cc017073a 0x641e6897911be 0x171c35f85b10ba2 0x1aec19c839d077a) (w 0x5c3cf86b30d5e 0x1afa00cc0170d7a 0x6421183bd10be 0xd3a00cc0170d76))))) (q (q (q (q (w 0x12b442440339102 0x110c1a780330f92 0x5c4d486ba825f 0xe7c43340198032) (w 0xc9c40e80210b36 0x91435c86b50dca 0xef435f851f12f2 0x95c19c86af0f3e)) (q (w 0x1aec00c81450d52 0x134a010c0170d66 0x84216838d0a5a 0x8600b80190d76) (w 0x8421187cb1095 0x5e00b80190d76 0xa4a00cc8d9069d 0x8619c85c70efa))) (q (q (w 0x1fda0a2c32d0c55 0x108c26641d98506 0x114c13983ea8527 0xce13380328533) (w 0x258a160c38d0f0d 0x12442db85b90f12 0xc0e1e782670672 0x153c1a981c907b5)) (q (w 0xada0e4c7890eb6 0xc4616d82df062e 0x96a195c59b1039 0x64c09e439b90e6) (w 0x1d7c2cf80868327 0x4ba043c5ab0b62 0xf14334412f84ce 0x213a21ec751079b)))) (q (q (q (w 0x255a21fc8dd0a4e 0xf5a231c49304c2 0x99c181879d09e2 0x12442dc875b079e) (w 0xcc425543d78672 0x128e05481f8892b 0xed407082651151 0x3cc15844db8776)) (q (w 0x994091809f0a9a 0x8413383cf07ae 0xe742e385b10ba2 0xe7409740218672) (w 0x10a420b87388247 0x1a5c220831e8563 0x22410b832106aa 0xef40d585250c96))) (q (q (w 0x16d42a58267036a 0x18242d885d10b3e 0xac41ce85c70f92 0x19a2158c3390246) (w 0x10fc00b82b1077e 0xac619c812311ba 0xf5a18fc5630a99 0xf3c010829109b6)) (q (w 0x16ac2eb8017027e 0xce42e385b10ba2 0x8632b82b1073a 0x18ea158c2170a91) (w 0xb040c343218112 0x237421f802107af 0x1a6416681568043 0xf1c32d42cd825a))))))) (q (q (q (q (q (q (w 0x13c6044864089b7 0x10fc149802100f9 0x74a010c72111ba 0xd4c3dc87c3096a) (w 0x10fe43a895e86a7 0x86010852d11b9 0x13543c4875b0031 0xce424883030b72)) (q (w 0x62181c3cf04ce 0x1e243ad81c909aa 0x726044864a8033 0x176415d84690251) (w 0xce41e782670032 0xf3c13380188253 0x384191831e8033 0x642cd85d9057a))) (q (q (w 0xce41e7830304ce 0xa440108017027e 0x643a287368033 0x1b34397873e8033) (w 0xef426684230032 0xf5c01082450cae 0x4a441f40198042 0xef4149807d0606)) (q (w 0x6ac00c80170042 0x841eb8021048a 0x3862eb80228033 0xaee32189610c81) (w 0x1b3436284151079 0xc7e02a889a8607 0x18ea191c3291145 0x3821ebc935071a)))) (q (q (q (w 0xf642ea85cb0ad6 0x3860dc83cf01da 0xf6628c845d0469 0x11041cb89dd0c3d) (w 0x124613387970ef2 0x87411a84830a2d 0x89432186310a3f 0x124415d453789c2)) (q (w 0x1f7215dc5370c66 0x150e3188537846a 0x150a2a3c64108ba 0x4a42a34543844a) (w 0xf5c19c81c90576 0xc0a094c0190112 0x110430d81ff0e96 0x147a0e4c4e10f2e))) (q (q (w 0x102438081c9044a 0xe3433d84cd0e06 0xdc20e4c4e1126a 0xeb417685150932) (w 0x13843cb83050ef2 0xc0e11285368577 0x17440e483ed0576 0x17342da85b10a96)) (q (w 0xe3434d867b0e1a 0xce41a68935099a 0x15431641c987ae 0x1d143b68660860b) (w 0x71c19c84911112 0x16241d984e10e96 0xd4428c85b50456 0x1de415d83970812))))) (q (q (q (q (w 0xf5e2708339069a 0xd4e13380ed06a5 0x138439586830a3d 0x1a1429b4491844a) (w 0x89426684910812 0x1a84338851e8923 0x82c112849106a6 0x1384266833907ae)) (q (w 0xaee15d84cc87af 0x10cc3418235093d 0x173419380868923 0x2574181829b0d12) (w 0xce41a985430922 0xaec112820b099a 0x21e1a682b907da 0x89404386710a6d))) (q (q (w 0x213c1eb83ed0576 0x6409481c9069a 0x1c3200cc3bd0cae 0x21e49a838d077a) (w 0x5e2094c2231095 0xf7c3d2417984ce 0x5e439b81e303ba 0x133419c83bd0d7e)) (q (w 0x6404389cb0252 0x3040f18768810f 0x102429280a50302 0x1f2c49a87970576) (w 0x88c3b440a5869a 0x14b400c8087014a 0x21e25a87c28033 0x7ea094c2510ad9)))) (q (q (q (w 0x88c05241798336 0x99c4b440a58d6e 0xa4c13783d68393 0x16ac2eb81c90e5a) (w 0x1c1432280890b9a 0x10d419c8935071a 0x642968439086e 0x14b41de8749014a)) (q (w 0x5f408640198032 0x72622e8536814b 0x1d5200cc01911b9 0x42c1f34251877a) (w 0xcbc255426f84f2 0x138c40c827310a6 0x55a15dc3e507c6 0xaea181c7cf0f36))) (q (q (w 0x114444988f70976 0xcbe24185868577 0xd4e33d805f0f9d 0x8a1ebc48307fd) (w 0x1d6c29a85dd01de 0x3b41e785830b0a 0x19410043df8372 0x8d4197406581b2)) (q (w 0xaea100c21d044a 0x11e410e42bb883a 0x23dc40c432f894a 0x5ac23e83d68873) (w 0x1176139880287af 0x11e623a8477117d 0x12ec27288e702d5 0x1246203895288fb)))))) (q (q (q (q (q (w 0xd2a24cc46d0ccd 0x159a03dc07b0726 0x6f44e443098612 0xa6620e82988727) (w 0x922252c3810c4d 0xdfc254424984aa 0x760ff801c84ab 0x19d20c4c3a70311)) (q (w 0x106416644a983fe 0x52621a8148859b 0x12621efc1ff07bd 0x3b40114499886e) (w 0x46612981188047 0x1552129c1ff0afd 0x39c3d444ab842e 0x8e0ff8022896b))) (q (q (w 0x8a0c8c4350321 0x248a272c5d70a6a 0x14661e884090902 0x7d426181c307ad) (w 0x63a1ebc12d047a 0x15dc0cf418f833a 0x1384361876e833f 0x1496098816a8a3f)) (q (w 0x150e1d483ab0cf1 0x151e12f825b0d31 0x9620c7c18f08fd 0x9ec17a800f0026) (w 0x1240fd447f8502 0x6c605481b08a93 0xc1a2a6c1b90dc1 0x8a0ddc1d50376)))) (q (q (q (w 0x14d42ee81d1010a 0x6e42c185850aee 0x90c1ea402383fe 0xc1e1df864e810b) (w 0x7d21eac3bf0ca9 0x115c481454f898a 0xeca22bc085046a 0x26344b6455583fe)) (q (w 0x152c1d281d08ac3 0x3844b685d50ad6 0x38608e81b901da 0x76a1d2c2610c3d) (w 0x158e07180e70446 0x194a17ac2f504b9 0xe241af4567878a 0x229449e862c8adb))) (q (q (w 0x9d42b6457f8ea2 0x161609a81f48adb 0x18e22c3c90b0ce5 0x6ee07686e10376) (w 0x14da2b7c2750add 0x109416f451f8a3e 0x14de13a838900be 0x1bda04fc09f0dd1)) (q (w 0x1f9a21ac435086e 0x25c3764437884a 0x158e2b186728b1f 0x22e222bc457093d) (w 0x7742628897132a 0x127e04c838b03c6 0xd9c2628947135d 0x127c11385030ef6))))) (q (q (q (q (w 0x140e41a838b0132 0x122a2c8c99311b9 0x99c2a8448b8636 0x166605887928aa3) (w 0x10d63a083270869 0x16863a489970e3d 0x99c0b884b70f85 0x16843a144b781da)) (q (w 0x16a61c388ba8b43 0x8a22dbc3c50cc9 0x9c12c422988ee 0x16862db85a08b73) (w 0x20622dbc7e906a1 0xbba2e3c24f0412 0x163c1af42ef822e 0xbe4033458f86ce))) (q (q (w 0x2244be88ae80cf 0x39c07484c685f3 0x174e13388d48b97 0xf4420280e50a49) (w 0xdcc26084048a4b 0x120415483fc8bbb 0x17ce26289948bdb 0x249a301c4c506e5)) (q (w 0x85c343461b848e 0x187e20483e68c3b 0x1dd2310c3bf0cb9 0x67423346278746) (w 0x16ee0ae81310b76 0x24aa319c531124d 0x13640a446398852 0x19161d1821109f2)))) (q (q (q (w 0x8e44f284bf1299 0x199607d81508ca7 0x55419f805b0a8d 0x1f320d8c1b1025a) (w 0x1a2c217433f8852 0x5440aa81b50f36 0x3940748400885f 0xb5c09c85b88a8f)) (q (w 0x4e61518349070a 0x1a022dcc41b0dcd 0x22142fb46678032 0x19d600680070022) (w 0x58c072843f10d5 0x12462288490887f 0x3a4072800d1185 0xc3414782bc8cff))) (q (q (w 0xa164ca8284857b 0xc3627085211125 0x6e4041808b0001 0x48414a83f48003) (w 0x38c20e87e68107 0x250433d408b81d2 0x15a41ef82910d06 0x47419c81b903da)) (q (w 0xae421683528243 0x162c2aa812086a7 0x48600680070022 0xd4c2cb80dd0029) (w 0x28c00c868f0242 0x37600680070022 0x48649883c50d25 0x4406e85f5070e)))))))) (q (q (q (q (q (q (q (w 0x376327800d000e 0x3742d1838b0241 0x193c00680070022 0x3400880070de6) (w 0x1a4c1e3865881bb 0x17dc2fd86810536 0x4400680070243 0x1a041e3864e87bf)) (q (w 0x4406e8120878f 0x13b206ec00d000e 0x20420d846505ce 0xcdc34183e90b96) (w 0xd5c1a8896b04c2 0x143c2ac86050f2a 0x58c07480e302be 0x1fc34783a702d2))) (q (q (w 0x193a090c67d0572 0x249c34087710146 0x4842de829b0a4e 0x161c00680070022) (w 0x26bc33e8631074e 0x1a340ef807f0d1e 0x37433980e70ac6 0x1fcc2c9412181c6)) (q (w 0xef42fa867512ca 0x1a4c2ac85ff0bae 0x19dc498858b0d12 0x48433d838d06a6) (w 0x19f434686310b0e 0x4406e8673135e 0x38c006800701ce 0x38c42b40dd82c6)))) (q (q (q (w 0x3742fc412181d2 0x21ac28c82b282bf 0x57c072800d087e 0x542aa861c8537) (w 0x38c07389af0bfa 0x4400680070b16 0xe1c4478684802b 0x266400a40e781ba)) (q (w 0x164c1c580dd0d0a 0x4400383df0d1e 0x1c00886f3001a 0xe041b94015801a) (w 0x17d407386f286a7 0x5400680070022 0x440af4015860e 0x13720afc00d000e))) (q (q (w 0x264c346422f845e 0x26442fa4015802a 0xc1e0068011000e 0x2074234888d0d09) (w 0x135c2cd8777125e 0x1a3c1ce85510886 0x3a407283bd060e 0x1c0088593064e)) (q (w 0xc1e00a867d001a 0x13c0a081510ce1 0x17ac24b82c50346 0x154448d84430b36) (w 0x99c19380e501c6 0x199a027c0150cfa 0x1a4c027868f0b52 0x1c0088593060e))))) (q (q (q (q (w 0x1bcc00a867d001a 0x5600680070022 0x1bca027c2310291 0x50600680070022) (w 0x123c0a080e70535 0xae400680070022 0x231c2694015802a 0x1a1420a840107fe)) (q (w 0x58c07480e501ba 0xfc401c83ee81bb 0x15d4272857a8073 0xe3406e40e78372) (w 0x123c00a867b0282 0x3761cc84f8802b 0x96c1bd83c50fad 0x12320a0c36904ba))) (q (q (w 0x52620083fd0336 0x1eb20b1c37f06c5 0x149c3da41a38706 0xdec05e83728463) (w 0x97600a825d04b6 0xa6e19681a7092d 0x97447483bf0cb1 0x5417882e505d6)) (q (w 0xc9c2a8832a85e3 0x860108244860f 0x16f2122c4171069 0x20042d6432b877a) (w 0xca1c1c339069e 0xd8a019c4af095a 0xcc27a4399812e 0x23c04a85f48067)))) (q (q (q (w 0x2a405685f4874f 0xfd633b857e87bf 0x62e4ca818b06c5 0x1d8c0e6441783c6) (w 0x85c17c41cd8aee 0x641ce875685f3 0x12fc27f81dc887f 0x1d6c2ab834e89bb)) (q (w 0x10b441a44e58f12 0x13fc111849e89ff 0x10c18e41018202 0xea40078489018e) (w 0x20ec16882c705aa 0x140c28589730be6 0x57411381811042 0x20d44d6894707c2))) (q (q (w 0x40448284dd0a56 0x1d741fa40438716 0x1d4439b844307ba 0x105c213826107c2) (w 0x24a426284d1139e 0x10c3ab838b01d6 0x273a021c1270d4e 0x10a080c38b050a)) (q (w 0x1afc38c87a7009a 0x49e15482288087 0x209a021c0430ea9 0x14c44aa4227823a) (w 0xa1622983e28453 0x46436a893b0e51 0xfc41458115023a 0x1364223849907de)))))) (q (q (q (q (q (w 0x13e427e8211095a 0x7542ec854b0c16 0x5b41d18217039a 0x1fc04b810d0c96) (w 0x71c07586f90e92 0x62c43141158d4e 0xe2c42a83411312 0x24142988751022a)) (q (w 0x1d5c1c5888f0e7e 0x2d442a41159326 0x3dc482824703f6 0x4540ae8555110e) (w 0x1a9c088810d111e 0x215205ac1c70716 0x25c01783630682 0x2d63aa838b016a))) (q (q (w 0x52c3d880b109bd 0x192a07bc905106a 0x44603f81d3042e 0x2e40c5834109bd) (w 0x20d4337838b085a 0x45643188548173 0x110c2b041198eaa 0x90412787850222)) (q (w 0x44c0ae816102fa 0x464211814d0e6e 0x6e405c80c7012e 0x71c07580f70daa) (w 0x19bc1c589990e7e 0x2e63a88755016a 0x2e4214853113bd 0x45205cc0b50eaa)))) (q (q (q (w 0x1d5405a80b9029e 0x2e6258888a816b 0x10a07bc34102c5 0x5aa021c719016a) (w 0x5c205ac6fd0386 0x112427e4111879e 0x3b408841138432 0x4561e8861e8223)) (q (w 0x152c30380b903a5 0x110c4b685d50ba2 0x46613b83988173 0xec20a5c4590929) (w 0x220a6c2e305da 0x243a0a7c82f053a 0x124c3bb85eb095a 0x163447f41638886))) (q (q (w 0x5c61c3899882db 0xdbc2dd887508cd 0x62e2af88fe82fb 0x1aea0e6c5670d7d) (w 0x1da435841d5932e 0x106c26541d583aa 0x7540e642118a62 0x7562988950839b)) (q (w 0xe210cc3270925 0x5b62eb803982da 0x183a120c4b311e1 0x87421c42778662) (w 0x1c41ba42c7835a 0x245c03b84c685a3 0xd041688361071e 0x114c3c5407787a2))))) (q (q (q (q (w 0x1403b42d188fe 0x24c4e182b480ef 0xb561a08352856b 0xec218ec5291305) (w 0xdfc476435385fa 0xde01b891c86df 0xe3e285849b0a11 0xf62163c52f058d)) (q (w 0xdea1ccc4e10a46 0x10021d8c4c503e2 0xa8c1e8840b0336 0xb621ecc487091a) (w 0x17449f43e180b2 0xfc623d88d087df 0xdda093c407024d 0x2cc0fc43f5855e))) (q (q (w 0x25c45840b3838a 0x106e3d08492882f 0x26844c7807104b5 0x1cc1ca436f86de) (w 0xdbc480407386be 0xdbe1a0837f12de 0xd82216c5210a3d 0xa4185443986ca)) (q (w 0x116615382968053 0x41c1f281831025 0x1dcc0ce81fc88cf 0x80c3db44898262) (w 0x80c03c87588407 0x1c43ac407580ea 0x131c10282070f6e 0x1d60de83d100ea)))) (q (q (q (w 0xf44098846702d5 0x7e203cc0750022 0x80e03c81bd00e2 0x41c1f2818303c1) (w 0x60c453816a8307 0x1d403c83ff0406 0x1d60de83d10022 0x42c13780810b5d)) (q (w 0x52409a82ea80f3 0xf4403c839b0802 0x22aa0a4c075037a 0xbb40f0816b0696) (w 0xf94159808108aa 0x80e001810b04de 0x11f41c7830107c5 0x122424687f908a2))) (q (q (w 0x10041ff8049055a 0x27440de8459026a 0x1244344420587a2 0xf8a156c0e3002a) (w 0x524102845104b2 0x6f41e882ad00f2 0xcac2fa414980ea 0x1d41cd8401026a)) (q (w 0x1e61e881bd00f2 0x1e603c83c70d25 0x784232821f02d5 0xf94040827f0306) (w 0x42c137820307ce 0x1dcc072813504b6 0x6f41e883ff07fa 0x1fe4450420380ea))))))) (q (q (q (q (q (q (w 0x1384241823d00f6 0xf444e881490626 0xa0a03dc203037a 0xf9408588db08b2) (w 0xd2c17384650fee 0x6f41e884e9098e 0x80c23a807b00ea 0x20422c825880f7)) (q (w 0x41c0c183e7005a 0x52603a81bd07a2 0x1ee0a4807b00f1 0x12412d826f0565) (w 0x4c424284890802 0x1d40de83d100f6 0x11d403c407b8406 0x80c03d80150d12))) (q (q (w 0x1a24045867e80f3 0xa14007407b802a 0x81c263834308fe 0xfec159804903fa) (w 0x239c499816b037a 0x11dc03c807b07a2 0xf9c41582588407 0x126c26686f2840b)) (q (w 0x100409a82050216 0x1ec1e880750406 0x81446d83e300f2 0xf441018401026a) (w 0x80e03c807b00ea 0x4d412d810b0409 0x1d41e883ff07fa 0x1792103c07900f6)))) (q (q (q (w 0x814085828385e2 0x60c1ad83e6850b 0x144c11e84c7020e 0x12424481fd10ea) (w 0xf4414281350802 0x1e403d8075037a 0xe2416b4183840e 0x9d412d83e3093a)) (q (w 0x60c101845904de 0xf4403c807b040e 0x236c44f407980ea 0xf4403c8075040a) (w 0x15cc43e86da80f7 0x5a400a8689055a 0xd04263807b01ca 0x1ee1e881bd00f2))) (q (q (w 0x11920b4c2af052d 0xf94004821f08ee 0xb446d827f03c2 0x11e2016c3d104b2) (w 0x97417285e50282 0x13ac01683e70216 0x151c098814902d6 0x1d40de840107fa)) (q (w 0xf4403c816900f6 0x18d42808464805b 0xd1c0b584c70262 0x9fc0f0800909d6) (w 0x42c1f383e50102 0x1d40de814904b6 0xa8c1e8816900f6 0x1d603c802d0552))))) (q (q (q (q (w 0x1c07181211345 0x1ec01682a300ea 0xb61e8807902d2 0xfa203ac0150d11) (w 0xe6a03cc10b04fe 0xfe40de83930946 0x1ee016840700ea 0x1ff4040c8a70a49)) (q (w 0x6f43db88210436 0x1ec016840700ea 0x13b4176848c8243 0x5261d5850a8283) (w 0x5a629c87fd0fe9 0x1d40de8585114e 0x4d4202802d080e 0x5a20c1c07b07a2))) (q (q (w 0x101c03a87590332 0x8840404169805a 0xa0c015821b0ffa 0x4840c1816900e2) (w 0xb42038075037a 0x6434f402d80f6 0x2240c440718d3a 0x11fc1f1407b8a8a)) (q (w 0x4862a2863a8103 0x11fc040845f0229 0xbaa040c40907a2 0x5da0b4c091012e) (w 0xcc416f41778386 0x1e2c0b784908307 0x10741f2416f88a2 0x1a2407480e308a2)))) (q (q (q (w 0x22c03a4015802a 0x19e0ba80668117 0x1f12074c0b107bd 0x7fc0704175846e) (w 0x62620e827681c3 0x1ea0ccc52f0575 0x39409c407b842e 0x40604c810081cb)) (q (w 0x6ea09cc26709c9 0x195c00041bb8aee 0x78600482828003 0x50a0fec4d71085) (w 0x102c3c8414391a6 0x2540f1420387a2 0x21e04387ba840b 0x15c2103c3851221))) (q (q (w 0xc0c18d82cd02fa 0x1d9c26886990f36 0x4b442f84c30386 0x2a40e289e48437) (w 0x39e13680e68153 0x24c210fc39f0c91 0x13140874237817a 0x4062f1888f0202)) (q (w 0x26420b802510f1 0x9664988756821f 0x4a212ec3c50cd9 0xd5c1a8833b067a) (w 0xe1c49888f88253 0x1d4c136c7210e4e 0x24c405e865284df 0x8de11b89e4817b)))))) (q (q (q (q (q (w 0x9220bdc22502f5 0x3be259826501de 0x8cc29c879b0cc9 0x99619683ca8467) (w 0x9de01987df0ba5 0xf5c20680fd0361 0xfec28e41b1881a 0xccc238427f86f6)) (q (w 0x23c0ee428585e6 0x6c392408f8382 0xab626b8782852f 0x45c2c4856b0285) (w 0x50e22983e8822f 0x73215dc7fd0399 0x6c40c742cd8446 0xfd2096c12d03ea))) (q (q (w 0x12bc3fd418f815e 0x17043c482170b9a 0x1c320d8c39d0796 0x196a16bc7510cee) (w 0x61a172c6690cee 0xb9e49887bf071a 0xb9c16b83c505c9 0x744073811085af)) (q (w 0xe941b340e78372 0xa0a088c39709e6 0xe141a482a307c2 0xb964b9885a83a3) (w 0xb62173c6e311c1 0x52a01fc04b007e 0xf14386414b8366 0x41608282048367)))) (q (q (q (w 0x93a178c50f10a9 0x149c24641ad835a 0x9ec23243018a62 0x10241e8811507ca) (w 0x149c4b04115821a 0x9ec1de86d484f7 0x9ec1c386c884f7 0x118c37d427b911e)) (q (w 0xf444918469064e 0x15244ad43138812 0x2040094135826a 0x20c40a084e70a32) (w 0x4540b0815d07a2 0x11942ef4081805a 0x5f649c817c822b 0x256c3e8808105d5))) (q (q (w 0xf44180887505c6 0x149c29680750812 0x4d4159408192c2 0x4c4242819d10d6) (w 0x223c1bf85e30102 0x102410d812c8103 0x102441c412d80ea 0x144a081d88263)) (q (w 0x50426381310696 0xb8c176811502c2 0x149c01688a70602 0xf44491812d0102) (w 0xb620489610a5a 0x2064b0852710a9 0x2040be83b10801 0x2584293812d005a))))) (q (q (q (q (w 0xf444918229111e 0xdca016c27b0812 0x442040c28b066e 0x1d6c377819f00fe) (w 0x20ec362411181da 0x1c8419c839d025e 0x1b3c01686cb0032 0xc1c0408122822b)) (q (w 0x2044c886d28103 0x1b2443d83870d8a 0xb436586cf022a 0xf1449886d4805b) (w 0xb4363838b0caa 0x18f400c863e805b 0x13143ea8926822b 0x7ea096c84706ee))) (q (q (w 0x4b6016812d0c36 0x4b2098c23902f5 0x4b601680b1070e 0x21e25b84b3010d) (w 0x189a09ac93110a9 0x2f442a41418886 0x3ba016c02d025a 0x167c2e882c500a6)) (q (w 0x3b4043405384ce 0x2544016408784ce 0x82016c02d0a62 0x1c32010c7290e92) (w 0x103c20a87510246 0x1c8444784d10e6e 0x3be39483390032 0xe34386880b0ea1)))) (q (q (q (w 0x4b639480ef087e 0x1fac2f783050625 0x48c2e185c50e6e 0x1c841c6870d025a) (w 0x1a9c39483390032 0x7543a880ef0042 0x3be44787368043 0x1cdc3a880810efd)) (q (w 0xe1c41c888f081e 0x21ec3868021124e 0x178c38c40218042 0x21e41b0412d8042) (w 0x179c0d241618716 0x17ac08b828d05d2 0x85410785d50b36 0x110c34383dd0222))) (q (q (w 0x7fc0dc832701da 0xb41f6875701de 0x1c3401087190e92 0x582077c935025a) (w 0x1c6407781cd0f4e 0xe2c3a880210086 0x10e13080210e32 0x1c6402182450d4d)) (q (w 0x8438c89d90042 0x10c1b787288087 0x10e01087190d26 0x110c3ad8763102d) (w 0x4464a581cc81df 0x1c64021835d12e9 0x229424b41178042 0x3bc22183270bd6)))))))))) (q (q (q (q (q (w 0x1cdc4cc87850d4e 0xe5c130812d0e1a 0x10c010871906ba 0xd7444781170ea2) (w 0x133c02180210e32 0x8438c804306ba 0x113c1fa85bc8087 0xdfc1a08091012e)) (q (w 0x8438c804301ee 0x10e1de802190aa 0x214401040ef81ea 0x3be07780f501ef) (w 0x7ac0f480350001 0x5c407740018372 0x3be0578282806b 0x3d600c85910cb9))) (q (q (w 0x732077c0ef122d 0x2ac48b411785ca 0x4e42cd40ef81de 0x69c0a0412d8646) (w 0x196c193862f0c32 0xd443d86690ca2 0x5061e2838712ea 0x223c0a083c50cc1)) (q (w 0x24c40104141870e 0x5061c3814102c3 0x23e20b8c21f0e2d 0x9ba0bdc7170462) (w 0x14f20a0c9910282 0x3d20bec141126a 0xe2c1c88717077e 0x22404340f582fa)))) (q (q (q (w 0xc7c312417d8aaa 0x88c1cf80a70b36 0x99c08a817d039a 0x25843df871b0e46) (w 0x24d400c89b700e2 0x3d41a6853d0a5a 0x1c60a08035005a 0xcc18a80530c0d)) (q (w 0x110c133812302c6 0x3da019c327073a 0xcc38d840910be 0xd434f81d50e46) (w 0xe2c0a0870f0e3e 0x167c191862880a7 0xce4133834f0b62 0xfdc3518731073a))) (q (q (w 0x29e0ea8053006a 0x1f619c812300f9 0x1c4422186231035 0xd4420807d0d3a) (w 0xc9c0ea838b00a6 0x48a03ec071014e 0x149c02140a78672 0x1c4029807d12c2)) (q (w 0x14c0c387be80a7 0x136c0104053871a 0x20ec0a086ff1262 0x1c8c019871a80fb) (w 0x582019c69f0e3e 0x50401a8033077a 0xce03e8975111e 0x10c07ac0531261))))) (w 0xc08780b68087 0x794080809911ea 0x5bc88f005a 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6287759928510736232138759754465301),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,139103590490275),(11,761166616981053492),(12,16979255381),(13,16712081577),(14,886396201694690895436865437737),(16,139654688727166),(17,93997782959210404992327709),(19,8560262142083443769477),(20,4787215711312213236697871265726632),(21,103366241173637),(22,16711999542),(25,1121523315304800341),(26,16711999657),(27,886458763679823073326479589383),(28,487305453156544496042502837299452614082626),(29,130868802688602808906743815),(30,118761685328007),(31,7969930299079092658311),(33,16711999575),(35,118761685573767),(38,14295670953),(39,21104030014093391368996621587340279863),(41,16711999705),(50,386578382959305066761281567924922548912145),(51,1207024624592855044),(55,139104932995241),(56,16711999612),(57,41542837540674451456251830144590848134),(58,1966243),(59,571997517233665424539738456211),(60,8707894651364148945029),(61,562996686424023069),(62,136904701575240),(64,65289926922153753148301385),(65,13208364209364797939719),(66,1148557009375174818),(67,30528513220555479965835284),(69,125908377215139),(70,13208377720165357772847),(71,12617949331),(73,120411020517574),(77,631419243840446821342454792354),(79,14647106643980540108804),(82,851279296895164548),(83,4612194980716457140297),(84,17114259603),(89,118209782268051),(90,824254400864469142),(91,616563963000159449008798343336),(92,309519165776233357734404456468),(94,17114800311),(98,119860593524752),(105,119309293969577),(110,14020088513048997437500),(111,10773348923201055662084),(112,3984960646211910934569),(114,70126220901799928511668391),(115,255046176605932330365764313108),(116,100615448461398),(119,8855477605656192893060),(122,17114800359),(130,103366241132677),(134,810742502202318980),(136,141300465705012),(137,14020088508101261893661),(139,65289927318511755197464628),(140,972894631594893445),(144,60450903049595440626835506),(147,1085494519158989007),(148,841831266642862133021270769670),(150,250091696365773244690210258961),(151,37783101282031965672456265),(152,1153061709319430317),(154,16711876822),(155,819750800968704134),(156,15385039471619370197028),(157,1035923583082487942),(158,1035927981531652230),(160,16711999703),(161,8892362092101244584100),(162,16643924049),(163,11474127041817504694280),(164,9335178530960543686844),(165,9445818460806594502829),(166,16913244367),(167,8043748802220925706402),(173,1153060606586691772),(175,1884323),(178,138551150149807),(179,2031830),(180,959380530956247174),(181,102266259734690),(182,562167573879150958004445250934441620602946),(183,76473450461726246140805320),(184,138552693194845),(186,100617059377302),(187,860288146155643045),(188,1076464776828543126),(189,1135044009724444756),(193,72846340893921841952358536),(195,13422485576),(196,9445818459157327061168),(197,1319624516922081346),(199,1040450275608510599),(200,462804790492092631454458246583918480490502),(201,1035927981732978822),(202,12544902944752088555602),(203,9445881521095975510191),(204,9335137994714801209506),(209,136903627710633),(212,2150128559605231334346751075393563),(213,15435874391),(214,1153054008510218415),(216,562996688034635805),(217,139651399090207),(221,69288058011655607540941719208565481478),(228,1153061709319807138),(230,1474612),(231,11363464596172743024660),(232,72544072541028086879649924),(240,8855419053362740609158),(249,105014636109975),(254,14020097521898996146268),(256,1148557008704086178),(257,1040457422434017446),(258,103366241058949),(259,127008023060630),(264,136905372770520),(268,1657386792662171721),(270,139100905914530),(275,93695551301644764466978838),(276,16712081637),(279,1720444884026351671),(281,57732960156129128151580805),(282,140200551743650),(283,140204444147890),(286,1148522920622260386),(288,1715930838434734148),(292,32039670540121858879045636),(296,17047683159),(297,11437445230550093045801),(298,9187514494833447780552),(299,1491011),(300,1135044009791570044),(301,896305396087570564),(302,16912474236),(303,124804368744580),(306,193521630543889),(310,16913473660),(311,2064508),(312,1139528917520589001),(315,37782916823603376103792713),(318,1842008532686258180),(319,631424986422634005957142962326),(321,131951194325124),(322,4259615216634763967248433322393708887756169260),(323,1026937276696404133),(324,574473094970082798742581878982),(329,140754200338601),(331,132505513828438),(332,1085493418036633764),(333,1657386792527405073),(335,9408884439714182586569),(342,38388006711013623231447069),(344,12581242467603137863709),(346,8486488680986473775304),(347,1035945575865442438),(349,103915527094324),(350,108210962383546307593183300),(351,227806659853984634505198206984),(352,140754200109225),(353,314470925933248783541657018376),(355,1139543212245262498),(356,8707894637619850805385),(358,16980090932),(359,1612356293946564646),(360,72846304058987637320040653),(362,14430150854),(363,16711024712),(366,69521167678161807717236870),(368,15053020595190753755202),(371,76170296597552512499892372),(375,2150098843603716459575852614696964),(376,1753215),(377,262470492037476332793191841836),(378,65894242622850078675615876),(379,1026940575633997924),(380,37782068178775651660480541),(381,8560262140434176327816),(385,1044937379474096264),(388,1941645),(390,1148557009375502524),(391,77380661380308926490812592),(392,574473699433001609407595872390),(398,140204511731943),(400,900766659550552085),(407,5192923329041194570895913798467746),(409,2576128490155799620174094440783916),(415,1121528809709142152),(418,136904567357609),(420,127008023060627),(425,138553297944785),(426,7707625167042179892444456842395668),(434,14564368470),(438,1603338098971279396),(440,9445881521099331387598),(449,31133234447846166000902212),(456,136903760986196),(460,140204712960162),(467,963869836059918422),(471,16913244372),(472,968382783818195111),(473,1376296),(486,16107167856),(490,12214526006),(492,76775645059170552631640265),(503,950370033166598281),(504,140204713058511),(513,9408924972109151125670),(525,1616854396015837264),(534,1148557009375428770),(535,5030607094576655003351121006968968),(538,202326246514761),(539,8449626716386238996644),(540,990909030103941206),(541,1071983720276877513),(542,17047617648),(551,1144032512986611838),(555,1148557009912471714),(558,9335097462319832735945),(560,1135039063399366828),(562,1135039063399170220),(569,77380587593325485431103688),(579,1144046262788341966),(581,1080995317645107374),(588,279808000370424893023302664236),(594,118211795378312),(595,2081016),(596,37783101291044110716018729),(597,15385147554160190070813),(602,9408924949567820423340),(604,8412679160296561352741),(628,1148555905367113890),(632,1026875696326549525),(637,1044962122310688903),(639,136903493492905),(665,13422813256),(666,3481897),(667,1031441426616492201),(668,105015642783906),(669,15436079206),(671,118211661512887),(672,9924825742699498405954),(673,1139547059999383758),(677,3547445),(678,93091014622876103441031209),(679,116011228913830),(681,3547409),(682,92362802389045),(685,3514653),(686,3547421),(690,9408965508352879984802),(694,1031445275242807497),(695,1031445275242733716),(699,3416373),(700,8855464086055177527368),(704,14093884498193834369086),(708,3547447),(711,574473397349129672136303476904),(714,13208765042928458195045),(716,1040449725517078711),(718,70126220906302428157116551),(719,3481929),(720,876630),(722,14610298737421724516418),(723,118210252169382),(727,1031423832416747653),(729,1116992766971650089),(731,841892317396752661897848201236),(732,616566985794377865346520776836),(739,633900866870027045895014727834),(742,1531270608053510173),(743,3449189),(744,3481957),(745,13134568225872584286281),(747,3383655),(749,3449191),(750,8781690629361354981542),(752,2941239),(758,9408884439714182652111),(759,3481969),(760,972894627433259077),(768,508967237207064624),(769,118761685827763),(774,3383679),(782,37783101282012172315336733),(784,14227791956),(793,16712081623),(796,136905372663977),(802,7707625168553632251807081982967837),(806,107598198429891477224464425),(809,140204444147862),(811,67),(827,16712081609),(828,136354073264332),(835,37783101282014371540017193),(840,13134536697925339783204),(842,9445705843319192862760),(854,7969957310228274937989),(875,1031445275242733749),(876,42540427933789595742189732397735125202),(878,9408663734191759048854),(881,120411020517526),(886,70126147096801536703266948),(889,136349240836228),(890,125908377215123),(894,100617260728470),(905,46732801196053),(912,16912449623),(941,3416421),(944,3383607),(945,3416445),(946,13208364209364596613161),(949,1148557005348479124),(952,31133234447846165530722324),(955,37783433377478385121067088),(960,140204712886453),(962,17248010364),(964,3416405),(966,16643760213),(967,8707894651363880632489),(972,972895730502123655),(973,102266461036706),(974,31133566511758590756855830),(977,9445872508951536042172),(981,824256599686299783),(982,136903694819497),(983,7933005284632488460420),(985,126037453485803870320500804),(986,140754200223957),(987,103366375415956),(990,14564270166),(991,14563328072),(995,414377900331532308),(996,3514709),(997,140204713124072),(1001,972895729294295190),(1004,10478313616807741784076),(1005,9445881522748598829262),(1006,140754603188414),(1007,3121509),(1008,1711437685778194461),(1009,1157562007659987028),(1015,414375151082717192),(1016,140754603188462),(1021,563017029805277244),(1023,851280947035054242),(1027,11437260579666835972134),(1028,564566552341255224669725327508),(1029,193521630543945),(1030,140203907186850),(1034,1148557009375109282),(1036,132503634845858),(1037,508966137695436848),(1042,117653986000981),(1044,14228119636),(1045,8560320698775009263749),(1046,89464237146016167200342024),(1049,129359674799147903906914324),(1052,16712007895),(1056,14228103261),(1057,14020088513050473963612),(1058,118761685950614),(1062,17046683735),(1063,2080855),(1066,2080982),(1069,972895731307806868),(1070,13208364209366676987945),(1071,17114800360),(1072,9445818464106941358256),(1074,12544348966810663755796),(1076,3137895),(1079,140204511314109),(1087,8560320671284534255752),(1095,136904701681880),(1099,972894631594852533),(1100,124807187701924),(1102,124806717800596),(1103,118211795779765),(1105,12101424440460393652241),(1110,13208332683068834390054),(1113,819701865049923605),(1114,125355601207437),(1115,1080994217999442092),(1118,972895731106570441),(1120,17114833086),(1122,13134644792563942072388),(1124,15385147569556373020708),(1125,1711436584052031547),(1126,140204713017532),(1127,1148557009375166637),(1130,1603340847884836932),(1131,5111761501465224958596606862622853),(1134,2031703),(1136,9298140916629932490900),(1141,7969961829224622252167),(1143,118211795820679),(1145,1117025213370474697),(1154,17181909205),(1155,13577366650332836921392),(1158,138000857333908),(1161,574473094970082794893887996036),(1164,9445881521099398168751),(1165,4612194980716322824228),(1168,9408924972110828871878),(1170,1076486768202145926),(1171,17181909207),(1175,38388006967749042118557776),(1176,17114800344),(1178,16980582616),(1179,118761685926071),(1184,16711983305),(1185,118761685434515),(1186,13208377720165357969481),(1196,972895731307823254),(1202,136904567349449),(1205,12544240884268099248148),(1206,1603340847884836900),(1207,990910679573217413),(1212,140204444623017),(1213,14430150839),(1215,1153061708514181295),(1216,1031427680908943508),(1218,93090424327065744601137181),(1219,140200014823574),(1223,136903627808918),(1224,16980582615),(1225,16980582613),(1227,17114800343),(1229,118761685926023),(1230,118761685950599),(1231,118761685901447),(1235,34156213174253781957345348),(1236,16711753897),(1240,1153060607593439420),(1241,1153061708514320574),(1242,138003206561927),(1246,7969930299079227113605),(1249,120411020517511),(1253,16980582549),(1254,508957340327264264),(1258,17114800329),(1265,9298140916629932490885),(1266,140200014921878)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x155425c82ad0c7d 0x1c3c05b81cd0372 0x50401a802d0086 0x8401982b9111e) (w 0x1c4029807d01ea 0xb627d859c8043 0x26a019c1dd0399 0x13ec16d40358266)) (q (w 0x2417a4043854e 0x4c00781e080a7 0x7f4120812e80e3 0xe7403ec2670886) (w 0x2de334866d0137 0x1442029c00f00a5 0x182430a84f5009e 0x8bc26b81e504ae))) (q (q (w 0x13e2d5860d0f92 0x3d61d483ab00e1 0x196a07bc3a30c7d 0x2de32e8661016e) (w 0x1ddc2ff832502d9 0xf3c23584431086 0x106c01c410189ae 0xf0408083a10792)) (q (w 0xe62358443079e 0x138c1d4807306c1 0x41c11081da80e7 0x43e0a682548203) (w 0x4561b9831b0fe1 0x14fa091c4e711c1 0xac0e6412f8472 0xe2413a858e8057)))) (q (q (q (w 0xde402582dc8267 0x50605889370fa6 0x7320a6c2ed0569 0x3e40e641618382) (w 0x58e0ef81cc81f3 0x7320b6c2210399 0x78c0e640998132 0x25604a81cc82fb)) (q (w 0x73207fc0ff0399 0x75c0e6419d837a 0x6960df81cc833f 0x732083c1070399) (w 0x71c086410b8216 0x6f644b81cc821b 0x7320dfc89f0399 0x22640e641c18b5e))) (q (q (w 0x75e44e81cc83ab 0x7320b2c1c702c9 0x1edc0e641d98f66 0x7763c081cc83b7) (w 0x7320efc8150399 0x26040e641e18dae 0x7a60e386ec83c7 0x732026c04d0399)) (q (w 0x1ffc0e641eb896a 0x8563b581cc83fb 0x16e210dc42f0399 0x71c052421f838e) (w 0x1e603c81cc814b 0x732014c1c70051 0x8140e64221921a 0x88e1d381cc840b))))) (q (q (q (q (w 0x732082c1050399 0x4040e6408f811e 0x4ce0e381328203 0x1ca20e3c1b91309) (w 0x73629686810392 0x7420a3c14703d9 0x14320e8c2a3137a 0x1a343a987850402)) (q (w 0x7cc28e422f8a1e 0xa7c24084190bba 0xdcc26084bd06f2 0x1f7c1aa41f38546) (w 0x2941f4423191aa 0xd7c1b384c1012e 0x19741df870e814b 0x1454123851c8483))) (q (q (w 0x9561528912848b 0x5b4184807900d1 0x9e40be803103ae 0x1452034c10b00ba) (w 0xb4c1b9407989ce 0x6439041d78592 0x4c629181308033 0x1d5409881b10ea5)) (q (w 0x18ac1948647078a 0x145c0d887848263 0x66c25f83c50eaa 0x14e405a86fd03f6) (w 0x18ac32383290262 0x16da098c68d0162 0x1c920cdc5770f12 0x4c61df86d10262)))) (q (q (q (w 0x7b206dc0db100d 0x7b208dc11b0142 0x6b206dc1b901b6 0x4d439241ad8a52) (w 0x110c1ce8276826b 0x133c38d839104af 0x9ee010871d0526 0x1eaa13bc44304ed)) (q (w 0x67404a822301d2 0x76e34081fd03b6 0x7c40fec23710a9 0x95c38742238e4a) (w 0x1c6c1b18727046f 0x108c264852d005e 0x1e6c181824f02a2 0x8cc0fa854f0386))) (q (q (w 0x1a04074805b0446 0x26a437f80210e3a 0xbe392801b0e46 0x1c94017865310a9) (w 0x1c9c125827a805f 0x1bfc3408175043a 0x1c9400d87231352 0x34c49a41f5805e)) (q (w 0x54407d816b02ca 0x16c0e181f10f36 0xbc0fa80e903fa 0xbe39281db0d02) (w 0x21fa02dc5d106d9 0x5d405a871b035e 0x30c05d84c90136 0x9ec29387290722)))))) (q (q (q (q (q (w 0x1a0401789cb0e4e 0x26a437f801b0e46 0x3dc497409b8e4a 0x26c1a2871b0886) (w 0x1c9c13d85270e52 0x1bfc39183271396 0x1c7401789a90036 0x24ba017c7250042)) (q (w 0x1bfc31f83270746 0x110c293872909fe 0x14c439180210e3a 0x95c01c409b8e4a) (w 0x1c7c04d870f016b 0x1ca4010871d0dbe 0x1c9429887230a4e 0xe7413b87228137))) (q (q (w 0x134c37f870f0852 0x1c6c04d82c1120a 0x1c94010871d068a 0x1c8c075833e8137) (w 0x16c42e888c507b6 0x1c741e7826712d6 0x20a069c39d0042 0xccc094858110d2)) (q (w 0x111c1db83c1009e 0xc9c235892f0892 0x8a429387230e52 0xe74069871b0526) (w 0x26c1c887bf0186 0x1c7436f871f00fe 0xbc36487250042 0x78c0e580008137)))) (q (q (q (w 0x13e4041820b0252 0x184c2c487630bb6 0xccc2c086170c22 0x111c1db83c1009e) (w 0x11ac49783c50892 0x1ca4193839d09ae 0x149c39183910f7e 0x1c7c1498229068a)) (q (w 0x1c7401786c90dbe 0x604d87250042 0x1efc12b82970e45 0x8438e871b0722) (w 0x8dc37f404f8e4a 0x8438e82c1120a 0x13c31c87230e36 0x269a041c7250002))) (q (q (w 0x1bfc193892f0be2 0x11ac05a870f09fe 0x110c04185270e52 0xf3c02786390e46) (w 0x1c7c04d80010e36 0x1c94010871d0dbe 0xee410682f28003 0x174c03280f1088a)) (q (w 0x17444a2808d0d22 0x16ac2d8855d0bae 0x85404483570b6a 0xf1431f86250e52) (w 0x1b2436f871f0182 0x197c0378723005e 0x99c010871d079e 0x20943df82930e36))))) (q (q (q (q (w 0x1c9c29689350722 0x10ca000c7250002 0x24d43e587bd039a 0x1c9439480010042) (w 0x1ca422b8727078a 0x1c943408727078a 0x5b412181ea805f 0x3ac03f81d902c6)) (q (w 0x1d6c09c896b0c9a 0x99c451859b0f12 0x8a416b871b0652 0x13e010871d091e) (w 0xa5403680d50321 0x154c3c487630c8a 0x1704237846d0fde 0x180440d80550b92))) (q (q (w 0x69c19687bf0796 0x13c391893100cb 0x18fc312870f1082 0x1c7436f8527120a) (w 0x1c94000869f0042 0x13e24c82ce8003 0x197c42a8001005d 0xfa40c280308003)) (q (w 0x1594356402f8212 0xc412881348063 0xb7c2108341097a 0x5a412d802f0636) (w 0xfbc1c482d90542 0x9d426086f50116 0x12404c80c6805f 0x102c1a0802f056e)))) (q (q (q (w 0xe2413a82d905be 0xc637a808b07de 0x1241c48359018d 0xb7c2058341056e) (w 0xfbc1c4827505b2 0x1b637a802f0116 0x1be31b82170da5 0x7e436885b3039d)) (q (w 0xe8c27e860b0a96 0x1a943238753042e 0xa403f844108b6 0x124018806d0ade) (w 0xbc02982b7007e 0xb7c16c84210816 0x13141c482750a6e 0xfbc1a083430982))) (q (q (w 0x2372014c6f50116 0x4099802f8842 0xd0c01483530682 0x23cc17f84648063) (w 0x10dc4d4878f01fa 0xa41a184c104ea 0xc5c00440318062 0xbfc18b8052807f)) (q (w 0x9d4212878f05b6 0xfbc1a184c10712 0x12601486f50116 0xb6c0f4845d007d) (w 0x2940a4403f8982 0x12f402980f505fe 0x1e143f8406d8686 0x20e00083bd0eaa))))))) (q (q (q (q (q (q (w 0x108420e806d0632 0x9d401884ef007e 0xa41f783410712 0x12437a83430116) (w 0xd4c27780828063 0xbf44a080530632 0xd04014803103c2 0xcd2014c6f50686)) (q (w 0xa42b682fd062e 0xc401782da8063 0xa0c477800100b2 0xa41c481190dea) (w 0xbc16f403184ea 0x16447780010062 0x46413a86f50506 0x87a017c0290712))) (q (q (w 0x1bcc12f82db00be 0x6f437a808b04b6 0xe24014811904ea 0xba014c02f083a) (w 0xb6c15281670cee 0xe2420e802900b2 0x2462014c02f04ea 0x42c102402f8a52)) (q (w 0xfe1c381408063 0x126165830b029d 0x16c2029c0ff02f9 0x16e4b5826700b6) (w 0xda438487bf0f31 0x22dc284406d815e 0x136406e40838a0e 0x23642081708117)))) (q (q (q (w 0x26e17182ed0759 0x264057803d018d 0x5641d940a58702 0x34e26180328187) (w 0x41206ac4c50065 0x3a640680dd82da 0x45a07bc7af06f1 0x26604c8381014a)) (q (w 0x129a052c3c50cd5 0xe438140ff8346 0x1c1438687010042 0xf1405b40398e12) (w 0x1cda05bc04d09de 0x249c05b87e30102 0x1cca05bc04d070e 0x2dc38a875500fa))) (q (q (w 0x3fc02686570072 0xd1203ec43d0002 0x1f425380b7870e 0x2644253407d8002) (w 0x1f6000807d04de 0x1344c8878d0e29 0x134000807d011a 0x13400d84a6809b)) (q (w 0x1362f081ee8037 0x1f605580af0de5 0x822055c2670259 0x4040b540ff834a) (w 0x131407f80450342 0x26d41bc848701a2 0x267c4e1899b008e 0x9341c3802102be))))) (q (q (q (q (w 0x23c14180af048e 0x116493824b0a62 0x2bc02280f70865 0xe1c125808f0506) (w 0x14c4010815f1072 0xe540244045924e 0x118445a80cf0c06 0x12fc26281a50866)) (q (w 0x20e40158031040a 0x374002802102be 0x264408881bf075e 0x92c1c389270a62) (w 0x6c2538927008a 0x249428e40058002 0x1a40e084bf0c06 0x21ba00dc0950006))) (q (q (w 0x173c4b680eb0442 0x1ccc22184fd0c0a 0x9bc10580950036 0x1d3439d8235059a) (w 0x265c0b6868d101a 0xdd425e886e8037 0x5b411a801b00fa 0x265c32383a30d1a)) (q (w 0x146a00dc2cd04de 0xaec00d84830496 0x265c346816d046a 0x21bc26a87fa8037) (w 0x82c406874d064e 0xe8c346816d046a 0xb3413789970c8e 0x1ccc05583b28057)))) (q (q (q (w 0x6c01587be808b 0x11200dc001000a 0x3ac40680f9020e 0x304315839d02fa) (w 0x1c5434681df04de 0x20a015c9970132 0x1e1427088cd0302 0x143c075891b04de)) (q (w 0x114060817c808b 0x1d32022c74d0e66 0xa2c01a40479016 0x195c03287ef0e76) (w 0x154346816b064e 0x69431586470f7e 0x78c01981070766 0x1d34060817d01a6))) (q (q (w 0x114018808f0de6 0x26438a87bf0056 0x6c0028001132e 0x9bc3c281c8806b) (w 0x1a342878045006a 0xac4cb80990e2a 0x4002801b0f7e 0xe740ee826e8057)) (q (w 0x3740774035872e 0x1f7404d82350fb6 0x9bc3c281dd03be 0x2644cb868d0a1e) (w 0x17ac14d862a808b 0x3ac1d984431192 0xc410280530e66 0x1e240ca4031812a)))))) (q (q (q (q (q (w 0xcdc02380c70b82 0x1bcc1ba806d007a 0x1d34018807d011e 0x1c5401a802b008a) (w 0x144cb801b0132 0x23c37940318002 0x265c34680e9132e 0x6b427485c6807b)) (q (w 0x16c3998107046a 0x1b41bc82af0e76 0x34429480eb033e 0xf400580af0dc6) (w 0x26438a80350056 0x1a34018807f0036 0x2e0008005132e 0x98413381430e65))) (q (q (w 0x86c1d98055057e 0xaac157804b0cf2 0xae419483790516 0x1b403f80af0d1a) (w 0x18ac05f800b03aa 0xac01e80af0dc6 0x6c04c8715006a 0x400289970062)) (q (w 0x10406a83768017 0xf4057800b018e 0x1c5401a802b0062 0x144cb801b0132) (w 0x12fc01940058002 0x5ac0cb824e8017 0x3e4219401b846a 0x149c1c6801b020e)))) (q (q (q (w 0xae010885f1262 0x1401981a511ba 0x123c0be80e30016 0x694071802a8063) (w 0x474026885c8057 0x91423484750e76 0x3e411587330766 0x28c00d824f020e)) (q (w 0x1d3436885291032 0x38c00580050cd6 0x6940db803102fa 0x2aa01ac033033a) (w 0xc2c17b80c5011a 0x91423d84a1072a 0x6040bf83b3019e 0x77c1438241075e))) (q (q (w 0xe2c00d89790452 0x149c01582d7084e 0x58401a885f1262 0xc401984c5034a) (w 0x3ac005800506d2 0x12005c17d01c6 0x6e002884d077a 0x2374002400b8016)) (q (w 0x186402a89cc8057 0x6ac14883bf0cd2 0xd34166826f1082 0x25fc0c380050042) (w 0x8d415d80050766 0x5b4015802102be 0x29c3a040318016 0xa4c00b87050e5a))))) (q (q (q (q (w 0x14015803112f2 0x5e00582cd04de 0x5e00b89d50055 0x2372018c6210009) (w 0x5c0028031120a 0x2e005824b0036 0x2c0608931109d 0xeca002c02b000a)) (q (w 0x840d5400b80ae 0x15e41588350802f 0xa4c16083210c76 0xb5c2478527000a) (w 0x155405e86c48037 0x6c002863b00f6 0x6e4ea8339073a 0x10d42d2809f07a9))) (q (q (w 0x16c404e85ef0ca6 0xce432b83510ee2 0x9a438983bb076a 0xc9c1c183bf04c6) (w 0x6c00b8005091e 0x22b4330402b873a 0x15540f385d70526 0x219417c87710b56)) (q (w 0x5c29383390112 0x18bc00281b90036 0x1b3a018c3bf073a 0x18da019c229017a) (w 0x19043ce809d0ca6 0x194c1ea40338066 0xcc0448771013a 0x141ce802b0062)))) (q (q (q (w 0xb0a00bc01b002e 0x5c427401b80aa 0x143c3d68038802f 0x5c0d180008057) (w 0xce498870c8063 0x155405b802b0062 0x41c380050cae 0x482015c2d7002e)) (q (w 0x26a401580050372 0x156c06d80d68063 0x85c25588330b06 0x19841ce864109e2) (w 0x1caa01ac11d0952 0x259401a86430c3a 0x40108005006b 0x41c38033002e))) (q (q (w 0xecc01582d7002e 0xd429940338062 0x1401883b30066 0xb5c00b80010042) (w 0x24c40d9402b8056 0xfa018c3870cb6 0xc41c380210f5a 0x1a52019c0170002)) (q (w 0x2e436a80ed0a4e 0x1b2c03788b3016a 0xc44b280330d9a 0x195c16b802b0b42) (w 0xe1c2778021000a 0x192a015c0170002 0x1419389310362 0xac00b8001070e)))))))) (q (q (q (q (q (q (q (w 0x1cdc07680aa8063 0x1d4431c82110766 0x5c0008387000a 0xe1c498839d0056) (w 0xc601880170002 0xe1c01889310c59 0x2018c0170002 0x202019c0170c66)) (q (w 0xac00b8001070e 0xd60198031079a 0xcc33483c50061 0x18640d3801a8067) (w 0x841bc828b0cc6 0x51a00dc3b3070e 0x155408e81a700aa 0x195433186190372))) (q (q (w 0xecc0a0801b013a 0x6e1c38021000a 0x6c01cc0b70cc1 0xcc01a80170002) (w 0xc41e2802b0062 0x44c8825c802f 0xe1c12c80170032 0x5c00c80011322)) (q (w 0x5c4c8817a802f 0x6e36c85048033 0x902015c99304d9 0x6600b802b0032) (w 0x1882015c8290fc5 0x249c0004031802e 0x5e00b802b0062 0xef400083c50071)))) (q (q (q (w 0x18ea015c0190886 0x17a427b82170432 0xc600280190bfe 0xe41a0859506e5) (w 0x5c1c583bd0002 0x26a401580310bae 0xf1400c84d708d6 0x7b41b587648057)) (q (w 0x47423585830bb2 0x1d8c3f0862e8063 0xce0028019078a 0x404e828b12b1) (w 0x176401881ed0eca 0x155408e80330b06 0x5c1c580050372 0xc601583b308d6))) (q (q (w 0x841e281410ca9 0xc401580170716 0x8429d402b85e2 0x1ed442a402b8056) (w 0x5c1c589310a62 0x19ba015c02b079a 0xac00b838b1262 0xe8c27e4031877e)) (q (w 0x113c4c74033842e 0x41c589310056 0x25ba015c0170062 0x642778119021e) (w 0xe2c01880010682 0x60158021002e 0xc7200bc1550765 0x53a00cc5ed0976))))) (q (q (q (q (w 0xa941a0827100e6 0xae21583b28043 0xb4200ac0150331 0x7fc2a6403185c6) (w 0xe61c48118806b 0xba01ec23b0359 0x7fc073402f8476 0x1061c281d0807f)) (q (w 0xeca022c1af0765 0x6d41d9404781f6 0x12e20f83b28093 0xeca026c40d0765) (w 0x104c1d94053884a 0x19620c83b280af 0xeca02fc05f0765 0x3f41d94069824a))) (q (q (w 0x1ce08183b280df 0xeca040c12b0765 0x55c1d9408382a6 0x23e09f8136811b) (w 0x43204ac13f0275 0x4fc2184099827e 0x28e05f80c2813f 0x204053c0010de5)) (q (w 0x279425f827e8157 0x235a057c53f130e 0x29a05ac07304f2 0x9c05340b78122) (w 0xf441ec8319005a 0x9e151843b0816 0x2cc0fb823f0129 0x1640538349038a)))) (q (q (q (w 0x2c4063805d00be 0x1660978598805b 0x1760568081130d 0x1341e880731055) (w 0x206140885a809b 0x2b6139841d0305 0x5a013c349004d 0x23200bc0c30326)) (q (w 0x2ce0fd81f902ee 0x70c0fd806902d5 0x252034c6dd047a 0x12fc017851708ea) (w 0x8e42d380b113ca 0xf60b2803c805f 0xcbc3d1801502dd 0x256163840708a2))) (q (q (w 0x240078013014d 0x7c2a080668013 0x3e06b80d9019a 0x44003800d014d) (w 0x3610b81c6800f 0x4605980470155 0xe62009c0690186 0x114051401f80ea)) (q (w 0x2c401680690022 0x1d402f80a9070a 0x2ec02280688023 0x9e405a80c30622) (w 0x4400f80a700e6 0x1d402f80a900ba 0x75c1f5401180a6 0x203403784550186)))))) (q (q (q (q (q (w 0xc3c0c48009068e 0x7e294802b0092 0x17c05480b10025 0x7cc17d80708027) (w 0x19402f83850126 0x1c1cc40458546 0x1e400c8008808f 0x15c43084750a52)) (q (w 0x26024852908ea 0x57411f81790ac9 0x147424583b08033 0x6600c81fb03ee) (w 0xb8c14e83190511 0xe643ed87f1013e 0x2ba02bc523000e 0x13a02ec0b10472))) (q (q (w 0x17400c404f823a 0x2c44f284bf0472 0x120c0474019800e 0x80c20583d10086) (w 0x2032021c2730876 0x83c465405d800e 0xbc29f88ea80cb 0xdca017c5290472)) (q (w 0xdf403a83410042 0xe601c80a68043 0x29a033c0070859 0x1a61a08091031e) (w 0xc609380310cf1 0x2da038c6870e65 0xd9421c896f133a 0x1d61b487150682)))) (q (q (q (w 0x23e00083970f1a 0x19e1f8854300cd 0x802048c0070469 0x1c03b409f800e) (w 0x4e003801280ef 0x21200fc007003d 0x1c04a4085800e 0x1d543c28114800f)) (q (w 0xd9407a866b078a 0xda438a80750682 0x62c06f407589de 0x6e40e980d902e6) (w 0x8341e08284812b 0x12bc19d80950426 0x15743c4860d06a2 0x17242e085bf0a96))) (q (q (w 0x1f1c1e5826904c6 0x23c3688089064e 0x1d3432386f10e86 0x19aa04ac3d30e12) (w 0x2a60f280a38262 0x2a404a80470ea9 0x18aa04ac70900ea 0x25ac3c485c104ca)) (q (w 0x1d343998089011e 0x191c03a80950e12 0x1de03b80a680eb 0x256404896f00d1) (w 0x11c00d811501e9 0x13841b4834106ca 0x21c02387328037 0x1c54044813103fe))))) (q (q (q (q (w 0x1d543c2866b0036 0x191c2778075014a 0x278c03e401b8e12 0xd941a08845029a) (w 0x1a4173404786d2 0x11c026806980fa 0x1361b483650682 0x1f404b81230489)) (q (w 0x17bc249846906ea 0x1ccc22180330c0e 0x19ac1e28755009a 0x191c1b4834106ca) (w 0x1d343a98709064e 0x1d60d88714809b 0x191c3848327009a 0x1363a6801b0ea6))) (q (q (w 0x1a4040c0970101 0xda41b28341008e 0x18744bd85b280d3 0x1d4c32380690e66) (w 0x6c3a9804d00ea 0x1d343238709064e 0x267425280388037 0xe1438a80398682)) (q (w 0x8944d8404d80be 0xdc4048809b117a 0x1e1402284e11182 0x1341a680a50eaa) (w 0x136277801b070a 0x1d52010c0210e29 0xd341c280a500ae 0x8600d804d0042)))) (q (q (q (w 0x8ba026c0b1040d 0x56c02082ff05fa 0x7cc04f80930cf2 0xa8c05287550f0a) (w 0x6c1c284ef0042 0x17c1c280388043 0x1f44a180a68073 0xae4036801700e6)) (q (w 0x44029805f070a 0xf0c0c681a88023 0x17bc06b89070926 0x182c303826b0aba) (w 0x2e4019823101e2 0x22400887330886 0xf143aa80390e2a 0x1d0c04781450cd6))) (q (q (w 0x1cec3a682170de2 0x16cc03f802c8023 0xe14076861d0172 0x111c0274017842e) (w 0x19427c84fd0116 0x152c2ec860b0226 0x1b442d981c70956 0x1c5400c82170de2)) (q (w 0x1d5400b87330052 0x23c39d8011014a 0x129a008c74d0c8e 0x1342d94017808a) (w 0xe1401387330c3a 0x10c03840198e9a 0x24c33c80590b66 0xa8c00b801903e6))))))) (q (q (q (q (q (w 0x843a982170022 0x1d34323801b070a 0xfcc14782488023 0x9a413184b3006e) (w 0x15f43e483570b9a 0x66c0e385830bb2 0x11a00bc0890372 0x2943aa801100ce)) (q (w 0x93c46780908033 0x12400dc529010a 0x30c005813c8043 0x1bc02e400b8106) (w 0x2e024804b0016 0x28414a80510075 0x3c13e806b023e 0x33406482e10352))) (q (q (w 0x167c22580d7057a 0x16c4118855d0bae 0x3cc07885b50b56 0x16c1e7896b04ce) (w 0xf410b800b0e66 0x23c33580210ea6 0x1b4439d86f10e86 0x2e32380890022)) (q (w 0x82c10b830d0ea5 0xfc08e8733002e 0x1c54044800b0b66 0x1cec05287550032) (w 0x443238743011e 0x129a005c6d10e12 0x252004c0110012 0xda41b283410a86)))) (q (q (q (w 0x3c15482d4801f 0x1c541b284730062 0x1cca007c01106d2 0xd340448007010e) (w 0x44323852f001e 0x20403b40078e12 0xda41b2818f0062 0x184177400f8682)) (q (w 0x18ac02a882d00c6 0x1f6406b80c90196 0x15ec29a86f10e86 0x85c01a857d0ab6) (w 0x5c03f88e0802f 0x14a423a80790cd6 0x1ccc07682ad0eaa 0xda41a08365001e))) (q (q (w 0x6e40088647011e 0x1ec38a400f8ea6 0x16cc0038753001e 0x191c368800b0012) (w 0x28c38a40078e12 0x1c0f2870912f6 0xc4778254800f 0x4c00d803d027a)) (q (w 0x17c04684a7003e 0xe14008802b0092 0x176400e4003800e 0x94c08d81bb045a) (w 0x8c10b844b089a 0x1ccc335875301c2 0x191c1a6802900ce 0x6e400382b90022))))) (q (q (q (w 0x2e04280148013 0xa6405680250131 0x26cc37186790296 0x94c113822b013a) (w 0x1d4c00685750ec2 0xfc399841d0016 0x16cc00487150112 0x129c01785290da2)) (q (w 0xe1400886470006 0x392001c73b000e 0x100c04984c111e6 0x104415184a71242) (w 0x1c1c280110006 0x1400081670002 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h47 h48 h52 h58 h59 h64 h76 h80 h92 h96 h122 h123 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z815 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z820 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1449 21),(R Z2644 u123 123),Z3874⟩,⟨Z466,Z1758,Z2849,Z3998⟩,⟨Z924,(R u101 Z1936 101),Z3193,Z4106⟩,⟨(R u85 Z1109 85),(R u76 Z2253 76),Z3572,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z43 1),(R u96 Z1537 96),Z2687,(R Z3906 u72 72)⟩,⟨Z529,Z1798,Z2891,Z4027⟩,⟨Z956,(R u48 Z2016 48),Z3292,Z4128⟩,⟨Z1180,(R u48 Z2343 48),Z3658,Z1180⟩⟩,⟨⟨(R u65 Z118 65),(R Z1605 u79 79),Z2753,(R Z3953 u78 78)⟩,⟨(R u80 (R u76 Z604 76) 80),(R (R Z1842 u44 44) u52 52),(R u121 Z2942 121),Z4051⟩,⟨Z1001,(R u121 Z2093 121),Z3328,Z4154⟩,⟨(R u121 Z1271 121),(R u48 (R u47 Z2390 47) 48),Z3759,(R u121 Z1271 121)⟩⟩,⟨⟨Z258,Z1712,Z2801,(R Z3973 u79 79)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R Z1888 u5 5) 37),(R u121 Z3132 121),Z4084⟩,⟨(R u85 Z1062 85),(R Z2166 u122 122),Z3496,(R u85 Z1062 85)⟩,⟨(R Z1339 u122 122),Z2583,Z3792,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1496,Z2675,Z3878⟩,⟨Z478,Z1763,Z2854,Z4010⟩,⟨Z928,(R u101 Z1941 101),(R Z3207 u122 122),(R Z4111 u60 60)⟩,⟨(R u21 Z1130 21),(R u76 Z2264 76),Z3579,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1551 u78 78),Z2691,(R Z3914 u72 72)⟩,⟨(R u76 Z541 76),Z1808,Z2910,Z4034⟩,⟨Z969,(R u48 Z2029 48),(R u96 Z3299 96),Z4132⟩,⟨(R u96 Z1213 96),Z2361,Z3670,(R u96 Z1213 96)⟩⟩,⟨⟨(R u65 Z129 65),(R u96 (R u80 Z1646 80) 96),Z2768,(R Z3959 u78 78)⟩,⟨Z619,Z1848,Z3095,Z4055⟩,⟨Z1018,(R u121 Z2106 121),Z3337,Z4160⟩,⟨Z1296,(R u48 (R u47 Z2437 47) 48),Z3764,Z1296⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),Z1727,Z2806,(R Z3977 u79 79)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1892 101),(R u121 Z3144 121),Z4090⟩,⟨(R u85 Z1069 85),Z2170,Z3512,(R u85 Z1069 85)⟩,⟨(R Z1363 u59 59),(R Z2592 u122 122),Z3826,(R Z1363 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1510,Z2679,Z3882⟩,⟨(R u76 Z489 76),Z1773,Z2863,Z4015⟩,⟨Z933,(R u47 (R u37 Z1969 37) 47),(R (R Z3233 u59 59) u64 64),Z4116⟩,⟨(R u21 Z1144 21),(R u101 Z2311 101),Z3635,(R u21 Z1144 21)⟩⟩,⟨⟨Z87,Z1571,Z2695,(R Z3942 u78 78)⟩,⟨(R u76 Z548 76),Z1812,(R u57 Z2925 57),Z4040⟩,⟨Z980,Z2049,(R u96 Z3308 96),Z4144⟩,⟨Z1221,(R (R Z2379 u78 78) u112 112),Z3712,Z1221⟩⟩,⟨⟨Z148,(R u37 (R u1 Z1666 1) 37),Z2790,(R Z3963 u79 79)⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z1856,(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z4062 u60 60)⟩,⟨(R Z1036 u92 92),(R (R Z2140 u44 44) u58 58),Z3372,Z4164⟩,⟨(R Z1312 u58 58),(R u121 Z2516 121),Z3780,(R Z1312 u58 58)⟩⟩,⟨⟨(R u65 Z434 65),Z1749,Z2815,Z3982⟩,⟨Z901,(R u101 Z1898 101),Z3166,(R Z4097 u60 60)⟩,⟨(R u21 Z1080 21),Z2211,Z3524,(R u21 Z1080 21)⟩,⟨Z1381,(R (R Z2616 u52 52) u59 59),Z3830,Z1381⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1520,Z2683,(R (R Z3897 u72 72) u79 79)⟩,⟨(R u76 Z501 76),Z1785,Z2886,Z4021⟩,⟨Z943,(R u101 Z1987 101),(R (R Z3260 u111 111) u123 123),Z4123⟩,⟨(R u85 Z1166 85),Z2335,Z3652,(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u96 Z1586 96),(R u37 (R u21 Z2719 21) 37),(R Z3948 u78 78)⟩,⟨(R u80 (R u76 Z592 76) 80),Z1818,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4046⟩,⟨Z984,(R u57 Z2067 57),Z3322,Z4150⟩,⟨(R u57 Z1239 57),(R u48 (R u47 Z2386 47) 48),Z3718,(R u57 Z1239 57)⟩⟩,⟨⟨(R u76 Z176 76),(R u101 (R u65 Z1692 65) 101),Z2795,(R Z3968 u79 79)⟩,⟨(R Z697 u16 16),Z1866,(R u57 Z3111 57),Z4080⟩,⟨(R Z1041 u92 92),Z2150,Z3454,(R Z1041 u92 92)⟩,⟨Z1331,(R (R Z2563 u52 52) u58 58),Z3786,Z1331⟩⟩,⟨⟨(R u65 Z447 65),Z1754,Z2839,Z3992⟩,⟨Z920,(R u37 Z1915 37),(R (R Z3181 u58 58) u64 64),Z4101⟩,⟨(R u85 Z1104 85),(R (R Z2221 u111 111) u123 123),Z3566,(R u85 Z1104 85)⟩,⟨(R (R Z1391 u92 92) u123 123),Z2630,Z3854,(R (R Z1391 u92 92) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1475 85),(R Z2645 u123 123),Z3875⟩,⟨Z469,Z1760,Z2850,Z4002⟩,⟨Z925,(R u101 Z1937 101),Z3200,Z4107⟩,⟨(R u85 Z1111 85),Z2257,Z3574,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z44 1),(R u96 Z1539 96),Z2688,(R Z3907 u72 72)⟩,⟨Z531,Z1799,Z2900,Z4030⟩,⟨Z957,(R u48 Z2022 48),(R u96 Z3294 96),Z4129⟩,⟨Z1182,(R u48 Z2345 48),Z3661,Z1182⟩⟩,⟨⟨(R u65 Z125 65),(R u96 (R u80 Z1635 80) 96),Z2764,(R Z3954 u78 78)⟩,⟨(R u76 Z606 76),(R (R Z1843 u44 44) u52 52),(R u121 Z2943 121),Z4052⟩,⟨(R Z1011 u52 52),(R u121 Z2096 121),Z3331,(R Z4156 u60 60)⟩,⟨(R u121 Z1274 121),(R u48 (R u47 Z2391 47) 48),Z3760,(R u121 Z1274 121)⟩⟩,⟨⟨Z261,Z1723,Z2802,(R Z3974 u79 79)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1889 101),(R u121 Z3137 121),Z4087⟩,⟨(R u85 Z1065 85),(R Z2167 u122 122),Z3501,(R u85 Z1065 85)⟩,⟨(R (R Z1340 u92 92) u122 122),(R Z2588 u122 122),Z3810,(R (R Z1340 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1500,Z2676,Z3879⟩,⟨Z479,Z1765,Z2855,(R Z4011 u60 60)⟩,⟨Z929,Z1957,(R Z3209 u122 122),Z4112⟩,⟨(R u21 Z1131 21),(R u76 Z2265 76),Z3613,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1553,Z2692,(R (R Z3915 u60 60) u72 72)⟩,⟨(R u76 Z542 76),Z1809,Z2911,Z4036⟩,⟨Z970,Z2030,Z3301,Z4141⟩,⟨Z1215,Z2372,Z3707,Z1215⟩⟩,⟨⟨(R u65 Z130 65),(R u96 (R u80 Z1648 80) 96),Z2770,(R Z3960 u78 78)⟩,⟨Z621,Z1850,(R (R Z3099 u122 122) u123 123),Z4057⟩,⟨Z1019,Z2112,Z3339,Z4161⟩,⟨Z1300,(R (R u48 (R (R Z2461 u16 16) u44 44) 48) u64 64),Z3775,Z1300⟩⟩,⟨⟨Z308,Z1729,Z2811,(R (R Z3978 u60 60) u79 79)⟩,⟨Z883,(R u101 Z1894 101),(R u121 Z3150 121),Z4092⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u47 Z2188 47),Z3515,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R Z1364 u59 59),(R Z2593 u122 122),Z3827,(R Z1364 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1517,Z2680,Z3883⟩,⟨Z495,Z1774,(R (R Z2880 u52 52) u64 64),Z4016⟩,⟨Z934,(R u37 Z1970 37),Z3252,Z4120⟩,⟨(R u85 Z1156 85),(R u101 Z2320 101),Z3639,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u96 Z1580 96),Z2696,(R Z3943 u78 78)⟩,⟨Z554,Z1813,(R u57 Z2926 57),Z4042⟩,⟨Z981,(R (R Z2059 u72 72) u112 112),Z3317,(R Z4145 u60 60)⟩,⟨(R u96 Z1223 96),(R (R Z2381 u78 78) u112 112),Z3713,(R u96 Z1223 96)⟩⟩,⟨⟨Z151,(R u37 (R u1 Z1672 1) 37),Z2791,(R Z3964 u79 79)⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z1859,(R (R Z3104 u92 92) u122 122),Z4063⟩,⟨(R Z1037 u92 92),(R (R Z2141 u44 44) u58 58),Z3399,(R Z4165 u60 60)⟩,⟨(R Z1313 u58 58),Z2541,Z3782,(R Z1313 u58 58)⟩⟩,⟨⟨(R u65 Z437 65),Z1750,Z2832,Z3984⟩,⟨Z903,(R u101 Z1901 101),Z3178,(R Z4098 u60 60)⟩,⟨(R u21 Z1082 21),(R (R Z2217 u111 111) u123 123),Z3525,(R u21 Z1082 21)⟩,⟨Z1384,(R (R Z2618 u52 52) u59 59),Z3833,Z1384⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u96 Z1527 96),Z2684,(R Z3899 u72 72)⟩,⟨Z505,Z1787,Z2887,Z4022⟩,⟨Z944,(R u101 Z1996 101),(R (R Z3262 u111 111) u123 123),Z4125⟩,⟨(R u85 Z1168 85),Z2336,Z3653,(R u85 Z1168 85)⟩⟩,⟨⟨Z113,(R u96 Z1588 96),(R u101 (R u85 Z2736 85) 101),(R Z3949 u78 78)⟩,⟨(R u76 Z595 76),Z1822,(R u121 Z2939 121),(R Z4047 u60 60)⟩,⟨Z985,(R u57 Z2070 57),Z3323,(R Z4151 u60 60)⟩,⟨(R u57 Z1245 57),(R u48 (R u47 Z2387 47) 48),Z3722,(R u57 Z1245 57)⟩⟩,⟨⟨(R u76 Z181 76),(R u101 (R u65 Z1698 65) 101),Z2796,(R Z3969 u79 79)⟩,⟨Z736,Z1868,(R u57 Z3112 57),Z4081⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2152,Z3456,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R Z1336 u92 92) u122 122),(R (R Z2565 u52 52) u58 58),Z3787,(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z450 65),Z1755,Z2840,Z3994⟩,⟨Z921,(R u101 Z1932 101),(R Z3183 u58 58),Z4102⟩,⟨(R u85 Z1106 85),(R (R Z2222 u111 111) u123 123),Z3568,(R u85 Z1106 85)⟩,⟨(R (R Z1392 u92 92) u123 123),Z2639,Z3861,(R (R Z1392 u92 92) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1482 85),(R Z2646 u123 123),Z3876⟩,⟨Z476,Z1761,Z2851,Z4004⟩,⟨Z926,(R u101 Z1939 101),(R Z3205 u122 122),Z4108⟩,⟨(R u85 Z1112 85),(R u76 Z2258 76),Z3577,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z64 65),(R u96 Z1541 96),Z2689,(R Z3908 u72 72)⟩,⟨Z532,Z1800,Z2907,(R Z4031 u60 60)⟩,⟨Z967,(R u48 Z2025 48),Z3295,(R Z4130 u60 60)⟩,⟨Z1189,Z2347,Z3665,Z1189⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1636 96),Z2765,(R Z3955 u78 78)⟩,⟨(R u80 (R u76 Z609 76) 80),(R (R Z1844 u44 44) u52 52),(R u121 Z2944 121),Z4053⟩,⟨(R Z1013 u52 52),(R u121 Z2100 121),Z3333,(R Z4157 u60 60)⟩,⟨(R u121 Z1277 121),(R u48 (R u47 Z2392 47) 48),Z3761,(R u121 Z1277 121)⟩⟩,⟨⟨Z262,Z1724,Z2803,(R Z3975 u79 79)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1890 101),(R u121 Z3138 121),Z4088⟩,⟨(R u85 Z1066 85),(R Z2168 u122 122),Z3508,(R u85 Z1066 85)⟩,⟨Z1341,(R Z2589 u122 122),Z3823,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1506,Z2677,Z3880⟩,⟨(R Z480 u12 12),Z1770,Z2856,(R Z4012 u60 60)⟩,⟨Z930,(R u37 Z1959 37),(R Z3210 u122 122),Z4113⟩,⟨(R u21 Z1133 21),(R u76 Z2269 76),Z3620,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1565,Z2693,(R Z3917 u72 72)⟩,⟨(R u76 Z546 76),Z1810,(R u57 Z2923 57),Z4037⟩,⟨Z971,(R u48 Z2031 48),(R u96 Z3303 96),Z4142⟩,⟨(R u96 Z1217 96),(R (R Z2377 u78 78) u112 112),Z3708,(R u96 Z1217 96)⟩⟩,⟨⟨Z139,(R u96 (R u80 Z1652 80) 96),Z2771,(R Z3961 u79 79)⟩,⟨Z622,Z1853,(R (R (R Z3100 u92 92) u122 122) u123 123),Z4058⟩,⟨Z1028,Z2117,Z3341,(R Z4162 u60 60)⟩,⟨(R Z1310 u58 58),Z2488,Z3776,(R Z1310 u58 58)⟩⟩,⟨⟨(R Z379 u16 16),Z1732,Z2812,(R Z3979 u79 79)⟩,⟨Z898,(R u101 Z1895 101),Z3155,Z4095⟩,⟨Z1076,(R (R Z2194 u44 44) u59 59),Z3517,Z1076⟩,⟨(R Z1365 u59 59),Z2594,Z3828,(R Z1365 u59 59)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1518,Z2681,Z3885⟩,⟨(R u76 Z499 76),Z1775,(R (R Z2884 u52 52) u64 64),Z4018⟩,⟨Z936,(R u47 (R u37 Z1972 37) 47),(R (R Z3258 u111 111) u123 123),(R Z4121 u60 60)⟩,⟨(R u85 Z1157 85),(R Z2325 u111 111),Z3641,(R u85 Z1157 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u96 Z1583 96),(R u37 (R u21 Z2710 21) 37),(R Z3944 u78 78)⟩,⟨Z558,Z1814,(R u57 Z2927 57),Z4043⟩,⟨Z982,(R (R Z2061 u72 72) u112 112),Z3318,Z4146⟩,⟨(R u96 Z1226 96),(R u48 (R u47 Z2383 47) 48),Z3715,(R u96 Z1226 96)⟩⟩,⟨⟨Z160,(R u37 (R u1 Z1677 1) 37),Z2792,(R Z3965 u79 79)⟩,⟨Z688,Z1860,Z3105,Z4064⟩,⟨(R Z1039 u92 92),(R Z2142 u58 58),Z3412,(R Z4166 u60 60)⟩,⟨(R Z1314 u58 58),Z2548,Z3783,(R Z1314 u58 58)⟩⟩,⟨⟨(R u65 Z441 65),Z1752,Z2837,Z3986⟩,⟨Z904,(R u101 (R Z1904 u69 69) 101),(R (R Z3179 u58 58) u64 64),Z4099⟩,⟨(R u21 Z1086 21),(R (R Z2219 u111 111) u123 123),Z3563,(R u21 Z1086 21)⟩,⟨(R (R Z1389 u92 92) u123 123),(R (R Z2619 u52 52) u59 59),Z3835,(R (R Z1389 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u96 Z1530 96),Z2685,(R Z3901 u72 72)⟩,⟨Z512,Z1796,Z2888,Z4023⟩,⟨Z945,(R Z2009 u111 111),(R (R Z3263 u111 111) u123 123),Z4126⟩,⟨(R u85 Z1170 85),(R u48 Z2341 48),Z3654,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1592,(R u101 (R u85 Z2742 85) 101),(R Z3950 u78 78)⟩,⟨(R u80 (R u76 Z598 76) 80),(R (R Z1839 u44 44) u52 52),(R u121 Z2940 121),Z4048⟩,⟨Z988,(R u57 Z2074 57),Z3325,Z4152⟩,⟨(R u121 Z1265 121),(R u48 (R u47 Z2388 47) 48),Z3756,(R u121 Z1265 121)⟩⟩,⟨⟨(R u76 Z182 76),(R u101 (R u65 Z1703 65) 101),Z2797,(R Z3970 u79 79)⟩,⟨(R u47 Z737 47),Z1869,(R u57 Z3118 57),Z4082⟩,⟨(R u85 Z1060 85),Z2154,Z3458,(R u85 Z1060 85)⟩,⟨(R (R Z1337 u92 92) u122 122),(R (R Z2567 u52 52) u58 58),Z3789,(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨Z455,Z1756,Z2841,Z3996⟩,⟨Z922,(R u101 Z1933 101),(R (R Z3184 u58 58) u64 64),Z4103⟩,⟨(R u85 Z1107 85),Z2251,Z3569,(R u85 Z1107 85)⟩,⟨(R Z1393 u123 123),(R Z2641 u123 123),Z3866,(R Z1393 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1488 85),Z2674,Z3877⟩,⟨Z477,Z1762,Z2853,Z4008⟩,⟨Z927,(R u101 Z1940 101),(R Z3206 u122 122),Z4110⟩,⟨Z1129,(R u76 Z2259 76),Z3578,Z1129⟩⟩,⟨⟨(R u65 Z65 65),Z1544,Z2690,(R Z3913 u72 72)⟩,⟨(R Z534 u12 12),Z1801,Z2909,Z4033⟩,⟨Z968,(R u48 Z2028 48),(R u96 Z3297 96),Z4131⟩,⟨Z1201,Z2348,Z3668,Z1201⟩⟩,⟨⟨(R u65 Z128 65),(R u96 (R u80 Z1642 80) 96),Z2767,(R (R Z3958 u60 60) u78 78)⟩,⟨(R (R u76 Z615 76) u92 92),Z1847,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4054⟩,⟨(R Z1014 u52 52),(R u121 Z2102 121),Z3335,Z4159⟩,⟨Z1288,(R u47 Z2401 47),Z3763,Z1288⟩⟩,⟨⟨(R Z270 u5 5),Z1726,Z2804,(R Z3976 u79 79)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1891 101),(R u121 Z3143 121),Z4089⟩,⟨(R u85 Z1068 85),(R Z2169 u122 122),Z3509,(R u85 Z1068 85)⟩,⟨Z1349,(R Z2591 u122 122),Z3825,Z1349⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1507,Z2678,Z3881⟩,⟨(R u76 Z488 76),Z1771,Z2859,Z4014⟩,⟨Z932,(R u37 Z1961 37),Z3211,Z4114⟩,⟨(R u21 Z1142 21),(R u101 Z2310 101),Z3632,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z71 65),Z1566,Z2694,(R (R Z3940 u78 78) u79 79)⟩,⟨(R u76 Z547 76),Z1811,(R u57 Z2924 57),Z4038⟩,⟨Z972,Z2043,(R u96 Z3305 96),Z4143⟩,⟨(R u96 Z1219 96),(R (R Z2378 u78 78) u112 112),Z3710,(R u96 Z1219 96)⟩⟩,⟨⟨Z141,(R u96 (R Z1654 u92 92) 96),Z2777,(R Z3962 u79 79)⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z1854,(R (R (R Z3101 u92 92) u122 122) u123 123),Z4061⟩,⟨Z1031,(R (R Z2138 u44 44) u58 58),Z3349,Z4163⟩,⟨(R Z1311 u58 58),(R u57 Z2490 57),Z3778,(R Z1311 u58 58)⟩⟩,⟨⟨(R u1 Z408 1),Z1734,Z2813,(R Z3980 u79 79)⟩,⟨Z899,(R u101 Z1896 101),Z3158,Z4096⟩,⟨(R u21 Z1078 21),Z2205,Z3521,(R u21 Z1078 21)⟩,⟨(R Z1367 u59 59),(R (R Z2615 u52 52) u59 59),Z3829,(R Z1367 u59 59)⟩⟩⟩,⟨⟨⟨Z35,Z1519,Z2682,Z3886⟩,⟨(R u76 Z500 76),Z1782,(R (R Z2885 u52 52) u64 64),Z4020⟩,⟨Z941,(R u101 Z1985 101),(R Z3259 u123 123),Z4122⟩,⟨(R u85 Z1159 85),Z2329,Z3645,(R u85 Z1159 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u96 Z1584 96),(R u37 (R u21 Z2716 21) 37),(R Z3945 u78 78)⟩,⟨(R Z564 u79 79),Z1817,(R u57 Z2928 57),Z4044⟩,⟨Z983,Z2064,Z3321,Z4147⟩,⟨Z1235,(R u48 (R u47 Z2385 47) 48),Z3716,Z1235⟩⟩,⟨⟨(R u76 Z175 76),(R u37 (R u1 Z1678 1) 37),Z2794,(R Z3967 u79 79)⟩,⟨(R Z694 u16 16),Z1865,(R u57 Z3106 57),Z4079⟩,⟨(R Z1040 u92 92),(R (R Z2143 u44 44) u58 58),Z3427,Z4167⟩,⟨Z1322,(R (R Z2562 u52 52) u58 58),Z3784,Z1322⟩⟩,⟨⟨(R u65 Z446 65),Z1753,Z2838,Z3991⟩,⟨Z906,(R u37 Z1911 37),(R (R Z3180 u58 58) u64 64),Z4100⟩,⟨(R u85 Z1103 85),(R Z2220 u123 123),Z3564,(R u85 Z1103 85)⟩,⟨(R (R Z1390 u92 92) u123 123),Z2626,Z3841,(R (R Z1390 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1533,Z2686,(R Z3905 u72 72)⟩,⟨Z528,Z1797,Z2889,Z4024⟩,⟨Z954,Z2011,Z3291,Z4127⟩,⟨(R u85 Z1171 85),(R u48 Z2342 48),Z3656,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1597,(R u101 (R u85 Z2746 85) 101),(R Z3951 u78 78)⟩,⟨(R u80 (R u76 Z602 76) 80),(R Z1840 u44 44),(R u121 Z2941 121),Z4049⟩,⟨Z989,(R u57 Z2083 57),Z3327,Z4153⟩,⟨(R u121 Z1268 121),(R u48 (R u47 Z2389 47) 48),Z3758,(R u121 Z1268 121)⟩⟩,⟨⟨(R u76 Z187 76),(R u101 (R u65 Z1704 65) 101),Z2798,(R Z3971 u79 79)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1870,(R u57 Z3124 57),Z4083⟩,⟨(R u85 Z1061 85),(R Z2164 u122 122),Z3491,(R u85 Z1061 85)⟩,⟨(R (R Z1338 u92 92) u122 122),Z2580,Z3791,(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨Z459,Z1757,Z2842,Z3997⟩,⟨Z923,(R u101 Z1934 101),Z3188,Z4104⟩,⟨(R u85 Z1108 85),Z2252,Z3570,(R u85 Z1108 85)⟩,⟨Z1396,(R Z2642 u123 123),Z3873,Z1396⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
