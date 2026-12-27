import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2506854 : Store4 := (node (node (node (node (node (lf 57349) (lf 11879686309) (lf 53332555702301) (lf 3473761)) (node (lf 918828892453707908) (lf 104465887019158) (lf 132506789404841) (lf 126454307012636)) (node (lf 10330320810210796666888) (lf 106115691421857) (lf 137454121795762) (lf 15435874371)) (node (lf 123705863954589) (lf 15906480269) (lf 3408153) (lf 123705863954589))) (node (node (lf 78582687194285503361908741) (lf 91277957943850287122137102) (lf 140202833862863) (lf 3539313)) (node (lf 7674638256168252850316) (lf 35738221977629) (lf 16980484301) (lf 11274715176)) (node (lf 981886983818403986) (lf 1459212463857246274) (lf 140754468831420) (lf 15033368672)) (node (lf 303139) (lf 8781650092566125265038) (lf 3195179) (lf 303139))) (node (node (lf 13355786375) (lf 62126769446957) (lf 1153045214564909264) (lf 3539327)) (node (lf 29138736029701) (lf 69823350956091) (lf 140203907735727) (lf 548916)) (node (lf 846763051944411276) (lf 8486466157489704943750) (lf 141304358772929) (lf 17046683768)) (node (lf 88859811084653856798556166) (lf 16175079633) (lf 3211583) (lf 88859811084653856798556166))) (node (node (lf 11342520455) (lf 132503030833297) (lf 1612345848116068390) (lf 10200973336)) (node (lf 47832446984211) (lf 106115691307167) (lf 13577312605488242360368) (lf 131953610063926)) (node (lf 35736342749209) (lf 1679555) (lf 3449251) (lf 35736342749209)) (node (lf 1044931881915957412) (lf 188022797295638) (lf 3244363) (lf 1044931881915957412)))) (node (node (node (lf 1204357) (lf 11611185293) (lf 53332690034775) (lf 3359079)) (node (lf 87420906365063) (lf 1531963) (lf 1908905) (lf 92369580261406)) (node (lf 1261025489527668744) (lf 141300197728433) (lf 1024053) (lf 983107)) (node (lf 123705863954577) (lf 7449747535) (lf 3522841) (lf 123705863954577))) (node (node (lf 11074117765) (lf 12819226791) (lf 140202699514015) (lf 3449251)) (node (lf 1234000593027235859) (lf 95509714816837451367415836) (lf 1957999) (lf 13087604776)) (node (lf 51129505521685) (lf 14295801989) (lf 210015244501054) (lf 15436021862)) (node (lf 29139809902597) (lf 53331750395921) (lf 3326251) (lf 29139809902597))) (node (node (lf 1122313) (lf 62126769446929) (lf 1153045214162190496) (lf 92368640737296)) (node (lf 117108525703317) (lf 35738356146207) (lf 140203773255855) (lf 15033172020)) (node (lf 88521357615255) (lf 15638077577) (lf 1157564759124345056) (lf 88521357615255)) (node (lf 100616656707719) (lf 14430150867) (lf 3408193) (lf 100616656707719))) (node (node (lf 11342520453) (lf 132504104607889) (lf 1071984270166769830) (lf 10201423896)) (node (lf 100615582834835) (lf 140200551866551) (lf 9445818464107210014928) (lf 13087801408)) (node (lf 18143888220177) (lf 1794243) (lf 3383707) (lf 18143888220177)) (node (lf 10994736881380318609442) (lf 999917878962077846) (lf 3178833) (lf 10994736881380318609442)))) (node (node (node (lf 1597587) (lf 15906218125) (lf 53332690001951) (lf 3342701)) (node (lf 113810124955783) (lf 12819341499) (lf 1958123) (lf 13087522846)) (node (lf 972865490711117960) (lf 9445602264933595480224) (lf 16980599003) (lf 17047249022)) (node (lf 106113677893777) (lf 14027448519) (lf 3490077) (lf 106113677893777))) (node (node (lf 13221798021) (lf 8781505959783715618958) (lf 9371954918370892693662) (lf 3187075)) (node (lf 10403111059) (lf 106115557073053) (lf 69826572574767) (lf 126455112319016)) (node (lf 85837127663781805736280084) (lf 1630279) (lf 1153061709118554302) (lf 983147)) (node (lf 11342749829) (lf 15101206735) (lf 3391797) (lf 11342749829))) (node (node (lf 22541666164741) (lf 132503030849705) (lf 129757943185572) (lf 13087408144)) (node (lf 1237015) (lf 69823216672799) (lf 1974385) (lf 16107044916)) (node (lf 8191210140627843104918) (lf 1044949476048404616) (lf 3187075) (lf 8191210140627843104918)) (node (lf 127005875364007) (lf 118761551708356) (lf 3522881) (lf 127005875364007))) (node (node (lf 11342651529) (lf 102266796662930) (lf 62129454243881) (lf 138548666662936)) (node (lf 100615985488019) (lf 140200551833759) (lf 9445818464106941382832) (lf 12885778496)) (node (lf 53330676293661) (lf 7315529805) (lf 3178765) (lf 53330676293661)) (node (lf 1417261) (lf 14564368537) (lf 3490135) (lf 1417261)))) (node (node (node (lf 1409359877) (lf 4228243495) (lf 52232909938719) (lf 3342703)) (node (lf 82209907429036952849072140) (lf 35738222026805) (lf 16980517101) (lf 10604183582)) (node (lf 87421711769747) (lf 581699) (lf 140754468946156) (lf 15772336214)) (node (lf 123705863905425) (lf 16040714439) (lf 3227943) (lf 123705863905425))) (node (node (lf 4764917767) (lf 62126769446959) (lf 1585320401457348688) (lf 3383707)) (node (lf 29138736029715) (lf 864795044787617948) (lf 110621361574202983892762670) (lf 138549740404776)) (node (lf 103914386137229) (lf 15503843527) (lf 141304359002353) (lf 16107110512)) (node (lf 30239321546759) (lf 15101206733) (lf 3424567) (lf 30239321546759))) (node (node (lf 84122371432583) (lf 97318390276241) (lf 1892455) (lf 139647641436176)) (node (lf 47830836387863) (lf 140200686117051) (lf 62129454063665) (lf 105565330604086)) (node (lf 1318945) (lf 745549) (lf 3260675) (lf 1318945)) (node (lf 10920940892388331929636) (lf 118761551593620) (lf 3293511) (lf 10920940892388331929636))) (node (node (lf 95118293082253) (lf 170428463505430) (lf 16175145191) (lf 10469408796)) (node (lf 7896026202252887867526) (lf 1441187619047702560) (lf 2056371) (lf 138551351017536)) (node (lf 53330676293649) (lf 15906513101) (lf 3522833) (lf 53330676293649)) (node (lf 4094009381) (lf 16846151899) (lf 3318163) (lf 4094009381))))) (node (node (node (node (lf 155653) (lf 12685025453) (lf 68725987057693) (lf 3490145)) (node (lf 1171471) (lf 100617260679318) (lf 15638257833) (lf 131951865233436)) (node (lf 1261025489527685140) (lf 141300197744817) (lf 1024121) (lf 15436636262)) (node (lf 88521357598865) (lf 1062963875027648652) (lf 3424537) (lf 88521357598865))) (node (node (lf 9463472261) (lf 11879702695) (lf 123710025097375) (lf 3252619)) (node (lf 7674638256168252850312) (lf 35738221912093) (lf 16980484269) (lf 100066832859176)) (node (lf 981886983952621714) (lf 14295867589) (lf 2089087) (lf 139653010145376)) (node (lf 319523) (lf 1712209) (lf 3244331) (lf 319523))) (node (node (lf 11208417415) (lf 35737416572945) (lf 1013431976446263456) (lf 83572547584016)) (node (lf 83418980840616371454885892) (lf 35738356211759) (lf 132507191861423) (lf 1597492)) (node (lf 846764701413179532) (lf 14564253893) (lf 141304224686305) (lf 139654889193596)) (node (lf 88859811120685952352403462) (lf 15101206673) (lf 3326271) (lf 88859811120685952352403462))) (node (node (lf 92918464454789) (lf 106114751733905) (lf 1071984270166999238) (lf 105563317338136)) (node (lf 47832447049751) (lf 140200686117039) (lf 13577312604388730732592) (lf 12214796342)) (node (lf 53328528793625) (lf 1794253) (lf 3514795) (lf 53328528793625)) (node (lf 8560081976655523119240) (lf 188022327394326) (lf 3260747) (lf 8560081976655523119240)))) (node (node (node (lf 1597573) (lf 15906218149) (lf 69825498701915) (lf 3228009)) (node (lf 113809185431687) (lf 4228358203) (lf 16175145129) (lf 10603626526)) (node (lf 7969714099905612644488) (lf 869299194305052832) (lf 696373) (lf 1597560)) (node (lf 123708011454623) (lf 6375989319) (lf 3293467) (lf 123708011454623))) (node (node (lf 13221601413) (lf 16040452263) (lf 9371954918371161194702) (lf 3473785)) (node (lf 10134659219) (lf 106115557187741) (lf 69826572574823) (lf 116559507521576)) (node (lf 51131384602653) (lf 1613957) (lf 1720444884026638398) (lf 139653412798566)) (node (lf 10773096719422698307588) (lf 62128917192721) (lf 3522863) (lf 10773096719422698307588))) (node (node (lf 13745036271623) (lf 91880723694654925561987088) (lf 1892579) (lf 9664102416)) (node (lf 117108257235077) (lf 69823350956079) (lf 9372026984762366017710) (lf 15435874356)) (node (lf 122606352326807) (lf 15638143113) (lf 1157564759124345024) (lf 122606352326807)) (node (lf 127005875314855) (lf 14698586323) (lf 3440961) (lf 127005875314855))) (node (node (lf 92919001391241) (lf 8855301943827497320616) (lf 1071983720075411622) (lf 15771828248)) (node (lf 87421443301511) (lf 140200551866527) (lf 9445818464107210014896) (lf 116561118134336)) (node (lf 35736342732825) (lf 1053962173398220994) (lf 3178761) (lf 35736342732825)) (node (lf 1433773) (lf 14564384981) (lf 3211601) (lf 1433773)))) (node (node (node (lf 106662426886276) (lf 1433647) (lf 69825498701903) (lf 3244399)) (node (lf 113811198828687) (lf 12685107355) (lf 1941613) (lf 117658348077086)) (node (lf 1269787) (lf 1153027620231053472) (lf 16980598971) (lf 131955623329876)) (node (lf 123705863938193) (lf 14966989007) (lf 3522845) (lf 123705863938193))) (node (node (lf 1105927) (lf 1450033) (lf 9371950412022486253726) (lf 3219847)) (node (lf 7748434236364146507923) (lf 139101174472877) (lf 69826438291503) (lf 11275165736)) (node (lf 85837127663781805736280076) (lf 56630687948871) (lf 1153061709118423230) (lf 1925240)) (node (lf 94569275629700) (lf 16174948559) (lf 3506485) (lf 94569275629700))) (node (node (lf 22541666230281) (lf 106114751783057) (lf 127558517031076) (lf 126453501706256)) (node (lf 30238247673875) (lf 96114251522628260181950494) (lf 62129856946257) (lf 983092)) (node (lf 8191210140627843104910) (lf 1044953874094915720) (lf 3195139) (lf 8191210140627843104910)) (node (lf 127005875298439) (lf 118761551708308) (lf 3547567) (lf 127005875298439))) (node (node (lf 6198790635083801870468) (lf 33538661720085) (lf 66527500754985) (lf 139648178307096)) (node (lf 100615985488007) (lf 140200551768223) (lf 9445818463007429755056) (lf 15772155968)) (node (lf 35736342700049) (lf 7315628109) (lf 3211535) (lf 35736342700049)) (node (lf 3288703013) (lf 1794139) (lf 3539287) (lf 3288703013)))) (node (node (node (lf 2483101701) (lf 7449468967) (lf 69825364418591) (lf 3375473)) (node (lf 82209907429036952849072136) (lf 35738222026781) (lf 16175177933) (lf 139648580960286)) (node (lf 102815008792731) (lf 1614019) (lf 1153060609606910140) (lf 14362280022)) (node (lf 123708011454617) (lf 13893165199) (lf 3309863) (lf 123708011454617))) (node (node (lf 4765048839) (lf 35737416605737) (lf 1585320401457348640) (lf 3441023)) (node (lf 46730922074131) (lf 1564735) (lf 140203907735783) (lf 139649252048936)) (node (lf 720662262378037388) (lf 13893165191) (lf 141304359002337) (lf 138554572243056)) (node (lf 56628540153895) (lf 16174948557) (lf 3506487) (lf 56628540153895))) (node (node (lf 92918464454791) (lf 132503030833321) (lf 61029808136231) (lf 85772107743256)) (node (lf 30238247673863) (lf 106115691372719) (lf 13577312605488510992464) (lf 13087719478)) (node (lf 18144022470681) (lf 745551) (lf 3293443) (lf 18144022470681)) (node (lf 10920940892388331929608) (lf 1761367) (lf 3342663) (lf 10920940892388331929608))) (node (node (lf 112710479126669) (lf 170427993604118) (lf 1908967) (lf 100066027552796)) (node (lf 7896026205551489900678) (lf 1441187619047604256) (lf 1859795) (lf 139650862661696)) (node (lf 88521357631641) (lf 14027432077) (lf 3391763) (lf 88521357631641)) (node (lf 7315234853) (lf 14967070875) (lf 3375457) (lf 7315234853))))) (node (node (node (node (lf 9518817198302440767492) (lf 15906250925) (lf 105181121517887267174711324) (lf 3514795)) (node (lf 9961593097067841052678) (lf 104465886920854) (lf 1974505) (lf 10469965852)) (node (lf 1261021641035644936) (lf 141300197744801) (lf 991317) (lf 16107044931)) (node (lf 106113677910169) (lf 5436465223) (lf 3473689) (lf 106113677910169))) (node (node (lf 10000343173) (lf 12819243183) (lf 140202833862815) (lf 3375481)) (node (lf 7674638256168252833928) (lf 33538661785629) (lf 139104127393965) (lf 105564391079976)) (node (lf 1286173) (lf 1679557) (lf 210015244632158) (lf 15435915366)) (node (lf 1351717) (lf 62128917192783) (lf 3260715) (lf 1351717))) (node (node (lf 13355901063) (lf 62126769446953) (lf 1153045214564909216) (lf 85771570872336)) (node (lf 117108257235091) (lf 35738356211743) (lf 140203773452495) (lf 14227767348)) (node (lf 1302559) (lf 15638143185) (lf 141304224686273) (lf 1302559)) (node (lf 100617059377319) (lf 16174948497) (lf 3350935) (lf 100617059377319))) (node (node (lf 9731907717) (lf 132504104607913) (lf 1071984270166999206) (lf 13087473688)) (node (lf 47832446984199) (lf 140200686117023) (lf 141303419363565) (lf 139650191573046)) (node (lf 53328528793617) (lf 1695939) (lf 3522821) (lf 53328528793617)) (node (lf 1044931881915957384) (lf 1540282755446259734) (lf 3293515) (lf 1044931881915957384)))) (node (node (node (lf 1204359) (lf 12684992653) (lf 53332690001999) (lf 3178861)) (node (lf 96217938927759) (lf 4094124059) (lf 893035) (lf 100066161770526)) (node (lf 972861642219094152) (lf 1153027620231151792) (lf 25233924200) (lf 16913031292)) (node (lf 88521223381137) (lf 7449731143) (lf 3326235) (lf 88521223381137))) (node (node (lf 11074183301) (lf 16040583343) (lf 8265145767599913156766) (lf 3506553)) (node (lf 10403094675) (lf 139101174472891) (lf 62129856897103) (lf 117659019165736)) (node (lf 51131384569877) (lf 14295867589) (lf 141304358887615) (lf 16107044971)) (node (lf 95119098552453) (lf 12396644407632502292496) (lf 3244337) (lf 95119098552453))) (node (node (lf 22541666164743) (lf 106114751783081) (lf 15906660517) (lf 100065222246416)) (node (lf 117108525670533) (lf 69823350956063) (lf 8855513644349823500462) (lf 876596)) (node (lf 87421577519247) (lf 1044953874766020804) (lf 1157564758318907584) (lf 87421577519247)) (node (lf 127004935774343) (lf 14295916691) (lf 3473729) (lf 127004935774343))) (node (node (lf 10268844169) (lf 12550856883) (lf 1908841) (lf 131951596797976)) (node (lf 100615985504407) (lf 105015642808479) (lf 8892402629997261095088) (lf 123158187999296)) (node (lf 53328528777241) (lf 1679437) (lf 3211529) (lf 53328528777241)) (node (lf 1532077) (lf 15101272277) (lf 3359063) (lf 1532077)))) (node (node (node (lf 1089541) (lf 4228259887) (lf 69825498701855) (lf 3285391)) (node (lf 44532435656713) (lf 9224227824150620029082) (lf 62129722466349) (lf 126454441230366)) (node (lf 10404369013426501156891) (lf 1153027620096835744) (lf 17114816731) (lf 14228062292)) (node (lf 123708011454621) (lf 16040730831) (lf 3522847) (lf 123708011454621))) (node (node (lf 2617319431) (lf 35737416622121) (lf 1843297) (lf 3416479)) (node (lf 1220629) (lf 139101174472861) (lf 110620845065368920025317422) (lf 131952670539816)) (node (lf 85837127663781805736230924) (lf 56630687883271) (lf 1153061708313116862) (lf 17046683755)) (node (lf 1368103) (lf 14027448465) (lf 3522869) (lf 1368103))) (node (node (lf 9739988966106397196292) (lf 132504104607919) (lf 129757540286628) (lf 131951059927056)) (node (lf 47830433718291) (lf 106115691405495) (lf 62129856913457) (lf 16912449588)) (node (lf 8191210140627843072142) (lf 1044953874766004360) (lf 3227907) (lf 8191210140627843072142)) (node (lf 1035923583082487942) (lf 972894631594852500) (lf 3195205) (lf 1035923583082487942))) (node (node (lf 9887797121270329483268) (lf 1387141674136010772) (lf 66528037642281) (lf 86871887822876)) (node (lf 7895918115861830975622) (lf 1581121) (lf 2056419) (lf 131954281152576)) (node (lf 53328528744465) (lf 6241755149) (lf 3293455) (lf 53328528744465)) (node (lf 4094042157) (lf 6376104027) (lf 3178845) (lf 4094042157)))) (node (node (node (lf 2483134469) (lf 4228243471) (lf 140202833862875) (lf 3457393)) (node (lf 6493974569610265067656) (lf 33539064504349) (lf 16175177901) (lf 426019)) (node (lf 120407194837147) (lf 1630403) (lf 140754468946108) (lf 139652339056726)) (node (lf 123708011454609) (lf 16040845519) (lf 3457321) (lf 123708011454609))) (node (node (lf 10134560903) (lf 62125695672361) (lf 1585320401457250336) (lf 3473791)) (node (lf 15944596496389) (lf 35738356244535) (lf 132507192058063) (lf 12214255668)) (node (lf 846764701413228692) (lf 14430036103) (lf 141304359002305) (lf 139654083887216)) (node (lf 56628540203047) (lf 14027432081) (lf 3522871) (lf 56628540203047))) (node (node (lf 9731907719) (lf 106114751766673) (lf 1612349146718330950) (lf 86871619387416)) (node (lf 47830433718279) (lf 106115691372703) (lf 13577312605488510992432) (lf 116560447045686)) (node (lf 53328528793629) (lf 12175328519692063703106) (lf 3326211) (lf 53328528793629)) (node (lf 10920940892388331913224) (lf 52232641372183) (lf 3162443) (lf 10920940892388331913224))) (node (node (lf 112710479093893) (lf 1396149973036613654) (lf 15638257833) (lf 105563585773596)) (node (lf 1253401) (lf 1441187618913386528) (lf 1859763) (lf 14228676692)) (node (lf 88521357631633) (lf 15906480325) (lf 3277077) (lf 88521357631633)) (node (lf 4094009357) (lf 1126021967331868826) (lf 3408225) (lf 4094009357))))) (node (node (node (node (lf 1106053) (lf 12684992677) (lf 1826911) (lf 3539297)) (node (lf 9961593105864873598982) (lf 855784546461073558) (lf 16175145129) (lf 139648446742556)) (node (lf 1261025489527685128) (lf 106115557105825) (lf 991285) (lf 16107724912)) (node (lf 106113677910161) (lf 6376005711) (lf 3490073) (lf 106113677910161))) (node (node (lf 11074084997) (lf 16040468655) (lf 140202699612319) (lf 3424633)) (node (lf 1204243) (lf 95509714830349899919622172) (lf 9298240007368015970476) (lf 11274838056)) (node (lf 33537319477269) (lf 1745093) (lf 210015244632126) (lf 131956831289446)) (node (lf 29140078370853) (lf 62128917192781) (lf 3309867) (lf 29140078370853))) (node (node (lf 7305658333200028598407) (lf 62125695639569) (lf 1153045214564843680) (lf 86871082516496)) (node (lf 117108525670547) (lf 69823350956087) (lf 140203773452463) (lf 14362001460)) (node (lf 86441664369572614550798358) (lf 14564335753) (lf 141304224555201) (lf 86441664369572614550798358)) (node (lf 127005338443943) (lf 8855446076609906966672) (lf 3375425) (lf 127005338443943))) (node (node (lf 10268778629) (lf 132503030800529) (lf 1044962122311188646) (lf 126454038577176)) (node (lf 87421443301523) (lf 105015911309471) (lf 141303419347153) (lf 12885450816)) (node (lf 53330676293663) (lf 1794255) (lf 3547567) (lf 53330676293663)) (node (lf 385069) (lf 1540282755446259734) (lf 3342667) (lf 385069)))) (node (node (node (lf 1597575) (lf 15906349229) (lf 69825498701911) (lf 3309933)) (node (lf 113810124972175) (lf 4228341787) (lf 909419) (lf 105563719991326)) (node (lf 972865490711134344) (lf 1153027620231151776) (lf 17114833147) (lf 17046683715)) (node (lf 123705863938201) (lf 7449862223) (lf 3391773) (lf 123705863938201))) (node (node (lf 13221666949) (lf 16040452239) (lf 9371954918371161194654) (lf 3539321)) (node (lf 12013707411) (lf 139100906021021) (lf 62129856897071) (lf 123156577386536)) (node (lf 85835946946058649289785356) (lf 14295801989) (lf 1153061709118554334) (lf 16108052592)) (node (lf 11611218085) (lf 12396716465226540220432) (lf 3375413) (lf 11611218085))) (node (node (lf 13745036271621) (lf 97318524493969) (lf 129757943185604) (lf 105562780467216)) (node (lf 702645114753925252) (lf 69823216672815) (lf 9372026984762365821102) (lf 1925172)) (node (lf 7010483411371519295630) (lf 972891882010476680) (lf 3162371) (lf 7010483411371519295630)) (node (lf 100617059360903) (lf 1744981) (lf 3506497) (lf 100617059360903))) (node (node (lf 11342585993) (lf 12282388627) (lf 66528037642343) (lf 10201530392)) (node (lf 100615582834823) (lf 140200551833775) (lf 9445818464107209818288) (lf 126456722931776)) (node (lf 53328528777233) (lf 6241787981) (lf 3227913) (lf 53328528777233)) (node (lf 128655344124076) (lf 123709622493337) (lf 3424599) (lf 128655344124076)))) (node (node (node (lf 872488965) (lf 7449485359) (lf 69825364451415) (lf 3309935)) (node (lf 44533509398537) (lf 1548349) (lf 13429788191944845393964) (lf 131951999451166)) (node (lf 10404369013426501148690) (lf 565315) (lf 2072701) (lf 139652204838996)) (node (lf 106113677861009) (lf 14966972615) (lf 3227941) (lf 106113677861009))) (node (node (lf 4764803079) (lf 62125695688745) (lf 53332690051153) (lf 3359103)) (node (lf 15944596496403) (lf 139100905906333) (lf 110621361578709332567638062) (lf 11275272232)) (node (lf 88521223397525) (lf 12027736546106338197510) (lf 1148555359906676926) (lf 17047576702)) (node (lf 56628003282983) (lf 123709085573265) (lf 3359031) (lf 56628003282983))) (node (node (lf 9740061023700435124228) (lf 106114751766697) (lf 129757942939812) (lf 9664659472)) (node (lf 30238650343447) (lf 106115691405471) (lf 62129856716849) (lf 17046683700)) (node (lf 8191210140077751713934) (lf 647245) (lf 3252619) (lf 8191210140077751713934)) (node (lf 1384489) (lf 117112082825364) (lf 3227975) (lf 1384489))) (node (node (lf 86321394720901) (lf 170428463505446) (lf 1621361843598311464) (lf 92369446043676)) (node (lf 7896026205551489900690) (lf 1441187619047702576) (lf 2056403) (lf 12885884992)) (node (lf 53330676293657) (lf 14027432133) (lf 3457297) (lf 53330676293657)) (node (lf 7315267629) (lf 6241869851) (lf 3277149) (lf 7315267629)))) (node (node (node (lf 2483200005) (lf 7449600047) (lf 123710025195679) (lf 3482023)) (node (lf 7674566190327676371080) (lf 35738221977645) (lf 139104396091565) (lf 983075)) (node (lf 120409073885339) (lf 1728707) (lf 139105000063164) (lf 126458870415456)) (node (lf 8264866511433774596240) (lf 16040714383) (lf 3522857) (lf 8264866511433774596240))) (node (node (lf 11208302727) (lf 35737416605713) (lf 1585320401323032608) (lf 3506559)) (node (lf 29139004497941) (lf 35738356244511) (lf 132507192058031) (lf 12885426228)) (node (lf 846764701413228684) (lf 15503777927) (lf 141304358904001) (lf 16912449656)) (node (lf 56628540137479) (lf 123709085556881) (lf 3277117) (lf 56628540137479))) (node (node (lf 10268778631) (lf 132504104607917) (lf 1612349146718330918) (lf 92369177608216)) (node (lf 47832447000599) (lf 140200686117047) (lf 13577312605488510795824) (lf 126456051843126)) (node (lf 18144022437905) (lf 1695949) (lf 3350935) (lf 18144022437905)) (node (lf 97318121824393) (lf 188022797295686) (lf 3195211) (lf 97318121824393))) (node (node (lf 918828891648401540) (lf 104465887019174) (lf 16175145191) (lf 13087506460)) (node (lf 18143619751945) (lf 106115691421873) (lf 1728691) (lf 14362894422)) (node (lf 106113677910173) (lf 13758931085) (lf 3375385) (lf 106113677910173)) (node (lf 7315365933) (lf 53332555816989) (lf 3440993) (lf 7315365933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d16199840d07bd 0x17fa3a3c2970a3d 0x7ba3a4c5830c52 0x112216cc2d905c6) (w 0xdfc03f45418a82 0x1d3620883e48e97 0x16da3a7c6390bd9 0x9e42bf87518c72)) (q (w 0x13f423247538206 0x1d5e06f81028eab 0x14623acc4ab0a4d 0x1d76288875b8932) (w 0x4ec0a182930245 0x1d7e3a7857e8247 0x18ec294476187c2 0xdaa2b0c5ef0ac2))) (q (q (w 0x9e23b1c423083e 0x143c28c476581c6 0x1da631c86368ecf 0x1d323b5c56107c1) (w 0x126436a474d81b2 0xb840f7476d8da2 0x614087476f85ae 0x19bc1f887148ee3)) (q (w 0x163e31a858e8ee7 0xfc436245fd8bfa 0x143c29e851c8eeb 0x1a640c586f68eef) (w 0x143c28e47798e42 0x1df631c85fa8ef7 0x1e0621e877f8c6e 0x1bda3c1c2e50a65)))) (q (q (q (w 0x1e1639f87410a7a 0xa023c3c2f10509 0xfc4375478985e2 0x1e2e244844e8dd7) (w 0xf7c3bec77d0bd9 0x1e3e0e584668f1b 0x173c301c6050c05 0x1e2436c4791887a)) (q (w 0x158c31f47938df6 0x1e5e19183d08f2b 0x14a236ec3f10db9 0x18e42e34799858e) (w 0x1e7629d877a8f37 0x7ba3cfc7510b8d 0x124c28f47a184ae 0x1e9631c861a8f47))) (q (q (w 0x16423d3c4990a41 0x17e42f245918ac6 0x1ea60f4835d0b4e 0x1eae0c282e50625) (w 0x16a60f4855f0b51 0xb743d6c1c90509 0x1ec628981ee8f5f 0x1ece33c80c90d89)) (q (w 0x4a3dac6350b61 0x9bc009470b8e16 0x1ee60e282848f6f 0x18da174c2e903dd) (w 0x18a4313479b8f36 0xc523ddc5cb0c4f 0x18223dec2650a8a 0x13fc14146098c72))))) (q (q (q (q (w 0x16cc2c8812e8c73 0x1f0624c84ea8f7f 0x7a23dfc7bf04e9 0x1e9431b45a78b4e) (w 0xcfc3db82828c6f 0x96c27947a58396 0xbc40aa47b7893e 0x15a42f683e08f87)) (q (w 0x10f43e3c5fb0f8b 0x1a4634880128f93 0x7923e4c40f0f91 0xbe23e5c48b04ca) (w 0xc9c1ea479f8f3e 0x1f360ac82fc87ab 0x10aa3e7c2c704ed 0xc9c22943fb87f6))) (q (q (w 0x17be31485ee8fa3 0x1f561ef87d38c76 0x1f5e0b382cd05f5 0x17b62b485ed07bd) (w 0x16e23ecc50f0a5d 0x9dc2dcc63b0c52 0x82c25347db8a52 0x10f2253c44f08a6)) (q (w 0x16dc13d47dd8c06 0x103c1ef45698ad2 0x1f7e08e83fc8b6f 0x7ba3f0c4a1089d) (w 0x1572157c2af056e 0x9b4280455d8abe 0x1f8e30285f08abf 0xa043f2c2bb0a51)))) (q (q (q (w 0x1fa613681ee8fcf 0x10ea3c6c78d0875 0x16ec13d47eb82ee 0x16222b1c5f10ac6) (w 0xeac21e45898ace 0x155c2aa80048fdb 0x155e08d81508aab 0x18623f7c053020d)) (q (w 0x1fa414047f18b52 0x159c2cf47f383a2 0x16f62b385bc8b3f 0x71c0f747f584ee) (w 0x4fe08d813e8fef 0xc2a2b3c5670b69 0x168c0f445b584c6 0x1fe615d85368b47))) (q (q (w 0x18722f0c5e106b9 0x1806300861d8c3e 0x1fee28a84270fbd 0x16c62d886350b01) (w 0x19f23fec4a308a1 0x123ffc17702da 0xc2a2a7c5510a9e 0x158c1f1455185ba)) (q (w 0x167630f859c9003 0x1e5429248038b0a 0x3441f245f18be2 0x201606d81068f2b) (w 0xdaa403c1870615 0x18a42c14809823a 0x18a608185cb0b07 0x1fc2405c50f0a61)))))) (q (q (q (q (q (w 0x14a410f84b50582 0x171c17e47f18a4a 0x203e1978452901b 0x422408c2f10a6d) (w 0x46409e48138182 0xf943be843c902b 0x205e19783d88efb 0x55240cc32707a1)) (q (w 0x1aea40dc10701a2 0x2ca40ec6ad081e 0x9bc059c0c70232 0xf341e9481f879a) (w 0x149431b84dc9043 0x5441cd88088c6f 0x1d8e18e876302aa 0xbf2404c49309b9))) (q (q (w 0xb3429446298c52 0x97416c48238836 0x28a412c30f062a 0x12ac2924827811a) (w 0x2400380f49053 0xaac15881ee8013 0xac631985d48557 0x50a2eac399099d)) (q (w 0x112c232482b8412 0xa0411481d4905b 0x1122417c4ff0c72 0x9743b748318772) (w 0x8c2419c30f062a 0x97c0f74835811a 0xc3c18a82d505b6 0x6d41988466906f)))) (q (q (q (w 0x20ee0e8827e9073 0xf8241ec11b0529 0x124c22a47d38fa6 0x210624c851a907f) (w 0x19622aec55d0009 0x552421c73d048e 0x2240514845811a 0xba617782e8908f)) (q (w 0x14aa177c22b04fd 0x12ac26e479b8f36 0x91412186549093 0x17462e985d09097) (w 0x208a426c0290285 0xe823e9c41b0fa6 0x3407b484f811e 0x1dbc18940f781f6))) (q (q (w 0xab40f740fb8316 0x89c40548518566 0xb74142485390a2 0x16562e9859490ab) (w 0x215e28c84f508a9 0xd02015c02b0e95 0x12442664341863a 0x132e24884ca899b)) (q (w 0x1752267c491099d 0x123424b44918922 0x70e0d181c2892f 0xc820d1c1a30381) (w 0xc6419b41c1862e 0xc8624784b6862f 0x12d219bc48f0971 0x6840d544b5891e))))) (q (q (q (q (w 0x6ae07987ae8343 0x20ca25bc1810ec5 0xc743d244b9830e 0xc2618488528bab) (w 0x122adc55b0009 0x156400245538aa6 0x862b28020800b 0x7a2054c57b0151)) (q (w 0x16940f445598b42 0x8862d5822083d3 0xd722b2c5dd06b9 0x178c1ae457b8bbe) (w 0x16962f2835c8b43 0x2a21aec5e706b9 0x187c2bb40a98c6a 0x161e30285868aef))) (q (q (w 0x15e22c9c5d30b25 0x174c01045798ba6 0x8862e982208043 0x154a2b2c6310ac9) (w 0x18cc2ac45538c66 0x15ee319857a8ab3 0x165a2b7c6230add 0x188c2cc45978c46)) (q (w 0x16ae31185d68b33 0x122e9c6230c15 0x18540f440058c2a 0x168630a85a083d3) (w 0x162a2bac5f90ae9 0x17e42ec458b8bf2 0x156e2fc855a8baf 0x170a2d2c5f90b49)))) (q (q (q (w 0x17142c645c38b8a 0xd961b280128b1b 0x4a18fc31f0025 0xc74009431b8636) (w 0xd861b08012863b 0x4a1b4c3690025 0x1bf400945c58d52 0x177637480128bb3)) (q (w 0x4a2efc70d0025 0x1c1c00945e38e22 0x179e37f80128bcb 0x4a2fcc6db0025) (w 0x199400946058e06 0x185636180128c17 0x4a30fc6510025 0x441b540138cfe))) (q (q (w 0x2e005836a8023 0xa12007c00f06d5 0xbfc184436b8fe6 0xf34194831e85ff) (w 0x1c2a184c3d307b2 0x1ccc005800f0022 0x3bc074831a8c47 0x18c6162876481d3)) (q (w 0x18ce32085bd04f1 0x13cc289825b0571 0x121c24c85210a32 0x1074210800e8c6b) (w 0x1996107851c8ca3 0xbe233fc2e90501 0xb8c18946a98f76 0xc4a17fc85105fe))))))) (q (q (q (q (q (q (w 0xbfc18746c385b6 0x147410287b085ff 0x143c29946db8a42 0x97412981ee8dd3) (w 0x34e06985548dfb 0xd7237fc40b0a51 0x422381c3a5074e 0x1e8c2714707817a)) (q (w 0x1c4612282fc8e1b 0x1d2e246848f09b9 0x1c2a3b1c5890c41 0x195a3b2c06500ba) (w 0x125a3d1c7330dfa 0x10ea307c5a50c1e 0x70c0ec440b8816 0x1b94172868c8f4b))) (q (q (w 0xb7416f869a8f5f 0x1240ee47af8f5e 0x1fce04780a08f63 0xaa615481e90b7d) (w 0x102a002c0050af9 0x5f433e440b87fe 0xcec1a7457d8c9e 0x214e05b855a9067)) (q (w 0x2c00780110bb9 0x2c00785e290b3 0x194052485b8e6e 0x14f4374485d80ee) (w 0x211e02e884690bf 0x292430c4ab08b9 0x1dc032800b076a 0x219603c809c90c7)))) (q (q (q (w 0x36c06948678112 0x6440bf864681a7 0x21a606b827881b7 0x1c2a435c7690a51) (w 0x14aa436c85d108e 0x17a210ac215042e 0x1c1410bc3af0aca 0xbb441a486f8e5a)) (q (w 0x21c617886e8906b 0x1172002c0050185 0xeba061c38b071e 0xc321acc35b06b2) (w 0x2dc202435b85be 0x16842aa85f70176 0x127c3b740bb8bc2 0xe3e24785248717))) (q (q (w 0x1bd2439c2c10a51 0x1cf243ac5390a7a 0x21d643a86fb0a8a 0x1cec37c853f0e85) (w 0xf241eb453f90ea 0x10f41c485248df3 0xc418d44138826 0x1d0e02688048e77)) (q (w 0x2016084880303b9 0x1eee17e87bb0a19 0x1dea379c6f310b1 0xe2c27948598a72) (w 0x8ec2d3438b8622 0x7442324875846a 0x3c2f34877897e 0x179e38c80110016))))) (q (q (q (q (w 0x14da38cc17d10d9 0x21cc3d4486d89ea 0x160c2e582f890f3 0x21f63b4852a90f7) (w 0x147a3cdc79b05f5 0x1d4413c487f8a26 0x220e17285349103 0x9a41e281870715)) (q (w 0x12a4292438b8a8a 0x118c11581ee910b 0x127c27a851308ce 0x188a443c5210a3a) (w 0x144c28d4889897a 0x223625f84689117 0x216a39dc00f0e75 0x17ea39bc7370022))) (q (q (w 0x200c083485b90fa 0x100c21d480383b6 0x97c12a81ee8807 0x21f63a4843c84bf) (w 0x3c2f2488f8212 0x2202448c72f0022 0x171c17d4881858e 0x1492449c2c71102)) (q (w 0xbcc298477f8efe 0xbb441d48958982 0x1054166879a9077 0x35c1628278912f) (w 0x30e061843c81af 0x226616181bd04ed 0x34c44dc1bf04f5 0x34e2d385a30ab6)))) (q (q (q (w 0x30c1c4838508b9 0x22403b85dc8187 0x17721c4c0a3014a 0x28244ec05b00c6) (w 0xbf244fc0a30046 0x8c040423f847e 0x18da011c0a10146 0xe5c1a040818956)) (q (w 0x12642a185189143 0xbfe16f82fe9147 0xab4428825f0d85 0x1f1c21d4837906e) (w 0x2296251851a8f8f 0x202a17fc53d05fd 0x151441b48a78a7a 0x22a61d584e2906f))) (q (q (w 0x43a455c05f063d 0x16602c818301d6 0xb3420a84ab0a55 0x22be07183e0915b) (w 0x10f2458c5070d41 0x1142459c1670822 0x112c22748b58896 0xbbe11682ee916f)) (q (w 0x22e607880f30b89 0x1dda45dc32707b1 0x165c2f048bd856a 0x20661f68818917f) (w 0xf8a460c3ed1175 0x101c1f048c38e9e 0x231e06f83e2918b 0xbe1e8802f07a5)))))) (q (q (q (q (q (w 0x40a464c0bf0205 0xb1c2b048cb82ee 0x130429a48cd881e 0x23462838708919f) (w 0xf5a40bc0cd102d 0xce423148d3864e 0x112c262c4c511ab 0x2366210853491af)) (q (w 0x148246dc20b0365 0xad428e48dd856a 0x143c159851a91bf 0x165c0d0451b8946) (w 0x23862e882fc8b2f 0xf8c3afc75f0205 0xf9e3af83e691c7 0xbea3afc1670875))) (q (q (w 0xb4443448e58486 0x239e254846890d3 0x23a61d184070881 0x20a2475c0df020d) (w 0xc9c37c48ed881e 0x23be1f583d08df3 0x1fb2478c3c9064e 0x3241e948f382ea)) (q (w 0x23de1d9835491eb 0x23e62a3819b0889 0xb1447dc16105f1 0x23fe13284f291fb) (w 0x114a445c4991115 0x14541fe49018896 0xe5429a43fd883a 0x13dc28c45158726)))) (q (q (q (w 0xdde1bb837907a2 0x37c29ac2c704f1 0x241612284e09207 0x13aa3c0c7810a55) (w 0x22da483c4f3072a 0x130c27548b7864e 0x242615087ba8987 0x10ea485c17105f1)) (q (w 0x2344360490d8822 0x243e27d844e91a3 0x13ec22988db089d 0x2446062882091b7) (w 0x244e077805f021d 0x1e9a470c24511c1 0x14e428c49158a86 0xd5248bc50f0932))) (q (q (w 0x13fc140491980e2 0x247629d87669237 0x43a48fc1cb0505 0xc64430492180e2) (w 0x248e10481b290c3 0xd3a492c2f1050d 0x9343d0492780ca 0x12fc12884ea8f43)) (q (w 0xd02494c521055e 0xd341aa83990082 0xdcc1fa835c9257 0x24b601881b287eb) (w 0x1e3a497c44f040e 0xed442749318896 0x7bc157887e909f 0x3c008860a90ff))))) (q (q (q (q (w 0x3a305c66b0016 0x202a335c3b10772 0x37c13c493385d2 0x7ba49bc751126b) (w 0x147428c820f0522 0x1cbc00588909273 0x22460ad88c88e5f 0x24ee03883f10221)) (q (w 0x18c0d6825903c5 0x6b623e893080c7 0x24c6117839f0999 0xf8249ec385062d) (w 0x19043ac493f881e 0x21ec08147598b7a 0x1f4e06c87d290f7 0x3d60e480b101e9))) (q (q (w 0x184a416c1d11059 0x14c08446138b56 0x250e27b88189283 0x202a2b1c56307c1) (w 0x124c3a349458976 0xeac0bc84e30f76 0x16e429349478492 0x16e620388288a4f)) (q (w 0x24320e3c1c71119 0xcfc233488d82c6 0x2526136827e921b 0xf5a4a5c26303c9) (w 0x65c189494d89ee 0x13062608850929f 0x1122413c24f104d 0xdbc20249518726)))) (q (q (q (w 0x1fae20787ea92a7 0x25561e083ed0891 0x10f24abc26d1079 0x141c34f49598746) (w 0x3441f0469d8d3a 0x256e20782850d3f 0x251228dc53d0a35 0xfc448849458a72)) (q (w 0xfd624683f49223 0xc220e3c481038d 0x1234307430987da 0x183e0b38896891b) (w 0x24a21c4c17d0711 0xd9c21848978902 0x1bc32b442f885e 0x18438544318d6e))) (q (q (w 0x2f442949298d6e 0x4439d48538d3a 0x257629d87d88e77 0x98624f826109e5) (w 0x11221bec37d0a41 0x1d84081495f8786 0x258e06f810492c3 0x25961e083ed0881)) (q (w 0xf4a4b3c0d507c1 0x86c19b49698686 0x1054208871c92d7 0x1a4c207869a8e3b) (w 0x131c29b46938e3a 0x25b620d83e08e3b 0x5bc33a496f81c6 0x59432249718c8e)))))))) (q (q (q (q (q (q (q (w 0x11124b8c97102ba 0x7dc246495192a2 0x8fa0fbc4db09c2 0x1041f4423f82e6) (w 0xca449343e9807a 0x105e20b8524924f 0xf824b6c0d912d9 0xc5a20cc0d90832)) (q (w 0xedc00549738bb6 0x14ec43843bf877e 0x25de27d83d692eb 0x25e621e836f0875) (w 0x153a3f8c69d0fe1 0x1a742a9454f8d3a 0x157634e855c8aa7 0x156a2aac69d0aa9))) (q (q (w 0x1a742d3455b8d3a 0x16a634e85a88b4f 0x15622d1c69d0b45 0x1a740f445598d3a) (w 0x21e634e887883d3 0x21d23d4c69d0f51 0x1a7415448758d3a 0x2ee34e80ba8553)) (q (w 0x34a002c69d0009 0xe8c27940d38d3a 0x23ee16688fa8d3b 0x25ee2ad859b0345) (w 0x254c2d0c5a10bed 0x72c23e84648bef 0x153c2b5497d8896 0x15741ae497f80ae)))) (q (q (q (w 0x100e0b884029303 0x12cc167852704ed 0x130445344b3837a 0x79401381e08983) (w 0x149e27c851883c3 0x846108820f0285 0x5844c1c0d912c1 0x103420485e0930b)) (q (w 0x19fc0e287e8930f 0xfc41ec467f850a 0x262619480cb0fd3 0xca41ec8025069d) (w 0x17842d583169317 0x1fd63fa862e8b57 0x442367c5070d9d 0x1cca4c6c10f0156))) (q (q (w 0x32c08846cf8d9e 0xfd62ae83f48223 0x1e52399c55d12e5 0x1e5623582870662) (w 0x25ce228892d089d 0xf7a4c7c0e107c1 0x37c44949918662 0x23341f2489382ee)) (q (w 0x21ac2e348cd881e 0x6ec3e7486b85f6 0xf8a3e7c62f0b7a 0xbea4c9c33501ca) (w 0x77c0ea499582ee 0x12bc3d441d5807e 0x9ce13982fc83bf 0x14aa257c79f1269))))) (q (q (q (q (w 0x103c06f82c70c66 0x233422d87da8c67 0x37c1638633081e 0x1f563ea88288f3f) (w 0xf3413780f10165 0x1f6e1c283de8167 0x1492466c0530759 0x3742ae44d389a6)) (q (w 0x1c0c21e499781aa 0x15be2b785a29333 0x18944cdc7691051 0x9ea4cfc50d133b) (w 0x169a4d0c0df006a 0x23724d1c2cb0582 0x3942aa49a58a8e 0x86410f845e934f))) (q (q (w 0x117e354850c8433 0x412354c17911c9 0x268a472c04d01ba 0x10944ba49a98546) (w 0x49e09382f692eb 0x265c2ae833507c5 0xf7c1c6852485ef 0xe6c04483409357)) (q (w 0x25121cdc3510146 0x14c0ee49ad85e2 0x26c6172885e935f 0x1b6434788710df5) (w 0x26d608d814e9367 0x1e2634587890dad 0x1b5436489750dad 0x9d24dbc6bd0d16)))) (q (q (q (w 0x7a42df49b98542 0x9143a541e9854e 0x6400f81dc854f 0x69c14f8274803f) (w 0x11e04480468b7f 0x1b623a5c28b0a51 0xba24ddc67b056a 0x121422b42e98d9e)) (q (w 0xb242d149bd8932 0x87404342bf857e 0x1b5448b86d0810f 0xa4491421d8dae) (w 0x217a4dfc4551247 0x151c391485f85be 0x14f429d86ec8e47 0x1bb439186fa8ddb))) (q (q (w 0x1b64408868e8ddb 0x9d2391c50f0a7a 0x14ca0d3c1a7054a 0x150c36849c185be) (w 0x143c4e049c38d92 0x270636b86bd0d7e 0x27024e2c4f5089d 0x270636b86bf0a7a)) (q (w 0x113a4aec4c712b9 0x38413c49c788f2 0x272e25181b29393 0x271a4e6c24509c5) (w 0x1b2c3b686d10896 0xb6636782d8938f 0x1dba0f7c6cf03dd 0x1b3c1b5476f8d9e)))))) (q (q (q (q (q (w 0xabe36782ae86d7 0xaaa253c6cf094d 0x1b3c25b42ab8d9e 0x12e636784b8896f) (w 0x214207dc6cf01f5 0x1b3c00548518d9e 0x209636788248017 0x1bf236dc6cf0db5)) (q (w 0x1b3c00746fd8d9e 0x463678010801f 0xe2a328c6cf0ca1 0x1b3c443438b8d9e) (w 0x218e3678862910f 0x20da12fc6cf04bd 0x1b3c17f48378d9e 0x24e6367893885ff))) (q (q (w 0x1e82499c6cf1265 0x1b3c44b47a18d9e 0x19ae367866a912f 0xefa43fc6cf10fd) (w 0x1b3c39d43bf8d9e 0x1fde36787f68e77 0x19fa260c6cf0981 0x26c436b467f8d9e)) (q (w 0x1e92367c68b0d7e 0x2c30a47a583f2 0x273e16185a69363 0x1cda41ac4bf1069) (w 0x18124e8c3b90762 0x18160058011001e 0x15f40c3817f0c89 0x274e19883e28afb)))) (q (q (q (w 0x26c6008800f1361 0xc3c18a825705b1 0x6bc24e845693ab 0x187426e449d890e) (w 0x275415687a093af 0x14f434581850f56 0x2c00885c48f57 0xb643d0831293b3)) (q (w 0x14f44ea82b3055a 0xc3c16a87a093ab 0x1e8436149db862a 0x1b0e4ed82ad10a2) (w 0x7ba467c2f3119d 0x52407a49db85e6 0x7bc136829504fe 0x11f448040f58cfe))) (q (q (w 0xa6414f85a68cff 0x277649881549203 0x191238ec2f30e39 0x191a4efc17b0306) (w 0x6364ef8675031a 0x534157824f0139 0x277e03b813b0286 0x1eb24f0c08d0139)) (q (w 0x96c0f740ef81de 0x36444847ad84a2 0x279608d81ee93c7 0xabc0a1813d00f2) (w 0xbb417381ee827b 0x93412b80f485cf 0x10b207ac2df061a 0x10b6374880b073a))))) (q (q (q (q (w 0x2c008800f0025 0x50c12782ae93cf 0x2961de807b014a 0x18524f4c4a10de5) (w 0xb0c13b49eb84de 0x13aa19bc33712d6 0x96e24084bb04b6 0x7ba4ecc00f13b1)) (q (w 0x126444b42d585aa 0x247c27e878e912f 0x95c3b7491f8906 0xab43d080fa84af) (w 0xb6c16a40fb8566 0x27b617687b885ab 0x25f24f7c2a3092d 0x26c24f8c1ad0922))) (q (q (w 0x7ba4f9c41f0846 0x27122abc2e70aae 0x27163ad84870932 0x247a338c6710cda) (w 0x97c18845d58baa 0x3cc078870a923f 0x180630084e093eb 0x156a4fbc4110d31)) (q (w 0x6bc3fe49f981ba 0x1ff625f8464835f 0x188a4fdc41107c1 0x109c31149fd8846) (w 0x28060ba865693ff 0x219a501c0a30cad 0x128c0f7405b80b6 0x281607385f890cf)))) (q (q (q (w 0x16a503c5d10c41 0xccc3be405b84b2 0x1afa3bec40d074a 0x1b4a504c679056a) (w 0x8e417d4a0b8a0a 0x283e2648536941b 0x14da4ffc42913fd 0x115a508c1551262)) (q (w 0x115e24481b10656 0x282a509c3b90c45 0x3ac5024a0b8a16 0x1d7e208875e940b) (w 0x10fa50ac26f0e15 0x252250bc1750756 0xa1a181c7a10606 0x72c4f8894985da))) (q (q (w 0x28660b0810293e3 0x260619a83331301 0x239a235c4fd08d5 0x92417d48e78662) (w 0x93c0f74a1b82f2 0x1e4450d424f84b2 0x1c8212cc3ab02f2 0x1bdc3c28547081e)) (q (w 0x25f43714a1d8a2e 0x20a43cc84a90e52 0x98c2a84a1f882e 0x58c32b86990aa3) (w 0x273a510c15902ea 0xbcc40549cf857a 0x93436d4a23898e 0x261620d8984849b))))))) (q (q (q (q (q (q (w 0x13f413687fd03dd 0x1d02512c2e7050e 0x1a64203840f10e2 0xb541864a278822) (w 0x3d2186c265093e 0x178a07ac6c30a1e 0x1bc1cd4a2981d6 0x71c15788869457)) (q (w 0x286606c8a18910f 0xc3a516c2af0a39 0x62c07d831504ae 0x95e11286da81f7) (w 0x118c0da83311001 0x146c16c480188ca 0x14c41ce86e8945f 0x5d43f745318a1e))) (q (q (w 0x25060ba89408fdf 0x28c60ba87ed0e92 0x2ea519c29704e9 0x7445124a35874a) (w 0x28e60378826946f 0x113c22882b31259 0x28ee10381b2925b 0x229c26388510eed)) (q (w 0x114a28dc51b05b2 0x1d02229c44f1396 0x241c39d47778a36 0x113c288825f064a) (w 0x12fc3e0425f88a2 0x1e840f2473b90a2 0x222c27a825e8f83 0x229a12fc4991082)))) (q (q (q (w 0x222e5178851098e 0x1a82483c4c708c9 0x1cea4e5c6d108ea 0x11d4393473b84ca) (w 0x6c433f4a3d8d62 0x121412f432b8656 0x28fe32088288cff 0x1c62520c0d90d31)) (q (w 0x247a521c623076a 0x934188491f8ede 0x16c62d88274849b 0x13ac28884bd0de5) (w 0x81c100837d1082 0x112c2288973089e 0x11cc37a86ef0932 0xdf623681d708ea))) (q (q (w 0x241a12dc49f04b5 0x1f823fbc1ef0fee 0x94427647e1864a 0x210624f81ee84a3) (w 0x13d428988770a42 0x12f446a49078a3a 0x291611184ea897b 0x29124abc95703dd)) (q (w 0x8042284a458456 0x144428f445192e6 0x239e0da88e6948f 0x7ba175c2eb13b5) (w 0x276e27a851310ee 0x18da45ac4791169 0x24ca31bc5210926 0x13344054a49898e))))) (q (q (q (q (w 0xec42118440899b 0x2936173836a9497 0x219a527c55b1201 0x265c08148678a26) (w 0x128c173895694a3 0x13d44b949578a3e 0x12ac4eb49738a32 0x16a44cc49d788e2)) (q (w 0x294e02681069333 0x2956222883113e5 0x148252bc5670b7d 0x219e157851d10ce) (w 0xae2266c5310999 0x7444a442918522 0x296611c89009293 0xa5252dc4c71059))) (q (q (w 0xba4311826d023e 0x147c25184a103de 0x47e2878a5b055e 0x20420efc4ad03bd) (w 0xa5617880ed13ba 0xc941de807b0705 0x1e4417e44ad8942 0x88c0ea479182f2)) (q (w 0x88e0768a0483ab 0x12f2153c475054d 0x11bc42444bd88fe 0x271e28b89c693bb) (w 0x16aa399c3190e65 0xc644c045ab8632 0xc362a2830c9303 0x1f9a0efc48f03bd)))) (q (q (q (w 0x1bc052448f89f2 0x3d629e80f4814b 0x1fc21c3c3870fb5 0x120444347e7871e) (w 0x16e0be805a8fe3 0x255a07dc54701f5 0x5f44ef4887855e 0x1ba44ae893892af)) (q (w 0x15a62b4857e92bb 0x21024efc2391329 0xabc28e85210a26 0x144c0d781ee9083) (w 0xd42502c88709ea 0x24ac2744a5d8676 0x24ae19589f489d3 0x155a20fc41f13f9))) (q (q (w 0x12d22abc2e7108a 0xaec35446138c26 0x112c262811e908b 0x27f60b58102823f) (w 0x297e0b881770cb5 0xd42093c12705f5 0x283a530c1070092 0x1e32179c42905e6)) (q (w 0x15742ed893d130e 0x12c43cd478d8aaa 0x265449b85c68963 0x28e61e28a38941f) (w 0x298e23784730d69 0x299635d84730e55 0x16dc3fa88e70a55 0x18943b4874f081e)))))) (q (q (q (q (q (w 0x239e27e82808feb 0x24be225892f1169 0xba2533c33f0639 0x96e29c894504b6) (w 0x12a414382bb0a55 0x344233846909fa 0x1da42db83e10662 0x1752174c40f0e9e)) (q (w 0x13d428e40e981d2 0x175613687f688cf 0x141c368846f0d95 0x29ae191862294d3) (w 0x169a3eec7030fb9 0x2582258c9a30962 0x24f41ef4a6d81aa 0x3741f04a6f8bae))) (q (q (w 0x3c430a4a7194de 0xddc4f94a7381e6 0x58422484450d16 0x295c32049f382b2) (w 0x1e6c2ad85251346 0x9140bb840f14da 0x266252bc051009a 0x1da430385bf082e)) (q (w 0x16042bf85890f6a 0x1e6c08482c10596 0x9140bb840f14ae 0x157c1e586228f37) (w 0x7bc19c85130abf 0x82c3f0882d08c6 0x112c193844f0fa2 0x157c0f7446388f6)))) (q (q (q (w 0x1d042878a5b098a 0x1ce423184a90f36 0x1f44227820b0932 0x112c23d87e1064e) (w 0x282c38a87090e62 0xb41ec455f8dc6 0x1f441f684530f37 0x20b6225847b064e)) (q (w 0x11e424c892f1229 0xede1db8442922b 0x1c542af882d0e41 0x19bc36986b71416) (w 0x1806300843c8abf 0x11a410c0c71041 0xb7c298499980ba 0x103c20886ce8a63))) (q (q (w 0x1d2408146cf880e 0x104406c8749887a 0x296e25f84f094af 0x13ac3ae832d1111) (w 0x11e424c844f08a2 0x282c38a87390896 0x27c117849088a3 0x1dfc21e83a306a2)) (q (w 0x114c25480270052 0x11ec19384630fa2 0xdaa117c7410896 0x82c0c3800905aa) (w 0x1f441178453089e 0x28c432b847b064e 0x1c541ed844b0a36 0x289c33786b71416))))) (q (q (q (q (w 0x1e8a228c45109a2 0xad428e83110a26 0x5b434c868505ba 0x11440ac816302ea) (w 0x241b544518cde 0xc14229844f0416 0x11ec19387d1030e 0x1c541ed844b045e)) (q (w 0x28c432b853d1416 0x151439c86b7143a 0x157c37b86e308a2 0xb4426422f8cde) (w 0x11ec19387d108a6 0x1e6c40744518896 0xad42284463865e 0x1d760ac816d0d0a))) (q (q (w 0x19bc5058715045e 0x296a117c55f0dee 0x11fc4838851060e 0x157e2a383c112aa) (w 0x1a64418841f0889 0x1bdc39085470ef2 0xc4412986da888b 0x20c624988568eff)) (q (w 0x2136505882d0e29 0xf0c32b48898e42 0xfb4222844902be 0x56437b87210a8e) (w 0x8be117888882bf 0x123a444c47f120d 0x9845264907881e 0x40c32580d1078a)))) (q (q (q (w 0x1a72130c47f1282 0xbf421e82330eda 0x161c2c485cf0c0e 0x26b436b840f04c2) (w 0x222414b847f0a2e 0x872130c5070da2 0x984345469d8fa6 0x98628b85070d3a)) (q (w 0xdac14084f91149 0x265408182bb01a2 0x18bc14b85d10b12 0x11d4122850d0f76) (w 0x141c35e426184c2 0x1d9a130c26106d7 0x22c2332c50f0cca 0x1afa130c22f04c2))) (q (q (w 0xc9c362469d8a0e 0x282c452c507138e 0x1b5a518c459138f 0x29d62838a5b8a36) (w 0x10f41d287330b6d 0x35453a8a77881e 0x2394084810300a2 0x18b42c4874f0c06)) (q (w 0x11d4286862f0c4a 0x260a53ac4591462 0x29d434e49838822 0x2142130c22f04c2) (w 0x11fc44482b3146e 0x8bc13088b09113 0xbb44ad86fa84c3 0x1d3c43381d11446))))))))) (q (q (q (q (q (q (q (q (w 0x1a3c3ff850d0c4a 0xdf60b1817706fa 0x1ffe42881d11069 0x1a0c41ac2b50efd) (w 0x9541884a378caa 0x1ffa12ac2b51082 0x954322877f04d2 0x1e5212ac2dd146e)) (q (w 0x89c0e884f9081e 0xc4436d851d0cb2 0x9a628d84670efe 0xad436dc5070cf1) (w 0x1434312874f04d2 0x95616e825508ea 0x954134c5070d15 0x5d40b1815906fa))) (q (q (w 0xb7441a425582da 0x1a9434486490cee 0x58c0bb815904aa 0x12e212ac16d02ea) (w 0x1b64346864d1376 0x58c0ba816d04aa 0x956117826102ee 0x282c130c5070d89)) (q (w 0x143423a88a486fb 0x1ffe27c88868973 0x26542ad829910e9 0x1e2439a870f05f2) (w 0xaec27c89070f26 0x127c28f429985e2 0x1b423c4ca4d055e 0x22d428386bf0e22)))) (q (q (q (w 0x128c28f8297040e 0x22d23c9c28109f2 0x153424f851f040e 0x29343c982f10532) (w 0x17444c18255086a 0x14447286250ed2 0x40c06880d50212 0x116425c862f0b12)) (q (w 0x260c134822f1416 0x9a611788b1045e 0x1c3c29f83a70f19 0x10ec21f840f0e6a) (w 0x1c4c53b87168533 0x1d3c316860308a2 0x282c22c84b90c4a 0x1c5e28386d68e27))) (q (q (w 0x36c389478d94ee 0x104c1ae4713856a 0x14fc1ff84010aba 0x1e3434187050e5a) (w 0x14406a82990e26 0x250447281090206 0x16243a787690c06 0x12e431786250c5a)) (q (w 0x260c22c8a0b0a2e 0x22c429e854505ea 0x956117825504d2 0xdaa134c17d08a1) (w 0x1a7212ac22f04aa 0xc642db429982ee 0x74c19f89988e27 0x1e4e0ac84508f1b))))) (q (q (q (q (w 0x98241ac6cf07c1 0x282c0ac82b508a2 0xa6611782550532 0x8bc14c816d0db5) (w 0x1ffc141425584aa 0x141c330429983a6 0x95611782550db7 0x268c17c8a5905f5)) (q (w 0x2296283822e8fff 0x295417d82451385 0x192c2ad81891346 0xfb4084805300a2) (w 0x18bc0f885d10b12 0x1a2c4db84b9149a 0x1b3436086bf0d92 0x37445286c50d42))) (q (q (w 0x145c06880d901aa 0x8bc12a84591416 0x22d625c88b083e3 0x162408181f106d5) (w 0x116411788b50c5e 0xa6430a41f19416 0xadc03c8143019a 0x192c33c81eb103e)) (q (w 0x1a2c0b9816b149a 0x36445286c50d7e 0x7c40ac8a0b01a2 0x257e1f6895e9333) (w 0x270e03b80cd0285 0xfb41e188c50885 0x229436286c90c96 0x9544cc810500a6)))) (q (q (q (w 0x18943a7862f0b12 0x282c22c822f116a 0x1712452c1f102b2 0x1e40a180cd0532) (w 0x293440f81eb056e 0x5341df809e80f3 0x334024813b023a 0x34445c810500ee)) (q (w 0x1a24324867700f2 0x1abc50c817302d6 0x95445286ab0d4a 0x116445a862f0b12) (w 0x7c40ac822f1416 0x1f4203cc22f06d6 0x28a09dc44b08f6 0x53604781550726))) (q (q (w 0x7c6250832d08a9 0x1b2214cc1a50275 0x8bc12a83bf8a0e 0x1abe1f68a5484ab) (w 0x22962a380d90d16 0x414029895f0c95 0x22c42a38507114a 0x116445a862f0b12)) (q (w 0x14c32348a59416 0x42408180d90d12 0x22940ac818b033a 0x18bc2c4837d04aa) (w 0x282c22c822f116a 0x95c18a407980f2 0x1e436d419d861e 0x282c38a4079845e)))))) (q (q (q (q (q (w 0x95649f8740845f 0x1d0212bc3f70e05 0x12a43bd83df0be2 0x289c0d6897d0662) (w 0xa1c2ea854c861f 0x36434c82e7144a 0xcc447181cb01a2 0x112c23e81ad035e)) (q (w 0x1e418786f702ee 0xa5c14c82748bab 0x209a117c22f0baa 0x83c0f782b902fa) (w 0x195c143826d0a4e 0xbf417c80970576 0x3441d1830f052e 0x40c21e86990092))) (q (q (w 0x1bdc0bb8a190212 0xba214cc1cb144e 0x72c3a0854d0902 0x1fdc031870a861f) (w 0xeac32b84830f1a 0x1ce427e826d04de 0x10f4187825b124a 0x120c0f140638396)) (q (w 0x72c1058205061f 0x80c103830e8a4f 0x9b40f785270a3e 0x1d0428789250e3a) (w 0x3440318407081e 0x42408186990092 0xa6437b81771432 0x1ed42c386030b92)))) (q (q (q (w 0x72c11785af0b66 0x18e369872100f2 0x1b8a101c3a30c69 0xf043db406380c6) (w 0x188a117c1cb144a 0xa6627b85110f2e 0x1e3c3cb84b70571 0xa1c27e84ff04da)) (q (w 0x147428c820f05ce 0x72c1f68a4b0532 0x1e3c4a484908533 0x147423384f908ca) (w 0xa6438a430f8396 0x282c06c869901a2 0x52c4b244b788fa 0x24ac14c452792aa))) (q (q (w 0x1d0214cca0b0e2a 0x25822eac79d1046 0xaec2878533080e 0xa5c47d887b0e82) (w 0x161c3b485cf0baa 0x14ce50c81610afe 0x14cc34c847d0531 0x299a14cc6f7096e)) (q (w 0x13fc137878f005e 0xfb44f884b789fa 0xf2c19c8a128a67 0x1a4017835306aa) (w 0xfb429989f50652 0x150c29d8a0b0e2a 0xce60668956805f 0x1a62017c47d005d))))) (q (q (q (q (w 0x14ec3a0802f130a 0x18c37186f70532 0x120c0f0402f80f2 0x9fc4fa826d0f42) (w 0x18e0e582dd10aa 0xa66132830d09e5 0xeac32b84311295 0x1f241d182990e72)) (q (w 0x75c1ed80f50e82 0x1bc3e042998396 0xa6415a82ad033e 0x18c39081cb0d86) (w 0x7941d58430833f 0x1e1418187390f92 0x75c28b819f0a8a 0x11f439081cb05ea))) (q (q (w 0x1a6406c8163033f 0x124214cc72100c6 0x13e4232878f05de 0xc0e0e5851d08ce) (w 0x9fc0f0803d1429 0xc0418387c10f72 0x157c18182ad10a2 0x151c361851b0396)) (q (w 0x282c38a829908fa 0xbe03c802f0dc6 0x1d6a0f0c2e90bf5 0x10f41d187b713b6) (w 0x1b5c0bb840f03c2 0x96c0e585070d92 0xcc41f3425b8d3a 0x119c187878f01a2)))) (q (q (q (w 0x260c34586d7081e 0x203214cc77b02ee 0x10f428684d905d2 0x268a181c1e1081e) (w 0xbe453883078482 0x18942e8874f05fa 0x78421e83030c5e 0xc0e0bb8459081e)) (q (w 0x109c4d884a10ecd 0xc3636b88710852 0x1a2c14c82970606 0x1b2436881771306) (w 0x96c0e585070d9a 0x13444e3425b8d3a 0x6bc3fb429988b2 0x203a136c4fd04da))) (q (q (w 0x1854187c44b0362 0x2492248c0f301e2 0x260c345849104da 0x141c36286c902ee) (w 0x72c50582990a9a 0x96e03c802f04b6 0x3c42ee889d0671 0x96c34e426d81e6)) (q (w 0x150c117425b805e 0x2062117c5430a4e 0x8bc24889f109fe 0x282c28386c512ea) (w 0x1d3c4e981ac845f 0x1a2c06c8a190afe 0xbc34e8507045e 0x169a117c25b00f2))))))) (q (q (q (q (q (q (w 0xbf212dc29b0546 0x169a14cc2f9060e 0x8ba183c29d054a 0x1f12117c07908fa) (w 0x40c36b857f0836 0x141c34580d90a36 0x151c361815901f6 0x3d644580f481f7)) (q (w 0xcc425485f10b6d 0x1b3c36b81ad12fa 0x3ec17a85070d92 0x9fc02289ea81f7) (w 0x6bc18782d5050a 0x6b60e5844b035a 0xf6c11780f501f5 0x257203cc02f00f2))) (q (q (w 0x3d6287853b084a 0x1ffc14c81e71201 0x3ea117c55b01f7 0xdaa19cc40f14de) (w 0xba2017c02f00f2 0x1b6a03cc1cb08fa 0xbe017866f005e 0x286436480f50d15)) (q (w 0xd521b5c0df1196 0x192c1f683270786 0x232c02481730d92 0x24dc2bf89630206) (w 0x1b1435f82c70906 0x20e2248c0df0a0e 0x1d3c13d83e30896 0xdac241857f0ea2)))) (q (q (q (w 0x124428386bf0dae 0x124601780df1416 0x1aba26cc8350d91 0x56434584d90a8e) (w 0x16243a7810312de 0xbd406f862f0c4a 0x33a26cca0b0d8a 0xf6427b83cd11be)) (q (w 0xc9c2a383ed1032 0x1494254880089e7 0x1b3c1f087e30c7e 0x112c19584f30d92) (w 0x1b1424882f501be 0xbc28384831416 0x1246248850714b6 0x37c1b588810dad))) (q (q (w 0x141c26c86be86d7 0x14f4445882489b3 0xdac35f84d90dae 0x141c35080530c96) (w 0x16244b1810302b2 0x124445a862f0c4a 0xbc06f84591416 0xdae063881480a7)) (q (w 0x1c82248c0c70e15 0x1f1226cc0df1196 0x3d43a0452781be 0x157e50c85338d32) (w 0x15fc3a886310a65 0xbf2299c6f70abe 0x7ce14f827503e6 0x110c1aa8323083d))))) (q (q (q (q (w 0x195c23e83ed0786 0x282c26c87150d32 0x4140248a1900a6 0x37c081817302b2) (w 0xec463441f805e 0x7cc2d185990346 0x1164398872102ee 0x1d3c2c087b503ae)) (q (w 0xb0c15e85870b9e 0x14d4299827b126a 0x37c20f857f0ea2 0x149a01dc02f00a6) (w 0xec37b41a3881e 0xb4449b403b80a6 0xfb408184450afe 0x37c21a871502be))) (q (q (w 0x54a0afc2f51416 0xe541c9823113ca 0x11dc2e985ac8463 0x9d410981f50496) (w 0x12a426784df09b6 0x11a42d7861b034a 0xcfc24981a303c6 0x8c40078a470906)) (q (w 0x1ec1d185450e72 0x1dbc04e80a3049a 0x1c2c0e6805b0112 0xad44e1836b04c6) (w 0x58c34286570d32 0x1240ac816d02ea 0x37c22c81050206 0x1c5429182f503ae)))) (q (q (q (w 0x7360af87211416 0x1c840e681a30afd 0x14c01d877702be 0xee02986d3005e) (w 0x102419b870309bd 0x57e30c88d1081a 0x57c21e893d07c9 0x91417e87470926)) (q (w 0x16a42eb850f0e72 0x273c3a081b9128a 0x9ec15d82bd0586 0x181c2df89350a6a) (w 0x1d443a7861d0b9e 0x16142c385890f6a 0x5dc46585810afe 0x1adc37b884d0e42))) (q (q (w 0xbc06f84590e62 0x1dda0afc03b00a6 0x37c2bf874f127e 0x7343ae8102839b) (w 0x282c38a884d0e42 0xbc01d805301be 0x1d3c49f402f82be 0x14c01786d28077)) (q (w 0x1984283866e805f 0xf5a017c02f00a7 0x13dc0afc78f0686 0x25da0e6c48309ea) (w 0x210443b84fb12d2 0x1e52118c4810fe2 0x1f9427a84f9110a 0x2302125c74f0ed2)))))) (q (q (q (q (q (w 0xcde017824d816a 0x1c8220fc5070d09 0xcde19b84458a0e 0xc6a23bc0bf083d) (w 0xcbc196800f0022 0xcbe0e88840865b 0x30407f804d045d 0x141c38a40ff8172)) (q (w 0xcde5058337045f 0x29c43f1863f143d 0x10f407d83a50b4a 0x5dc2e385fb12f2) (w 0x1c2437b873900f2 0x116428386e30e62 0x72c1744079881e 0x11f644b867a85d3))) (q (q (w 0x11f428382310d09 0xbc05f80b500f2 0xbb45164079866e 0x1d3c207824b12b6) (w 0x11f60e888668463 0x8c2267c3290635 0xadc526423188fa 0x92c3e2851d01a2)) (q (w 0xf5c19489f489b3 0x74451684f7091e 0x746207876909b2 0x3fc07d89f9020d) (w 0x2e406085c70afe 0x123e411869881ff 0x5dc07f876903a2 0x1c2437b87390d6e)))) (q (q (q (w 0x107c28386e30e62 0x117a07fc0bf016a 0x136452041d182ee 0x11fc3aa441f8f8a) (w 0x89423f84f089b3 0x10f41d184d904fe 0x210425f841f0bf6 0x1a1437b8177065e)) (q (w 0x1e407f85070dc6 0xcdc207802f017e 0x3fe24082e880f3 0x1e65058079045d) (w 0x1e3a112c31907bd 0xc241e9833f09f6 0x1b8c174c3ed0906 0x153401780b50a0e))) (q (q (w 0x153441680790a46 0x282c11780790a46 0x13fc41d88868633 0xc642a18444883f) (w 0x139428f431980f2 0x1ff42328445855e 0x11a223fc4f709f6 0x7341a181c7088a)) (q (w 0x1a1423f83d707a6 0x71e24081cb0a0e 0x1b8a0e6c0370e65 0x2d40e383438a0e) (w 0x148c21a854d017e 0x9520e3ca0b045e 0x254a222c5230e9e 0x153c2f485f506b2))))) (q (q (q (q (w 0x1fbc21d843d009a 0x11142bf85fb020e 0x13442078a0b0a2e 0x1c2429184350a9a) (w 0xf5a1acc6f702ee 0x13d427b84bd14d6 0x127c15b8789148e 0x3445208a4d03d6)) (q (w 0x141c34286b706b2 0x2e406080bf016a 0xd0c29184350a9a 0x1e418c822f038e) (w 0x147203cc02f1416 0x13dc46941c79286 0x6540ce43198a3a 0xac16a877e8687))) (q (q (w 0xae15a81430422 0x1c5434282b50631 0x2fc05a8a0b0a0e 0x67a1acc079005e) (w 0x18c510869901b2 0x5fc22840638e42 0x282c38a80d90d32 0x11420cfc2b500c6)) (q (w 0x1fbc32b84458322 0x1adc0cf87c50afe 0x287439082b500c6 0x141c37187150d0a) (w 0x1e417a83590a8e 0x18e0178a0b017e 0x20b450582e90d89 0x1b1435e802f016a)))) (q (q (q (w 0x1faa03cca0b00c6 0x784181819f825a 0x67a0f0c1cb0906 0x91431687bb0c06) (w 0x78435088b51396 0x1b3422c8a0b0da2 0x80c21e419f82ee 0x5dc20780ff0bf6)) (q (w 0x241c24f851881ff 0x1da41f080d1149a 0x3fc45a86250e9e 0xbc22c8679033e) (w 0x1f4c34586bd1416 0x1e4364840f0da6 0xc6207fc0630d7e 0x72c2418303052e))) (q (q (w 0x1af4366802f016a 0x1b4c3688a0b0d8a 0x8c4312419f80c6 0x282c22c819f116a) (w 0x1afc3e9868b0d7a 0x18c03c86c90da6 0x136413f407981fe 0x210419784bf05da)) (q (w 0x1a2c35e80ff00f2 0x1e603186bf0fa6 0x18e207fc0dd14a5 0xc241e981d301e6) (w 0xbc05a854d07da 0x1af450586c50a46 0x18c35f87d30d16 0x28c4369407980f2)))))))) (q (q (q (q (q (q (q (w 0x1e6031807909a2 0x282c36284830359 0x282c41686c4833f 0xf8406e8a7683c3) (w 0x78436486cf02da 0x1894316874f0c06 0x2dc05e819f116a 0x1af401784591416)) (q (w 0x1b4403c82f50da6 0xac4a641e180c6 0x151c0ca89a50a3a 0xad43c9402b856a) (w 0x192a101ca0b0d8a 0x1b3c10187ed088a 0x18b4301802b0d92 0x19e415a819f116a))) (q (q (w 0x2d422c86d103c2 0x1af450586c5005e 0x1e417a80630da6 0x67e2fd89588057) (w 0x282c36284810359 0x1a2a0f0c915035b 0xf8406880d91112 0x1b2417a86cf0a8a)) (q (w 0x22d4312874f03c2 0x1af403c802b035a 0x116450580630da6 0x14441e587de8057) (w 0x1c54460872080c7 0x16ec3f1893f1416 0x37c28386f70a6a 0x37c49f4079816a)))) (q (q (q (w 0x224c26a850c835b 0x78616387f50c66 0x120c0f088c10d91 0x78650586c5016a) (w 0x272400f81b90009 0x16f42cf812704fa 0x272c122862f0ba2 0x1b440f086a1116a)) (q (w 0x234406f84591416 0x250c45141b9858e 0x16ec3f181ad0d92 0x282c36280df04f2) (w 0x1b4c35f81b9058e 0x1e6015802f00f2 0x6e615a8547038d 0x37c291856104a9))) (q (q (w 0x270c50041e1881e 0xcc01a870b020e 0x5fc1b5856312f6 0x78416782d10d32) (w 0x234406f81a30afe 0x75c0dc8721081e 0x282c38a82b508b2 0xad42a38342806b)) (q (w 0xc2c129813c8373 0x1a643f7817f0cae 0x37c0f082bb05a2 0x15fc0dc8721056a) (w 0x6e4390840f0f8a 0x141c34280350d6e 0xac03c80df016a 0xbc05c80c1017e))))) (q (q (q (q (w 0x282c12686c4806b 0xf3448686148373 0x112c469832b036a 0x786286846d0ac6) (w 0x1b3c0f081a30c49 0x37c05a81b90d92 0x68e50586c505ea 0x1d3c17a80df1069)) (q (w 0x78441686c883c3 0x1b140d188b50c4a 0xac03c80350da6 0xae01784591416) (w 0x16742e7827303b9 0xd608385850b0e 0x914151829b0961 0x141c3a040798532))) (q (q (w 0x143c5118a2c8347 0x80e10f880883c3 0x143c3328a491459 0x13fc0af84b68463) (w 0x72c241892509fa 0x68e01581a282bf 0x732126c0d913f5 0x7361f083e3081a)) (q (w 0x13fc0e984cf07ad 0xbc440f8281050a 0x5040a4800884ab 0x1f414382af0286) (w 0xc74311852d098e 0x1e3c2628465067e 0x13fc27d83cd0796 0x8c40e5848311a6)))) (q (q (q (w 0xca420f83d680fb 0x506287825513ea 0xb24480804d0ab5 0x16244ca82fd020e) (w 0x47a0a4c1770ba2 0x1ccc026803508da 0x181c3a688b3074a 0x1a6406c81490be6)) (q (w 0x1f435b82450282 0x30405a845907b6 0x1ce438487310172 0x22f428386f702ee) (w 0xcdc0d1802f08ee 0x20f425281ee80fb 0x131c31182af0a3e 0xf2c40084c50a5a))) (q (q (w 0x120c46984ff09f6 0x293a08fc1e10a1e 0x265417e87430586 0x5060bb85d10b12) (w 0x2a0a4c4590399 0x131410581b30796 0x234c19387e1089e 0xd4236844b0276)) (q (w 0x9140a085f30292 0x30405a811f0d6e 0x1ce438487310172 0x37c45e86f702ee) (w 0x25fc01b874c806b 0x15fc12287e3020e 0x96449b8a0f0b76 0x1a6420882c501ae)))))) (q (q (q (q (q (w 0x1f437180df006a 0x1c2439c86f702ee 0x68c23b88bd0a0e 0xcdc01780b90182) (w 0x25e401b8a34806b 0x10644468107087a 0x3640b184110e9a 0x282c01a822e80fb)) (q (w 0xa5c2e388fc806b 0x1bdc3718699126e 0x8c40f082bb0a3a 0x143c29c8945117a) (w 0xac28387410d0a 0xd601a802f017e 0x1f206bc87d020d 0x1f62c387e30c06))) (q (q (w 0x47e01a802b0619 0x3c4079832b0c29 0x12a4408414182be 0x10ec249840709ba) (w 0x187414b812d0a3e 0x18b431587bb0c06 0x1a8445a89cb048a 0x143c05a84590282)) (q (w 0x1afc4d686d1005e 0x1b240b6811f0a7a 0x1b5c50586c501ea 0x47e01a86d30056) (w 0x235c4d883cb11a5 0x25dc22741498906 0x120c0a483230942 0x57e50586c50293)))) (q (q (q (w 0x49c3a18853139d 0x1eec2e885890546 0x22d44e582450c5e 0x146c35f815f0d42) (w 0x1b0436680b508b2 0x3d4364816d005e 0x1af4505802b0dae 0xd436886d3023e)) (q (w 0x251444a8938823f 0x270a093c50f0a72 0x1fbc30a864b02fa 0x34407880f3052e) (w 0x18bc12a87bb0b12 0x1a8445a89cb048a 0xbc05a84590282 0x1afc0bb86d30da2))) (q (q (w 0x49c08f8679117a 0xac36b80f50d92 0x3c601a8a0b0d8a 0x192a0a0c4fb0fc1) (w 0x162414b87ef04d2 0x272c122862f0f76 0x37c0a486a1116a 0x1afc0bb80f10d7a)) (q (w 0x1b4408f8679117a 0x116407a86c9024e 0x282c362802f016a 0xd4369802b0dae) (w 0xd40dc802e81e3 0x167c00f807c81eb 0x272c122862f0c5a 0x282c28b86a1116a))))) (q (q (q (q (w 0x52436886c10d9a 0x2d422c851b0d7e 0x1b5c50586c5005e 0x3d436486d30056) (w 0xbe01a80f10d16 0x24cc14b84af0d79 0x146c332851d0d7e 0x3d436481630a1e)) (q (w 0x12ec29c80f10d16 0x1b5c01789450576 0xae2015c02b006a 0x5f409e402f8526) (w 0x14e015805280fb 0x112424983a31399 0x92432440f18a32 0x212c35a40f5848a))) (q (q (w 0x5640cc890901ea 0x47e044809e81eb 0x38e16880e30ed5 0xf42093c3cb1031) (w 0x2c008831f0636 0x57e4a481ee8293 0x1484289849f123d 0x144c0af41998a3a)) (q (w 0x148428e84a309f2 0x92a0afc67501da 0x103c0af851d08fa 0xc54114885082bf) (w 0x243c1ea41a38626 0x6e624c8327090a 0x1ee20e5c3cb07a1 0x1b0c42f84cd0296)))) (q (q (q (w 0x1c43e5414b85ca 0x5b405f8960839b 0x1d8444841e181be 0x11e4497422981b2) (w 0x5fc0cc422f8932 0x8c627f827e8333 0x5340a783fb02a9 0x37c3f7414d811a)) (q (w 0x9563a886308497 0x96615982d90981 0x3c18f80cf07ad 0x128419680110016) (w 0xf5c057827084d3 0x16c408440af8a02 0x2714288832c84e3 0x13dc1e842738eb6))) (q (q (w 0x8a620d822884fb 0x6bc3d684c303dd 0x121c24c84f50a26 0x7be17188d8835f) (w 0x6be3ad81af04e5 0x1b42140c3f10f2d 0x19440a442858a0e 0x12841f788f9083a)) (q (w 0x49c1344149923a 0x52645e891d0292 0xf2c1fe88f5005d 0x1cba017c3ef0f3a) (w 0x66c2248377024e 0x66c4a8429387de 0x13240f7419b87de 0x14520f7c79d10a2))))))) (q (q (q (q (q (q (w 0x11040c782918522 0x63e21083ef12a2 0x5540a980b10241 0x62c211876f0126) (w 0x1a0c36882290d2e 0xacc15a82ad10a2 0x19b439e81c706ce 0x141c4e040938336)) (q (w 0xfb41d884408163 0x2ae05580ce8243 0x27a20e2c1c510a1 0xd6a0e3c91d0842) (w 0x66212cc26504b2 0x5b43334199856a 0x100421f42998d02 0x8d611a82fa8573))) (q (q (w 0x22aa162c0bd132d 0x26241e9810b079a 0x39c18d410b87e2 0xfc408583d901d6) (w 0xb144a040e79312 0x1eec10c825a858b 0x169410b82430d52 0x1894304862f0ba2)) (q (w 0x184c18b421982e2 0x16dc22d821b071a 0xb1c072852b04ee 0x39a072c40f127e) (w 0xa8c11f421b8192 0x39211fc2170f52 0x3963a8874f0ed2 0x25e42058413047d)))) (q (q (q (w 0x18b42e88603087a 0x103c3b488730c5e 0x8d6165823484ef 0x25ca164c9170dad) (w 0x1e9c24c82b3090a 0x8a167c5070d7e 0x24b2050c0a1041a 0x12643ad87a709ea)) (q (w 0x180c4ac84ee841b 0x14343dd862d0466 0x19e43ba88f485b3 0xb640bb81710cc2) (w 0x18943b485250952 0x8bc36584730a1a 0xa5c3ad84f70932 0x141c164840f0f4e))) (q (q (w 0xefc16788b11416 0xb260b68756845f 0xe8c32787f30d1d 0x10e40ac816f02ba) (w 0x5bc32142cf8876 0x26441a742d98cb6 0xba61f8806d05c7 0x1ea4181c21f09b9)) (q (w 0x102c2d24309891a 0x1e9203cc97900f2 0xce453782a90b36 0x8bc14242a98072) (w 0x198405a8982861b 0x61c0cb88d30d16 0x24c44d880a10796 0x214437e880b0992))))) (q (q (q (q (w 0x192c1568a2f1116 0xe8c09285070d7e 0x18b4301843d0756 0x1d9c25084750a1a) (w 0x279c45e86f28633 0xca62838a088647 0x1b3a18cc7170632 0x22c418683190a0e)) (q (w 0xfc40e54319845e 0x8c28a89b1064e 0x28bc42886fd011a 0x1994156864b0d16) (w 0x198435f87670942 0x4940b6816f02ba 0x1c5c0ac85071412 0x1962011c77b0632))) (q (q (w 0xab639e88431152 0x215a011c0230e2d 0x28444f84a10366 0x1a42046c08d030e) (w 0x24444c481971226 0x1a34323865d07e2 0x253c4b686608143 0x94c07186bd05b6)) (q (w 0xb6c046868a85b7 0x1fb41d1864b04a6 0xc9c3a78603087a 0x214428686250c5a) (w 0x103c28386d11396 0xc4a046c2b3056a 0x192c345825305c2 0x28240b7815d10a2)))) (q (q (q (w 0x8c04681590a0e 0xc9c174408d845e 0x236046869c8567 0xb6e19383f107a1) (w 0x1a52170c51d09ee 0x234c0c380b51306 0x13dc32986670efe 0xb8402982e10a3a)) (q (w 0x1fb441485290576 0x189431687690c06 0x22c418684750a1a 0xb860468023081e) (w 0x14720cec1590339 0x1b74193827d84fa 0x2340ce42e99416 0x11ec46a419d85c2))) (q (q (w 0x149437986ef0952 0x119c25085111052 0x18943b485210a3a 0x1bd420784750a1a) (w 0x8c046819d0d4a 0x104c2d24023845e 0x1da430189790816 0x8ec4d186250c5a)) (q (w 0x103c3dd845f0a1a 0x91423a87ba811b 0xa5c01188b1033b 0x1ecc073422f861a) (w 0x56450585070d16 0x5dc36d817102ce 0x8be011822f01cf 0x1c5a0bdc17b0435)))))) (q (q (q (q (q (w 0xf7a170c22f0ef6 0x1e44ee83e10552 0x10f416383a509a6 0x145c0ce823510d6) (w 0x18bc2cf85d1048a 0x18ac30e862d0c06 0xe3c439874f0e26 0x11d428686250ed2)) (q (w 0x86c34a4079881e 0x564174815f0d02 0x196c228866682bf 0x18dc255879902be) (w 0x17443eb86250ed2 0x11d428682450c5e 0x5c40bb8159081e 0xc3417088b100f2))) (q (q (w 0x8e1df8023045e 0xbf417c8241139d 0x1eec4d4899480f3 0x8544ca415f82e2) (w 0x1aec40e82770596 0x1a9c1ed84d10a72 0x1da431785d10d66 0x147a117c1710c4a)) (q (w 0x265414b825b0406 0x4ba101c1710f76 0x162405e8109002e 0xe9c38640bd8b26) (w 0x1eec10182970b4a 0x2f403a42a982e2 0xae203ac28f0266 0x211c2e24133874e)))) (q (q (q (w 0x11a163c17d10ba 0x1714135805d039e 0xa5c28f89c3040a 0x207c16382330f76) (w 0x34406f817d0d46 0xf7c1f086890662 0xe8c1d285f70832 0x145c4bc843b087a)) (q (w 0x19dc35986a71416 0xbd42a6850f0d6a 0x11e0bb84350046 0x85a102c5a10809) (w 0x104c1ae893f058a 0x5b42058979087a 0x1a7c085426b881e 0x4ac09482748217))) (q (q (w 0x103c29e86d68253 0x14fc135866c8257 0xb1e0288996858b 0x1c1a162c72d0589) (w 0x1da420942e180a2 0x18b4301862505d3 0xc4e1c78734861b 0x21e218cc2a70e59)) (q (w 0x1da430182350816 0x18b418682a30ba2 0x1434046862f0c4a 0x9aa046c171081e) (w 0x172c3a787690b06 0xb04165823f0b8e 0x10f410b824310d6 0x85e0bb840f0816))))) (q (q (q (q (w 0xf8425a89970c31 0x1da411a82e10a4a 0x17ec2e885890e9e 0x5dc20782170c0e) (w 0x16da10bc08d08e6 0x104c1c2863b0bde 0x26aa11fc40f087a 0x8fc2fd874f0ed2)) (q (w 0x8ec17e423f881e 0x11cc3f3823b8546 0x17443b486270a1a 0x25e430385fb0bfe) (w 0x9ae1ab840f02e2 0x18bc2e883ff0551 0xaa6286862b0c3a 0xb2e193898908a5))) (q (q (w 0x28f4195c44b00a6 0x1a72197c46d14c6 0xcde21a80230a8a 0x24442f2805f05c5) (w 0x1d3c19383f11312 0x180c21e83a30c4a 0x1962171c50d0c5a 0xacc32743398566)) (q (w 0xf8401c85aa8567 0xce44cf834387be 0xe94159853d0626 0xffc1d182e30756) (w 0x1da43a7843b087a 0x143431686030c4a 0x1a74283812a85c7 0x4442f1412b85c6)))) (q (q (q (w 0xfc4488806d00b2 0x14f43498659030a 0x1bc429e87348223 0xb844c0834285c7) (w 0xf8433086cd01aa 0x18bc2c4850707be 0x10ec1ff86250e9e 0xe94286862d0c06)) (q (w 0x145c112843d058a 0x1da43a7862f0b12 0x143431686030c4a 0xbdc39942c58256) (w 0x40c08380b7009a 0x18943a7899707c6 0x136317858905c2 0xb8c468834386ba))) (w 0x103420485070cc2 0x143409582c5081e 0x257 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,207993875794555023565875363844),(4,963857191877664901),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(15,10920940892388331790341),(16,130868728892618215167950853),(17,77380587516760990008942679),(21,1139537709519003673),(23,631425892895655804092420554905),(26,9335092916379678318617),(29,1860056471602651158),(35,17678415130087798560033678679485591919426127986707517136928793),(38,8296438960980168946075500498100249),(41,139103724306519),(44,972864940955279495),(45,6383334645262242160775),(49,9335052420825128099997),(58,39555055130883736575190006681196216565562742087696),(60,1000352269977598010409483690016),(62,9334836215053907296401),(64,38387564223371075929227312),(67,9961593115210722435078),(70,172883549119465925126881596126155520679965),(73,42540448223626839186783019082571448407),(80,64382421049289885391978512),(82,76472122016891824709468305),(84,1878015339741216787),(85,702645114888167556),(87,75566202613617822642159798),(88,9335052369691662614582),(89,959367336615452819),(93,168797668150216573936684183442075429158916),(94,130868433726703586047631365),(97,108211847831768195266109472),(105,421967749342159459622661945971799740268548),(107,29319919473846178935914504),(109,869283249304879120),(113,572008835561480223),(114,124826276852661674932969527),(115,959333247593488417),(116,8523283071797061427332),(119,855784545856987271),(120,500938184535555203279582718762399285387305),(122,39881403831704815922335540419339132957),(123,963870386419859607),(125,1000352270494138392211066626080),(127,10330568516987066195975),(133,103371016610686257658052695),(136,42706581344122865524821629597077200912),(143,62870046294216368882516103),(144,1153045214564884687),(145,65892360838755939798630540),(147,15101288661),(148,11363613213309903577117),(149,23478191420601707641391873093507154845569546190877),(153,12987016787980898795549),(157,15503892644),(158,76470978278226308315119761),(159,6936818032816711508108),(160,139103791898829),(164,9408979012006950060225),(165,5192928284428276736185400217116831),(166,345764107516461582118808967110381446242440),(175,549949476640233586785370303199881065635865),(189,117108659953817),(198,725163654659670032),(199,5192928275964799771119674895728793),(204,9445872508949119623325),(205,9445746392767330263193),(206,4464621008333759127584),(207,1855597951952076832),(208,1315075283132653572),(209,9445872482559699771552),(211,11363433064927097757716),(213,869295344739147911),(214,12618144956902162227225),(215,1153060609002741929),(220,1139543211373142164),(224,178126521466949),(225,10847144912193109417990),(226,9334921799941246754983),(227,77078356066366433256800320),(229,120411020501188),(230,1085473624411127961),(232,36573843402994766265679897),(234,126455716831369),(239,279808000370424893023302664236),(240,29319919505384022590332953),(244,307041168638452088749129302044),(247,9445881522747592007873),(248,1139534964834541732),(249,96725429056282854917668884),(251,61147003104704681136571173945312116802),(257,302342308784744856652767497046742173726351495774052377),(258,2515281262251981731506388558430236),(262,9445872508951737147560),(264,1067448230181314708),(266,1720444882952527919),(267,11602018593862667635075549735454163415871816704025),(268,2311093828806889864888398839250434747681878182818425937949),(269,959354692231733401),(270,69277554966580),(272,130870278536229392593764366),(273,716156463525953590),(274,188022797295683),(276,4685864837028946092057),(279,513188515898186160926457597373703306584089),(280,116011228913830),(282,11806488200064071442464),(285,11806208965891655467037),(287,572010484829118496),(293,84628386433217748785111057),(294,1540284404713381913),(295,102266461036689),(296,72846562344937562890952873),(298,1860034479222349855),(299,1010193228122421061514877747227),(300,77380661434357068881911977),(301,14905446628856040898589),(303,9445872508951737147580),(304,14228070484),(308,76473302829218064208461976),(309,2576165635006771215283246187487261),(310,42041155995367831963932249468274090048),(312,18135842811238431282331656),(313,9445872508950462185641),(315,37729214876955908336548127140268671842114783649817),(318,9445872495206566756540),(320,117112082899097),(322,16107118704),(328,633902376846786506857498640540),(329,5192923328738557202040498347516016),(330,5172633491494854327295388845072537),(332,8486204919017993150497),(339,13577348635934729969705),(340,189339913405728045525860970252037144332814365212516377),(341,106115557081245),(342,7464555680224634095876149718294569),(343,139100905914525),(344,3219781),(345,6937111509776833715774514392465424),(348,12986944721041012031517),(351,14610298723676822274079),(355,123615875086324775648419849),(356,84628386433217747979804692),(357,9335097460669692575897),(359,58490230748746427290719578464052576285),(362,106115691372716),(364,5756068777312087449624),(365,14295908505),(368,10330361346456203501573),(369,1157564200911724608),(371,105015642783903),(372,15238595941778422620192),(373,140200551743647),(375,131403921899695),(377,1148555357825917087),(379,1012738319093439244299231444996),(383,1148557006153900192),(385,111225344855152481020543023),(387,14905446626656480772125),(388,33615920458638320246121313551471489049890415575084),(390,1697926885017247776),(391,1044962121438535813),(393,210023767433310),(395,1468229558850871302),(396,13577884568688433569833),(397,108311694327940),(398,109411205955716),(399,116008275722372),(400,13503584177088541343790),(401,77078356034831889075798044),(404,1139514617694257180),(405,9335097463418471645271),(406,119861063303365),(407,76473413487139763612622935),(411,626470505518103847171363889216),(412,6937213022371802687303293950681104),(416,1035945575865442438),(417,513163423413351642510428562618330541957145),(429,9445881489759759950000),(430,15053020595190753755202),(432,112709740839044),(434,113809252466820),(436,120406322233476),(437,7859159740101816459411),(443,9445872495206566863053),(446,1736825),(451,188022327484495),(452,4219216619733235869011128433573952),(453,76473450466210052343849105),(455,210015244607582),(461,38552277361872608387087029389998825608),(475,8302034751047723122833),(479,15033376864),(499,28412966809682178847457300),(500,999917878961578119),(506,269899643983874462136911577092),(513,12987070831177568362525),(517,12987079838376621506589),(523,1720444884026613847),(524,1540281106178498585),(534,633902378470176560832933511326),(535,1144037465621446814),(536,75324599894032),(553,9335097460668551725188),(555,15839076485),(559,4464580475937247166496),(561,1044959372861153413),(565,1071983718196207782),(582,37480722203628425615786028),(583,14094024110882264113217),(584,7859020122464376094840),(587,1639378441399271468),(590,132504305901737),(595,9298240004618700030148),(598,139101979517073),(601,69825901027375),(604,13873091020662606823465),(613,1144046262788341934),(614,77380661434356521609183406),(628,5192893616968946864282996160725188),(633,9335065928324133093508),(650,1153061706366836926),(664,9445881522746383933623),(671,1157494381789184064),(672,9408852906269245710496),(679,1751936540138848260),(680,58337607596429223751049361),(681,1769950938648330244),(682,1787965337157812228),(683,549700692145356836058130727057),(684,1769972931565568044),(685,1823994134176776196),(686,1842008532686258180),(690,14352044320389790793794),(691,3547445),(692,154485075001366),(695,1193512179262144556),(698,3318031),(699,3481873),(700,3547409),(701,14499618272979467206722),(702,725166955476254736),(705,3449113),(707,3514649),(708,3547417),(709,3318043),(710,3350811),(711,3416349),(712,3514653),(713,3547421),(714,3547423),(715,1787953244006555652),(718,3481897),(719,3547433),(721,1783483730447679532),(722,14942340130748496445506),(724,1842030525603495980),(730,7121298999746523037841),(732,1720497661725778023),(734,3547447),(737,3350847),(744,3547457),(748,954843394345042004),(750,864771401797632064),(751,1134987379439861884),(752,14610298737421724516418),(753,1143994578694602878),(754,1080944183911415920),(755,981902380337037398),(758,227055460081734),(763,20605184100368234344513846969725632540),(764,819735405523927094),(766,2892061),(768,279807698175895012607363776544),(769,3514721),(770,1035947774888738918),(772,3383655),(773,981897982155882520),(775,4685968444011913281567),(778,80273342496820),(782,3481969),(783,657604719426961424),(785,119860593524856),(788,19647258394216945212899348),(792,1396163717603188767),(818,140754603188397),(821,123709689569415),(824,77378484340205069557170200),(831,1153060609002578108),(840,711649014467035166),(841,1144031963700273247),(846,12885893184),(847,188026622558295),(877,10201538584),(878,977381184965869622),(884,1153061709319749822),(885,977386682524008512),(886,1157564200911634496),(889,981897982156210240),(892,14430150804),(894,106115355779217),(895,1720444883154198590),(897,123314603042287727034376258),(901,80273342496888),(902,911200342696349283335164002352),(904,11806425149670160670752),(907,17046683769),(908,62870636590033325060661368),(913,636378258548810373966470758430),(919,1080983771162443888),(923,1144034165945630846),(925,633901773564580931691752169641),(930,1540287703919812687),(931,139105000063037),(932,29319919473846178935914516),(933,1720444882952626235),(934,12618009843414641926169),(935,3383639),(936,3383607),(937,2287643980713353723924),(939,10330568524683647590420),(940,1400689310684733502),(943,12986944727638753157151),(945,3023129),(946,80274080735352),(947,140754603188460),(948,3383679),(950,130300450308148),(951,106115691282591),(952,7969862721992052097160),(953,119305065365528),(954,119307279958068),(956,725145517147291678),(958,34155954870289456265691158),(960,38387453493361538668937248),(961,9445881521098123124895),(962,1157494381789249600),(963,1148518521434792086),(965,129757540286633),(968,29319919473864323226796049),(973,972894630655074437),(974,140204712927420),(975,38387195238940657437827097),(977,869296994543140880),(980,262470492037476332793191841836),(981,77078355922221554003771422),(983,869299739899117598),(984,10921089541962830520356),(985,689132662241525788),(986,3416373),(988,855784546259771542),(989,4464580475937112850464),(990,9335137974922719338656),(991,148568824309665231264286933004),(993,77077212179048040338997390),(994,227055460081686),(995,3579091739247999451158),(997,1085473624411127944),(998,1441240395807162416),(999,13909417045358889328681),(1000,127558517170340),(1001,572004985794191385),(1002,4685981958111276752966),(1004,1153061709319880926),(1005,1540282755446349903),(1006,8702163913194689032935436039241760),(1008,139103792021709),(1009,3514711),(1012,117111142949012),(1014,12987016787982039646225),(1015,10330613552982870114321),(1020,1148555359906676799),(1021,1148538315596882077),(1025,257506036793998641153001570312),(1026,257506036793989633953746812936),(1027,7121298999746992791697),(1032,9408965508355497320607),(1033,10330415389651463372805),(1035,118761551274117),(1036,15101239506),(1037,5679624391829790533496166651469832),(1038,9371909852130196578344),(1040,118761551274131),(1043,62870599741582824055120008),(1044,1720444884228038750),(1045,6936754985170774499476),(1047,8486452634044358377606),(1048,1153060605982441581),(1049,7969930302377627287687),(1051,1139543209829392544),(1055,124257968619629),(1056,1153060609002422429),(1058,11806776448033617158161),(1060,111225861386506744800010288),(1061,1080943079768596521),(1063,8781650092015765151889),(1064,139101174472878),(1065,14942159953224739758086),(1068,140204713058492),(1069,1589840494832894014),(1071,1148557008100139191),(1072,13208440776058102145091),(1073,65893984233300869403254917),(1074,53199119357155448965939336),(1075,140754468323485),(1076,1396185707164459033),(1078,1148548762098712766),(1079,72539681652918763341316112),(1080,9445881522747390484639),(1082,14905446628855839596585),(1084,519972560299795235629690440237428496515116),(1087,1139540459775164573),(1089,9445881514501053358239),(1091,9335178501820867928221),(1095,29319919473846178935898120),(1100,1396172513696210991),(1101,1396172513024851975),(1102,7084310912915574169664),(1104,1035950524204638342),(1107,1148557009173881022),(1109,950343643813716100),(1110,115457101755155197662339103),(1111,1540282755446136863),(1112,11275280424),(1113,12986944724889504325663),(1115,129757943226581),(1117,14497259668),(1118,140204712665245),(1119,10810269458237556883522),(1120,15101239444),(1121,227054990180374),(1124,10330415389651731947542),(1125,10330613566177009647636),(1126,831924723608170158328480210953),(1127,9445881516150320652447),(1128,67),(1129,14295908500),(1133,1044951125181399172),(1134,1153060608667033757),(1135,1153060609606557853),(1136,15975389310328519335968),(1138,10330568516986596392967),(1139,124807321936022),(1140,1153045214161264721),(1141,10330568524683647590408),(1142,14093884491596093464663),(1143,118211795894468),(1144,1761493),(1145,12987016787982039588881),(1147,8892375597402702774408),(1149,11806488200064943775769),(1151,77380144848956864553558185),(1152,14905446628856040955950),(1153,11437553330685716389913),(1154,111225344864159681416273961),(1156,36573843258872980180303901),(1157,11806353092076257116189),(1160,14295441555),(1161,972878135564640391),(1163,17114833137),(1164,8560262142083107987609),(1165,116011228913814),(1166,140204713017569),(1168,972870438983245974),(1169,11275640973),(1170,9408663734191356371094),(1171,7969952820925654245509),(1172,657600871001948200),(1176,131957436235919),(1178,1396163717401862169),(1181,959359640101134484),(1183,1540300898059345942),(1184,10330613552982870097937),(1187,7464553207366021465375787568341009),(1192,1153045214162182304),(1199,1153045213960470673),(1203,1540282755445891091),(1205,13503584176538181550119),(1206,1540300897387798553),(1208,711654512695975969),(1211,124808865546388),(1212,1585320401457225760),(1215,19948751844240868136501252),(1216,262474421489161483201370275844),(1219,119687567288493311217205314),(1220,14295441541),(1221,972894631460651141),(1222,972865490711109768),(1223,1540282755446136851),(1224,188029843783767),(1225,1540287703248461831),(1226,11806353092076257017881),(1227,15089828501747556081668),(1229,1860056472676524126),(1230,1697926886091186270),(1231,4686017992406525075550),(1232,11437373169105750794247),(1235,119989097627488584571437060),(1239,89464347790445215033270289),(1240,119860593524788),(1241,633901772863424455172675780638),(1242,57430876234641815261855886),(1243,4649138005708783386654),(1244,11363487112520337170452),(1245,9334903781686459678748),(1246,139104395755684),(1247,1062973770028089485),(1249,7859159740101682143365),(1250,1153060609002602665),(1254,111225344855152482161532969),(1255,14905446628856175190060),(1256,1144038015041675390),(1258,1148557006153785504),(1259,128453054316015210472013865),(1260,981897982156013608),(1262,111225861422538290866479152),(1263,96718234970215894479134745),(1264,53199193144132843315757192),(1265,10330568523584068886553),(1267,981897982155915292),(1270,824254950418931862),(1271,110016824868395680054878237),(1273,5192923324204753337014787137347609),(1274,824246153117728888),(1275,711634718332543063),(1278,10330469431197724491796),(1279,1148540514217484408),(1281,62870636594528677679530000),(1282,76473118204129897195233437),(1283,3023169),(1284,1139514613868953628),(1285,85),(1286,11806425149670294937632),(1288,5172633491494854327299237135769750),(1291,12987016787981905371153),(1292,10330568530181138620436),(1293,11806425167262682431505),(1300,76772656299278158145814654),(1301,38552277361872608387087034337868374161),(1302,1153060609606402205),(1303,140204712665279),(1305,1387212592636002324),(1308,8892118866382264983697),(1309,103915124465796),(1310,8855473075661977755750),(1311,1945624865596563550),(1313,539803518839196218551904116856),(1314,9445818463007429484711),(1317,1153045214162182303),(1320,1012719580152844812904445411332),(1323,29319661219429147404869652),(1326,8560226112736332939399),(1327,702645111263600673),(1328,693316547372087957579322564630),(1329,1080956277666685031),(1330,9371981909726180876393),(1331,127006948868228),(1332,131956831363177),(1334,3468379716618840866835),(1335,122416357268346466149736454),(1337,824246153117728820)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506854,get4 s2506854 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506854 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xace159853d0671 0x28c0a7811b0df9 0x1cdc2f1809100ba 0x1a6c3d789c306d6) (w 0x37c15a80db095a 0x19cc343865901b2 0x1f0a162c0d10a7a 0x1b64214808f0afa)) (q (w 0x36406f86f30d1e 0x193c331867d095a 0x34415982c50a9a 0xeac2fb83f307c2) (w 0x145c29f82e3074a 0xe8c11284351416 0x11ec06486808567 0xc9c1f8834d07b2))) (q (q (w 0x6943d883508673 0xd5e193813b08f6 0x265c0e1805103b5 0xce41ab866701be) (w 0x29bc18b859b0bb6 0xe4142882909ae 0xf7c1f0821f0662 0xc342fb86ff082e)) (q (w 0x10f41d182b3071e 0x282c28b82250876 0x1da43a7862f0b3e 0x143431686030c4a) (w 0x8c45883370256 0x86c34741c3886a 0x4440c682b38cfa 0x2344102843f0756)))) (q (q (q (w 0x10242068a0b07b6 0xb8c28b853f0822 0x94c03e430d881e 0x23c02e80b50146) (w 0xb1439b85e30206 0x19641d184ad1386 0xdac1028a17087e 0x1c3c15a806302fe)) (q (w 0x14f433986870d26 0x162450583db0a2e 0x101c31686030c5e 0xb16204840d081e) (w 0x1f40518227109d 0xf8c05a80490662 0x18bc2c48103020e 0x28e04786250e9e))) (q (q (w 0x37c0aa852d0e45 0x1bcc04780a301a2 0x193c2be83a3095a 0x8140318a17087e) (w 0x1534331867d0d1e 0xb8c18682c50dce 0x103420484110a7e 0x4ac0e18407081e)) (q (w 0x8c5058517066e 0x18b430188b1086a 0x86c349412b8a1a 0x3241ec41c38d0e) (w 0x1bac33e8327044f 0xf6c0c681c30a7a 0x70e208840f1416 0x1cdc2f1833b109d))))) (q (q (q (q (w 0x18c06d886306d6 0x1a1c34982ad056a 0x103c20383db0a7a 0xed405140db8822) (w 0x15f406f83230147 0x1a3c327872300c6 0x36c2a686630cfa 0x8cc12384a90386)) (q (w 0x10fc1b984e309b6 0x14fc26883a70266 0x25e4203840f0822 0x180c30e812b06da) (w 0x145c286862d0c56 0x36e45884350046 0x11b451e844b0595 0x126445b86ee8257))) (q (q (w 0x4ac02941c38a8a 0x11b423981c3147a 0x10d401188b101b6 0xab62a2828481b7) (w 0x1bca085c0c90215 0x4a41008209059e 0x1afc0d9867d0502 0x69401680c909f6)) (q (w 0x6e424c81cb089e 0x1bd41938485137a 0x14fc20782ad0dd6 0x10d40118a0b0a2e) (w 0x180c317856701b6 0x2762094c50d0c5a 0x1cda100c3bd076a 0x432104c3bd076a)))) (q (q (q (w 0xc741f280cb01a2 0x8241a780590662 0xfc4488806d0396 0x14f432c869b064e) (w 0xb1628386ca8413 0x262416d88db08f6 0x4a4104899b064e 0x8c28686250e9e)) (q (w 0x36c0ae816f086a 0x4a420781108253 0x8c06d83db02de 0xfc41134111886a) (w 0x1a1c104c3270253 0xf6428387b28597 0x44450583f1064e 0x262402c85dc8223))) (q (q (w 0x574327868f1222 0xb3e50586eb02de 0xc9c16782270cf9 0x36c50581110dd6) (w 0x446207899a81b7 0x8a113c0530ccd 0x1c5a156c435055a 0xb3e21a80230a7a)) (q (w 0xb3c08880530589 0x143431280db055a 0x14c51e40db8d3a 0x8c2a2832e855b) (w 0x70c37a42cf886a 0xb3c352847508e6 0x10d401180db08da 0x6de0db832081b7)))))) (q (q (q (q (q (w 0x70e20483ff0875 0x16a4167c48d0605 0xe9417d82a30536 0x1744122819d0e06) (w 0x10f4315861d0c5e 0x1434316860312f2 0x187c1d585e485c7 0xcc41a7806d00be)) (q (w 0xb6c46d83df090a 0x1d3c21e83a31312 0xc9c31686030c4a 0xa12181c91107e2) (w 0xc3621a80230a72 0x69405a89b90dad 0xbd42a689bd0372 0x88218bc3f1064e))) (q (q (w 0x273c0ef8239037a 0x214151829b04b6 0x1ac4351899300f2 0x15cc1aa847b052a) (w 0x15ec03681830402 0x1acc34486490b4a 0x96a036c8d10ba2 0xbec042c2a3059e)) (q (w 0xc64122819d0b4a 0xc34099894700da 0x104418b850f0a72 0xc0c203840f081a) (w 0x70c19383f10396 0x36c21a80230a2e 0x1d3c31785670ba2 0x187431686030c4a)))) (q (q (q (w 0x1b6468850d0c56 0x60e34b817b0d05 0x19d432280590025 0xc9c4c483d90192) (w 0x251c0dec91107e2 0xb2c28785390306 0x1b4181840f0822 0x187406d84350046)) (q (w 0x197a036c50d0c56 0x265c3f74183845e 0x77e396835d10de 0x1ad433682e10fb6) (w 0x10f40e1862f0b12 0x18943a7822512f2 0x806286862d0c06 0x112c39580c30431))) (q (q (w 0x60c189844f011a 0x80429c8499090a 0x10f44bc8225064e 0x18243a784350046) (w 0x70c03686250ed2 0x36c286862d0c06 0x30e2068342811b 0x80619883dd14c1)) (q (w 0x80422e81b708c1 0x10fc1d1804d0c32 0x112c39580c30802 0x1c3c3398735089e) (w 0x14e424c84850306 0x1894304862f0b12 0x103c31686030386 0xc9c142850d081a))))) (q (q (q (q (w 0x23421a802300da 0xdc05d404d81b6 0x265c4fe810707ca 0x1ea40e8828f017a) (w 0x80c11c824104b6 0x1acc32f87030b4a 0x18bc2c485d10a2e 0x4cc0e1862b0c3a)) (q (w 0x10ec312874f044a 0x18b4301843d074a 0xc6417140378a1a 0x1d3c28b8225006e) (w 0x70c315861d0c4a 0x1344286862d0c06 0x96c03c86a2806f 0xaa425482391022))) (q (q (w 0x174428b843f03ee 0x143c315861d0c5e 0x4cc35386b30b4a 0x236286862d0c06) (w 0x96c3d4807503a1 0x18bc2c982390482 0x4cc2b285710b4a 0x1d6286862d0c06)) (q (w 0x1d43dd80851329 0x1a242d2808d086e 0x145c35386b30cbe 0x251c099862f0ba2) (w 0x187431686030a1e 0x216203850d0c56 0xa8c14d88d10611 0xc64122819d05f6)))) (q (q (q (w 0xdc2068411010a 0x1344099854d0a1e 0x8c28b81c3009a 0x174406d82f5086a) (w 0x187431686030c5e 0xde036850d0c56 0x13f422581d5050d 0x121422784ed06a2)) (q (w 0x12a40688331064e 0x105c1f083df0576 0x6b42fb86a30dfe 0x14e424c86bb047e) (w 0x145c359865f0d6a 0x1da421a80231416 0x1361d1874f044a 0xa5c08482750cc1))) (q (q (w 0x25dc024851f016a 0x113c1a881a509ea 0xcc41938485137a 0x159c2c4849907be) (w 0xe8c312874f0c5e 0x14343168603087a 0xa5c42582fc810b 0x12841c1851f00f6)) (q (w 0x221c179872f065a 0xf8434b80df0dc2 0x1f6c2fb83f30832 0x1a0c396866d0a1e) (w 0x145c02680850a9a 0xbd421a80231416 0xdc036862f0ba2 0x18943a7822512f2))))))) (q (q (q (q (q (q (w 0x10f41d180db0876 0x136286862d0c06 0x36c32f80470c91 0xdc03686250e9e) (w 0x10f402683ab09a2 0x11e286862d0c06 0x6c0fc856f00a9 0x199c22d81db03b2)) (q (w 0x8202ac33106ae 0x7f40fc8051003e 0xac42ac85530382 0x35406f82d30b82) (w 0x137410f80550832 0xf841ef84930072 0x17dc14b828b0a3e 0x914153819d05f6))) (q (q (w 0x1534291850f008e 0x13426883ab074a 0x10f44bc82250746 0x8c50585170876) (w 0x174406d82f5086a 0x18943a7862f0b3e 0x18ac30e862d0c06 0x8601b806d0a1a)) (q (w 0x37c0aa82f10d45 0x276404780a301a2 0x101c031850d095a 0x1ad44a3864902fa) (w 0x19dc344850f0a72 0x8c1ed865f103a 0x18ac30e80db086a 0x104401b806d0a1a)))) (q (q (q (w 0x9d410e40398042 0x25dc28f80b5052e 0x26f422781a509ea 0x145c24c8327090a) (w 0x103c286862f0ace 0x90c00f8940808f 0x17a421f83af03be 0x1cb43828565040a)) (q (w 0x19540be80a2803f 0x13631785890fde 0x37c37082f3110d 0x7c1b6872f009a) (w 0x19b434b850f00c6 0x145c023854d0d06 0x162417a84351416 0x18b4301862f0b3e))) (q (q (w 0x102420684070a1a 0x6ec4b5401f8822 0x185c16981d909ba 0x79c0fc81ff0b86) (w 0xa2c18487030b4a 0x143c38688d1074e 0x6742a682fb052e 0x7c2688245054e)) (q (w 0x103420484110072 0x1b401b8021081e 0xbd421a80230a2e 0x18bc2cf85d101b6) (w 0x7e286862b0c3a 0x6f2010c3270fd1 0x7c0bc817102ce 0x7c0bb86db01b6))))) (q (q (q (q (w 0xc0c25c401f81b6 0x22c400f84731416 0x5c445b8680806f 0x36c4588473006e) (w 0x82424c801f08da 0xdc531812a806f 0x8fc10b4037803e 0x199c340872504d6)) (q (w 0x113c2258a650e02 0x297c239846d064e 0xdc00f80db1162 0x10d4011853909a2) (w 0xadc0d940398932 0x13d44bb851f019a 0xe419389bd089e 0xe600f846d0932))) (q (q (w 0xdc01c8a630559 0x22dc5324037803e 0xcbc23685390932 0x8c00f8037081e) (w 0xffc381401f886a 0x28a2011c43d0876 0x3ac00940378196 0x534428830a8073)) (q (w 0x88a023c26300d6 0x24ec346810f0196 0x19ec36e815d00e2 0x32c2ee404d82b2) (w 0x1c449d8913131a 0x19d202ac6eb0db2 0x86c33d406b8216 0x3b41f8892080db)))) (q (q (q (w 0xb0c506406d80da 0x2162d2807904b6 0xfc4038869f0219 0x2f62a288fe811b) (w 0x2f437583271231 0xd52061c4870932 0xc9c1f880710912 0x7c21e83a301b7)) (q (w 0x143431686030217 0x262402c86148257 0x1dd4345864b1222 0x4ac0ae816f0a0e) (w 0xe43b840599416 0xfc448880711312 0x279a01cc06b0412 0x36c1de81cb076a))) (q (q (w 0x824322832707e2 0xe41598179029b 0x1640858159115e 0x180c312874f003e) (w 0x187a02cc50d0c5a 0x6ac06580c5008e 0x28404682dd01da 0x15417f80fd07b6)) (q (w 0x5740b7804d1416 0x282c0ac8435024a 0xe40b2814c808f 0x5645058055008e) (w 0x5c4036806a8073 0x4ac0ac803902ce 0x1434312874f00b2 0xe541394039803e)))))) (q (q (q (q (q (w 0x11e13280bd09d6 0x15624c84870a8a 0x244c009815d0d21 0x32c0648223009a) (w 0x1c449d810f131a 0x269a009c15907e2 0x1eac36b404d81c2 0x1ae29e888280b3)) (q (w 0x7c28380590d7d 0x16601c8411081e 0x1b62d2890100f1 0xa5c17c82bb0dd1) (w 0x212046c53910b2 0x63449d40858266 0x251c36680850f66 0x7c505808d0da2))) (q (q (w 0x1024206840711a2 0x174428780390822 0x187431686030c5e 0x141c02c850d0c56) (w 0x5c43d9893a811b 0x164283808d02b2 0x24ea02cc01f1416 0x6143b8898d006e)) (q (w 0x1c5a01bc07107e2 0x16601c840f00b2 0x1af430a82f101dd 0x1af2046c0cb018a) (w 0x1c4046810d01da 0x7c283868b07e2 0x23602c80390822 0x178c22f82bb01dd)))) (q (q (q (w 0x32c06286d70542 0x1bec009810d0d0e 0x1c401b80ed02f6 0x23434986e507e2) (w 0xf6c01c840f00b2 0x19d2009c01f1416 0x1974347816d117a 0x16606f88c88073)) (q (w 0x23626d83730409 0x28606080b90ab9 0xf941c283ff0175 0x2ee21e843b12f2) (w 0x2ec4c383a90571 0x15542a9856d00ae 0x19e205dc019016e 0x1b3405d86bf117a))) (q (q (w 0x145c08181071342 0x32606f88d103ae 0x22f418882630c89 0xe435f82e50a7a) (w 0x5b40b181751412 0x1d3c30180c902b2 0x189431685bd0b12 0x141c330850d0c5e)) (q (w 0x1982064c013003e 0x1eea070c5070026 0x144bf812d012e 0x23444c7843d0876) (w 0x18b430186250e9e 0x1cb2002c0190a1a 0x75c28b80bb122e 0x180c312874f003e))))) (q (q (q (q (w 0x18bc2c481070c5a 0x28b433c40978a1a 0x1b442878539119e 0x95446880970d16) (w 0x16f44d08005080e 0x162446581070c4a 0x38406f850d0c5e 0x7c0eb80c90a0e)) (q (w 0x2dc4bf40979416 0x2944d840bb8032 0x192c031817d0146 0x23421f40a38cf2) (w 0x18ac30e862d0c06 0x2ec051868a811b 0x142038097128e 0x232c08380b51342))) (q (q (w 0x75c50580e101be 0x16f428788d1003e 0x189412a862f0b12 0x324286862b0c3a) (w 0x5dc33040058a0e 0x4c0648507000a 0xf842078716800b 0x37c28686250e9e)) (q (w 0xe2a002c00501c2 0x66416c8a3910a2 0x25e0ac85450916 0xd42051c0cf11a5) (w 0xcc4052c489064e 0x32617f867c8177 0xf2c004826f0145 0x133421687b905de)))) (q (q (q (w 0xb7c12c88a70296 0x1af435f853d117a 0x7c21a83db0a0e 0x3b60098053000a) (w 0x1f5202ac055003d 0xe8c325806f0176 0x266c2fd843d0fda 0x1b5c35f80550da2)) (q (w 0xb1400f80ed0a0e 0x179202ac01300a6 0x29205dc06100d2 0x192c03780ed9322) (w 0x141c48b86d1128e 0x18ac30e801f0a1e 0x10f41d186250e9e 0x154286862d0c06))) (q (q (w 0x169410a815e81df 0x18bc2e881c304ee 0x18943a782250ed2 0x1434316860312f2) (w 0x944502410b847e 0x12a436885170eda 0x42c33c85f7082e 0x10f41d186d10916)) (q (w 0x1da411f86bd0876 0x1f4c34585171416 0x894316860312f2 0x267428686250e9e) (w 0x3bc18985070dae 0x18943b48005003e 0x15607080550a1a 0x3be0be8827110d)))))))) (q (q (q (q (q (q (q (w 0x4c02980550589 0x101c00280b080ab 0x7da058c055081e 0x1024206808d0266) (w 0x18ac30e862d0c06 0x27bc26e408d8a1a 0x18ac30e80750f76 0x1d62b2860d0a1a)) (q (w 0x1bc03a80ef0cf1 0x2341d18437074e 0x12a436889470c96 0x21c428785370a72) (w 0x1b5c366868b05e2 0x187446885070d7a 0x145c058850d0c56 0x384002801f1416))) (q (q (w 0x1024206840f080e 0x1f4202ac0550822 0x1dbc185406f8912 0xdac13185f900b6) (w 0x26ec346864d1386 0x1400f86d90cf6 0x58c0b6817702b2 0x1d6070805502ea)) (q (w 0x56406488bd0d39 0x38402a816d02ee 0x20dc341408d80ea 0x154432a40b182b2) (w 0x2c415a87bd0d2e 0x56451c40b182b2 0x16c273887e81df 0x31c2ee889d0712)))) (q (q (q (w 0x3bc09e8841019a 0x1a3c32786f504ce 0x56400f80b10cfa 0x5d40b1816d02ee) (w 0x16e03a80e100aa 0x3be32c87af0b69 0x141c34585510c95 0x267c37d410b8652)) (q (w 0x7c046805b0216 0x58c0b6817702b2 0x1d4070805502ea 0x2c429f89b280b7) (w 0x9b4508408d8a2e 0x32442f82f10c9e 0xe60ac850f0072 0x1a1c37d82b501dd))) (q (q (w 0x103c04684d10072 0x154201cc159080e 0x1bbc3298695056a 0x14c01c805b0532) (w 0x5640028013003e 0x5d40b1816d02ee 0x1603a80e100aa 0x21440388a450f95)) (q (w 0x11b400f825f0932 0x19c2009c545000a 0x145c2a28013064e 0x4e00f800508de) (w 0x3a01cc46f0509 0xecc1dd85dd0396 0x30c48883270196 0x4c33186eb0372))))) (q (q (q (q (w 0x1400f8a0b0072 0xddc28a83c68027 0x14f406d8a2f07e2 0x7c21a89d5032e) (w 0xe60098227122e 0x1b7c34a80e30e55 0xe44075834080ab 0x1c406d83530ee2)) (q (w 0xf6c02a832707e2 0x299c1a9405588da 0xfc40388911064e 0x7c236805b861e) (w 0x1400f8055000a 0x1560098039044e 0x15420780370d25 0x89c00f83db0072))) (q (q (w 0x11a009c69d0026 0x11bc23685170eda 0x1400f85070a8a 0x3f4015800514d2) (w 0x3f401582c50026 0x872009c69d0026 0xde29185170a0e 0xb1201cc00508de)) (q (w 0xe4023c22700b6 0xe6002846d003e 0x103c072819f01b5 0x7c28386bd0dae) (w 0x1b6c002846f0026 0x11b400f80470072 0x134401b4039800a 0x1af43cf86d6806f)))) (q (q (q (w 0xe400980370a0e 0xac162846f050a 0x4e002803901fa 0x9942a281a30399) (w 0x72c1d986f28057 0xfc406d802b0502 0xf144b8402b864e 0x25c2a280bd11ba)) (q (w 0x113c27d802b0cc6 0x1264002846d064e 0x1912015c01f02b2 0x151405e88dd078a) (w 0x99c1e28a2a806f 0xc9c01b868f0c9e 0xac0b6816302ea 0x11b400f83db0932))) (q (q (w 0xae0098159000a 0x9942a2873b0629 0x4c0ac846d0d3a 0xae015801f000a) (w 0x4e01580e70025 0xd0400781410501 0x36c0e583530722 0xae19383f100e2)) (q (w 0x4c01bca690009 0xe602d80528027 0x14236801f0026 0x9fc0e2867e8027) (w 0x13f434e854505aa 0x1264193849d089e 0x4c002846d003e 0x113c0748052808f)))))) (q (q (q (q (q (w 0x14e24c844b061e 0x239a02ac00b063d 0x1f4c34582e714e6 0x16e38b85070cc2) (w 0x25dc28f80b51465 0x245c02d407189ea 0xac22b849d089e 0x1423683db064e)) (q (w 0x7c24c80470026 0x14236801f00a6 0x11b401c80370026 0xefc002c01f000a) (w 0x156c06a81028027 0xbf4160887510a6 0x16242e8816b08be 0x96a00fc50d0c5e))) (q (q (w 0x121427440378ab6 0xfb41e08499064e 0x11e1ed80130a86 0x1bca029c1ef0291) (w 0x1994250818f005e 0x1f32017c91d0f3a 0x143c3ce80f1052e 0x2540ee405b848a)) (q (w 0x7fc0fd83ad05fa 0xe1c2bd848d0bd6 0x105c4ee890506e2 0x167c3a787690c3a) (w 0x18bc312862b0ba2 0x1d625582450a1a 0x58422384250d29 0xbf433383a302b2)))) (q (q (q (w 0x124c14b83ef139a 0x247429d879d00b6 0x23340ee405b848a 0x12342bd81fb0bd6) (w 0x27742708371070e 0x18743a7862f0b3e 0x1da425584170c56 0x2422046c50d0c4a)) (q (w 0x23a4270409582d6 0x12ac315861d133a 0xd54020834c812f 0x14c04982928163) (w 0x24e37a866d0a8e 0xbe029802f0cc5 0x1bec339819b0e6d 0x25e04b850c817b))) (q (q (w 0x136c1d185b90881 0x189431587690c3a 0x2f4061c4ab0a1a 0x146424984a1005e) (w 0xfb419381cb14c6 0xbe049881909ee 0xbe01785470d39 0x14c0e381210de5)) (q (w 0x12841f683270396 0x24e40c84f70a32 0xa1404980c30e2d 0xfb453185190926) (w 0x266a049c81909ee 0xf0c0c48443080e 0x23434782470c9e 0x1b9c37886f512da))))) (q (q (q (q (w 0x1d3c04985470dda 0x145c017850d0c4a 0xbe1f68a63000a 0x4a44a880f50d05) (w 0xfb433686d10e5e 0x2f60c789b08127 0x2f430584210241 0x83c17a81cb0a0e)) (q (w 0x12841f6832704fa 0x2f640c84f70a32 0x1b5c16580f50891 0x25c05e867313a2) (w 0x72c5318093048a 0x22c401783ed064e 0x13dc28c84a1008e 0x1a5a049c0131032))) (q (q (w 0x3c204bc72f1496 0x286404b82450f9a 0x18ac2e885890c3a 0x1284049850d0c5e) (w 0x298c13e8519052e 0x13dc1f683270396 0xbc46080b51032 0x24e02388b10026)) (q (w 0x12840f88a3b0a3d 0x19ac1a7833b001e 0x72c4c4861500be 0x13ec27b83ed064e) (w 0x1d202fc819079a 0x141c36b805f0cd2 0x1428b88d1050a 0xa1a03ac02f14c6)))) (q (q (q (w 0xbb40e7809781e6 0x205c44385e5017b 0x35401b801e8187 0x5ac4fe82e1046a) (w 0x1f3c37080c30d06 0x1744382873d0d2e 0x18bc2c48a1911ca 0x1434315861d0632)) (q (w 0x1c5c430808c803f 0x187418c801f048a 0x1434312862b0c12 0xbc049853b00ea) (w 0x13dc27f83cd016a 0x4c1f688191182 0x1428b8a631162 0x8a4333401f808e))) (q (q (w 0x1814525819b0d2a 0x1cac36586810942 0x151c02988df0a32 0x13dc1f683270396) (w 0x1400f871f1032 0xde283805e805f 0x205c44380bd063d 0x240c04a86df0d02)) (q (w 0xf3427f84f707da 0x286434a85bd1032 0x1cac46080b50b12 0x1744315861d00b6) (w 0xdc333850d0c5e 0x1bbc3588727048a 0x28f4002871f005e 0x7c365801f008e))))))) (q (q (q (q (q (q (w 0x156c026889a803f 0xbe15e89cf0b46 0xde06e833507c9 0x6ba015c4890055) (w 0xf6c01540478a86 0x13ec037402b803e 0xac330404d9032 0x6c4026402b8a0e)) (q (w 0x3f428386bf09e6 0x14e00f802b0026 0x1d5c36b853b13e5 0x16241f688c1016a) (w 0x16e009850d0c5e 0x230405a8a19136d 0x4c002851700b6 0x16286862f0b12))) (q (q (w 0x5cc32583c30149 0x41408183310092 0x266a02dc0b51186 0x230402d845d07ba) (w 0x141c00286d10956 0x18bc31285890c12 0x7c00980470a1a 0xd52002c02b00a6)) (q (w 0x6c405d85e50cd6 0x206402681cb079a 0x11b423783ed064e 0x7c0098047000a) (w 0x91c4d74005858a 0x7e0e980968027 0x1423d80390655 0xae21183b6800b)))) (q (q (q (w 0x282c01cc1270e29 0x13650384de808f 0xe2023c505008d 0xe6023812704c2) (w 0x1762023ca0b0d89 0x2142029c0051416 0x1c2a02dc3010f72 0x64081405f8a0a)) (q (w 0x142439f4019820e 0x1b1c002804680eb 0x236281870a808f 0x24e0bb82451009) (w 0x256124817305f9 0x176418f831b11dd 0x16f451f405f80be 0x2ee06a897e812f))) (q (q (w 0x2342ef80530c45 0xd941b4805f0bce 0x81c415405386c2 0xd4202fc21108aa) (w 0x82c1bc81b3004e 0x47a046c4a7089e 0xc43cd40bd80ba 0x30e1f684428063)) (q (w 0x25e0dd809704f5 0x1b4a064c007019d 0x6c403740e18a06 0x11c478837c80df) (w 0x19c45540478da6 0xf3406388d280cf 0x11c07086d481c7 0x32600680c8808f))))) (q (q (q (q (w 0x94c37e82ab027d 0x2f61de80bc81c3 0x5f437e82d71369 0x39e4df838281cb) (w 0x39a074c19312bd 0x3ae1c0837f06f6 0x31606280cb06c9 0x3be1af83630855)) (q (w 0x3c617080ff0aa9 0x14c207ac11b02a5 0x5f42ab40fd8a7a 0x42e2a2820c820b) (w 0x295a070c19101c1 0xdbc2fb410d82c6 0x2160b88084821f 0x2f208dc00b00a5))) (q (q (w 0xabc28f407b80f6 0x1ae400286aa817b 0x47e2388848800b 0x15fc2c4860705d1) (w 0xbe44c802e8243 0x25e06f840f012d 0x422094c3a50bc1 0x1f42095c103058e)) (q (w 0x4b627d88db004e 0x3644b380191301 0x6620881630e9a 0x30a09ec3cd11a5) (w 0x180209fc4250302 0x3844f041418956 0x1dbc07a40e18556 0x11a07ac6fd04ba)))) (q (q (q (w 0x1dc07041498a0e 0x13417e407780ca 0x270c1b58052809b 0x52e124804c81c3) (w 0x53640b882100a5 0x277a0aec96701e1 0xf820afc901139e 0x9243c841658812)) (q (w 0xec4335805482cf 0x3c08d416f8772 0x3c02a40118022 0x46e42d843a80ab) (w 0x1d620b8c3b90021 0x46a0bcc86905a2 0xa342d4878104ae 0x17442ca88fb028e))) (q (q (w 0x183c32082390482 0x12ac1668415115a 0x140c35b411b82ee 0x7c0e9846a82f7) (w 0x23c4356401f867e 0xf3c35b817b000a 0x55c09b8154800b 0x6064bb845482f7)) (q (w 0x60e02e89270e15 0x1ada0c2c1bb0dc5 0x12a402641898e22 0x5c61d88170809b) (w 0x280a0c6ca190ded 0x195a0c7c3a30756 0x5fc1d5818f01ca 0x64e1728740831f)))))) (q (q (q (q (q (w 0x65e38882a1008d 0x6662e886f70e72 0x11520cdc8170921 0xf6427d80cb1476) (w 0xa4431140cb87a2 0xe422086650942 0xe629d879d123a 0x172c3a7858302b9)) (q (w 0x25e443c415d8b8e 0x4843b486070816 0x8d411d857f0b12 0x2de05b8a6c8243) (w 0x65c0cec9170e71 0x181c3a084030e7e 0x57407885890242 0x2de05b87090e62))) (q (q (w 0x10f44bc83ff0251 0x13440cc86070876 0x3c617a87090e62 0x3c4201819d0e7d) (w 0x142402340b7816e 0x1da44fa848e81e3 0x1c2c40b86848243 0x14bc18285368253)) (q (w 0x195c3d1886482bb 0x1214227419783da 0x1fa0ccc3250936 0x31401040298052) (w 0x19c1f8834f0676 0x1d2010c3271222 0x39c250807f8a0e 0x36c0108055008e)))) (q (q (q (w 0x24441e584fb064e 0x2e1c8800a8043 0xd4c1bc839100a9 0xfc419384890f16) (w 0x244403383cb09f6 0x1f8400540c58042 0x2e27d835311b6 0xde4065c0cb0a3d)) (q (w 0x36e1e584f700aa 0x1e12065c4f70195 0x1d043ec8537108a 0x188430d85d10222) (w 0x1ca432b824709c6 0x1c6c35b87210e72 0xe4c06584930a0e 0x11ec06d8395076a))) (q (q (w 0x145c005846d090a 0x13dc1f8832700fe 0x5bc1d180670792 0x31448883cb0042) (w 0xed4419400b808e 0x2e00582da8043 0x33a033c9bd00e9 0xf6427d83cd08c6)) (q (w 0x1214005832707a2 0x18447b800e80ff 0xf2c46d831f0332 0xf4440b882109f6) (w 0x1fe03f8485064e 0xd4a062c40f111d 0x152065c33d07d2 0x297202ac3cd0796))))) (q (q (q (q (w 0x239a06dc36500c2 0x1b8c09082f90576 0x1e7c3a3802d0b92 0x13d44bb85af0f6a) (w 0x113c03887290e82 0x1cfc24c8035122e 0xc9c37b817701e2 0xf3c3b984850016)) (q (w 0x52438d83ed0e42 0x694023807f07d6 0x42c2a289c4805b 0x1214193802d00ea) (w 0xc9c03380470292 0x152a016c149008e 0xac09f8011095a 0xfb4093817101d2))) (q (q (w 0x1c8434286570d32 0x5dc0b5817302c2 0x2c337802d0dee 0x1ec219406782b2) (w 0x3e02e8021001e 0x91c0d2883f09b9 0x187400786570026 0x20a4320863d0b3e)) (q (w 0x122439486b70956 0x13ec3a0846d08f6 0x1c2c1e885410162 0x30c40b8821080e) (w 0xfb40ac8739064e 0x1c84093817111e2 0x2c3378067005a 0x4e00580ce801f)))) (q (q (q (w 0x118c4c5847b0681 0x13ec1e68013000e 0xc9c1e883d90056 0x5c447883ed02b2) (w 0x56c34c8721024e 0x3c34281690cae 0xd3a007c00b0cde 0x1c6407a83970306)) (q (w 0x152009c3b5011e 0x4c1e8814d00f6 0x19c0ac83271042 0x58c34c81750cae) (w 0x19bc007816d0d0a 0x25c39440138016 0xd44052847b0d6e 0x19bc0168739064e))) (q (q (w 0xfac38d800f0016 0x4ec39440218026 0x1ce435b81b3012e 0x3c005866f005a) (w 0xae00983eb0e36 0x137c0fa84b303d1 0x1f142d7861b04ea 0x113425580af0512)) (q (w 0xd428f87290926 0x69418885490a2e 0x98c04e81e30272 0x841d183450056) (w 0x10c02283f90dc6 0x54c20780d101e6 0x1d040a780b5008e 0x1fec08e88d30ede))))))))) (q (q (q (q (q (q (q (w 0x1740088055032e 0xc9c003808900f6 0x564398802d0e72 0x195c21a806705ea) (w 0x1a140b1869902ea 0x2c337800f02da 0x8600983eb0e36 0xae029807701c1)) (q (w 0x1ca43a080970dc5 0x11ec35b89ff01e6 0xd4405280f501ca 0x841da833b0e32) (w 0xac044807b00ba 0x5640168739064e 0x1a640ba865700ce 0x3c0b6868502c6))) (q (q (w 0xfac38d800b0cde 0x5b434280e30026 0x3e005866f001e 0x19402e80e300a5) (w 0x861d5810c8027 0x1d0423d88290e51 0x30c2a080b1080e 0x1da4010872107da)) (q (w 0x33438581010afe 0xb439c8327016a 0x38c32b8049001e 0x4c478871b01b2) (w 0x1f42015c00b0cde 0x48c1a5805f0052 0x38c01583d912ee 0xd9c1af8013064e)))) (q (q (q (w 0x8438d40298d32 0x33438580cb0057 0x1c8441088bb016a 0x5c41a383930692) (w 0x1ce419386990052 0x195c005866f005a 0xf42014c3670026 0xc9c1a3834911b6)) (q (w 0xb942654043819a 0x1161d0817b045a 0x108c39083ab111d 0xd3423d8045080e) (w 0x19bc0168739064e 0x24405a800f0016 0x31c066870b0676 0xb944ff817a808b))) (q (q (w 0x1c841d580c50e82 0x1141f583ed0e36 0x75c048803d0086 0x31c06689290e16) (w 0x19bc0168739016a 0x195c024800f0016 0x10e014835f0026 0xeac3a0840f0f01)) (q (w 0x1c8425482bb05ca 0x1ce406183a102aa 0x1ca42388140808b 0x1b8c16e801f00bf) (w 0x10f430385890496 0xe7439087410756 0x114203842313fe 0xcec01e8929048e))))) (q (q (q (q (w 0x1ce400680070122 0x91c02f401f86be 0x1a401386b70276 0xb439c83ab001e) (w 0x2cc47586e2808b 0x181c2c480450e16 0x1d04022c3ab087a 0x101c21189ff0e42)) (q (w 0x2c337802d0e72 0xd7c32b8049001e 0x11202fc6f90e36 0xb439c8741081e) (w 0x1c6c32b8049001e 0x116005866f0df2 0x54c253839f10d9 0x1c2c03981190912))) (q (q (w 0xd7c016800b064e 0x26c041881a80cb 0x19e33785890af2 0x188427184930301) (w 0x91c394847100ce 0x1a401386b70276 0x11417288bd00ca 0x17c06187210756)) (q (w 0xb439c8327003e 0x124007800b0cde 0x1c6c01480130cae 0xf6200fc0430df2) (w 0xc9c021801f068e 0x50c0308a3a803f 0x113c01383810e16 0x25dc1a580550fa2)))) (q (q (q (w 0x38c19383d911a6 0x2343e84029803e 0x10e01683270fc2 0xeac27187631281) (w 0x2043a04045848e 0x1c840618541080e 0x1ca40738493008a 0x11b423d83490696)) (q (w 0x2d433783270086 0x91c38580610082 0x24a400986570e72 0xa401680e3019a) (w 0x114c25340418016 0x10400881cb0696 0x3343858061064e 0xb400f80e30052))) (q (q (w 0x76c4928184803f 0x31434c859d0e82 0x25041d580210b0a 0x2064394872108e2) (w 0x7c27e84fb0896 0x24a401e803f048e 0xa405a80cd0e16 0x195c47880e30e36)) (q (w 0x19bc01687390026 0x4e024800f0016 0x1b8c06f81bb1005 0x24a442584710506) (w 0x3402e803d007e 0x19bc37b80490e72 0x38c4bb80cd0e16 0x2c19383eb0e36)))))) (q (q (q (q (q (w 0x1ca427e800f005a 0xc9c27d83d10896 0x6ec2b48100803f 0x11ec371872901be) (w 0xfc494812d0506 0x13fc05a803d00c2 0xf640a688170e36 0xc9c41088f107a2)) (q (w 0x2c3378049001e 0x75c07189288043 0x113c013820b0366 0x7c010834b0fa2) (w 0x104406b401f864e 0x19bc37c871b01b2 0x1a64024800f0016 0x195c01687390756))) (q (q (w 0x5fc0ca87210322 0xaa010c01f0026 0x195c01080b511e2 0x5fc0c887210d32) (w 0x1ce400f8013032a 0x4e005866f005a 0x101c207819302a1 0x9d411b8306803f)) (q (w 0x15742d281a9100a 0x8c01b83a507fe 0x61c00f888f0876 0x1c240eb847100e6) (w 0x15fc3a787b50e62 0x1ca42c486070266 0x1604284873f006a 0x19bc05f80490212)))) (q (q (q (w 0x28bc4988156803f 0x314203874100d6 0x7c21883ab11e6 0x29c056824d0d32) (w 0x9406480cf0156 0x1624303857f0e9e 0x424284873f006a 0x1a1405f8049001e)) (q (w 0x19bc01687390026 0x4f4029401f8016 0x16002806100d2 0xffc206848d09c5) (w 0xeac50b88f3048e 0x843b286568043 0x140d38471027a 0x18743da8709003e))) (q (q (w 0x162430381330b0a 0x142439f80350e52 0x12400781090b02 0x1ce40098685017e) (w 0x16005866f005a 0xa8438880950861 0x161c2e780050dee 0x12400780bf0212)) (q (w 0x2c33780130d0a 0x16023802d0e72 0x1c6a00fc8ed0e81 0x16002802191e2) (w 0x4c0058025019d 0x1c841f6832707b2 0xf341e84013800a 0x1c841f683270026))))) (q (q (q (q (w 0x181c0424005800a 0x27dc1f040138b9e 0x39c2508074804b 0x1d040bc86e2804f) (w 0x5743bc8009105e 0x1c8433782f50316 0x1d02004c4f70e52 0x62401c85cd13ae)) (q (w 0x1bdc150824500ea 0xc422a84930012 0x66c02981290886 0x15419d83970732) (w 0x230427d83cd004e 0x3c39c800b1032 0x1ca41a788f1008e 0xd5424486b708f6))) (q (q (w 0x1c84093817107da 0x261938005005a 0x9e09580ff0141 0x11a00cc4190031) (w 0xccc2f6402980ea 0x3041f3402b881a 0x2941d187488063 0x1400780310662)) (q (w 0x19bc02380090182 0x153443340318016 0x7244f681ab0f0e 0x37c06c86e30d32) (w 0x19bc016803101a2 0x1c2c00484350016 0xc600a802901c6 0x7a445e874b0e81)))) (q (q (q (w 0x8dc11e86f70ed2 0x204c40280930afe 0x11c402881a904e2 0x1cc409280310d6e) (w 0x240608517001e 0xd4394802d0e72 0x2c3378029008e 0x181c2d480228063)) (q (w 0x1624152829d046e 0x6a41708271100a 0x1c2435b847100a2 0xe633780c10e62) (w 0x181c21e83a301d9 0x3c2bf85890e9e 0x201a01ec009000a 0xa8437b826305ba))) (q (q (w 0x16c1ad403f852e 0x1d043c2839b0dee 0xa3c414824f1216 0x16341d181170512) (w 0x4d4011843d07ee 0x164430185c9025e 0x16bc2d987b50ed2 0x13c32b803f04ea)) (q (w 0x344371801b002e 0x40c02c81090d32 0x1c24193803d13c6 0xc28b80050e62) (w 0xe424483db0182 0xd439480310d0a 0x11c004866f0052 0x2c0168739001e))))))) (q (q (q (q (q (q (w 0xc62fe81308007 0x14f43c140398876 0xf63a0850f0d32 0xb242c385890025) (w 0x4bc00e82748027 0x1efa00ec58f0f6a 0x1604084801b002e 0x24c40ab8113003a)) (q (w 0x1b8c4fa881105e2 0x1c2437b82a10026 0x1ce406080150e62 0xd4007802d007a) (w 0x101c005866f008e 0x104434c8409081a 0xc20787410a1e 0x195a00bc0290012))) (q (q (w 0xdd411983b50132 0x10fc24481e501b6 0xe9c35b80870022 0x6d40dd857506da) (w 0xb0c13d89cf00da 0xc9c37180df0ea6 0x5400287310e12 0x103401a87290002)) (q (w 0x101c03180e30812 0x15fc3a884110d32 0x162430385850aee 0x3c2c087b503e6) (w 0x22f437b85870b9e 0x103c3a080170d0a 0x1ce400480290006 0x2c33780c1005a)))) (q (q (q (w 0x13fc4694001808e 0x73c0bd801b924a 0x204417888871262 0x1c2c287802d13ea) (w 0x232a00ec02901c6 0x74371800101be 0x5c34288bd0dee 0x104420786990e82)) (q (w 0x2401a8003080e 0x19bc06080150052 0x601080470016 0x217c07b81450079) (w 0x1d0400588f10052 0x2a42c581148007 0x18c415e802f139e 0x1d443be87530026))) (q (q (w 0x7cc2bf874f02ca 0x16043da85870b9e 0x8c446940138206 0xbc440880cd0456) (w 0xa428789f5110e 0x434087875e802b 0xf3c34280150d32 0x1624303877d0a2e)) (q (w 0x40c2bf874f02ca 0x1bdc00986e30e82 0xd439480d10006 0x4478871b0052) (w 0x1cc400780470012 0x1ce4384800b0cde 0x1c442cb4017805a 0x4cc15085e104ea))))) (q (q (q (q (w 0xc37b81f3002e 0x1df400087310e12 0x1ed4394802d0e72 0x181c2c385cf0b02) (w 0x15fc3a781650b12 0x344004800f0206 0x19bc0148047006a 0x24fc478871b0016)) (q (w 0x3c081857f0e9e 0x19bc478871b0012 0x812001c0d10016 0x1f8c4bc863f082e) (w 0x1f141f087c70bf6 0x5e3be840f0956 0xc9c244806f01b5 0x137414f84968043))) (q (q (w 0x9c38882450c22 0x4401086b708e2 0x10f432b83a3095a 0x3c384897911e6) (w 0xb439c80090a2e 0x23c438d80350e52 0x2c3378029008e 0x186c2fd857f0b8e)) (q (w 0x1e414f815e8043 0x1b8c07c80330ab6 0x842088699002a 0x25dc05c80010b8e) (w 0x1bdc1e583cd064e 0x234c00b8741117a 0xd439480d1016a 0x2428b88f10e36)))) (q (q (q (w 0x1ce43848731001e 0x2fc34283cf005a 0x11c005866f0006 0x24040a5402f8052) (w 0x1f444c84930cae 0x5417986e3017a 0x156c1b686990022 0xcd44c084110e06)) (q (w 0x5941f183e105ee 0x401787510e9e 0x1bdc1e584f70172 0x234c00b8741117a) (w 0xd439480d1016a 0x2428b88f10e36 0x1ce43848731001e 0x2fc34283cf005a))) (q (q (w 0x11c005866f0006 0x5434c402f8052 0x24d41f086e30822 0xaec34287510e9e) (w 0x1d0401784a90a6e 0xd439480bf002e 0x1c6c005866f008e 0x24014851711e2)) (q (w 0x1ce43848731001e 0x234c27b83cf005a 0x560688003016a 0x128c45982eb0d31) (w 0xbe44ca874709ae 0xaec00a85c70bf6 0x1bdc01784a90a6e 0x13dc00b8741117a)))))) (q (q (q (q (q (w 0x2d405f88d30d0a 0x1c241e780d10006 0x2428b800f0e62 0xd4394802d0e72) (w 0x2c3378029008e 0x290a001c8f10e36 0x1d1c11986570942 0x3c17c89951436)) (q (w 0x1bdc01687390012 0xa4071800b0cde 0x285c1fa84de802b 0x195c1d582490096) (w 0x2844254817d0042 0x2d405c89770a6e 0xc9c3be8103020e 0x24000800f0e12))) (q (q (w 0xd4394802d0e72 0x15fc00188f10e36 0x11c37b861b0bf6 0xaec071800b0cde) (w 0xa4031850f002a 0x25432b402f8b8e 0x2844109817d1202 0x37c2ad86e3110e)) (q (w 0xaec01780dd01aa 0x1cc4384850f002a 0xd401687390002 0x171c00188f10e36) (w 0x2c33780470dee 0x195a00ac02900c6 0x23cc37181eb020a 0x1534207879f10ce)))) (q (q (q (w 0x2421a80150e82 0xd4394802d0e72 0x19bc02388f10e36 0x1bdc2fd80030016) (w 0x1fe40a340158052 0x17cc01085950952 0x25dc1f983f70a1e 0x2d408787410032)) (q (w 0x22cc08d877d12f2 0x364208818d0ebe 0x49407180150d32 0x1cc43848327079e) (w 0x1ce40048517001e 0xa401a8729005a 0x17ec2bf88f10e36 0x2c33780470dee))) (q (q (w 0x25406e80ba802b 0xa8408181090e22 0x1bdc00a8685017e 0x4023800f0e12) (w 0x23c438d800b0cde 0x15fc2e3802d0e72 0x665288022802b 0x1b8c42f8741081e)) (q (w 0x1cc438480bf00b2 0x40148047001e 0x23c438d800b0cde 0x15fc01687390012) (w 0x1a62010c0150bf6 0x14c06c808b031e 0xfcc00889c3002e 0xe9408784ad0322))))) (q (q (q (q (w 0x10ec479843d0cae 0x22f415a8741081e 0x54010868501c6 0x1cc438483cf0bf6) (w 0x2428b8005001e 0xd4394802d0e72 0x2c3378029008e 0x5600188f10e36)) (q (w 0x1da439c88bd003d 0x1b8c42f801e8043 0x104401e401f81be 0x1d0442f86e303c2) (w 0x84342801f0076 0x1ca401687390012 0x19bc0148047006a 0x1da4478871b0016))) (q (q (w 0x22fc0d0401f802a 0x1ed430382750266 0x16042c482450482 0x2fc15089fd0c52) (w 0x334115801a8043 0xc408801d110e 0x1a1401d87410a1e 0x543a781650042)) (q (w 0xa401a87290efa 0x23c438d801f0dee 0x3c02380090002 0x1c24005866f0e62) (w 0x14da00dc02d0e72 0x90414f8495009a 0x1574069835d0e06 0xaf405c82bb037e)))) (q (q (q (w 0x4c13c827b1132 0x6c01240138efa 0x1d0428780130dc6 0x1cc438481650076) (w 0x1ce40048001001e 0xa401a8729005a 0x1d3c3a888f10e36 0x11c00f86f7002a)) (q (w 0x4ca009c00b0cde 0xd7200dc4010062 0x261c01c83ff0056 0x4dc34282a10036) (w 0x1bdc3988709016a 0x246c469401b8226 0x55c00d801d85e2 0x204417889311422))) (q (q (w 0x3c01687390a1e 0x11c01a87290012 0x7c00a80030052 0x37c3718555132e) (w 0x406a80d90d32 0x1c6c00980dd0e12 0xe005866f11e2 0x3ec20b87dd0b9d)) (q (w 0x1d04207801b8956 0x3544cb855b0006 0x7c37b801301ba 0x1cc438480150ed2) (w 0x1ce40048001001e 0x1c6c01a8729005a 0x19bc014804711e2 0x38016)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14295171077),(1,14899912824),(2,14295310456),(4,14295171168),(5,1745049),(7,14295171105),(8,14631420108),(11,1416266118938182985890287479975469114657570838),(12,32156158279432902574555707519247068787360592461828),(13,305338753207834116439002077554780122321644217713467424),(14,9408798844928486719636),(17,8276094662233603991441753449431069),(19,1012719580152844824450391343129),(20,2064504),(22,1974485),(26,9335092916379678318617),(27,12618036868861837647879),(35,52),(42,117112150016204),(44,84628017354219986402648089),(81,7859258817094125502596),(82,959381083128144008),(91,479159944201176341968668857930105644883993),(113,14295474323),(117,124258572632205),(119,1144037465621446861),(126,1148557007093506231),(127,10330568516987066195975),(143,111225861386506744732450857),(178,1540284404982276118),(179,34155733495845923638968337),(198,84631891463228132818100244),(199,32070850690196588342734580315711086673),(258,2515281262251981731506388558430236),(308,76473302829218064208461976),(351,14610298723676822274079),(430,15053020595190753755202),(524,1540281106178498585),(535,1144037465621446814),(598,139101979517073),(679,1751936540138848260),(682,1787965337157812228),(685,1823994134176776196),(686,1842008532686258180),(708,3547417),(904,11806425149670160670752),(908,62870636590033325060661368),(930,1540287703919812687),(931,139105000063037),(935,3383639),(947,140754603188460),(948,3383679),(1044,1720444884228038750),(1048,1153060605982441581),(1095,29319919473846178935898120),(1104,1035950524204638342),(1118,140204712665245),(1136,15975389310328519335968),(1139,124807321936022),(1144,1761493),(1145,12987016787982039588881),(1169,11275640973),(1203,1540282755445891091),(1212,1585320401457225760),(1227,15089828501747556081668),(1265,10330568523584068886553),(1278,10330469431197724491796),(1279,1148540514217484408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506854 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x27fc1b6874506b9 0x259c2ae80d90d32 0xd439480370002 0x1cc43848029008e) (w 0x23c438d800b0cde 0xf8400184070012 0x23c438d8003080e 0x181c47080568027)) (q (w 0x5621e8167111e 0xe0c05288e701d5 0x1d1c05a80150746 0x27fc17884a1003a) (w 0x37c34c83310dc6 0x59420c83df01a2 0x6c3a0850f0026 0x3c39883270dee))) (q (q (w 0x1da40168739000a 0x153c2b5855b0aba 0xdc384800112ce 0x11c01a87290e9e) (w 0x1c6c00184070052 0x2c337800911e2 0x109c13487668027 0x5645e853d01fa)) (q (w 0x101c39c88290e81 0x278c34c401b8ed2 0x162402c86e3002a 0x22f434280230c0e) (w 0x259c2ae80130036 0x1cc4384874f006e 0x1ce40048001001e 0x11c01a8729005a)))) (q (q (q (w 0x1c6c005866f0052 0x4e001840711e2 0x22f434280bf0031 0xa402387310e12) (w 0x4c2fd857f0002 0x23c438d802d0e72 0xc203800b0cde 0x155200ac00f0012)) (q (w 0x1a640c682bf0172 0x1a1414f84ad13fe 0x91405b871105f6 0x195c398870901fe) (w 0x6637b840711e6 0x12b410283f30021 0x4628b83cf024a 0x2fc4fe89970045))) (q (q (w 0x2941cb80110d0a 0x5437b80190d6e 0x400287310e12 0x15fc2e38029008e) (w 0x23cc32b89790876 0x17ec21e83a50746 0x1c6c005866f0026 0xc203800f11e2)) (q (w 0x6004802d0e72 0x1c00880550145 0x2c4508397001a 0x47c2a68830800f) (w 0x8cc068818f1246 0x1c6400b808f013e 0x1a14071801102fa 0x29435b80270046))))) (q (q (w 0x1d04077842f000e 0x195c1d183a50002 0x10ec4bc88f3087a 0x4c2bf85fb0c36) (w 0xd43948003080e 0xa428b88f10e36 0x140238009086a 0x1c243378731001e)) (w 0x2c19383cf0e72 0x141c2858715005a 0x8e 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h59 h64 h81 h90 h92 h100 h110 h114 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2506854 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1103 85),Z2344,Z3761⟩,⟨(R Z298 u69 69),(R (R Z1390 u92 92) u123 123),Z2680,Z3954⟩,⟨(R Z586 u28 28),Z1635,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4089⟩,⟨Z807,(R u101 Z1941 101),Z3433,Z807⟩⟩,⟨⟨Z61,Z1154,Z2416,Z3832⟩,⟨Z403,Z1512,(R u114 Z2796 114),(R Z4017 u90 90)⟩,⟨(R Z669 u69 69),(R (R Z1733 u36 36) u50 50),(R (R Z3210 u110 110) u122 122),(R Z4138 u124 124)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2009,Z3519,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1197,(R Z2482 u110 110),Z3886⟩,⟨Z473,Z1557,Z2841,(R Z4036 u90 90)⟩,⟨(R Z722 u110 110),Z1817,Z3300,(R Z4166 u124 124)⟩,⟨Z959,(R u100 Z2054 100),Z3608,Z959⟩⟩,⟨⟨(R u100 Z177 100),Z1224,(R (R Z2618 u49 49) u59 59),(R Z3923 u90 90)⟩,⟨Z528,Z1587,(R Z2884 u64 64),Z4061⟩,⟨Z783,(R u101 Z1890 101),Z3333,Z783⟩,⟨(R Z1037 u92 92),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3665,(R Z1037 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1108 85),Z2383,Z3784⟩,⟨Z331,Z1447,(R u114 (R u100 Z2689 100) 114),Z3963⟩,⟨(R (R Z591 u28 28) u44 44),Z1647,(R u58 (R u57 Z2953 57) 58),(R Z4097 u124 124)⟩,⟨Z812,(R u37 Z1961 37),Z3439,Z812⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1166 85),Z2428,Z3861⟩,⟨(R (R Z429 u25 25) u41 41),Z1525,Z2806,Z4021⟩,⟨Z684,(R u100 Z1753 100),(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z4151 u124 124)⟩,⟨Z897,Z2026,Z3525,Z897⟩⟩,⟨⟨Z141,Z1202,(R Z2487 u110 110),Z3900⟩,⟨Z498,Z1561,Z2852,(R Z4041 u90 90)⟩,⟨Z751,(R u100 Z1863 100),(R Z3311 u124 124),Z751⟩,⟨Z970,(R u121 Z2093 121),Z3615,Z970⟩⟩,⟨⟨(R u100 Z183 100),Z1228,(R Z2645 u123 123),Z3934⟩,⟨Z541,Z1592,Z2906,Z4066⟩,⟨Z788,(R u101 Z1898 101),Z3341,Z788⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2221 u123 123),Z3689,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1112 85),Z2389,Z3817⟩,⟨Z344,(R u85 Z1475 85),(R u101 (R u85 Z2742 85) 101),Z3968⟩,⟨(R Z617 u92 92),Z1656,(R u121 Z3137 121),Z4102⟩,⟨Z817,(R u101 Z1985 101),Z3456,Z817⟩⟩,⟨⟨(R u65 Z71 65),Z1180,Z2433,Z3866⟩,⟨(R u65 Z443 65),Z1540,Z2815,Z4027⟩,⟨Z694,Z1765,(R Z3259 u123 123),(R Z4156 u124 124)⟩,⟨(R u114 Z925 114),(R u100 Z2042 100),Z3564,(R u114 Z925 114)⟩⟩,⟨⟨Z155,Z1215,(R (R u114 Z2589 114) u122 122),Z3905⟩,⟨Z512,Z1572,Z2859,(R Z4046 u90 90)⟩,⟨Z773,(R u100 Z1867 100),Z3318,Z773⟩,⟨Z980,(R (R Z2164 u110 110) u122 122),Z3619,Z980⟩⟩,⟨⟨(R u100 Z187 100),(R (R Z1282 u81 81) u90 90),Z2654,Z3938⟩,⟨Z550,Z1598,Z2910,Z4073⟩,⟨Z793,(R u37 Z1908 37),Z3372,Z793⟩,⟨Z1076,(R u100 Z2264 100),Z3722,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1140 21),Z2395,Z3825⟩,⟨Z377,Z1501,(R u114 Z2790 114),(R Z3978 u124 124)⟩,⟨Z645,(R u37 (R u1 Z1672 1) 37),(R (R Z3205 u110 110) u122 122),Z4128⟩,⟨Z821,(R u101 Z1996 101),Z3501,Z821⟩⟩,⟨⟨(R u1 Z103 1),Z1191,(R (R Z2456 u44 44) u64 64),Z3881⟩,⟨Z462,(R Z1547 u90 90),Z2832,Z4032⟩,⟨Z714,(R u100 Z1797 100),Z3292,(R Z4162 u124 124)⟩,⟨Z944,(R u100 Z2048 100),Z3575,Z944⟩⟩,⟨⟨Z172,Z1220,Z2594,Z3917⟩,⟨Z519,Z1583,Z2878,Z4050⟩,⟨Z777,(R u37 Z1875 37),Z3323,Z777⟩,⟨(R Z1011 u28 28),(R (R Z2169 u110 110) u122 122),Z3649,(R Z1011 u28 28)⟩⟩,⟨⟨Z287,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u114 Z2674 114),(R Z3944 u90 90)⟩,⟨Z562,(R (R Z1629 u28 28) u64 64),(R u121 Z2941 121),Z4077⟩,⟨Z797,(R u101 Z1934 101),Z3399,Z797⟩,⟨(R u21 Z1081 21),(R u101 Z2316 101),Z3756,(R u21 Z1081 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1104 85),Z2345,Z3762⟩,⟨Z300,(R (R Z1391 u92 92) u123 123),(R u100 Z2683 100),Z3957⟩,⟨(R (R Z588 u28 28) u44 44),Z1641,(R u58 (R u57 Z2947 57) 58),Z4090⟩,⟨Z808,(R Z1957 u110 110),Z3434,Z808⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1156 85),Z2417,Z3854⟩,⟨Z404,Z1514,(R u114 Z2797 114),Z4018⟩,⟨(R Z670 u69 69),(R u100 Z1749 100),Z3211,Z4140⟩,⟨(R u21 (R u1 Z842 1) 21),Z2011,Z3521,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1199,(R Z2483 u110 110),Z3895⟩,⟨Z484,Z1558,Z2842,(R Z4037 u90 90)⟩,⟨(R Z723 u110 110),(R u100 Z1846 100),Z3304,Z4167⟩,⟨Z962,(R u100 Z2055 100),Z3612,Z962⟩⟩,⟨⟨Z179,Z1225,(R Z2641 u123 123),Z3925⟩,⟨Z531,Z1588,(R Z2885 u64 64),(R Z4062 u124 124)⟩,⟨Z784,(R u101 Z1891 101),Z3337,Z784⟩,⟨Z1038,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3666,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1109 85),Z2385,Z3795⟩,⟨Z333,(R u21 Z1449 21),(R u100 Z2692 100),(R Z3964 u90 90)⟩,⟨Z613,(R Z1653 u92 92),(R u58 (R u57 Z2956 57) 58),(R Z4098 u124 124)⟩,⟨Z813,(R u37 Z1969 37),Z3447,Z813⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1168 85),Z2429,Z3862⟩,⟨(R u65 Z434 65),Z1529,Z2811,Z4023⟩,⟨Z687,(R u114 (R u100 Z1754 100) 114),(R (R Z3236 u59 59) u64 64),Z4153⟩,⟨(R Z906 u50 50),Z2031,Z3543,(R Z906 u50 50)⟩⟩,⟨⟨Z146,Z1203,(R u121 (R u114 Z2516 114) 121),(R Z3901 u90 90)⟩,⟨Z500,Z1562,Z2854,(R Z4043 u90 90)⟩,⟨Z757,(R u100 Z1864 100),(R Z3312 u124 124),Z757⟩,⟨Z971,(R u121 Z2096 121),Z3616,Z971⟩⟩,⟨⟨Z184,Z1230,(R Z2646 u123 123),Z3935⟩,⟨Z543,Z1595,Z2907,Z4068⟩,⟨Z789,(R u101 (R Z1904 u69 69) 101),Z3351,Z789⟩,⟨(R u85 Z1060 85),(R u100 Z2251 100),Z3690,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1129,Z2390,Z3821⟩,⟨Z346,(R u85 Z1481 85),Z2753,Z3971⟩,⟨Z618,(R Z1657 u92 92),(R u121 Z3138 121),Z4120⟩,⟨Z818,(R u101 Z1986 101),Z3458,Z818⟩⟩,⟨⟨Z88,Z1182,Z2434,Z3868⟩,⟨Z455,Z1541,Z2824,Z4028⟩,⟨Z695,Z1782,(R Z3260 u123 123),(R Z4157 u124 124)⟩,⟨(R (R Z930 u81 81) u90 90),(R u100 Z2043 100),Z3569,(R (R Z930 u81 81) u90 90)⟩⟩,⟨⟨Z158,Z1216,(R (R u114 Z2591 114) u122 122),Z3911⟩,⟨Z515,Z1579,Z2862,(R (R Z4047 u90 90) u124 124)⟩,⟨Z774,(R u100 Z1868 100),Z3319,Z774⟩,⟨Z982,(R (R Z2166 u110 110) u122 122),Z3620,Z982⟩⟩,⟨⟨Z188,Z1305,Z2656,Z3939⟩,⟨Z555,Z1599,Z2911,Z4074⟩,⟨Z794,(R u37 Z1913 37),Z3384,Z794⟩,⟨(R u21 Z1077 21),Z2276,Z3724,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1142 21),Z2401,Z3826⟩,⟨Z378,Z1503,(R u114 Z2791 114),Z3980⟩,⟨Z647,(R u101 (R u65 Z1692 65) 101),(R Z3206 u122 122),(R Z4130 u124 124)⟩,⟨Z822,(R u101 Z1997 101),Z3505,Z822⟩⟩,⟨⟨(R u1 Z104 1),Z1193,(R (R Z2458 u44 44) u64 64),Z3883⟩,⟨Z463,Z1553,Z2837,Z4033⟩,⟨(R Z719 u110 110),(R u100 Z1798 100),Z3293,Z4163⟩,⟨Z945,(R u100 Z2049 100),Z3578,Z945⟩⟩,⟨⟨Z173,Z1221,Z2613,Z3918⟩,⟨Z520,Z1584,(R Z2880 u64 64),Z4052⟩,⟨Z778,(R u37 Z1879 37),Z3325,Z778⟩,⟨(R Z1014 u28 28),Z2170,Z3651,(R Z1014 u28 28)⟩⟩,⟨⟨Z288,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u114 (R u100 Z2676 100) 114),Z3945⟩,⟨Z563,(R (R Z1631 u28 28) u64 64),(R u121 Z2942 121),Z4078⟩,⟨Z804,(R u101 Z1935 101),Z3403,Z804⟩,⟨(R u21 Z1083 21),(R u101 Z2317 101),Z3758,(R u21 Z1083 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1106 85),Z2354,Z3763⟩,⟨(R Z322 u5 5),(R (R Z1392 u92 92) u123 123),(R u114 (R u100 Z2685 100) 114),(R Z3958 u124 124)⟩,⟨(R (R Z589 u28 28) u44 44),Z1642,(R u58 (R u57 Z2949 57) 58),Z4095⟩,⟨Z809,(R u37 Z1959 37),Z3436,Z809⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1157 85),Z2418,Z3858⟩,⟨Z405,Z1517,Z2799,Z4019⟩,⟨Z671,(R u114 (R u100 Z1750 100) 114),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4148⟩,⟨Z883,Z2019,Z3522,Z883⟩⟩,⟨⟨(R u65 Z129 65),Z1200,(R Z2484 u110 110),Z3896⟩,⟨Z489,Z1559,Z2849,(R Z4039 u90 90)⟩,⟨Z724,(R u100 Z1861 100),Z3305,Z724⟩,⟨Z967,(R u100 Z2056 100),Z3613,Z967⟩⟩,⟨⟨(R u100 Z180 100),Z1226,(R Z2642 u123 123),Z3927⟩,⟨Z532,Z1589,Z2887,Z4064⟩,⟨Z786,(R u101 Z1894 101),Z3338,Z786⟩,⟨(R Z1040 u92 92),(R (R Z2195 u44 44) u59 59),Z3668,(R Z1040 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1110 85),Z2387,Z3810⟩,⟨Z334,(R u21 Z1455 21),(R u37 (R u21 Z2710 21) 37),Z3965⟩,⟨(R Z615 u92 92),(R Z1654 u92 92),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4100⟩,⟨Z814,(R u37 Z1970 37),Z3449,Z814⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1170 85),Z2430,Z3863⟩,⟨(R u65 Z437 65),Z1530,Z2812,Z4024⟩,⟨Z690,(R u114 Z1755 114),Z3246,Z4154⟩,⟨Z921,(R Z2033 u36 36),Z3547,Z921⟩⟩,⟨⟨Z149,Z1213,(R u114 Z2574 114),Z3902⟩,⟨Z503,Z1563,Z2855,(R Z4044 u90 90)⟩,⟨Z761,(R u100 Z1865 100),(R Z3315 u124 124),Z761⟩,⟨Z972,(R u121 Z2100 121),Z3617,Z972⟩⟩,⟨⟨(R u100 Z185 100),(R u121 Z1274 121),Z2647,Z3936⟩,⟨Z544,Z1596,Z2908,Z4070⟩,⟨Z790,Z1905,Z3352,Z790⟩,⟨(R u85 Z1062 85),(R u100 Z2260 100),Z3716,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1131 21),Z2392,Z3823⟩,⟨Z371,Z1496,Z2769,Z3974⟩,⟨(R Z642 u5 5),(R Z1658 u92 92),(R u121 Z3143 121),(R Z4121 u124 124)⟩,⟨Z819,(R u101 Z1987 101),Z3467,Z819⟩⟩,⟨⟨(R u1 Z91 1),Z1187,Z2435,Z3875⟩,⟨Z459,Z1542,Z2829,Z4030⟩,⟨Z697,Z1785,(R Z3262 u123 123),Z4160⟩,⟨Z936,(R u100 Z2044 100),Z3570,Z936⟩⟩,⟨⟨(R Z163 u36 36),Z1217,(R (R u114 Z2592 114) u122 122),Z3914⟩,⟨Z516,Z1580,Z2866,(R Z4048 u90 90)⟩,⟨Z775,(R u100 Z1870 100),Z3321,Z775⟩,⟨(R Z985 u81 81),(R Z2167 u122 122),Z3633,(R Z985 u81 81)⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1309 u25 25) u28 28),Z2665,Z3940⟩,⟨Z560,Z1606,(R u121 Z2939 121),Z4075⟩,⟨Z795,(R u37 Z1914 37),Z3388,Z795⟩,⟨(R u21 Z1078 21),(R u37 Z2278 37),Z3742,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u21 Z1143 21),Z2411,Z3829⟩,⟨Z400,Z1506,(R u114 Z2792 114),(R Z3983 u90 90)⟩,⟨Z648,(R u101 (R u65 Z1698 65) 101),(R (R Z3207 u110 110) u122 122),Z4132⟩,⟨Z823,(R u101 Z1998 101),Z3512,Z823⟩⟩,⟨⟨(R u65 Z116 65),Z1195,(R (R Z2460 u44 44) u64 64),Z3884⟩,⟨Z470,Z1554,Z2838,(R Z4034 u90 90)⟩,⟨(R Z720 u110 110),(R u100 Z1800 100),Z3294,Z4164⟩,⟨Z954,(R u100 Z2050 100),Z3579,Z954⟩⟩,⟨⟨(R u100 Z174 100),Z1222,(R (R Z2615 u49 49) u59 59),Z3919⟩,⟨Z521,Z1585,(R Z2881 u64 64),Z4054⟩,⟨Z781,(R u37 (R Z1888 u5 5) 37),Z3327,Z781⟩,⟨(R Z1015 u28 28),Z2188,Z3661,(R Z1015 u28 28)⟩⟩,⟨⟨Z291,(R (R Z1366 u28 28) u59 59),(R u114 Z2677 114),Z3946⟩,⟨Z565,(R (R Z1632 u28 28) u64 64),(R u121 Z2943 121),Z4082⟩,⟨Z805,(R u101 Z1937 101),Z3417,Z805⟩,⟨(R u21 Z1084 21),(R Z2325 u110 110),Z3759,(R u21 Z1084 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1107 85),Z2382,Z3764⟩,⟨(R Z326 u5 5),(R Z1393 u123 123),(R u114 Z2686 114),Z3960⟩,⟨(R (R Z590 u28 28) u44 44),Z1646,(R u58 (R u57 Z2950 57) 58),Z4096⟩,⟨Z811,(R u37 Z1960 37),Z3437,Z811⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1159 85),Z2424,Z3860⟩,⟨Z406,Z1524,Z2803,Z4020⟩,⟨Z683,(R u114 (R u100 Z1752 100) 114),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4150⟩,⟨Z894,Z2025,Z3524,Z894⟩⟩,⟨⟨Z139,Z1201,(R Z2485 u110 110),Z3897⟩,⟨Z492,Z1560,Z2850,(R Z4040 u90 90)⟩,⟨Z747,(R u100 Z1862 100),Z3306,Z747⟩,⟨Z969,Z2061,Z3614,Z969⟩⟩,⟨⟨(R u100 Z182 100),Z1227,(R Z2644 u123 123),Z3933⟩,⟨Z539,Z1591,Z2899,Z4065⟩,⟨Z787,(R u101 Z1895 101),Z3339,Z787⟩,⟨(R u21 Z1044 21),(R (R Z2196 u41 41) u59 59),Z3670,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1111 85),Z2388,Z3816⟩,⟨Z335,(R u21 Z1461 21),(R u37 (R u21 Z2716 21) 37),Z3966⟩,⟨(R Z616 u92 92),(R Z1655 u92 92),(R u121 Z3132 121),Z4101⟩,⟨Z816,(R u37 Z1972 37),Z3452,Z816⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1171 85),Z2431,Z3864⟩,⟨(R u65 Z440 65),Z1536,Z2813,Z4025⟩,⟨Z692,(R u114 Z1758 114),(R Z3258 u123 123),Z4155⟩,⟨(R u114 Z922 114),(R Z2034 u36 36),Z3563,(R u114 Z922 114)⟩⟩,⟨⟨Z152,Z1214,(R (R u114 Z2588 114) u122 122),Z3903⟩,⟨(R Z506 u90 90),Z1571,Z2856,(R Z4045 u90 90)⟩,⟨Z771,(R u100 Z1866 100),Z3317,Z771⟩,⟨Z979,Z2117,Z3618,Z979⟩⟩,⟨⟨(R u100 Z186 100),(R u121 Z1277 121),Z2652,(R Z3937 u124 124)⟩,⟨Z546,Z1597,Z2909,Z4072⟩,⟨Z792,(R u37 Z1907 37),Z3353,Z792⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2262,Z3719,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u21 Z1133 21),Z2394,Z3824⟩,⟨Z372,Z1500,(R Z2778 u50 50),Z3977⟩,⟨(R Z644 u5 5),(R u37 (R u1 Z1666 1) 37),Z3158,Z4123⟩,⟨Z820,(R u101 Z1995 101),Z3491,Z820⟩⟩,⟨⟨(R u1 Z92 1),Z1189,Z2437,Z3880⟩,⟨Z460,Z1546,Z2830,(R Z4031 u124 124)⟩,⟨Z698,(R Z1788 u36 36),(R Z3263 u123 123),Z4161⟩,⟨Z943,Z2046,Z3572,Z943⟩⟩,⟨⟨(R Z164 u36 36),Z1219,(R (R u114 Z2593 114) u122 122),(R Z3915 u124 124)⟩,⟨Z518,Z1582,Z2869,(R Z4049 u90 90)⟩,⟨Z776,(R u37 Z1873 37),Z3322,Z776⟩,⟨Z989,(R (R Z2168 u110 110) u122 122),Z3645,Z989⟩⟩,⟨⟨Z284,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z2671 u36 36) u50 50),Z3943⟩,⟨Z561,(R (R Z1628 u28 28) u64 64),(R u121 Z2940 121),(R Z4076 u124 124)⟩,⟨Z796,(R u101 Z1932 101),Z3395,Z796⟩,⟨(R u21 Z1080 21),(R u37 Z2285 37),Z3746,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1144 21),Z2412,Z3830⟩,⟨Z401,Z1511,Z2794,(R Z4011 u124 124)⟩,⟨Z654,(R u101 (R u65 Z1703 65) 101),(R (R Z3209 u110 110) u122 122),Z4134⟩,⟨Z825,(R u101 Z2000 101),Z3515,Z825⟩⟩,⟨⟨(R u65 Z117 65),Z1196,(R (R Z2461 u44 44) u64 64),Z3885⟩,⟨Z471,Z1556,Z2839,(R Z4035 u90 90)⟩,⟨(R Z721 u110 110),(R u100 Z1801 100),Z3299,(R Z4165 u124 124)⟩,⟨Z956,Z2052,Z3602,Z956⟩⟩,⟨⟨(R u100 Z176 100),Z1223,(R (R Z2616 u49 49) u59 59),Z3922⟩,⟨Z522,Z1586,(R Z2883 u64 64),Z4058⟩,⟨Z782,(R u101 Z1889 101),Z3328,Z782⟩,⟨Z1021,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3663,Z1021⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1389 u92 92) u123 123),(R u100 Z2679 100),Z3948⟩,⟨Z576,Z1634,(R u121 Z2944 121),Z4084⟩,⟨Z806,(R u101 Z1938 101),Z3432,Z806⟩,⟨(R u21 Z1085 21),Z2333,Z3760,(R u21 Z1085 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
