import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2714651 : Store4 := (node (node (node (node (node (lf 57349) (lf 7449468967) (lf 68725987057693) (lf 3178773)) (node (lf 96216999387271) (lf 139100905971885) (lf 141302345490593) (lf 3391835)) (node (lf 118208171532423) (lf 963883583378350214) (lf 1941613) (lf 109960827043856)) (node (lf 6509830173) (lf 6510223433) (lf 140754200477928) (lf 139651399532616))) (node (node (lf 11074117765) (lf 401453) (lf 139103322218653) (lf 3309863)) (node (lf 14161191059) (lf 516157) (lf 59930162520101) (lf 3424613)) (node (lf 10404368998033204142098) (lf 1044945627757707400) (lf 8523735143) (lf 136349643374616)) (node (lf 1351717) (lf 14698586323) (lf 68727732019293) (lf 138553766936676))) (node (node (lf 11208351879) (lf 103366241173668) (lf 52232909938719) (lf 3473729)) (node (lf 86321931657363) (lf 117111747322053) (lf 13208364209916567371846) (lf 3482023)) (node (lf 103914654638229) (lf 14832771277) (lf 7449747505) (lf 1294366)) (node (lf 15503581351) (lf 120960574849172) (lf 1720444884832075870) (lf 15503581351))) (node (node (lf 110510650499205) (lf 1548349) (lf 140202699612319) (lf 3260747)) (node (lf 6641530511650192507012) (lf 47833655336967) (lf 7047274569) (lf 3441021)) (node (lf 7010483411371519295630) (lf 14027448519) (lf 2056419) (lf 1638472)) (node (lf 12483674284) (lf 104576584825608357357961242) (lf 141304157634784) (lf 12483674284)))) (node (node (node (lf 1106053) (lf 12819243183) (lf 105181121531399715726917660) (lf 3227927)) (node (lf 927837190414786694) (lf 1135011022429913244) (lf 1153045214564942032) (lf 3318163)) (node (lf 18143619768341) (lf 44535120453701) (lf 8389501005) (lf 126453501706256)) (node (lf 88521357631641) (lf 123709085573321) (lf 2056315) (lf 136353669906516))) (node (node (lf 7231862348606289805445) (lf 97318457409680) (lf 139103053652125) (lf 3326251)) (node (lf 46730922074131) (lf 499761) (lf 13134568226422340206628) (lf 3359079)) (node (lf 120407194837147) (lf 1695949) (lf 8523735087) (lf 98966515908636)) (node (lf 1315079681447600132) (lf 1744981) (lf 14020088513050138345532) (lf 139654620758136))) (node (node (lf 13356032135) (lf 103366241058964) (lf 69825364418591) (lf 3178821)) (node (lf 117108525670547) (lf 117111478853765) (lf 128108608413863) (lf 3375481)) (node (lf 8117288054694580748428) (lf 13758931085) (lf 1657384043480219696) (lf 123155906297886)) (node (lf 15637717129) (lf 1540278906820018198) (lf 9445881521099734106334) (lf 15637717129))) (node (node (lf 10268844169) (lf 68723570860085) (lf 9371954918371161194702) (lf 3490127)) (node (lf 47830433718291) (lf 12027664488512367419398) (lf 66527500738633) (lf 3359103)) (node (lf 8191210140627843072142) (lf 16040714439) (lf 1859763) (lf 1867876)) (node (lf 11879686309) (lf 9224371956933029675162) (lf 3227907) (lf 11879686309)))) (node (node (node (lf 1089541) (lf 11745419407) (lf 123709890977949) (lf 3326235)) (node (lf 7674638247921714299016) (lf 8523341883) (lf 1153045214564843680) (lf 3473761)) (node (lf 88520954912905) (lf 12101532530700077023240) (lf 68726792429613) (lf 98966247473176)) (node (lf 123705863954585) (lf 941365585509941392) (lf 8523833435) (lf 136353804124246))) (node (node (lf 1543626759) (lf 12550840499) (lf 69825498701915) (lf 3424565)) (node (lf 46731190542357) (lf 55530505183301) (lf 128108474179749) (lf 3506535)) (node (lf 1286173) (lf 1679437) (lf 131407143362735) (lf 117658213859356)) (node (lf 15369412773) (lf 1531270608053633044) (lf 141304224522429) (lf 15369412773))) (node (node (lf 40133852274697) (lf 991257) (lf 140202833862875) (lf 3375433)) (node (lf 117108525703317) (lf 125908377182341) (lf 9076843046387410583718) (lf 3473785)) (node (lf 86441664369572614550798358) (lf 6376005711) (lf 811091) (lf 138549069316126)) (node (lf 127554490237064) (lf 1108007568553951430) (lf 9445881518900173848766) (lf 127554490237064))) (node (node (lf 42333143965709) (lf 4094009373) (lf 53332690051105) (lf 3473749)) (node (lf 47830836371463) (lf 113812943986823) (lf 15638257893) (lf 3473791)) (node (lf 2214846489) (lf 8781650092566125265038) (lf 16712130791) (lf 2080894)) (node (lf 15906218149) (lf 53332555816989) (lf 3326211) (lf 15906218149)))) (node (node (node (lf 4630683653) (lf 16040452239) (lf 123709890928845) (lf 3227941)) (node (lf 3422724115) (lf 140200551866527) (lf 194620404039779) (lf 3309923)) (node (lf 84122707067016) (lf 114912455614601) (lf 139104127393965) (lf 117657945423896)) (node (lf 123705863938193) (lf 6107603027) (lf 16980598971) (lf 136354475212896))) (node (node (lf 10134560903) (lf 4094074901) (lf 53332690001951) (lf 3522875)) (node (lf 46731190509573) (lf 55531042086981) (lf 1044961022799544484) (lf 3375473)) (node (lf 88521223397525) (lf 6241755205) (lf 131407076245678) (lf 136349911810076)) (node (lf 1026919682631049348) (lf 120960574963908) (lf 1139548160517701820) (lf 1026919682631049348))) (node (node (lf 110511187370119) (lf 12819341499) (lf 123710025162911) (lf 3490121)) (node (lf 99516339626117) (lf 1630279) (lf 7047274597) (lf 3219847)) (node (lf 105014166282391) (lf 5302181903) (lf 2056439) (lf 116560312827956)) (node (lf 163831125229612) (lf 1108007568553853078) (lf 141304358969569) (lf 163831125229612))) (node (node (lf 95118293049477) (lf 103916399665309) (lf 1585320401457250336) (lf 3424599)) (node (lf 87421443301511) (lf 127008023109831) (lf 136904835899593) (lf 85771570872336)) (node (lf 2214830105) (lf 6510223439) (lf 16577781975) (lf 125357748158536)) (node (lf 1433647) (lf 68725987057749) (lf 3482023) (lf 1433647))))) (node (node (node (node (lf 155653) (lf 7449600047) (lf 68725718556749) (lf 3227925)) (node (lf 113809185431687) (lf 139100905971869) (lf 123709890896033) (lf 3178845)) (node (lf 711652314142883974) (lf 1035941177416278150) (lf 8389501029) (lf 116557896908816)) (node (lf 2214797329) (lf 53331750363153) (lf 17181909238) (lf 123159530176596))) (node (node (lf 11074183301) (lf 401425) (lf 139103053717709) (lf 3326247)) (node (lf 10403111059) (lf 4228358193) (lf 55531981545509) (lf 3457381)) (node (lf 10404369013426366930962) (lf 1044949476249747592) (lf 7449927759) (lf 138548666662936)) (node (lf 55528894341157) (lf 14295916691) (lf 1711436586065690716) (lf 139653278580836))) (node (node (lf 13355835527) (lf 103366241173652) (lf 69825364451359) (lf 3506497)) (node (lf 99516071190675) (lf 125907840344261) (lf 13208364209916567371814) (lf 3359091)) (node (lf 103914654638221) (lf 15906513101) (lf 1657385143260479568) (lf 109961766567966)) (node (lf 15503515783) (lf 1761367) (lf 1720444884832075838) (lf 15503515783))) (node (node (lf 10268778629) (lf 4094124085) (lf 140202699579599) (lf 3293515)) (node (lf 7822122132367603810436) (lf 56629748359175) (lf 66527500755017) (lf 3473789)) (node (lf 8191075032088930599054) (lf 14966989007) (lf 2056403) (lf 1736788)) (node (lf 3288703013) (lf 14967087323) (lf 3162371) (lf 3288703013)))) (node (node (node (lf 1204357) (lf 11879702671) (lf 105181121517887267174711324) (lf 3293463)) (node (lf 26939175854089) (lf 1135011022429847708) (lf 1013431976714698912) (lf 3375457)) (node (lf 13745439023113) (lf 12101532530700077023300) (lf 8389500973) (lf 139647641436176)) (node (lf 88521357631633) (lf 123709085556937) (lf 8523849851) (lf 139652204838996))) (node (node (lf 1105927) (lf 3959857203) (lf 9298167940976811278492) (lf 3195187)) (node (lf 29139004465171) (lf 1441185969645944864) (lf 13134550210374361710628) (lf 3408231)) (node (lf 120407194820755) (lf 1794253) (lf 13503584176538181550126) (lf 1277980)) (node (lf 1315106069726666756) (lf 51132995510293) (lf 1711436585126035516) (lf 139654889193596))) (node (node (lf 7305658333200028598407) (lf 434201) (lf 105784551419033653416149022) (lf 3227973)) (node (lf 117110136283283) (lf 125907571875973) (lf 9076870068535266394310) (lf 3408249)) (node (lf 8117414157133615939732) (lf 15906611405) (lf 1007715) (lf 125354929586206)) (node (lf 96768164659336) (lf 1540282755446259734) (lf 9445881521099734106302) (lf 96768164659336))) (node (node (lf 13490069641) (lf 4094074925) (lf 9371954918371161129118) (lf 3375445)) (node (lf 47830836387863) (lf 12027736546106405347334) (lf 8121032777) (lf 3383707)) (node (lf 1318945) (lf 13893165199) (lf 1728691) (lf 1884262)) (node (lf 12685025453) (lf 1810525) (lf 3252619) (lf 12685025453)))) (node (node (node (lf 1409359877) (lf 16040452263) (lf 139103053766869) (lf 3522845)) (node (lf 7674638256168252850316) (lf 8523341871) (lf 1153045214430625952) (lf 3490145)) (node (lf 720660063086346376) (lf 12101532530700077006856) (lf 13429788191944442740780) (lf 1245208)) (node (lf 123705863954577) (lf 1008921229322190992) (lf 8523833403) (lf 139652339056726))) (node (node (lf 2617434119) (lf 12148170899) (lf 53332690034719) (lf 3506485)) (node (lf 46730922074117) (lf 55531042054213) (lf 130307497435301) (lf 3309933)) (node (lf 51129237069845) (lf 5436448837) (lf 140203773255855) (lf 123155772080156)) (node (lf 15369281669) (lf 12544200348022960848916) (lf 1153060609606910172) (lf 15369281669))) (node (node (lf 84122371432583) (lf 171531867422744) (lf 123710025195679) (lf 3408201)) (node (lf 99516071190661) (lf 954875284611965060) (lf 9076870068535266164902) (lf 3506553)) (node (lf 86441664369572614550798350) (lf 7449747535) (lf 811059) (lf 139648580960286)) (node (lf 127555161342088) (lf 999917328870719638) (lf 9408965512754617893054) (lf 127555161342088))) (node (node (lf 86321394720901) (lf 8389107757) (lf 1585320401457348688) (lf 3490133)) (node (lf 10256524826167014998022) (lf 127008023060679) (lf 136904835915977) (lf 3506559)) (node (lf 2214846481) (lf 1712209) (lf 16712130775) (lf 116561655005256)) (node (lf 12684992653) (lf 68725718605909) (lf 3350935) (lf 12684992653)))) (node (node (node (lf 9463472261) (lf 8781505959783715618958) (lf 139103322218709) (lf 3309861)) (node (lf 10134659219) (lf 140200551768223) (lf 15504023779) (lf 3342691)) (node (lf 87971199107208) (lf 1044949476249747652) (lf 130307430383788) (lf 123155503644696)) (node (lf 123705863905425) (lf 5704933395) (lf 17114816731) (lf 138553498501216))) (node (node (lf 11208302727) (lf 3557072917) (lf 69825498701903) (lf 3350935)) (node (lf 46732801187861) (lf 55531042021381) (lf 1062975421309026468) (lf 3408241)) (node (lf 103914654638235) (lf 7315497029) (lf 139654017433774) (lf 138548935098396)) (node (lf 1368103) (lf 120960574963860) (lf 1153060608667254972) (lf 1368103))) (node (node (lf 13490004103) (lf 12685107355) (lf 140202833862863) (lf 3162443)) (node (lf 117108525670533) (lf 47834058006599) (lf 66527500755045) (lf 3375485)) (node (lf 122606352326807) (lf 7449862223) (lf 2023651) (lf 117659824472116)) (node (lf 1433773) (lf 9076798001593970114710) (lf 141304224751841) (lf 1433773))) (node (node (lf 112710479093893) (lf 139100906021045) (lf 1585320401323032608) (lf 3473751)) (node (lf 118208171548823) (lf 118211393151111) (lf 16712016101) (lf 86871082516496)) (node (lf 53328528777241) (lf 53331750395977) (lf 2039929) (lf 126457259802696)) (node (lf 3288719399) (lf 53332555767837) (lf 3514795) (lf 3288719399))))) (node (node (node (node (lf 155655) (lf 7449468943) (lf 51132995575837) (lf 3326229)) (node (lf 96217938927759) (lf 139100905906333) (lf 141302345474209) (lf 3277149)) (node (lf 963857191810515078) (lf 1035945575865442438) (lf 7315693645) (lf 123154966773776)) (node (lf 6509830169) (lf 5436416017) (lf 16712122600) (lf 125358553464916))) (node (node (lf 13221666949) (lf 11879702673) (lf 121510330736797) (lf 3244331)) (node (lf 7748434236364146507923) (lf 4228358177) (lf 59930162274341) (lf 3506533)) (node (lf 87421711769747) (lf 1044949476249731208) (lf 7449927727) (lf 139648178307096)) (node (lf 55528357404677) (lf 14698602707) (lf 1711436586065690684) (lf 138553901154406))) (node (node (lf 11208417415) (lf 99517749035156) (lf 69825364418639) (lf 3522881)) (node (lf 117108257235091) (lf 112713432342661) (lf 13208337187768711561254) (lf 3391859)) (node (lf 121508719763613) (lf 14832738501) (lf 1657385143260479536) (lf 116558836432926)) (node (lf 126455515504774) (lf 1540282755446358086) (lf 1720444884831944766) (lf 126455515504774))) (node (node (lf 110511187370117) (lf 4094124061) (lf 140202699579551) (lf 3342667)) (node (lf 7822230220957683957892) (lf 56630687948871) (lf 8121032805) (lf 3506557)) (node (lf 8191210140627843104918) (lf 16040730831) (lf 2056371) (lf 1753174)) (node (lf 7315267629) (lf 16846151899) (lf 3187075) (lf 7315267629)))) (node (node (node (lf 1204359) (lf 16040468655) (lf 123709890978005) (lf 3326231)) (node (lf 114910844690577) (lf 1135011022027194524) (lf 1153045214564941984) (lf 3408225)) (node (lf 18143619751945) (lf 99135754491495030974873608) (lf 7315497005) (lf 85772107743256)) (node (lf 123705863954589) (lf 114912724066449) (lf 8389615707) (lf 123159664394326))) (node (node (lf 1543577607) (lf 3557187603) (lf 1826911) (lf 3309875)) (node (lf 46731190509587) (lf 1613893) (lf 13134568226422339960868) (lf 3424615)) (node (lf 120409073901723) (lf 1794255) (lf 140203773452495) (lf 109961632350236)) (node (lf 12148121765) (lf 1531274456545771588) (lf 141304224653533) (lf 12148121765))) (node (node (lf 1122313) (lf 991285) (lf 105785658228184424664121374) (lf 3227975)) (node (lf 86321931657349) (lf 125908377247941) (lf 9076870068535266394278) (lf 3424633)) (node (lf 8117414157133615890572) (lf 15906480269) (lf 1007699) (lf 126454441230366)) (node (lf 127555161342116) (lf 122609976533143) (lf 9445881521099733975230) (lf 127555161342116))) (node (node (lf 13490135177) (lf 4094074909) (lf 9371950412022486253726) (lf 3391829)) (node (lf 47830433718279) (lf 118211393167559) (lf 136904835916005) (lf 3408255)) (node (lf 2214846493) (lf 16040845519) (lf 1126035161941164210) (lf 2031736)) (node (lf 15906250925) (lf 53332555817045) (lf 3293443) (lf 15906250925)))) (node (node (node (lf 4630585349) (lf 12819226767) (lf 121510733455517) (lf 3359007)) (node (lf 1204243) (lf 8523341855) (lf 1859683) (lf 3514795)) (node (lf 720660063086346376) (lf 114912455614661) (lf 139104127590605) (lf 109961363914776)) (node (lf 88521223381137) (lf 1728595) (lf 17114833147) (lf 125359358771296))) (node (node (lf 4764917767) (lf 1482805) (lf 53332690001999) (lf 3522869)) (node (lf 46732801155093) (lf 46734143692805) (lf 1062977070778040516) (lf 3285391)) (node (lf 51131384569877) (lf 6241787981) (lf 139654017630414) (lf 125354795368476)) (node (lf 99517413499013) (lf 1531274456545656852) (lf 1153060609606910140) (lf 99517413499013))) (node (node (lf 9731907719) (lf 4228358203) (lf 123710025162959) (lf 3424585)) (node (lf 117108257235077) (lf 1026932878649892996) (lf 9076870067985174806694) (lf 3539321)) (node (lf 86441664369572614550765582) (lf 6375989319) (lf 679987) (lf 1474612)) (node (lf 127555161325704) (lf 1108007568553951382) (lf 141304359002361) (lf 127555161325704))) (node (node (lf 95118293082253) (lf 8389107741) (lf 1585320401457348640) (lf 3359063)) (node (lf 87421443301523) (lf 118210990497927) (lf 16712016103) (lf 3539327)) (node (lf 53328528793617) (lf 53331750412361) (lf 17114783975) (lf 117661166649416)) (node (lf 15906349229) (lf 51133398294557) (lf 3416479) (lf 15906349229)))) (node (node (node (lf 10000343173) (lf 1450033) (lf 123709890928797) (lf 3211559)) (node (lf 10403094675) (lf 105015844126878) (lf 15436906723) (lf 3375461)) (node (lf 87971199090824) (lf 936859236700815496) (lf 138554371571884) (lf 125354526933016)) (node (lf 725166411895472272) (lf 5839151123) (lf 17114816699) (lf 139653010145376))) (node (node (lf 13355786375) (lf 11363464594523139899412) (lf 69825498701855) (lf 3375425)) (node (lf 46732801122309) (lf 11953940561512800755716) (lf 1062977070777794724) (lf 3441009)) (node (lf 103914386186389) (lf 7315628109) (lf 7449976913) (lf 139648446742556)) (node (lf 161631296610310) (lf 117112082825364) (lf 2089087) (lf 161631296610310))) (node (node (lf 84122371432581) (lf 12819325083) (lf 140202833862815) (lf 3195211)) (node (lf 117110136348821) (lf 56630151028807) (lf 57731273498697) (lf 3391869)) (node (lf 87421577519247) (lf 7449731087) (lf 2023635) (lf 123157382692916)) (node (lf 1532077) (lf 6376104027) (lf 141304291885280) (lf 1532077))) (node (node (lf 918828891648401540) (lf 139100906021021) (lf 141302345490653) (lf 3490135)) (node (lf 118207768879239) (lf 127007486173319) (lf 15638241481) (lf 98965710602256)) (node (lf 2214830097) (lf 5436448841) (lf 25233924200) (lf 136352864600136)) (node (lf 4228259887) (lf 68725987057741) (lf 3547567) (lf 4228259887))))) (node (node (node (node (lf 141838207991812) (lf 11879702695) (lf 68725718556701) (lf 3211543)) (node (lf 113811198828687) (lf 851282596235411612) (lf 141302345375905) (lf 3211615)) (node (lf 1253401) (lf 1646665) (lf 7315693613) (lf 125353990062096)) (node (lf 6509830161) (lf 6510223377) (lf 17181909224) (lf 126458065109076))) (node (node (lf 13221798021) (lf 11879686289) (lf 139103053717661) (lf 3309867)) (node (lf 1220629) (lf 516145) (lf 13134568226422340206660) (lf 3539301)) (node (lf 102815008792731) (lf 181425459019852) (lf 8523735119) (lf 86871887822876)) (node (lf 55528894275589) (lf 14430134419) (lf 1711436586065559612) (lf 139653412798566))) (node (node (lf 13355901063) (lf 846776247694688404) (lf 52232641437727) (lf 3547567)) (node (lf 99516339626131) (lf 125908377215173) (lf 13208364209916567142438) (lf 3252619)) (node (lf 6936696433977169445004) (lf 15906480325) (lf 1657385142991847472) (lf 117658348077086)) (node (lf 15637733541) (lf 1540282755446358038) (lf 1720444884026638398) (lf 15637733541))) (node (node (lf 13490004101) (lf 8389107771) (lf 140202699514015) (lf 3359055)) (node (lf 1237015) (lf 56630687883271) (lf 7047258185) (lf 3539325)) (node (lf 8191210140627843104910) (lf 14966972615) (lf 1859795) (lf 1835104)) (node (lf 7315234853) (lf 14967070875) (lf 3195139) (lf 7315234853)))) (node (node (node (lf 9798992004) (lf 12819226791) (lf 139103322218715) (lf 3277083)) (node (lf 6493974569610265067656) (lf 1564735) (lf 9445746397716005126304) (lf 3440993)) (node (lf 88520954929301) (lf 12101532526851584983048) (lf 68726792429645) (lf 86871619387416)) (node (lf 88521357598865) (lf 123709085524113) (lf 8389615675) (lf 126458199326806))) (node (node (lf 2617319431) (lf 1378133375302656018) (lf 53332690034775) (lf 3391797)) (node (lf 46732801122323) (lf 46734412161093) (lf 130307766132933) (lf 3457383)) (node (lf 837756402579759250) (lf 14631420108) (lf 140203773452463) (lf 116558702215196)) (node (lf 12148056197) (lf 1531274456545771540) (lf 141304224653501) (lf 12148056197))) (node (node (lf 40133315338247) (lf 8120606745) (lf 123710025195735) (lf 3342663)) (node (lf 99516339658901) (lf 117111747289221) (lf 8781695141208057757862) (lf 3449251)) (node (lf 1302559) (lf 5436465223) (lf 1007667) (lf 136350046027806)) (node (lf 1044931881714614408) (lf 135804653068439) (lf 9445881521099197104318) (lf 1044931881714614408))) (node (node (lf 15944059559941) (lf 8389107765) (lf 1843297) (lf 3424597)) (node (lf 47830836371475) (lf 127007486189767) (lf 128108608659657) (lf 3441023)) (node (lf 53328528793629) (lf 16040714383) (lf 17114800375) (lf 2064508)) (node (lf 12684992677) (lf 68725987057755) (lf 3318163) (lf 12684992677)))) (node (node (node (lf 2483200005) (lf 16040583343) (lf 139103053766813) (lf 3522847)) (node (lf 1543675923) (lf 69823216705567) (lf 6913040483) (lf 3539297)) (node (lf 87971199107220) (lf 128107132035271) (lf 139104127590573) (lf 116558433779736)) (node (lf 123705863938201) (lf 5839167571) (lf 16980599003) (lf 126458870415456))) (node (node (lf 4765048839) (lf 29140480991253) (lf 69825498701911) (lf 3227961)) (node (lf 29139004465157) (lf 55530236715013) (lf 1062977070778040484) (lf 3309935)) (node (lf 85837127663781805736230924) (lf 7315529805) (lf 139654017630382) (lf 126454307012636)) (node (lf 125906229436549) (lf 121510330671253) (lf 1153060609606779068) (lf 125906229436549))) (node (node (lf 10268778631) (lf 94905178124558541550665754) (lf 140202833862871) (lf 3457353)) (node (lf 117110136316053) (lf 1026937276964839556) (lf 1908841) (lf 3187075)) (node (lf 88521357615255) (lf 7449731143) (lf 1666398938913718322) (lf 109963242962996)) (node (lf 483375) (lf 1108003719927611542) (lf 141304359002337) (lf 483375))) (node (node (lf 112710479126669) (lf 68723570810909) (lf 12986944728738600452128) (lf 3408215)) (node (lf 118207768879251) (lf 127007083520135) (lf 15638257865) (lf 83572547584016)) (node (lf 6509830175) (lf 5436465225) (lf 17114783959) (lf 123158724870216)) (node (lf 15906218125) (lf 53332555767885) (lf 3449251) (lf 15906218125)))) (node (node (node (lf 13221568645) (lf 401455) (lf 139103322218701) (lf 3227943)) (node (lf 12013707411) (lf 139650796044462) (lf 1876069) (lf 3391845)) (node (lf 50029859676187) (lf 8560226109437932765320) (lf 1957999) (lf 126454038577176)) (node (lf 1008894837821505680) (lf 14430150867) (lf 2072701) (lf 126459138850916))) (node (node (lf 10134610055) (lf 103915996881045) (lf 69825364451415) (lf 3408193)) (node (lf 83417800140907063963435012) (lf 11953940565911115702276) (lf 1892455) (lf 3457393)) (node (lf 103914386186381) (lf 14027432133) (lf 7449976881) (lf 98966650126366)) (node (lf 11745419399) (lf 990909030104334484) (lf 69827243663455) (lf 11745419399))) (node (node (lf 9731907717) (lf 9224227824150620029082) (lf 140202699612375) (lf 3244363)) (node (lf 117110136283269) (lf 56630687899719) (lf 8121032807) (lf 3416479)) (node (lf 105014032031895) (lf 100949364644900102929432590) (lf 2023603) (lf 139650057355316)) (node (lf 1532079) (lf 8255152219) (lf 141304291852512) (lf 1532079))) (node (node (lf 918828892453707908) (lf 103915996946589) (lf 123710025212065) (lf 3539287)) (node (lf 118208171532435) (lf 127008023044231) (lf 16712016073) (lf 1179664)) (node (lf 53328528777233) (lf 6510223437) (lf 140754200477928) (lf 138551887888456)) (node (lf 7449485359) (lf 53332555702301) (lf 3383707) (lf 7449485359))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf123d6c2df0789 0x1daa3d7c2e5086a 0x9fc12447b189be 0x9220dac0d9036a) (w 0x17123d9c0d9035e 0xe5c1e347b58b16 0x168c2a683ac8f6f 0x17e437086710f73)) (q (w 0x12b435086a30bee 0x17e628182b309ce 0xc7a3ddc54d0b89 0x1b7c34f47bd89ee) (w 0xf423e0c6bb0f7f 0x19d23e1c57708c6 0x1f1e32887c58dd6 0x1a343e4c6df0db9))) (q (q (w 0x1f3623a85a30f97 0x2423e7c5210b85 0x1fe197807f0106 0x20e2ae85630b91) (w 0x24609c809d025d 0x4e62d985630775 0xeba3e8c5950b65 0x15dc1ea47d3872e)) (q (w 0x1ba23ebc0fb0fab 0x1f6e36d87d98dd6 0x162c22485a70b8a 0x1f7e07c800e8fbb) (w 0x15741ec47e181ea 0x115417683d387a6 0x37c16483bc87b3 0x1f963e486ba8fc7)))) (q (q (q (w 0x1f423f3c5430b46 0x15642d947e98baa 0x1fb60c8811a8fd7 0x1b223f7c4970981) (w 0xeea3f8c6e90dd6 0x13fc2c347f381ae 0x19aa3fbc5db0feb 0x155a3fcc6750dd6)) (q (w 0x1972361c5ff0d86 0x16542db47fb8db2 0x1ffe375868a8ffb 0x200e23c88018dd2) (w 0x161a402c7f90761 0xa042db48078bb2 0x15fa404c5d70b2a 0xbd4025480b8baa))) (q (q (w 0x1abc360867a901b 0x20463fa8760901f 0x154425548138eda 0x205e36f866c902b) (w 0x13f425a48198d1a 0x1ffe3ff86749037 0x17d440ec68d08f5 0x19d41e2481f8cda)) (q (w 0xbcc26848218bfe 0x1a4e34a86929047 0xf5a412c6f308ee 0x162c2e0482785e6) (w 0x20ae367866e9053 0x20b61e2854d0b81 0xee2417c8030b89 0x16542da48318582))))) (q (q (q (q (w 0x20d617a83d29067 0x1ff241bc6eb0c79 0x1bac36d48398bae 0x20f630380f29077) (w 0x1ca639480d70e5d 0xf0241fc55f0485 0x6240b148418582 0x21161a685b89087)) (q (w 0x211e1f585010b71 0x21263b980d70ead 0x1aa4425c6eb0d71 0x1d5406b8762909b) (w 0x21462a584aa909f 0x1e2a2f7c5ef0c15 0x198a305c75f01ae 0x76419386270d12))) (q (q (w 0x21562b9858290a7 0x32c42bc2330485 0xd641ae882c90b3 0xd7627f858486b3) (w 0x18a2416c2f5001d 0xeea314c1d90be6 0xa0c2db485b873e 0x1f5e23287d690bb)) (q (w 0x1d62304c6c70c11 0x1ca639480cf01a2 0xeea3acc5210b8d 0xcfc191485f884e) (w 0x17cc30648618642 0x18be36f862e8c1b 0x218e35186c10ce1 0x1ba2432c4ab0762)))) (q (q (q (w 0x207c1da4837906e 0x21a634a867290cf 0x1d22435c4810b6d 0x1b32436c1970312) (w 0x205c365486f8d9e 0x21ce227883490e3 0x171243ac6eb0d51 0x165c1f448778b22)) (q (w 0x189e31381d890f3 0x124243dc56f0b05 0x1ba243ec19108ba 0x212e2e186e99096) (w 0x21fe27b81c303a5 0x15f2440c42110b9 0x3dc007488390e2 0x1f843a2488581fa))) (q (q (w 0x222636786e0910f 0x472445c5710b09 0xd1c28e488d819a 0xd9c1f38468911f) (w 0x222a1f3c16902c2 0x5dc38744698992 0x222e36786788993 0x224e1e288918dde)) (q (w 0x1a3c44ac6cf0ca9 0x226623c8311112f 0x17a244dc5950b91 0x1c312889d8d8e) (w 0x12e40f8851c913f 0x7c40ea48a1896a 0x229628e88a383da 0xefa453c28103c1)))))) (q (q (q (q (q (w 0x914124856b0b62 0x229e13d88a69153 0xc9c003889d0cbd 0x22ae28085a4913b) (w 0x22b62fa86dd0b4d 0x11ec457c7cb0b4d 0x22ce363865e9163 0xf1245ac54b0951)) (q (w 0x1b7c32948b7886e 0x145425a48b98cda 0x22f628a84b69177 0x9f613e828503c1) (w 0x20ba142c8010b89 0xa7a400c295087a 0x58e0b4816304ba 0x223a12ec5f30be1))) (q (q (w 0x12dc0ea84b903da 0x1544253429f8362 0x17d4336869f075a 0x1bcc34984728be3) (w 0x1a7e3e286da8be7 0x215a33ec6950cf9 0xa943da482f818e 0x1b6c37784750b4e)) (q (w 0x19e42ff85f70d16 0x162c1cb83c50cea 0x162c2d142a587f2 0x22fe2b885808cf3) (w 0x11ea460c58b0b4d 0x140c3b448c38f96 0x231e1c0847a918b 0x11d2464c8af08e9)))) (q (q (q (w 0x16740f048cb8ffe 0x196634a8658919b 0xeb2467c38708f1 0x20ac37048d18566) (w 0xab42d183b511a7 0x235625b84b90a02 0x19cc2d3854d075d 0x18cc2fb85fb0dc2)) (q (w 0x17a400345fb8c62 0x19bc1d745e98bd6 0x140c3bc45eb8bee 0x1da415987608bef) (w 0x19be19d85a28c63 0x1d52339c0a70769 0x7040f048d78496 0x17f62fe863491b3))) (q (q (w 0x11ea31ac89f03b1 0x18940ec489f912e 0x189646983ae83b3 0x152c25348db8b46) (w 0x197e32f832691bb 0x237e13f827903c1 0xeb4470c54d0b4d 0x17d62fa866d0dba)) (q (w 0x1a4435fc6c10d7d 0x238e23d85490dbb 0x239623d88970615 0x239e1c082b309ce) (w 0x23a615984e70615 0x23ae3d085d50f45 0x166c230812907d1 0x23be1c0886691db))))) (q (q (q (q (w 0x90a478c7bf0ca5 0x1b0432b41ef83de 0x23ce28b84b68caf 0x1a47ac54f0b89) (w 0x11d22f1c5e50bc6 0x10dc15245e587f6 0x17fc33a83c8854b 0x22da2ffc3af0cd6)) (q (w 0x172a465c4371196 0xe5c45b48f78b2a 0x23ee1fd872a91f3 0x11e247ec2d10971) (w 0x1dc247fc3cb0ffe 0xe0447f4901886e 0x24161fd88ca9207 0x168a483c18f0235))) (q (q (w 0x1ffc23949098a06 0x39c02681128fff 0x243644583c49217 0x1fee19387fb0d0d) (w 0x472044c2110111 0x88c155421180da 0xa240ee828c921f 0x16ac46983ac8513)) (q (w 0xef2488c2b3051b 0x1bac34e4913873e 0x245e0c48210922b 0x246622482950b89) (w 0x101c3e988d30b4d 0x151248dc2770176 0x1544260484b9096 0x1caa48fc3c9123b)))) (q (q (q (w 0x11243a049218162 0x15940f482409247 0x59a0f4c1ed0b6a 0x14842e04087810e) (w 0x249620383ae83db 0x1bba374c6e90a8d 0x126c26849278d9e 0x782494c57109da)) (q (w 0x2224350492b8a5e 0x24be25685a5125b 0xf42498c45507a1 0xec2499c3a5089e) (w 0xeba49ac2b3102a 0x12ea49bc7b70ff2 0x20ec3544939855a 0x125c28184c30b4a))) (q (q (w 0x189631285a68d53 0x2c42c5883b880e 0x24f636f86aa9277 0x14ea49fc1a10491) (w 0x23c4187494186d2 0x1f1e3e3830e9287 0x1af2279c4f30b09 0x148435446bd8d9e)) (q (w 0xb7c2ff46a98b16 0x1f042a245ff872e 0x251e2a584c0928b 0x25261d988d30b51) (w 0x1a824a5c2b90a1e 0x218c25346a18d9e 0x253e28085b4929b 0x1aba493c9270d59))))))) (q (q (q (q (q (q (w 0x24f433646af8d82 0x24f6032888c8cdb 0x24ba4a8c5030b49 0x1a8a497c2b30a06) (w 0x7408b46a38d82 0x33c12446c18236 0x195635e865492a7 0x29c2db85650485)) (q (w 0x25561d683b107d6 0x6842b2894f0959 0x1b324a7c2490486 0x22262be85a71112) (w 0x1f1436449578b16 0x1fc63f8857c92b3 0x256e2be8959078d 0x49c12f495d872e))) (q (q (w 0x257e3f887b484bf 0x21c62be8871075d 0x19d24b0c5210f0d 0xacc1e484ab122a) (w 0x134233ac49705be 0x25642be4915807a 0x259606b83bc92c7 0x13424b3c5690481)) (q (w 0xe1418949698aea 0x25b62b4824492d7 0x1a4b7c39f12c9 0x115c1e9425d84ba) (w 0x25ce042816892e3 0x169a3eec2950fb9 0x77c1454975880e 0x25e620385aa92ef)))) (q (q (q (w 0x171a4bdc1b70489 0x20de29082ab106e 0x24924bec4970985 0x26061cb897f9106) (w 0x9124c1c2f70645 0x1af436641ef83de 0x1b3622b87d48d7b 0x4123eac6cb0af9)) (q (w 0x15124c2c00b0012 0x98449f49878a42 0x9d420387dc927f 0x2626242811c8fbb) (w 0xaac322c6470c89 0xe142a4498b8dea 0xb7c24b84c4931b 0x246444883c6931f))) (q (q (w 0x24ea448c58b0892 0x249c2e3493b872e 0x264616f8521098e 0xeea356c6cf0d59) (w 0xab401446cf8836 0x265605d89249327 0xef249bc397126d 0x157406a811d003e)) (q (w 0x1bbc224890c932f 0x185e3238616921b 0x1caa4ccc58b1231 0x1cda4cdc76f04ea) (w 0x1cb24cec7a504ea 0x192a4cfc77f04ea 0x192e15e83271166 0x1742459c5030a12))))) (q (q (q (q (w 0x4122e7c5cf0ab2 0x10404441058466 0x2262b985848083 0x13ca2e8c05b10fd) (w 0x13744c744f38ae2 0x7a614081e890ff 0x252a140c4d90d51 0x11141ac46a98806)) (q (w 0x24be273892e86b3 0x1a4a5c4e11321 0x179c00345ed8bda 0x179e315822e800f) (w 0x95a117c62d045d 0x196c19342578c72 0x18b632e83268c57 0xc9a31cc661064d))) (q (q (w 0x1994193465b8cc6 0x1976333835e864f 0xf821afc66906bd 0x1a6c24c43e18d02) (w 0x126634c84988cc3 0x18522abc6c50aad 0x1bac32e46158dd6 0xf8636f83e08cbb)) (q (w 0xd7a2abc6df0aad 0x191c309435f8d2a 0x95e32382568c27 0x1a315c6d70c55) (w 0x1b642f340078db2 0x18b636c862c8bcf 0x1862301c6c70c05 0x1b1c30f46198d8e)))) (q (q (q (w 0x18de36386368c3f 0x18e2323c6c70c99 0x1a242f646398d6a 0x1936344865a8bdb) (w 0x188a308c63b0c21 0x18ec30246238c76 0x18ee0bb88008c0b 0x1fa14fc4fb053d)) (q (w 0x137433a407f8012 0x16ac28084ba8cb7 0xe8c164800e8977 0x198e20d83bb0782) (w 0x1996136826f0e75 0x146c333c1f50b6d 0xf041a385630cd3 0x19d620d81390776))) (q (q (w 0x16740f7828b0485 0x8cc12241ef8aca 0x140c4c6459d8362 0x9343aa46818446) (w 0x173410b829c8d13 0x193234ac5951136 0x1e02220c4470882 0x1dc234cc7a30566)) (q (w 0x6bc122469b852a 0x1b1627287688d6b 0x1b1e27284eb0ef1 0x3a334c6690b65) (w 0xd1c33446d78746 0x106c3e885950772 0x12a42a585a28db3 0x227236fc7bf0f92)))))) (q (q (q (q (q (w 0x219a1cdc39b0732 0xc4a058c3fb0162 0x68425546eb913e 0xeb405385510492) (w 0x200640b87bf076a 0x21da44fc5950b99 0xdfc19348778862 0x15942dc498d86f2)) (q (w 0x26462b183d6931f 0x211e23d88470a91 0x97a219c43308e9 0x10b42e4425f8462) (w 0x3fc05249a18a3e 0x31c0928233074e 0x19343598512814b 0x1ace21884748a27))) (q (q (w 0x15dc44f49a387da 0x10ce1f68432934b 0xeba4d3c34b0a35 0x1a2c40b87d90f76) (w 0xcba3ddc4750d1a 0xfc435949a988be 0x26ae178831c8d67 0x16da4d6c0dd0775)) (q (w 0xbb43e1434b8696 0x26c62118830935f 0xeea32ac6550625 0x148426049b381be) (w 0x14042a149b5892e 0x26e61bf847a936f 0x20d214bc2970b89 0x162c4a849bb8202)))) (q (q (q (w 0x140c1fc86de937b 0x27062c785a6937f 0x229a4e1c5770ba5 0x99c4e049c58426) (w 0x272601a84c4938f 0xebc1da82b90735 0x27361ad84c09397 0xcc4e449cf86aa)) (q (w 0x274624b84a69393 0x274e14885930b89 0x132a4eac33d094d 0x11943a049d785e6) (w 0x276e28085b293b3 0x1dc246ec8dd0b49 0x9c00749d993b2 0x277e2f085cc93bb))) (q (q (w 0x170a4f0c1a10959 0xd1421549e38b26 0xdcc19149e5877a 0x18d6139863493cf) (w 0x225e23c88970625 0x129a4f4c3990759 0xbcc19149eb925a 0xef41a282d493db)) (q (w 0x2c06589ef8776 0xef41a2832e93e3 0x10c432f49f38776 0x175441949f58876) (w 0x27e6281854893ef 0x9124fdc3f908e9 0xfe43b749fd8aca 0x200413085f493ff))))) (q (q (q (q (w 0xfe428185f09403 0x2816176832e9407 0x1f8a503c0cb001d 0x16342d147e3873e) (w 0x218416b83209413 0x283640c83b49417 0x283e191801f0635 0xeba508c2d70635)) (q (w 0x284e23a88199032 0x226c50ac2170a71 0xd2c4fb49a5934a 0xb141c6831c8697) (w 0xe9c007406180c2 0x24e0428092858b 0x273250bc3650a75 0x143c2534a1985ba))) (q (q (w 0x18640d44a1b8562 0x273e4e78478943b 0xeb2174c03705d1 0x1ee250fc6a510d2) (w 0x1f2440b850f0572 0xd4c1a784c08a1f 0x117c1e847b9939e 0x6a60f381a8939f)) (q (w 0x15f20f3c54d1111 0x2226347886f90de 0x11a42664a2188ea 0x9bc2d24a238996) (w 0x289e1c08472944b 0x90a2f2c1810bc9 0x162c3f34a29819e 0x176c2c147e78a42)))) (q (q (q (w 0x1bb43e489509457 0x21ee2ec887a945b 0x212e281858b1095 0x472438c39710e1) (w 0x21aa517c06501a6 0x138c2be447f88fe 0x21ae20d83c089c7 0x150a518c4af0cd1)) (q (w 0x28043ea4a338d7e 0x19543404a018566 0x15444a44655870a 0x21a41d949498a96) (w 0x16a4253854d0d4a 0x1efc3ea43b39292 0xee01d89148b53 0x1a2c3eac7c5078d))) (q (q (w 0x16aa51ac479122b 0x27ae137850313d6 0x146a48ac91508e9 0x222423c4a37868e) (w 0x13ac51dc3811473 0x17602e811c947b 0x152251fc38108f1 0x1640074a41870e)) (q (w 0x291627c85849487 0x238e111838711c5 0xe0421c82df11fd 0xf541b3830291ff) (w 0x15cc1d383d7148f 0x292e07c811a9493 0x1302526c053031e 0x1d62527c52305ba)))))))) (q (q (q (q (q (q (q (w 0x11ea528c295087a 0x11ea529c5470dba 0x3f408d4a55870e 0x215e061885694af) (w 0x16aa52cc88908f5 0xe408e4a5b925a 0x153448a4a5d822e 0x192415e4a5f9192)) (q (w 0x230c2d54a618bc6 0x5fe0bf8a549187 0xd5c294859310a5 0x1f641e285c70b8a) (w 0x10e423c4a558f8a 0x1b242be4a6382ee 0x28861f58a2094cb 0x12d2500c4e91401))) (q (q (w 0xf5a533c4ed0936 0x15343ea4a69873e 0x18ee23c863b0d16 0x288a142c28508e9) (w 0x13b62b884ed0936 0x149c16d83590cb9 0x13021acc7d90f8a 0xe7c1dc465d901e)) (q (w 0x288e15988648fab 0x247a535c2c70771 0x151a48fc7c510ea 0x29be2458a6d86e6) (w 0xec2538c41b0b75 0xacc1da4a73929a 0x125c26c84a894eb 0x1f2e3e585aa94ef)))) (q (q (q (w 0x29e61dc80250775 0x2772446c0631119 0x277612482430466 0x5a253dc4370bc9) (w 0xf0253ec5cf0432 0x132a53fc0db0592 0x2a062ba852d05de 0x1f5a541c1b10491)) (q (w 0xdcc24547d7873e 0x11541c4848a950b 0x2a26165831c950f 0x209a545c06d0231) (w 0xb1c1de48278af2 0x28465078a10951b 0xd9e1ea836707ad 0x44a547c57307a9))) (q (q (w 0xef2548c18f00d2 0xeea549c3bb068a 0xbe43e149e593ca 0x2a5e2318a8e952b) (w 0x46a54cc17708e9 0x147c2604a9b82d6 0x2a7e0cb8116953b 0x2a861e8804707a9)) (q (w 0x150a551c573073e 0x12323e0c4a70f82 0x12bc2bf4aa5831a 0x4e609c886b0aba) (w 0x28562e48a150b99 0x15bc1ae4aa78ade 0x2aae02b81d29553 0xf6a556c39f1361))))) (q (q (q (q (w 0x34442f42fb85f6 0x25a2557c39f07b7 0x25a617b849b0386 0x2ac62ac85631541) (w 0xc724ddc4591375 0xcba559c38b0586 0x2acc439c3d910e6 0x2ace02c80fd05ea)) (q (w 0x12e255ac3a31519 0x113c43c4ab78936 0x11442cd83e890f3 0xd8c1b285ce9573) (w 0xee42b185b29577 0x11b255ec33f0686 0x162c361446d8322 0x88c1c28546957f))) (q (q (w 0x2b0e0fa851c9583 0x1612562c3a51541 0x15bc2c24ac789ea 0x209e1d388269593) (w 0xc8a565c8030b8d 0xc0c1e842ef85de 0x2b3e44183ac959b 0x216a568c4e50af9)) (q (w 0x13a42be4ad381ae 0x2b5616387d489d3 0x167256bc3a507a9 0x31455a4ad98186) (w 0x2b6e02c811a956b 0x160a4b1c9630791 0xfac4ed4add8baa 0x8dc2ab49db894e)))) (q (q (q (w 0x2b8620d83b895bf 0x2b8e20d85d70fa1 0x462572c0d70489 0x11aa573c01f004a) (w 0x1b408d446b8656 0x97e14c825e95d3 0x2bae06180d3001d 0xf4c1ea82ff0589)) (q (w 0x83429d42c58af2 0x6c4118824095db 0x2bc617288f895df 0x2bce01283b705ad) (w 0x130426282010379 0x140c2d484a695eb 0x293e2708a4e8b53 0x2bde0c381770df5))) (q (q (w 0x132257cc24b0e25 0x2f412e44c9830a 0xfe42fa4afb815e 0x103c1d2887895fb) (w 0xe241c5832e90f3 0x2c0612c81e095ff 0x2c0e2db85b303ea 0x6e010801b0395)) (q (w 0x862bb83a5139d 0x14e2418c4191061 0x196a4e7c21906de 0x9d4464465b872e) (w 0x37c35a48c98802 0x2c1620d8ad28d6b 0x2a32583c56b0489 0x126c4eb4b09873e)))))) (q (q (q (q (q (w 0x2c2e069824893af 0x2b92586c34705a5 0x1702587c5850abe 0x1f4a588c58b086e) (w 0xe0c23d47d387f2 0x13341b483009627 0x70c17b84d08603 0x26e61fb89b8962b)) (q (w 0x102a58bc3630925 0xab45334b19866a 0x209e07b88269637 0x2bca58ec92703d9) (w 0xe7c5474af3868a 0x2b762b78adc951f 0x2af254bc39f152d 0x13644da4abd8682))) (q (q (w 0x1a062738680936b 0x143a0f7c59503dd 0x34524450f8806 0xd2e2ca834a9493) (w 0x269236cc5d70db1 0x13942d449a58aee 0x2c60bd80b08b53 0xd620bdc4e70ca9)) (q (w 0x15d44ef4359888a 0x18ee21b863a8cab 0x133e267855b09a5 0xd2a269c3a313e1) (w 0xddc1ac434b8baa 0xc840128a0a86b3 0xfb41fb832693bf 0x2c7e56f83b093e3)))) (q (q (q (w 0x16ea590c5d71135 0x12c416a4b23868e 0x140c46144b1804e 0xb7c2604b258702) (w 0x6f2594c497164f 0xb9444e402f805e 0x2cae3db83c501d2 0x113631686870899)) (q (w 0x129a343c2df0791 0x2cb62a882b10a0a 0xeb2503c0df140d 0x974530832707e6) (w 0x100c33783ac965f 0x18d2337c7c9102e 0xebc1d685a70032 0x2fa31ac7c9102e))) (q (q (w 0x172598c5e30c02 0x30c08b405d81a6 0x10e43c94b3381ee 0x10dc3a94793887a) (w 0x133a3a3c7930e8e 0xe0452c47938a5e 0x2cde29785d2966b 0x1f2428188b512a1)) (q (w 0x296c53b48b58f7e 0x15d449584d494b7 0x2c5e58b848c9257 0x7ee0fd82010a8d) (w 0x150c2a381e50a25 0x200e40181ec8403 0x21a59cc2730b4d 0x7cc58040878536))))) (q (q (q (q (w 0x210c0a4814b042a 0x1241e9416582ca 0xf41e94215808a 0x1ba42e348438072) (w 0xcec28388528dd3 0x24ca580c4ab0952 0x1702499c57905e6 0x214a59dc591087e)) (q (w 0x16ca59ec43f088a 0x11d259fc6690a2e 0x11e25a0c479066a 0x13ec3cf4b438a82) (w 0x15c43b54b4589ea 0x2d0c1554b478b0a 0x18cc31786930c7e 0xa5421e85c702ee))) (q (q (w 0x214c15884a68c5f 0x149c29f8b450ef6 0x164c2a5887714a2 0xa542e381ff0b8a) (w 0x13fc27a84d7087a 0x18ce03486fe8a7f 0x8740ea822315f2 0x1a343df853e9687)) (q (w 0x2d0c29388531682 0x21dc2e381ff03c6 0x18bc11e81a10b26 0x10f42e288f502ee) (w 0x14142a441ff852a 0x1dec0d1838110a6 0x149c41b8529168a 0x171c26b84f509fe)))) (q (q (q (w 0x18bc11e859310ee 0x1afc21e85c511ea 0xa540ff82ab0c82 0x20dc5a3462f82ee) (w 0xa540bb843d0c5e 0x7fe126876d03fe 0x2c64317c6390d09 0x54c018825c91eb)) (q (w 0x2dc09980ab02a2 0x54401881528157 0x2c640578afb0246 0x18ac30886830156) (w 0x11e45a08353064e 0x1a4c31e861508ea 0x9343b640318c86 0x2de27789d68157))) (q (q (w 0x17b4091c6210379 0x2d1a099c0971392 0x1a343df8a510a7e 0x5dc2a0822108f2) (w 0xaac21e82950b8e 0x1ed42e381770062 0x10f42e2859310ee 0xc605581ff052a)) (q (w 0x2ae27f806d03a9 0x10f40558a3f0ec1 0x1d920a8c21d02ee 0xd743b1857311f2) (w 0x7140ed81b9058e 0x9c16c84690092 0x1b4192832303a6 0xdcc1c0876109fe))))))) (q (q (q (q (q (q (w 0x54421e823508f2 0x1a4c377888b15f2 0x1914155821d0de6 0x5dc14a80310dea) (w 0x46a018c24d0eda 0x15bc3b8415180d2 0x187c0de41538b02 0xe042a341d983b2)) (q (w 0x10bc1f68a1283ff 0x11a602b811a86a7 0x1e9a29fc4971445 0x192a308c56f0ae2) (w 0xd1459146158702 0x7dc0fa814c8c87 0x1a0e4a184a683ef 0x1bd607e88430229))) (q (q (w 0x3f410a88431019 0x17041a8854290ef 0x1afc36487d90a4e 0xb6c1e245c18da2) (w 0x1c41e48f9888a 0x76c0ef8286907b 0x250e04b8b3083bf 0x275e21a842f0cbd)) (q (w 0x2a62511c2af1139 0x3541e04a3f87f2 0x3ac1e34b198592 0x12426540eb8892) (w 0x191c17543c7899a 0x26c08e4b238cbe 0xe1c52c4b438236 0x212e290884a968b)))) (q (q (q (w 0x214a5a4c5731489 0x13e42c34b4b8a16 0x2d3e16f830a969b 0x44a5a8c39d0aad) (w 0xfac52c4b53819a 0x9404e800e96ab 0x2d5e0238304813b 0x212a405c56f1015)) (q (w 0xfcc2d1484b89b2 0x14f45944b598b1a 0x157c1204b5b91d2 0x2d7e14782aa96bb) (w 0x2c9a5b0c52510a5 0x200c345854b10ea 0x14841c084e108f2 0x1a8c2534b63886e))) (q (q (w 0x162c51685c296cb 0x10dc2394a2d8a42 0xa8c3e74b678702 0x1ae437889510a8a) (w 0x1aac43a86af0f92 0xa8e2c585210a06 0x1bc625388f10615 0x2da6283850510a5)) (q (w 0x168c5b5c8d311a1 0x224e44981ec96db 0x2c9a5b7c2a31369 0x224c37785510d5a) (w 0x1ab616f852103da 0x2802021c0430605 0x6a42534a0187f2 0xfcc4f441a98956))))) (q (q (q (q (w 0x11ea5b8c2b313d3 0x27561bd82b113aa 0x151a5b9c29113c5 0x3b412e45278a4e) (w 0x162c0f640e981d2 0x125c15985a896eb 0x2dde10f88528b53 0x189a5bcc5030a85)) (q (w 0x1f3a5bdc2930522 0xe5c3374b7d928e 0x2dfe06781168cdf 0x7b45c0c54b0985) (w 0x10bc1934b838a42 0xab41b9831c970b 0x20061598800970f 0x18b240ac2b31029))) (q (q (w 0xd44a14b8987ea 0x25d613a89749717 0xf225c6c5d7113d 0x2e3e074825d05ce) (w 0x197c59582e51399 0x21d43e283970bd2 0x18e43428408939b 0xc9c5b882ea8813)) (q (w 0x1692175c25d0c9e 0x163c2d245118a22 0x8be2f6822e8b4b 0x11142c5866f064d) (w 0x9cc288464f887e 0x169613385a48a23 0x1a1615a82db1139 0x2e41fa84051139)))) (q (q (q (w 0x1cac2eb8880913b 0x1bea440c5950ece 0x25ca5b8c1910336 0xd5c2a149738536) (w 0xabc1934b91869e 0xa5e2c982969727 0x171c2c883570811 0xbac3304b958b8a)) (q (w 0x9542e2466184ba 0x193424c42558b26 0x197a5cbc2db05be 0x1cb25ccc40307e6) (w 0xeb25cdc7770842 0xcec2d54b939726 0xf1400c8b8a973b 0x1b2440b87c5075a))) (q (q (w 0xe5c2be895d0d96 0xabc17086849717 0x2e860c88726973f 0x227225ac5610969) (w 0x4c1894561815a 0xccc23d489d866a 0x2cc412e8181064e 0x25c41e43338032)) (q (w 0x2e5c55f844c9747 0xf2404c83551646 0x2afe3e28ba31662 0x2fa598c0f5001d) (w 0x192c3028687012e 0x1a1a325c019064e 0x19bc4294b9781ce 0x2e963e489c71672)))))) (q (q (q (q (q (w 0x1b7e36f893f0b55 0x1d0249fc5610761 0x7dc28d4ba78312 0x7de0a685b9069a) (w 0x12242d9838b0a35 0x20262eb85951012 0x7de141859503ed 0x8bc31081d70379)) (q (w 0x1fbc26182e70bda 0x125c43a86c3092e 0x1b2c3e486de83af 0x21c2117c5030afa) (w 0x1fe434346df814e 0x29644dc86148ff3 0x18562be86d30d26 0x2a0c4b682610975))) (q (q (w 0x93c3894ba98362 0x2eae14d81e0849f 0x2eb62af82310d29 0x20cc2db81ad134d) (w 0x2ebe2ca8a830492 0x2ec63aa80b50e25 0x2bd25d9c2510e25 0x1cc01449c99392)) (q (w 0x2ede13785aa976b 0x8bc3b78ba90ed1 0xab43e48871014e 0x15f43658817075a) (w 0x2ada5d4c76f072e 0x2ea43444ab789e2 0x2ee60cb82109753 0x1d7638d80b50eb9)))) (q (q (q (w 0x1c46128824d0e21 0x2543d987df022d 0x1cac05f8283174e 0x1d040538107046a) (w 0xb9c3de876a9777 0xe1c37f4bbd85b2 0xf240738a91177f 0x29641998373177a)) (q (w 0x1b45dd8181015a 0x41c11a87410ec2 0x1a4c36487c5014e 0xeb400c82ad0da6) (w 0x205c1cb88d110e2 0x275c301857d0d96 0x10e45d98ba90572 0x205c1d6842f086a))) (q (q (w 0xcce1cb857d0d96 0x1852301c2e10791 0x2a0c141872b0302 0xeb400c83330ed2) (w 0x21c436580a7102e 0xe5c21a842f0afa 0xb644b143339752 0x46424180e7063a)) (q (w 0x18c403682111012 0xab41cb87670ee2 0x2ea421680a70907 0x21c45d9849f0666) (w 0x258e24b84aa8c2b 0x18561cb8615159d 0x2eb4567c29b113d 0x2a0c12288a70abe))))) (q (q (q (q (w 0x175c36f8bbb8362 0x2ef63b887670ed2 0x2ef253ec29b14f9 0x2ea421683330c2a) (w 0x1d403b851a8667 0x2cda03bc14d0b72 0x3a30ac5750536 0x49c09281e100f2)) (q (w 0x1cca59bc14d0296 0x1a22436c86d1742 0x63c37c43338666 0x65437d4ba18312) (w 0x1caa37dcba10e4e 0x2a0c0fb4ba9974e 0x29c5d4828303ef 0x2ecc3b7872b0872))) (q (q (w 0xccc1fd83f907d6 0x82c020801a9753 0x1cc14d808702ce 0x1ecc01488df027e) (w 0x3e40078063035e 0x33c0c4811701ea 0x7da00dc7510e76 0x1cac14180cf174e)) (q (w 0xec41568bb30036 0xfac21683971752 0x205c1fd83f90872 0x6e199857d0d96) (w 0xc42020ca330da1 0x1f1432c83c91216 0xd541a886c90da6 0x84422687610afa)))) (q (q (q (w 0x1cac3b780cf0806 0xccc1ee83971102 0x2ecc3b387410322 0x1042be40878036) (w 0xd441ad85b30a02 0x1dbc22685950bae 0x1d9c0438407080a 0x6c19983dd07d6)) (q (w 0x21e07381168083 0x1d9a09fca7d114d 0x23144f041f78036 0xd5654182490ed2) (w 0xd521adc1971509 0x1da21aaca830c62 0x1e4c29584f116f2 0x9fc46f88d903f2))) (q (q (w 0x8441ad835504f2 0x1dac16c8197019e 0xe5c07383c90d0e 0x1efc06782110ec2) (w 0x1afc36487c50d96 0x9e60cb857d0da2 0x3c56c86810ed1 0x18c03480570dfe)) (q (w 0x1b4435f82790226 0x65c10887610afa 0x12b213cc72b019e 0x6c455b43558a06) (w 0xb7c24b86f086b7 0x110435b827887bb 0xfac22384070806 0x2ecc02081f7085a))))))))) (q (q (q (q (q (q (q (q (w 0x20243b042798666 0x9143b481a10cb6 0x2aea202c5d71776 0xd0c0e5832f0412) (w 0x1224104cab9037e 0x44411f8091001e 0x2192220c0c301a6 0x68407884970ac2)) (q (w 0x91420287690906 0x220422383971776 0x1a542ba876b175a 0xccc1f5883904f6) (w 0x10162eb842d029e 0x4bc24780570411 0x34c11f8441001e 0x1a542ae84050186))) (q (q (w 0x4c42d9827b114e 0x165444085d71072 0xccc1f5842d0ede 0x1040a78bb30036) (w 0x23a00dc27903ee 0x5340ae827d044a 0x1d52020c0730292 0x9f459b401b8036)) (q (w 0x1d409381e080e7 0x1d613e814d0296 0x6e3b8824d0035 0x9242b281b100ed) (w 0x2e8a03bc2830486 0x6045c5408f817a 0x49e1cb83af08ea 0x49a0a5c16b022d)))) (q (q (q (w 0x1a4c3658817049a 0x11e2093c57d0da6 0x2dfc0b58195177e 0x1a4c39580e70eaa) (w 0xfec4ae857d0da6 0x6c5d98107024e 0x5760c388ce829f 0x1c4a0a7c24d029d)) (q (w 0x4940b241f79242 0x31c06c800e82cb 0x298213cc70d0413 0xcec2c686850a06) (w 0x2e413a85ab0b4e 0xebc1d680971716 0x1b2c3e48817020e 0x1b243e283c5006a))) (q (q (w 0xcce4ae83970afa 0x65c08983850c65 0x2a2c3b0872b0626 0x29c1d589430026) (w 0x39c2038035020e 0x14bc27884ca8677 0x1dac4b688df0aea 0x1cac16f81b11506)) (q (w 0xb6454587610c62 0x1014067872a880b 0x39c1cb833b0762 0x2b64007433b880e) (w 0x15c03480630e0e 0x205c19d8766880b 0xf1436986590d96 0xe5c2be86c90f8a))))) (q (q (q (q (w 0xcce3aa833312ba 0x1dac4b684f10971 0x1d8431882df0362 0xeb41e2833b855a) (w 0x1b2c36488170f8a 0x39c54583970afa 0x1d2a220c95d0dbe 0x2eba223c74311a2)) (q (w 0x175c22e8191027e 0x6c2208bb2827f 0x19f41e244418eaa 0xb6c19d893e889b) (w 0x3c440b87c5078a 0x15f43a086cb0d92 0x1dbc4408761027e 0x257407383971516))) (q (q (w 0x53c19984410ece 0xf1209fcbb30036 0x12c16c857d12b2 0x15c0df81cb0416) (w 0x20e411f88a7001e 0x4fc06180d30ede 0xfac1cb895d01ce 0x2ecc19984410ece)) (q (w 0x24fa00dc01b029e 0xfd41cb82db173e 0x6e00d87548097 0x4fe0cb819b0df1) (w 0x6e3b8824d0035 0x2d04074834f064d 0x42405984791346 0x14042544109886e)))) (q (q (q (w 0x1f42b28844829f 0x5341218077035a 0x22aa03bc7b30492 0xcba03ec4b704c2) (w 0x9745c9407b80f6 0x13408e414d8ac2 0x15c07c81128417 0x59607a816485b7)) (q (w 0x53605c80ad0299 0xcce0df80570395 0x97219dc2b51445 0x1f21a7c0a90166) (w 0x170a03ec24912da 0x2e945bd84418a52 0x1f643e483ab1672 0x11762c5866f0c9a))) (q (q (w 0x2542241c2110ec1 0x443d98abf04c2 0x1cac16d8165001e 0x21b4083842d0e82) (w 0xf24241868705c2 0x10fc2c587c50f92 0x123e21b844910da 0x25c0798001017d)) (q (w 0xeb41f58407091e 0x205c364839708ba 0x19bc222843f0892 0x193c30686050b16) (w 0x15f43658bb3020e 0x13c403e445d8036 0x1a1c318876b0362 0x21b42418397060e)))))) (q (q (q (q (q (w 0xec44c0886d010e 0x205c1cb858b08ba 0x1b243e286cb0f92 0x6c22484370afa) (w 0x82c189407d9766 0x120c2be86d30cb2 0x82e4368409066a 0xb841e4802d061d)) (q (w 0x1b4c32c86c90f8a 0x1d040c88482861f 0x1584187845d8ece 0x15f41cb83ab0416) (w 0x111421f8449086e 0xc3e03e8bb30036 0x1b0c18485bf0401 0x2fc04b80990792))) (q (q (w 0x18ac32584990c02 0x1f1415782b30c9a 0x10fc36886bf0d92 0x1f45d98107088a) (w 0x205c18783ad0032 0xe5c00d857d0d96 0x112421b886d0906 0x1bfa03ecbb30036)) (q (w 0xc443a08a91070a 0x2e7c1e480e7005a 0x196436487c5029a 0x111421f84490da6) (w 0x205c18783ad1766 0xe5c00d857d0d96 0x10dc22e807d015a 0x1f65d9801b0892)))) (q (q (q (w 0x13c40898b970ed5 0x25b400784b900c6 0x64416d81b115b2 0xc1c3b387410c62) (w 0xec422e82ad072e 0x1b2c40b839700fa 0x10dc2be86c90f8a 0x1f65d9801b0892)) (q (w 0x266593854b0f9d 0x2fe0e184f103a1 0x131c3e782930379 0xb7c57a85210a96) (w 0xac02b80bf0ed6 0xc1c318800f0362 0x30c36487d910ea 0xe5c05383b101a6))) (q (q (w 0xc3e2be86cb102e 0x292a22ec06d0fd9 0x1d84007819100da 0x188418787670e82) (w 0x21c41d883390c9a 0x1f405380c301a6 0x15f43658817072e 0x111421f8449086e)) (q (w 0x1cb203ecbb30036 0x18d2247c86d15d2 0x3cc14986091732 0x1b2c4cc858b12be) (w 0xf1401a87d913a6 0x15f436487c5072e 0x12b2265c01b12ba 0x2cec36184990a7a))))) (q (q (q (q (w 0x82c18985e707be 0x5c30385ef075a 0x3cc15a80b90026 0x1b2c3df8817107a) (w 0x1f644e986d30cb2 0x132c1e282df006a 0xe5c47c895d012e 0x6c2be86c90f8a)) (q (w 0x2e52105c07d020e 0x5341d68943113a 0x246414a85910676 0x1f6436588170416) (w 0xf1401a86d30cb2 0x23e44ae80970996 0x15f436487c5072e 0x53603e81070036))) (q (q (w 0xe0c48c88510809 0x4c00b889701e6 0xeac306811902d6 0x49c4f881171286) (w 0x1efc04b814d14f6 0x1b4c34987d90d96 0x25741e2803501ce 0xe5c47c810700fa)) (q (w 0x6c2be86c90f8a 0xb6c031800e8027 0x2543a081910226 0x5e08380e7107a) (w 0xa54077804b1729 0xd43b380171332 0x5c0a58478802f 0xec419c82b50612)))) (q (q (q (w 0x1b2c40b801310e2 0xf1436986930fb2 0x15f436487c5072e 0x6c03e895d01ce) (w 0x1cac5c4861c8027 0x1b243e288f9061e 0xec44388339019e 0x1b2c40b8397014e)) (q (w 0x1caa00bc01b0afa 0x5c009404b94f6 0x5e43684828027 0x4c0738a8b0ec1) (w 0x1d82093c07d12ba 0x1d9c3a0819115d2 0xd5c3ac8b228297 0x246414a85910b8e))) (q (q (w 0xd407387d90296 0x1b243e28397078a 0xce400d895d0afa 0x33c43883b10096) (w 0x205c0098127014e 0x1f436986930d96 0x2ecc00d857d072e 0x70c03940138eaa)) (q (w 0x934009401b8382 0x26c06687de8027 0x1ce29485448097 0x1f616f87c70789) (w 0x197a093c469001d 0x2ee20a5c1bd0c3e 0xc04268414d819e 0x2504266420b89ea))))))) (q (q (q (q (q (q (w 0x1612180c4f509a2 0x1b742a3430f89f6 0x1edc08483c48627 0x4261cb867d0d26) (w 0x242219dc1771229 0x20621abc8d111a6 0xeae1cb8a7b07f6 0xf7e2c582751075)) (q (w 0x146159805102f5 0x59a0bdc5d90fe9 0x1e40a34167939e 0x51e2ea87fc80f3) (w 0x2352202c90d1331 0x11a6262854b092a 0x22fa241c66d1369 0x1f944a8449589ea))) (q (q (w 0x101c5b588c08933 0x233412f44c584ea 0x61c589425f83c2 0xcee21c833a8997) (w 0x2e1a294ca2f0fc1 0xe0440f452b85b2 0x1fe4468456191a2 0x19dc34345bf872e)) (q (w 0x17be29089468bcf 0x782300c28312a5 0x23cc0f046058a2e 0x1836009876c8c0f) (w 0x229c57789670c0d 0x181e0e881d5040e 0x18860d8806d09fa 0x914453855f159d)))) (q (q (q (w 0xb6c59846338492 0x22340c880cf153e 0x297408246358322 0x18d40cb8a9f048a) (w 0x13143954105819e 0x1dc41cb83c3020a 0x196c5a3463590f6 0x2a7c08e80e70392)) (q (w 0x192e0d08197019e 0x192c39584070bf1 0x1dbc3b086350342 0x19c42a58b648c6b) (w 0xd5e28188d106ae 0xd5a31ac6350c19 0x1d84318876707f2 0x18d424f83970ede))) (q (q (w 0xfe41cb83568c6b 0x15c00743578566 0x28a2327c0630c97 0x19b646f81e10462) (w 0x15861fd81810ac1 0xfe415685010519 0x9843b384b9096e 0x6c4541810512da)) (q (w 0xe5c1e1876909f6 0x41631a860d019e 0x12dc146c1f5111d 0x13ec541896d0972) (w 0xb7c234466f8362 0x2fc0e8876b0376 0x3c335805710ea 0x19bc05380d3124a))))) (q (q (q (q (w 0x13ec0d88ad9080e 0xe5c3b087690e56 0x1cd41ef87a2817f 0x183408280be87bf) (w 0x237c12440bf8c6a 0x156c14f4105819e 0x2b6432784fb0b0a 0x183431a80bf0f42)) (q (w 0x11a616b8324817f 0x71231ac14d0bb9 0x91410389df0092 0x1b427f80ab03a2) (w 0x2ae1ae85710abe 0x282c194836108d1 0x219424b876a88d3 0xe5c2438325055a))) (q (q (w 0xf7c2b785dd0ae2 0xc921efc56f072e 0x1e6c4328487055a 0x1eac3d283ab092e) (w 0x29c1ef873b0f42 0xc140238a8b0236 0x6840d78a0b08d2 0x161c14f86350156)) (q (w 0x1b42ad856f0ae2 0xea405f84ff06ba 0x2fe30683970786 0x1dac3b3818116c5) (w 0x1cda14fc7610e56 0x15843b343df8ac2 0x1a72243c7610e56 0x2a9c253842d1042)))) (q (q (q (w 0x19a42d983290a02 0xfac1fd873d0baa 0x14f42534635872e 0x1a8c337cb290616) (w 0x19ac33888750cae 0x125c16f863511a2 0x18d61cb82b307be 0x92413d86330d29)) (q (w 0x121a319c2450abe 0x157c5158601072e 0x120c1d84685848a 0x1dac318848385be) (w 0x122235bc3970ec2 0xcac1a1849308da 0x11b633485b30652 0x19be24b82df0cdd))) (q (q (w 0x1adc30887810d32 0x19c443a86570d46 0x11b41f583af0cd6 0x21ec51585590ae2) (w 0x11b61cb83c30bb6 0x1b7e3008ac7053d 0x180436f8571053d 0x19bc1ef8796853f)) (q (w 0x19c443a86570d46 0xe5c15983b10cd6 0xf7c56e878087bf 0xf7e3008ac7014e) (w 0x15c43c086350f39 0xa7c1ef85590ade 0x180434280a708da 0x23c4474429f8ed2)))))) (q (q (q (q (q (w 0xf7e24b82df0956 0x1334105820d1555 0x19b451481c10ad2 0x1dac27a84870506) (w 0x18c43b3838107be 0x28ac1cb83c30ec2 0x253c431895487bf 0xd2c28d89f6890f)) (q (w 0x146e50f84aa899b 0xa7c0d681a107bd 0x21fa31ac60d017e 0x2e434e88750266) (w 0x125c29f865b0956 0xacc1cb876b0e56 0xa0c30685710342 0x2fc41f88a703f2))) (q (q (w 0x2fc14f86350ec2 0xeac3bb46358c1a 0x1e5a336c7810e5a 0x14fc30887370756) (w 0x15bc3368571072e 0x29c067846d07be 0xa7c0d681a10c6a 0xa7e3b4860d017e)) (q (w 0x193c1efc1b10c0d 0x183414f84fb15b2 0x29b4192429f817e 0x219443a82ad0d72) (w 0x1e7424b89b50a42 0x26d439b446d8f2e 0x232c33d83fb0d5e 0x211a303c397116e)))) (q (q (q (w 0xc9435f868d06e6 0xebc1568671102e 0x1cf424b83fb10ca 0xe5c23686070f4e) (w 0x241439a446d8bb6 0x5ac23687a30f2a 0x87405380cf047e 0x11c0e98a8b0236)) (q (w 0x11a416c83050092 0x176c0d081af1416 0x15bc1ef85870156 0xd7403684f30ab2) (w 0xea405f829f09fe 0x2fe30683970786 0x8fe3b78b6f0ed5 0xa7e3b0876b05be))) (q (q (w 0xc161cb82b30905 0x73214fc29f0ed1 0x3a0e6c1c1044a 0x1ecc06383010386) (w 0x73446f824912ce 0x14426286ff0e56 0x16f43b787610e26 0xa7c05f839709ea)) (q (w 0xec2028c7690c1a 0x1f1443486870216 0x129c341869d0d4a 0x23143b5849705be) (w 0x1dc4389880709ea 0xe5c3b787610c62 0x183402887690217 0x203c5944051817e))))) (q (q (q (q (w 0x1dac1c083dc839b 0x1d843188767118a 0x140c378429f8ede 0xa7c3b443018702) (w 0x1834028858509ea 0x1a8c28188dc80a3 0xec443486e50ce2 0x1e921eec3970566)) (q (w 0x1d841ee87ab060a 0x2d7413085710ade 0x1442af8245014e 0x180a028c7690c1a) (w 0xc9c1d8834f01da 0x1a943e2835910d2 0x12b420183f30d3a 0x1c4c08588c50bf2))) (q (q (w 0x183415983970ede 0x1d8402881a1017e 0xfcc4e6410b8ed2 0x25c059869d0806) (w 0x14fc255851b01da 0x1c4c3b584970cb6 0x15c40d082b3072e 0x13d414f40978ede)) (q (w 0x14430680970b0a 0x1da43b080bf0216 0x7dc141848680a3 0x195c5ad4097814e) (w 0xec4335867110ea 0x125c16f809714e6 0xe5c2ed84950ed6 0x13d45a340978566)))) (q (q (q (w 0x43435b410b8ed6 0x42c25f8b6300fa 0x1d9c56e8771086e 0xacc1cb8713012e) (w 0x25e2b88ac680fb 0x14405f807d0c19 0x2c32028c7690ec2 0x9625c84b7004a)) (q (w 0x1f62ad855f048a 0x13ec086c1b10b0a 0x14630683a900a2 0x75c0d0869d14ed) (w 0x29c05480b3048a 0x25400741d7872e 0xc842f4805b00ce 0x29cc5cc82ad0576))) (q (q (w 0xb9c17281d711b6 0x125c2c5852105b2 0x1da43b888c5047e 0x13fc389876b0ede) (w 0x1fd42ed8397017e 0x5ec279835d0abe 0x1ef20bdc60d00a2 0x2bb450b832905ae)) (q (w 0x174417b84cf041a 0x1c4a0ebc05b0386 0x6b40f0423f817e 0xa7e12182490462) (w 0x26e45c2430591be 0x1a343d78b8f13f6 0x7044df876b0cee 0x8940ea81d30342)))))))) (q (q (q (q (q (q (q (w 0x7dc05480b3060a 0x28721eec397014e 0x16ac15d89d704e6 0x29cc25489fb1372) (w 0x152c351868d0dca 0x236c338881710d2 0x1bfc03583dd075e 0xfe4462818511c6)) (q (w 0x13fc1cb876f0ed2 0x1440bd823f0ece 0x2e0a1eec60d017e 0x75c2f6876b0246) (w 0xc1400781f90056 0x7dc14187b3105e 0x29c2de84ff0752 0x10dc08486f30d62))) (q (q (w 0x2a605480b30ece 0x2bd2059c4ff03ad 0x27c418f862305b2 0x11e43dc82ad06e6) (w 0x205c357868b0762 0x42633b867b0f8a 0x19ac0d28b7b14a9 0x193415d83b110ca)) (q (w 0xfdc0848af11656 0x6141cb8353086e 0x2cc3b58a13092e 0x20bc007802b00b6) (w 0xeac39582830f66 0x13fc1cb83a90ed2 0x1d9c0c284370b7a 0x13fc40587710152)))) (q (q (q (w 0x2fc0bd823f07ba 0x2b0a054c60d00a2 0x12e4059c4b70586 0x13fc1ae855b16ba) (w 0x14245a541098362 0x183408480508247 0xeac38d417b8152 0x3c2ce80a704f2)) (q (w 0x167400741a58e4a 0x3c063872a847f 0x1c40378a6084f3 0x184c40b8137076a) (w 0x245434b868d01da 0x1dc437f843714f6 0x9841fd8185072e 0x38c04a82330482))) (q (q (w 0x29c1d482790262 0x1fdc0d28767047e 0x202c02d806700d6 0x127c0d8817b07be) (w 0x14418384ff0152 0x1463aa80bf0c1a 0x26da037c94d0759 0x1c62768a670a3e)) (q (w 0x174a04ac9db0759 0x108455240a98a66 0x14b42ba8b20817f 0x1be159806e81c7) (w 0x196c33b8817163d 0x125c15983970d0e 0xec411b84aa81db 0x4de40b87bf0aae))))) (q (q (q (q (w 0x19820bdc24b0e41 0x129c5c882e1015e 0x1a8435f83c90762 0x1b8437187c51056) (w 0x254407681a70db6 0x244420182b3125e 0xbaa0d2c3970a06 0x1a1c1e48b9105c2)) (q (w 0x1efc3e288690d76 0x2bc05e869d0d4a 0x6942a58a73094e 0xe5c15989110806) (w 0x1b945db41a58a06 0x69e4ca840710d2 0x1dc200bc46f002d 0x8ec49780171232))) (q (q (w 0xe5c28181a7014e 0x9bc4a886db0fb2 0x95c0028120802f 0x148459e8b230456) (w 0x150c110821f054e 0x122c30783730a92 0x1edc5c8842d0c72 0x3a002c3970792)) (q (w 0x45c24780570182 0x14073811b0d82 0x9bc237899910da 0x1dc41cb8051034e) (w 0xec41f583f30566 0x140c00b86a911b6 0x1f643e286e7072e 0x1afc370882b0db6)))) (q (q (q (w 0x14413789510dc6 0x5e10f8072800b 0x16002858b0ee1 0x13f40d982cb0979) (w 0x3d4446800e80e7 0x1cac57c818d01f2 0x162c44887411236 0x1dc40738051072e)) (q (w 0x30406681268243 0x1cac093ca9f032e 0x2be4028858b1236 0x1764090877100a2) (w 0x12e2090c76f0c1a 0x6cc165822b8ab6 0x230434f87b6846f 0x1caa11dc3f9086e))) (q (q (w 0x1d0412bc761122e 0x1b8441583af014e 0x140c0d281a7176e 0x14413783f90676) (w 0x1d9c0738769072e 0x23c2f541a58242 0xc446080350dc2 0xfe41378397054a)) (q (w 0xa9621c8a98834f 0x238a170c65311d1 0x2a4438042eb830e 0x29c1758a8b088e) (w 0x2edc370882b075e 0xfe402883970a06 0x1f245db430586ae 0xc1415288c50d1a)))))) (q (q (q (q (q (w 0x1d9c3b483f900a2 0x1c6a0d2c121034a 0x69c11d43058496 0x2be402841a784de) (w 0x81442941a5834a 0x7360e687ac840b 0x1dba11dc0bb0755 0x81c0e241a5834a)) (q (w 0x177218fc1d503a2 0x69427d81211592 0x69c3b841218c1a 0xe043ff87ac834b) (w 0x2c4429e88da834f 0x11cc1fc83970b16 0x19ac40b87d90d1a 0xed61fc8397075e))) (q (q (w 0xb7c3d6854b0cb9 0x148421b83dd8d5a 0xed621b83b4888f 0x161c27d80050ed1) (w 0x16389860d0242 0x1dbc002887b0c19 0x2ca2002c0510496 0xd5c3b0446d8a42)) (q (w 0x183409087f50ece 0x120e27d858086af 0x1d9c0d287690ade 0xd5c028860d0242) (w 0x14028823511ae 0x187c4eb40058ede 0x6962b8820a8243 0x25a2105c9270eb1)))) (q (q (q (w 0x88c520435789fa 0x122e11c8030890f 0x123e210827d1071 0x20da254c2950eb1) (w 0x13f411b44ab8446 0xb0c25a85b2846f 0x176c3b344ad8a2a 0x1dc225ac0050c1a)) (q (w 0x183421b84c58baa 0x10227ac4b5000a 0x95c3f08b6707d6 0x1d04034818f1522) (w 0x57437f87130e56 0x12d400282390062 0x1a2c02880bb014e 0x8e627a87b70f8a))) (q (q (w 0x29c3a08a910dfd 0x1f14345815d01ce 0xe5c0478035078a 0x12d411a848b1762) (w 0xd611c805109ea 0x5542e383790409 0xa5431d829704d6 0x102047c1770062)) (q (w 0x10603487e1019a 0x111c1c080710ed5 0x10457487610c62 0x1cac3a086ff1742) (w 0x18340ae808f0e26 0xfdc1fd83eb000a 0x185c25a893707da 0x1a2c33d86bf0cfe))))) (q (q (q (q (w 0xab433e86f30f8a 0x1edc33b88170762 0xd4028839709ea 0xaec289801680e3) (w 0x26341bc825d0c52 0x1a2c35c83b108f2 0x98c1fb8a550cd6 0x3bc1a987bb04d6)) (q (w 0x5dc018829501e2 0x142cf8051072e 0x57200bc4f5096a 0x23e1c382230626) (w 0x2ba43b084470215 0x1c4c39587410312 0x1441cb823b002e 0x39c01a84b50c1a))) (q (q (w 0x142ea877100e2 0x5e028824b0c1a 0x1d7438680bf0e1d 0xeb41be8408806b) (w 0x1c633586510616 0x8041b984910ecd 0x1abc2368071055e 0x1a1c48f867b0d72)) (q (w 0x1114216859f072e 0x2ec224886d087e 0x1dac16f852100a2 0x183421b8017092a) (w 0x29c4368087000a 0x112421b80510176 0x1c602882351762 0x21b43bb8b9b0919)))) (q (q (q (w 0x112403880350fea 0x1411a842d086e 0x2ec05a80170c1a 0x14841ee403580a2) (w 0x21e24a876a80e3 0x5c306839700e2 0x18343fa8761006a 0x1adc3b44035802e)) (q (w 0x12fc183858709f6 0x183400b8035010e 0xa4c11081d8806b 0x204430640b58522) (w 0xd601a80bf802e 0x162440b87bf0129 0xe5c34380ed0cee 0x252076c4970566))) (q (q (w 0x205c3df81370b12 0x1fbc2928132812b 0x3b404a86ab10fe 0xb7c1cb82b3092e) (w 0x14f43f740ed817a 0x25432986ab11d2 0x3b4159849714e6 0x1dc42b784830ed2)) (q (w 0x21e04382df072e 0x5c002860d00a2 0x16da002c0bf006a 0x1b7423c403584fa) (w 0xdbc0b140958a86 0x24a205fc53106da 0x84c10b821907ce 0xdb444f40ed8a76))))))) (q (q (q (q (q (q (w 0x3b2077c5950b96 0x2c6c1d640bf817e 0x12e2076c3eb0b5a 0x2ada099c2cb036e) (w 0x11ca09bc2cb0366 0x1f645c141558d1a 0x137c3cf416390ea 0x86616188ba840b)) (q (w 0x2eaa0bcc1790e65 0x14e447b42398532 0x98e4a28a7684bb 0x16ca135c5990c09) (w 0x2dea14bc5150852 0x2fc27642998c9a 0xd4e1a18668817f 0x9f42db826b0b75))) (q (q (w 0x3be077825c84d7 0x16ca12ec259050d 0x1084135427d86a6 0xde62918b6086a7) (w 0x28aa17ec2fd09a1 0x15e405b43dd8ae6 0xf9e2738b2c816f 0xa8a1f6c4df130d)) (q (w 0x237c12f42a389b2 0x4263fb810884bf 0x1ab21fbc1770c75 0xa0c03b440989c2) (w 0x1c6270807080ef 0x102131c4d904c5 0xe6c59740418316 0x10fe141882e8317)))) (q (q (q (w 0xefc25981f1146d 0x90c2b285b90ad6 0xa0c06e8249084e 0xd1c518858683e3) (w 0x106c2d9855d0772 0x111e2ed85830ab2 0x592236c4dd1651 0x139411741658182)) (q (w 0x1e9c26c8016845f 0x167c40885d511d6 0x13ec4058770802f 0x25c00bc017096b) (w 0x13d626b800489db 0x46a289c5db1021 0x298a28dc1890fc2 0x1a4c1d888b70a56))) (q (q (w 0x1bbc37988171116 0x146c3a08a510dda 0x1dac26c8769046e 0x14279835d00da) (w 0x8ec3b087130e56 0x1d9c3aa88d7072e 0x75a11bc4ed0a26 0x1ecc007805b07be)) (q (w 0x1caa0ebc283087e 0x202c1d481d70756 0x19c13c823e8477 0x1da41fd83df00b6) (w 0x1dac02884d91426 0x10dc11a83970476 0x13b43b08767030a 0x14211dc4f50a26))))) (q (q (q (q (w 0x42c11fc76909b2 0x1d8411a87130c42 0x1211bc2370476 0x13845a3423b89ce) (w 0x1bec05f874084f3 0x1edc0ae8a6301ce 0x19ac40b87c50d1a 0xe0421b85bd0786)) (q (w 0x13d413c40bf8ece 0x8de11b815d800a 0x1e7a13cc5db0b0d 0x8ec00284e1012e) (w 0x4361d48307021a 0x1db211dc4490951 0x16444294237846e 0x6040c2870c8757))) (q (q (w 0xf0c3a38a3489db 0xa6c0544513872e 0x2ec39540a988ce 0x96414e451b8eaa) (w 0x8da295c1df01de 0x2efc289452d9762 0x1d9c28d8257032a 0x1fd42ea83070176)) (q (w 0x464073821102d6 0x14b411b80a700da 0x135c04342578eaa 0x131424a8153002e) (w 0x21e27a8586802f 0x6920a9c2570ec1 0x3b40c4801b05b6 0x126c28d80bf0e82)))) (q (q (q (w 0x14b405383970786 0x5c11b80bb04ae 0x6e3b58153010e 0x1da400d848b0ecd) (w 0x54c00b823709ce 0x1d54002815309c2 0x142ed8086800b 0x1dac0d8823e800b)) (q (w 0x7dc14181d70492 0x8dc05383a90ec2 0x1427a880b046a 0x2d5c505401782ba) (w 0x46405581af08d2 0x1d84279806d0c42 0x29c1d483c309ea 0x43400b8005046e))) (q (q (w 0x163b684f5000a 0x5e110821f0c51 0x1200dc8a7053d 0x139410240878d12) (w 0x1436280128157 0xb4c0368bb2817f 0xd6c45e83df003e 0x4c26b83a90936)) (q (w 0x2fc04381b1000a 0x1dec036871e81db 0x135c1ef825109be 0x4c2758087017e) (w 0x1dea002c0ed000a 0x176c2bf408789be 0x3b61898478817f 0x43606483a310bd)))))) (q (q (q (q (q (w 0x1f42011c0230781 0x23f20a9c5950cce 0x189a0aec49b0366 0xd20d2c26504e2) (w 0xb341974035884e 0x75e32482be8367 0xcba0fbc25b050d 0x1db2102c33f06ca)) (q (w 0xb5457042378d12 0x8de04b8236847f 0xee212bc5011271 0x1caa14fc4130742) (w 0x77414e42bf84da 0xd1c1e042d383b6 0xb6e2ca87d10cd2 0xb52189c5630771))) (q (q (w 0x35c435856b0d6a 0x8fa19fc41b0fe6 0xb6a11fc41b14f2 0x7da1efc41b01ae) (w 0xe8455c87f307b6 0x9720fbc41b1072 0xd9455d80830fe6 0x116c58b8489032e)) (q (w 0x21e275808688d3 0x14ac0e182290395 0x3c0cd81df0372 0x35406281110aba) (w 0xb6c36c849301a2 0x9f40a9883910fa 0x4461ef841b0b2a 0x8fa0dcc09b01c1)))) (q (q (q (w 0x158c57042298ac6 0x9f455e8228847f 0x156405f448b8836 0x106c09c86ce817f) (w 0x16dc257823e8273 0x16dc05f841b14e2 0x77c07740bf8836 0x20e40a9814104ba)) (q (w 0x116c071423f8836 0xdec1ff847a81c7 0x10242a6807087ff 0xc4e18985b680e3) (w 0x44a204c62f0815 0xb943f7405380a6 0x3543f0440b8a46 0x1b410887410236))) (q (q (w 0x5ac395876102de 0x12560208a9082df 0xb1c03684fd0649 0x1cfc24a86fc898b) (w 0x1ca4395842703e2 0x5dc0c08187049a 0x1d8424ac0051476 0xe54073895a89e7)) (q (w 0x1a2406b87f30232 0x13ce51084f300da 0x5ac10880d102dd 0x5be24a84f30ec2) (w 0xc444ea8121005d 0x11b443f84970a4a 0x1d2090c38105be 0x1bfc0c7872b01a2))))) (q (q (q (w 0x21d432c812080eb 0x1b2c36486d30f7e 0x1da430a876b0afa 0x16543aa80d70036) (w 0x10b421c824d0e82 0x10dc3b8888902de 0x10e43a0412182de 0xccc007449582de)) (q (w 0x22a42e982d1041a 0x914319829b0abe 0x213c0d88ad90036 0x125412685950eaa) (w 0x4840b7842d000a 0x25ca090c16f1202 0x1d0437f80750082 0x6040c3872b084e))) (q (q (w 0x5ac0b78439085a 0x5bc21b87710242 0x1d62b382188083 0x1d544b2856b0d69) (w 0x213c08c87e10592 0x9343a0876100da 0x1040b78439000a 0x13ac3b040419766)) (q (w 0x5be26f871e8243 0xd6c27582c70ec1 0x10434487b10d8a 0xcbc03a89b08083) (w 0x131414f832106c2 0x5bc03ac2c700da 0x5be26b80ab010e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,16979255381),(3,216055242866692),(9,66527433515093),(11,27448000561),(13,139100369043604),(16,140202431144134),(17,990909029164556421),(18,70126147164364328548991125),(23,161631296610313),(24,572010483016966175),(26,9445872513898264248477),(29,9076843046387410083975),(32,1139527811834060887),(33,1035941177416278159),(37,716158662683582613),(40,57180443811892),(41,5903647236803349586055),(46,815239503753126021),(48,923348437818286213),(55,267426484283635825972804730953),(56,572013783833829449),(57,129757741654149),(58,9335097462318960287897),(59,9335043392731595645076),(60,56825896815999337094086789),(61,981897979001675909),(62,74659729681894429093699748),(63,4422080338314117699579800034803847),(65,1153061708313116883),(67,126457259958377),(68,16712007895),(71,495453140125728785),(72,837758051981418645),(73,62870636662092569238446220),(74,33249445004549917436936224),(75,2040039),(76,7748766872050519959116362096910398),(78,108312298430598),(82,968373436358566035),(84,9408965512752537133215),(85,126459139006569),(88,3579051200253008257049),(89,623991905946996016830192525476),(90,571991790580981766),(91,1071983720276877513),(95,77380587629359780612186300),(113,1148557008704381135),(116,1842020078028251140),(117,12618144951404268347417),(118,33249297399070480161701920),(119,77380661434359820144066734),(130,815247201072816281),(132,1121522216397775029),(133,2039910),(134,139102516387987),(136,77380661434349924204060825),(144,13422764137),(145,4612176960270029504558),(147,123705595469974),(153,8560320698774204096645),(155,127008962584709),(156,77380587629359780612186260),(159,1013398437112283152),(163,1148557009912299708),(165,3320765255823183372294),(166,1013420429224943769),(167,13135149190774271000612),(168,87971199107217),(169,1153061709319733421),(170,1873550777609060432),(174,1044962122512638085),(177,15237582619218283315238),(178,67103500276667713489936531),(179,72241804224151581202047130),(183,9335088446317437722648),(188,1008892084880678937),(189,136349643374645),(191,1585320401322614801),(197,56494725369673081465992047972109565956),(210,222105442828317),(211,31133418946815949248544841),(212,881501563393400308432514744324),(217,1031444175731146949),(218,99517413433477),(220,6641530511650326749316),(230,272378244514577835265767391305),(235,14315123807345938309124),(236,261234070108037126),(239,103915929854108),(243,4612231011163079073852),(244,1153060604975915181),(246,1720444884832018526),(247,1148555905836744852),(248,139102516584605),(251,77078356066364233897836697),(253,1657381842846081063),(255,13577299091390355546160),(256,7464233776522854902899843476865100),(258,131406270963909),(260,99516339626118),(261,1616862092127354942),(264,110511657263252),(266,122060220457095),(276,76473819383094721889534152),(277,1112516666678870180),(279,6678387956155306254428),(283,1892532),(284,140200551743647),(285,1720444883556818975),(287,42540468506038256411704352203871625365),(295,10201538613),(298,1720444882952626235),(299,1031448570488528965),(302,860291444757594268),(303,9408654724793481027741),(305,4058770141607484588068),(309,9445872502353861918877),(316,139104932921569),(318,9445872513899271258321),(320,4686036001307274739750),(322,38387896215219308503482400),(324,138551150149788),(326,138554371514557),(331,9445872513899338244253),(332,4685878361574743728172),(337,1616862093603823717),(338,1585320401323089951),(351,10469482549),(354,1040453574142902404),(361,12819210398),(365,77380661434349923868516500),(368,15348145979623324852294),(372,12027664488512367419431),(373,486445940870971409),(375,8560329696078257004680),(381,74357129229057803783684231),(382,74357498236005668105797767),(384,309516445619338758067348619332),(386,123155503644725),(391,16712122597),(393,9445872497405590012092),(399,1044961568394117254),(403,224306412503116),(413,3579082729299630088214),(415,626466576952114665015452541081),(421,1148557009912176828),(423,1842018978516606982),(425,9445872502354197463197),(426,13134644787616005259300),(427,1148544913942061191),(428,1860056470931497033),(430,16712122569),(431,129661352860747545828704270),(435,1108003719927685270),(444,4095641104608263618604),(461,3136320334185749331972),(469,38387933023129165116063788),(473,63140865368410444705342629295335899156),(474,4686035998007800537108),(483,9076870068535266394247),(489,122060220711062),(492,1013428127551529110),(493,1139527817807241369),(494,139104932864215),(495,633902378470194579079666507929),(496,126035018123768025208995866),(499,1603336998251765833),(502,13577375661930608123952),(507,4685909891720205819926),(511,12986944719391476154397),(514,4686035992509906731039),(516,37480131907821365579317276),(517,13208337187768913027151),(537,12986944727088862855199),(543,139100368904339),(544,1720444884831682607),(547,139104932864213),(550,1932095923027591238),(558,1013420427748515990),(564,5192928275965058052566550930882713),(565,9371954918370355814558),(566,13208364209366677250121),(575,9335178524913900683425),(577,140754200477925),(579,1657384043480358929),(581,77380587534781988608811208),(583,1148557008301310109),(588,1661896990164557884),(596,1720444883556876319),(597,38387195225416114324635665),(598,77380587552798586611278025),(600,1049450876786745509),(602,139104932896894),(605,940903649198873063455611125820),(610,1031441426616492185),(612,86871619936289),(613,1585320401322975249),(614,9408979025202096079020),(615,1071984270166769830),(617,1026937826452086931),(625,206716307038281),(628,206716307021897),(630,85772108308513),(647,1878069770868924493),(648,1711436586065633325),(659,13577375652582880043056),(660,7416406357135395594391),(661,5192928284428498097112085507063964),(688,3726679198787932069917),(722,208915598770235),(724,4612231010613927256137),(735,31133566511758590756855830),(736,13909417055807135875151),(743,1153061708313116862),(744,127007083331719),(753,213856219611140),(754,1585320401457291293),(755,15348154987922225438742),(756,218254266122244),(758,222652312633348),(759,13208440781555660283974),(760,126034501659974905484714052),(761,1724931989905834064),(762,15385147558010427047996),(763,1026930674592751688),(765,11400650838089163833364),(766,3547445),(767,31133234447846165530722324),(768,1139510222534189209),(772,3252503),(773,9371635122109512581172),(776,136905774579814),(780,3252517),(783,3252519),(784,1139536613296480409),(786,37783433282889047305846804),(788,224854020571180),(789,213861052039244),(790,216060075294796),(792,125357748035653),(793,77380661434346622715986068),(795,3252537),(801,1153060606586691772),(802,3547457),(803,3252551),(805,84122438541444),(806,222657145061452),(807,10268852361),(810,631425591586668718407550746814),(812,3514697),(815,217709342736460),(817,9335065928324669931654),(818,138548934582325),(820,9445872513899271258316),(825,1531305793096949828),(826,9445872501804441968788),(828,1711437685778645084),(830,3514711),(832,1657393389127671825),(835,12618036865013211799574),(836,1474681),(841,3514721),(842,77380661434359819607163038),(844,9371972920119111884869),(845,17046167583),(848,3449189),(849,3481957),(855,3481959),(857,12987079838376621506589),(862,3088753),(863,3481969),(865,1860053722890649650),(866,15301812329),(867,125357748330601),(870,1148541614467727510),(871,1139534415078768788),(875,117112149426308),(876,9408979013657022865618),(884,38387453524886736060530736),(885,257520848017045989605989679112),(890,8191322730618124664967),(904,12080840825),(940,1720444883556876350),(982,12618036868861838114889),(983,12618036870511105556559),(984,15436030057),(986,1720444885033271358),(988,886471457437845056170932953120),(991,3416421),(992,33249445004552116728627268),(993,1148536116574019782),(994,3383639),(996,3416445),(997,1589839395187032124),(998,37783433354953239219109920),(999,1720444884832018494),(1001,12544348973408069525524),(1002,120960709206212),(1003,1148536116774953113),(1004,3383679),(1005,3137917),(1006,4686035992510107738141),(1008,87421443301508),(1009,968391031363379333),(1011,38388006945228844958449744),(1012,1148557009912430812),(1013,1153060609405583580),(1014,1013397337601654920),(1015,13208364209916567396422),(1016,25703686248),(1017,990909030104211609),(1018,17181909193),(1021,192970331111500),(1024,1032498818955718821412696924233),(1025,38387896242242555669512224),(1026,1544781406935744532),(1030,64987179143083960426365063),(1033,17180852296),(1034,107598235323379625314820132),(1035,3416405),(1037,1062975421309067460),(1038,1873550777474744352),(1041,74357498236005668642955430),(1042,14130642861308592652320),(1043,1040449724912705683),(1044,1720444885033402462),(1045,3449173),(1046,968384434159108228),(1048,1013427028241260745),(1049,1153061709319864508),(1050,999917328266346631),(1052,1148557008301686972),(1055,135802303979668),(1056,990909029768831124),(1057,122060220211335),(1060,7379386762146062336052),(1061,4686036001307274756144),(1062,3023207),(1063,84122639433780),(1065,3320765255823988736044),(1066,17181909207),(1067,103366240968851),(1068,117110606307475),(1069,120960709206164),(1070,9445872513898734067869),(1072,1044947826982305928),(1075,29319845709414273399390228),(1076,3514709),(1077,1139534415078654100),(1079,28253823080),(1081,8302003219252859027591),(1082,3383655),(1083,8191322753158112985223),(1084,1139534415481462938),(1085,17114800353),(1087,13208332683068834390054),(1089,22885113960),(1090,118207768879236),(1091,7822108621017824526366),(1097,38387896242240905932324934),(1098,3449161),(1100,257520848090832965900962103304),(1101,9445881522749001547998),(1104,9298203974172413624516),(1105,130307698565256),(1106,1135037413796184200),(1107,139100905971886),(1110,1878069772278267964),(1111,1589839396126556220),(1112,37783433305410893599178784),(1113,37782953658532082641051652),(1114,15385147564608570490916),(1116,2793801),(1120,1711437685778513980),(1121,37782916796576829731733536),(1122,15301845101),(1123,1585320401322975264),(1124,4612235510914549547037),(1133,37783433354950489835978772),(1134,940942028867007175288410374204),(1135,103915996954781),(1136,1711436584052219964),(1138,257520848017045989606124191776),(1139,30528956027997586176131104),(1142,9408830389920510238877),(1143,29319845709410425108693012),(1146,307037240588872628475169177628),(1147,9445881522749001547966),(1149,85768417288277),(1151,31133418915280302805082134),(1152,139644487065687),(1153,29319919505393919335858198),(1155,716156463458951304),(1156,1711436586065633372),(1159,1441185969645813777),(1161,118211795779732),(1165,4612235505416387600413),(1166,13208364209916567248966),(1167,124825649627337670324174870),(1169,86869942198359),(1170,12544348966810663755796),(1173,77077544414117043620905126),(1174,3121509),(1176,9076811512392852299974),(1177,1040455223679312073),(1178,881516070503235676836121051156),(1181,38388006850642804537008153),(1182,905311496569036933),(1187,13208422760010325221446),(1188,309517654471344368206515503124),(1189,38387195225429859092643878),(1192,1711436586065633340),(1195,4686036011203080978492),(1199,4686036011203080994878),(1200,1035944471051493460),(1201,13134550211474074664996),(1202,959382182505652377),(1203,124807187701924),(1205,12101532526851450347528),(1206,124806717800596),(1207,968391031027835033),(1208,1148541614467629206),(1210,1711436586065502237),(1211,1135011021691650204),(1212,14020088505352013185053),(1213,1031423832416747653),(1214,13208364209916567396390),(1215,37783396443444095414935572),(1217,8560329696077853819015),(1218,117658348609669),(1220,9482639885309171630216),(1221,1724912746170286112),(1223,1139540462862303411),(1224,1130538760830238870),(1225,6051198665896525602885),(1227,1112506216687542405),(1228,1720444885033213983),(1229,16912711741),(1230,1135033560404377661),(1231,1135017067729715261),(1232,9445881521099733065823),(1234,77380661434351023514378446),(1235,130307430523052),(1236,1148540514956067020),(1237,7674777890300112208007),(1238,990909030104211613),(1239,1148536116574019785),(1240,1139527817807634633),(1241,990909030104211589),(1242,1612358492500041798),(1244,1585320400853245984),(1245,1013428127148531847),(1246,1711437685778587708),(1248,1711436584052031547),(1249,9408965508355497582782),(1250,1139542110049312935),(1251,208915598639163),(1252,108209708009455645025157143),(1253,841829755485587614731245502468),(1255,16040902799),(1256,13134568226422474448964),(1259,1783478785128718412),(1260,122609975935006),(1262,887312492832915590),(1265,1720444884026376251),(1266,76170591758968490734878868),(1267,1044945627757215825),(1268,1531292598890307652),(1269,37782769240641937905057845),(1270,8560329699926614810760),(1271,8412674679794329354372),(1273,981901830849675412),(1274,1783495277937418316),(1276,13577366645385034596400),(1278,138000857333908),(1279,138544975421525),(1280,54708505568571484302647369),(1281,126035128849273411945013316),(1282,981902929958609095),(1283,117110136283270),(1284,1711436585126035547),(1285,70126110207819738898301060),(1286,1589821251701473300),(1287,1044949476249747589),(1288,70126110207823587592184006),(1289,29319919527918515347783700),(1290,77380661420849021262217422),(1292,108202698242201286787850313),(1293,107599010100150317097787465),(1298,1711436586065690677),(1299,1585320401457348681),(1301,139104933036257),(1302,4686036001307274756156),(1303,905323041642455173),(1307,130307430326444),(1308,4464580493531580858400),(1310,544988887534608416),(1311,12987070831177568526367),(1313,905307647540011140),(1314,136905708314825),(1315,609136020496080754009288392838),(1316,9187514494832574906515),(1318,87421443252359),(1319,1612345298024783945),(1321,33249297399069380650074144),(1323,968361891083649159),(1324,4464580493531446640672),(1325,37782916823603376103587876),(1326,87971199090823),(1327,309514329740872988338164072470),(1329,1585320400987488287),(1330,27649843304),(1332,1108003720128938134),(1333,1031445275242807497),(1335,911191879182738453830208127024),(1338,12544240884268099248148),(1339,1603340847884836900),(1340,120960574963845),(1342,77380661294709194334920854),(1343,990909029500035205),(1344,9408884439714182586569),(1346,1013431976714305617),(1347,8302025743298712903840),(1348,8449545644995674964101),(1349,110511187476628),(1350,1031441426750709908),(1351,1121518367436087446),(1353,117112082899092),(1354,1148544913002610895),(1355,9408960992110882447510),(1357,84122706968609),(1358,13208945174268498165830),(1360,1108007568553951367),(1361,1121518367436087431),(1363,77380661420850670529659086),(1364,17114800329),(1366,1139528917520589001),(1367,1139528917520195737),(1368,138003609215111),(1369,8449622213886123122823),(1370,1031441426146336915),(1376,1657385142991790097),(1377,138554371571901),(1378,1108007568822427783),(1380,17114800360),(1381,38387453493361538668937248),(1382,609136020754357694537387278470),(1384,25233924197),(1385,990910129817165977),(1386,1031445275377049801),(1387,1108007568822427798),(1388,125906229338259),(1389,905311496300576903),(1390,17114833145),(1391,126035018141776923609833493),(1393,1148557009039925461),(1394,959366238378950809),(1395,108312164221061),(1396,110511657263254),(1397,99516071190662),(1398,139654017433777),(1401,125359158239381),(1403,86871083065377),(1404,1245237),(1405,1842018980395655174),(1406,15385147560759206117436),(1407,123709689569481),(1408,7220795340957158942497085518626852),(1409,9445872513898734149806),(1410,9335065929424987136153),(1411,116010624778388),(1412,1031442526463664276),(1413,846776246755074181),(1415,9187523500931043066009),(1416,14093884498193632993367),(1418,9076843046387410608263),(1419,1153045214430617760),(1420,990909029500002437),(1422,1616862093402497118),(1424,9408979023553500029150),(1426,37782658542159797328248864),(1427,108202919607636519910301769),(1432,716156463525970052),(1433,968373436425642131),(1434,4464580493531446583328),(1437,1720444884026613847),(1439,9445872513898734256301),(1441,87971199082632),(1442,4464580493531446247441),(1444,136904567349449),(1446,140754200338633),(1447,99135754595085519656919108),(1448,15385134050510213890067),(1449,5903665252851260653701),(1450,8154005873315648503840),(1452,1711436585126027349),(1454,135802303979684),(1455,1441256888145936416),(1457,4685936918815998287904),(1460,4021845121114304888878),(1462,309521886043794948981476966473),(1464,1013398437112299536),(1465,210015244632123),(1466,1720444885033345118),(1467,3320765255823988760620),(1469,222109872152620),(1470,945894393560854487196821405758),(1472,13208422760010325221414),(1478,9408979023552627589310),(1484,1783494178157273166),(1486,14020088496555383365692),(1494,77380661434346622716108958),(1497,1245305),(1498,59243416400319521383055493),(1499,1711436585126035509)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2714651,get4 s2714651 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2714651 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9f42ae823f0925 0x175c36c82db07be 0x23b210cc41b0b2a 0x182c392423f8742) (w 0x7ec282814a853f 0x1043b3414b8a86 0xb6e14a87408083 0x1c4c02082190ee1)) (q (w 0x7640f183ec8433 0x2cec1738b691602 0x14844da840b12fa 0x21d436587bf092e) (w 0x1b4435f86c90fb2 0x8ea199c2910526 0x2a140a5423b8fb2 0x25f459d82e7085a))) (q (q (w 0x26d43ac840b0322 0xccc11d87410a42 0x1b4443a87d90d7e 0x1da420d857d0d92) (w 0x2ac02082190e26 0x13f403a40ab84a2 0x11a40fb832e8297 0x145420d88390bae)) (q (w 0xfb20fbcae30a2e 0x1874110862d0a1a 0x131c01981bd03b2 0x21d416f8359123e) (w 0xa443ec85211676 0x6c458340338526 0x6f614f875f0d9e 0x21240d88b070fe5)))) (q (q (q (w 0x1af401942198eae 0xa9c53740338afa 0xcc35c8ac116e2 0x1c4224842d0a42) (w 0x21d43ec80988067 0x8640198a650a42 0x140a581f7037a 0x10420d816f049a)) (q (w 0xce1288bb30156 0x1daa04cc5d70221 0x26402040338066 0x157427b8b148133) (w 0x2bb42e840ab8ace 0x133c19186d90712 0xbdc0e1805b0156 0x1c4c04c87708223))) (q (q (w 0xe1428f86e88133 0x135414a84490446 0x1d8402387410dfe 0x297408c81910336) (w 0xb3c00781c100ae 0x21ac00d855d0ace 0x106c3f9833f09a6 0x1a2402080330e26)) (q (w 0x35c389401b8132 0x6e12886890036 0x26636780ab0cc5 0x32c06f8111001d) (w 0x6c04cc4f70132 0x1b1c02080330d12 0xcc02086890132 0x26611b80328037))))) (q (q (q (q (w 0x3c0d981c305f9 0x21ac2ae83a30742 0x13c40ae849b0d9e 0x2640208bb301ae) (w 0x280a00dc0330036 0xf42019c4e70566 0xe7c1e8404188ae 0x2ae2008b248133)) (q (w 0x4ba088c5d71349 0x55c051825b0276 0x3a0a5c5b70147 0x26ec18b827d0266) (w 0xcac19683908267 0x574535827c82bb 0xa1a0b7c40f0b2e 0x156c2db8b3f0266))) (q (q (w 0x4ac0968ad707a6 0x165c19588790296 0x103c244848d031a 0x1e241d0816e8267) (w 0x1e44099839082df 0xcac196816f000a 0x103c24681930912 0x5be5a6827c8267)) (q (w 0x4cc2cb840f02ba 0x103c24681930912 0x6c12887168267 0x94438c415d800a) (w 0x8ac0db800e8367 0xf4c18a831715ae 0x57413e81b31376 0x4ac24481910266)))) (q (q (q (w 0x634096828702ae 0x16dc2d981f5091a 0xcb41c88597081e 0x122424681930656) (w 0x21e40d9412b881e 0x644099815d0256 0x1c42095c40f091a 0xe3c0ce859710ba)) (q (w 0x4ac207848d0912 0x96c0488118825b 0x52c1e983190b6e 0x1224095859710f2) (w 0x1d6a099c40f091a 0x55e002827b049a 0x2cfc0ab8621050d 0x65c09985b704fa))) (q (q (w 0x12342cb832b025a 0x16da096c40f0912 0x3418141578276 0x96c051812f07a6) (w 0x66c1c840a38b6e 0x103c1968489091a 0x21e20aec12d0656 0x103c2cb848d02ae)) (q (w 0x64e00281b282af 0x28c2bc814b15ad 0x6640c988790147 0xcb4096815d0722) (w 0x123424485970656 0x28a096c12b081e 0x103c2468597065a 0x1d940ab88790256)))))) (q (q (q (q (q (w 0x4ec0ce40a3800a 0x5bc3c888790b6e 0x12342cb80a3071e 0x14095840f0912) (w 0x4cc3c840a3825a 0x14244859702de 0xe4420780a3025a 0xcac19680a30336)) (q (w 0x28e2078489091a 0x1b3c1f4825b0121 0x1d8c20785970742 0x103c24685970b6e) (w 0xf42048c0a30256 0x1efc4e840a385da 0x4b615989d08257 0x2c82051c4550145))) (q (q (w 0xd8419741338aee 0x52e22780908277 0x2642020c5770081 0x2408141578ab2) (w 0x5be20a823e82bb 0x2e320c9c4e1169d 0x177a0ccc57708ae 0x6ce2dd85b90b2a)) (q (w 0xf420dbc0dd10b5 0x1d8a0dec55f0ad6 0x1c20fac765000a 0x9b40184071886e) (w 0xc6137803083ef 0x1c5a10cc2df1205 0x26841e542378496 0x112a11dc7c5123e)))) (q (q (q (w 0x115c099423f8ff6 0xf041f585aa8267 0xb5213dc2ad094a 0x29c08e427d9526) (w 0xa7e0f383ae850f 0x552167c7f11051 0x5561c083f90066 0x130217bca0d08e5)) (q (w 0x2822174c4c305d2 0x10741e042fd87de 0x162c24c8544862b 0xc5e28184d90a42) (w 0x79e20381e712fd 0x169a0dbc41d036d 0xc24253431987e6 0xcae27c88a08613))) (q (q (w 0xb82199c41d0771 0x2c9a170c3810066 0x10bc239433f8a42 0x115455043598702) (w 0xe162278aa086b7 0xe5c1d688b90325 0x2462eb809087bf 0x1be2a6854b00dd)) (q (w 0x168a225c0d50779 0x35c121446980de 0x1256171839a891b 0x126654984b10779) (w 0x8f42a785550c49 0xfe43d544a58bf6 0x4e609c86748963 0x205c3df88150759))))) (q (q (q (q (w 0x9f613e89648987 0x131e1bd83fd08f5 0x2542011c0270045 0xdb41e940278a9e) (w 0xbe4498436d86d2 0x6240b242f98af2 0x13562278ad682cb 0x17f437180270479)) (q (w 0x140c53b86a70d46 0xb26164844a804f 0xc52225c0d10e79 0xe2c452431581a2) (w 0x1ce1658073064a 0x32e1d180cb0775 0x1b5a1d1c64f0239 0x297408e83bb003e))) (q (q (w 0x7e0cb841d062a 0xc56194832d0855 0xcaa1b1c3630725 0x15742ad8831058e) (w 0x1b84350812c8657 0x13ae031811c89bf 0x7a037c06f16d9 0xa8c4da401f81a2)) (q (w 0xc961a0832489e7 0x1a9227ac1590921 0x13fc04444f98d26 0x26c453586688a1b) (w 0x144e2bf85590aba 0x29da28ac00901c1 0x78e28383ed03c6 0x21d435083090fdd)))) (q (q (q (w 0xc2624b86db0dc2 0xfb628184d913a1 0x145e1fc83971425 0x231a28dc8af08e5) (w 0x284a019c0330d1a 0x11a2296c7cd0a9a 0x262c3da446989be 0xf541f2856c89bf)) (q (w 0xc0a04fc09b013e 0x29621f2c021158a 0x59c2e945318302 0xd8404187c282cf) (w 0x1f645be408386ca 0xa7a1b0c52110ea 0xe04298429f9106 0x152650283d28a7f))) (q (q (w 0x126c277821309a1 0x14d429d857905e6 0xde01b81d88427 0x290a088c4570221) (w 0xca423541d980ca 0x10ec1ba847288d7 0x4ae09586ba89a3 0x14d626e86810a06)) (q (w 0x2a8c547809b001d 0x145600685148a77 0x2761dc809d07d1 0x226a2a7c59b1429) (w 0x16542e68b03042e 0x29e429d885a8aab 0x1f2446e453b873e 0x4ac2a245578f7e))))))) (q (q (q (q (q (q (w 0x1c52095c52109b2 0x15c63ab872d019e 0xf444b883a70205 0x23222bfc57708ae) (w 0x15444e445818302 0x21d43e283cb078a 0x166613a872e8797 0x1d222cec0d90051)) (q (w 0x3a2d6c70502e6 0x16ce06280d581aa 0x174a029c0f900a5 0x16ee2c4854b153a) (w 0x2fa048c4510121 0xe941c240bf8bb6 0x4e62ed8138870b 0xcfa041c4630105))) (q (q (w 0x35c13e433f89c2 0xe9615984c284fb 0xc2219ac33511e9 0x19c039430989ba) (w 0xa26295828880e7 0x1172261c06d0645 0x3a22ec1910a52 0x2b643d88357026e)) (q (w 0x1d043ee87710d8a 0x1d540a6845d0e56 0x14090824d0ede 0x25da09bcbb30026) (w 0x162c484414d83b6 0x126c277882286af 0x115c550445d8af2 0x13cc3b445298aee)))) (q (q (q (w 0xc0a295c76f0ee2 0x122455883d10716 0xc0e2b185590652 0xe1c0ba84391471) (w 0xe2e041849082eb 0x171e1cb88050d0d 0x2842032c06516a5 0x24d21a2c31b068a)) (q (w 0xfa22e5c8170f7e 0x29aa208c1290822 0x59a2e6c3a1081a 0x1772094c59b0252) (w 0x59e1ae87f50ade 0x166e1d0840d0fe5 0x2b6a029c18f00a5 0xe9c36645d181fa))) (q (q (w 0xbc419145eb81ee 0x9840d08a5a85e3 0x17e62818243048a 0x2c9a2fdc0d10239) (w 0x11c007460386f2 0x181608d893d1686 0xa540bb843d0509 0x60413a80aa850b)) (q (w 0x1a342a688ac8157 0xdd416e88e48c0f 0x11cc19b85a286eb 0x4940a4433787fa) (w 0x526196854e824b 0xcba021c36b0085 0x24aa1adc38506b6 0x118c4d442ff85fe))))) (q (q (q (q (w 0xe162f781ec86d7 0x5220f7c1ef0ea9 0xfe41d7454f88be 0x36c064800e875f) (w 0x1046229841081b7 0x1960328a430229 0x4562bb845f15ad 0x114e06b84191081)) (q (w 0x2ccc2d1c5d1001d 0x277448945d1945e 0x8b61168b508bdf 0xbb6176845506e1) (w 0x1cba1b8c43d0f69 0x3a305c3f90802 0x139c037401d803a 0xfe41cb806f8a06))) (q (q (w 0x10b41ca83d08c1b 0xb840aa806f05b2 0x5563b7806f87f2 0xb862c6842f0f99) (w 0x1cc2139c2730c51 0xca307c72f000a 0x1604395403387f2 0x143e9876e8b03)) (q (w 0x185659881168c27 0x146e1f7858d0a35 0xc8426782050645 0x8f42518948840b) (w 0x1b9c36d85fd0d86 0x101c05d82770b4e 0x8f627388008177 0x3a251c92d06ad)))) (q (q (q (w 0xacc2ab44cf81fa 0x122c24945fd8a06 0x133c162448b8836 0x17be2f787548c2f) (w 0xb1630b80f70589 0x140c2ab827b1169 0xec4c1427b8f92 0x90e12187548077)) (q (w 0x63c526805d0c29 0x17452e800e8aaf 0x155230acb33019e 0x18543aa46178baa) (w 0x2bfc5074615832a 0x188e13a893a8c43 0x81601c80450409 0x26cc06f8023160d))) (q (q (w 0x105c214832e8047 0x104c211832e882f 0x75e31581d68847 0x4cc04184f506d9) (w 0x206a214c4570222 0x1d8c1638a6b0ace 0x169c28083eb080e 0x7b437687c9144a)) (q (w 0x1cac15f87710b16 0x25c08487550ed6 0x2dd43ed89bc83db 0x1b430284c2857f) (w 0xdcc15687c089eb 0x130e03684c30642 0x136427982d90e26 0x148427f84970a06)))))) (q (q (q (q (q (w 0x1d8404b876b0ed2 0x18141958a448c0b 0x1dba195c7610b3e 0x1d8427f832b04f2) (w 0x13cc16c84c28657 0x148424b850309b2 0x1bfc0b984aa8987 0x1d041c782950892)) (q (w 0x2d0c07287e109ea 0x1b427f821115d2 0x64449181ec81cb 0x2d243b280e5032e) (w 0x9bc261876900e6 0x1ce3b784ff046a 0x1d5408484c30ed1 0x21ec3b784ff00e6))) (q (q (w 0x9e4389810b0ec2 0x1ce3b084ff0656 0x39624b84d913d5 0x1ce43d80730ee1) (w 0xf52084c87b0ee1 0x2d207fc3a701fe 0x2bfc17840b585ce 0x125c3e041ed865e)) (q (w 0x1da446284d90a42 0x68c13142118ed6 0x522131c2210a0e 0x2741dd42798aee) (w 0x522178c5970826 0x52604b856f08a2 0x226a195c5f316e9 0x15dc23187c306d2)))) (q (q (q (w 0xf2e16f83ca871f 0x1d52116c58f0459 0x3743aa41b7836e 0xf562fc875481bb) (w 0xf92067c0cf0ea9 0x1d521f2c32d08be 0x9fc3aa42338466 0x6b60d6875484ff)) (q (w 0x1d52120c2410ea9 0x6d43aa4245848a 0x35e06b8754836b 0x1d52123c2470ea9) (w 0x8d407042498492 0x36606c875481c3 0x1d52063c0c70ea9 0x34c3aa40c38186))) (q (q (w 0x37e06f875481a7 0x1d520d7c1af0ea9 0x6c43aa42318462 0xa0e14187548363) (w 0x1d52209c7f30ea9 0x237c3aa445190ba 0x130e4b287548957 0x1d5227ac96f0ea9)) (q (w 0x229c3aa41e983d2 0x17ce4bd87548b2f 0x1d522fcc9670ea9 0x2943aa460592da) (w 0x134e2698754814b 0x1d52312c9c50ea9 0x2c143aa462793ba 0x18b657587548c57))))) (q (q (q (q (w 0x1d52317cae50ea9 0x2b4c3aa46358fc6 0x18ee41f87548c73 0x1d5232bcb0f0ea9) (w 0x1743aa465b9666 0x1976503875480bb 0x77a330cb5d0ea9 0x28043aa41df846a)) (q (w 0x8be11787548cc7 0x1d52333cbad0ea9 0x1dc3aa425f84be 0x416082875480ef) (w 0x1d5203ec07d0ea9 0x18043aa46338c66 0x7c60f887548c03 0xa2221fc43f0ea9))) (q (q (w 0x12343aa4289846a 0x97611a825c891b 0x1d520dcc2350371 0x32c3aa427d84fa) (w 0x19a642c87548197 0x1d522cec59d0ea9 0x8d428a42098412 0x14562cd8754846b)) (q (w 0x1d522cdc9fd0ea9 0x2c2c3aa466d960e 0x17462e887548cdf 0x1d5233ac8570ea9) (w 0x8f43aa445388a6 0x155e2ab8754847b 0x1d52011c0230ea9 0x1094197467f935a)))) (q (q (q (w 0xa242cb4415882a 0xc7416b84af1066 0x15fc004884303da 0xca4214814b08ae) (w 0x123c08883690712 0x4cc10b85d70aee 0x15ac12140098332 0x2bfc49982788297)) (q (w 0x137a0f6c4570922 0x9ca13cc2950446 0x13dc540426784ce 0xbcc2bc83d10ace) (w 0x274449683b284e7 0xb5e1cf89ae8513 0x1daa1c4c9330ed5 0xcba1d9c39f05f2))) (q (q (w 0xe7c41883b30712 0xece1cf88308713 0x6e41ec809d065d 0xecc1cf855914f2) (w 0x5ee127817a813b 0x10b429d8bb30ed9 0x135450283d6849f 0x1dba081c35b0206)) (q (w 0xdcc25f87710422 0x258c3b44211855a 0x1dba1b9c6ed0f7e 0x6843b8837316ea) (w 0x84419184d70482 0x77412d8a370b72 0x672097c2ad025e 0x14dc0ed820d00fe)))))))) (q (q (q (q (q (q (q (w 0xcbc57f8a8705da 0xe401f812f07d2 0x3c17a8873079e 0x15dc53c83b901c2) (w 0xe7c08185590abe 0xecc1c484bf15aa 0x27456b4039849e 0x26c1ec832f089e)) (q (w 0x361d9800d0196 0xfe4dd8635001d 0xe401f8a7901c1 0x21ca006c39f001a) (w 0x2c64062800f01fa 0x15cc0bd40398766 0xfe01c800d036e 0x32401f835b001d))) (q (q (w 0xe7c01c800d14fe 0x361cf83bb0766 0x1da43b784a307d9 0x1dac15680398ee2) (w 0xbe404d8b09077a 0xe7c19782d707b2 0x1064206841b07d6 0x210c00e403f801a)) (q (w 0xb1c546801d863a 0xedc00e407f873e 0x1fc16b8038803b 0x1dac1cf83bd055a) (w 0x281422a82f9003a 0xfac1cf832f15fe 0x3420c840d0836 0x107c502400d807e)))) (q (q (q (w 0x6c0fa401d881e 0x16002876e8073 0x91201fc213016d 0x66c02e407f837a) (w 0x26e2af824480bb 0xeaa04ec4570715 0xdf43ec87cf13c6 0x1a7410f822106ee)) (q (w 0xacc096812b0f82 0x32629084dd092e 0xfe4270850308d1 0xa0c06782428197) (w 0x4ae067811c8207 0x4ea097c0d11519 0x13f440d83210686 0x7641d08567058e))) (q (q (w 0xcba0bdc4c5156a 0x173420c8aff1356 0x3c02c8a6b058e 0x6760bd82c9156a) (w 0xe4c08d808d03a5 0xc541a080470092 0x13f403a84c50642 0x2ad4007819d00b2)) (q (w 0x5ec0978a6b0592 0x14f44a34047858e 0xf1202cc5ab0b4e 0xb943e28875123a) (w 0x12a203ac4350a46 0x2bfc244412f904a 0x6762b7861682f7 0x4ea0edc3770a85))))) (q (q (q (q (w 0x158c1e884890606 0x83633982468277 0x8461fd818111dd 0x115c2eb809102f5) (w 0x2e005815c8123 0xc4c2db86430451 0x19b41df415d8836 0x3bc0ef85b682f7)) (q (w 0x2c744da40ef8b2a 0x8a60d7866e83bf 0x91e07e88350ef9 0x93e2da89a70b6d) (w 0x96e4de87db1331 0x21d43ec8b810f9d 0x163418c42c98a42 0x4b626e812c85db))) (q (q (w 0x1d8a181c9ff0ec5 0x4dc3b2431391f6 0x10218cc7670ec6 0x14bc14e404185e6) (w 0xd1c1a1831c8683 0xdce2b4824286b7 0xdf606182330489 0x7fa03bc0cf00ed)) (q (w 0xc3a1c4c78b12c2 0x20b41eb438b8ae6 0xacc1c188668727 0xf40a583d68743) (w 0x15dc01ec0fd0232 0x1594121414b8eca 0x19f43798b748757 0x25c07b8a488767)))) (q (q (q (w 0xf163e58476876f 0xf3e3b480470ec1 0x3e41e8c4eb001d 0x209c00740f581ea) (w 0x2ab41788a0481f3 0x1102178c2f5073e 0x5c438d42f58526 0x1c9a0b8c4c90e92)) (q (w 0x1c6a1ebc18102ee 0x16b20bcc4ed02f2 0x61438243d995ee 0x61c38d43e98dee) (w 0xe43b241838306 0xfb6128876c8073 0x121c37f819500ed 0x11bc14181b30a02))) (q (q (w 0x5262ec814880ef 0x102a0c1c18307d1 0x15dc2a743e989b2 0xf962bb83e48817) (w 0x12139c46304e5 0x25c55344199236 0x109628b80048837 0x1952214c6230009)) (q (w 0x13740e64441812e 0x27e050809e839b 0x4a2050c4e70bf9 0x139c180412988c2) (w 0xb861f782e08603 0x2dda0b9c17304f1 0x156409d41e583ca 0x4b42d08ade8277)))))) (q (q (q (q (q (w 0x171c02884970b7e 0x1a1c33b87bf12c6 0xacc00284dd072e 0x4b6036832080a3) (w 0x8e40af827f00f1 0x97a03cc0d902b2 0x3640da859b0152 0x1bcc358838481b3)) (q (w 0x21d43ec838482bf 0xc3404581ff0d72 0xe0c0af865906be 0x1df2045c52305ba) (w 0x6d619683290a92 0xaf20ffc3f9176d 0xa2213cc5090a06 0x76a13fc4070566))) (q (q (w 0x89404941db8a46 0x126c27884b68127 0xb76206832e857b 0xd9401d8a0f001d) (w 0x2dc277849b0426 0x14d201dc2f30af2 0x13ec56440b79326 0x45c034819e8427)) (q (w 0x15ac1c9430d8232 0x92412080d3021e 0x291c53443218cea 0xf4c02181688653) (w 0x5a616884f48087 0x912196c0d30be5 0x8740e9435f8362 0x6c432b41bb8376)))) (q (q (q (w 0x10b410589b486cb 0x15cc5348a8f05b2 0xe162ee85868417 0xd7a194c39f0651) (w 0xd921afc4d30466 0x1f42c2436589f6 0x3a1c9c4fb0362 0x15c03181c906fa)) (q (w 0xb4c12c824e8393 0x2a24007424f853a 0x7661d3887703b2 0x96620f840f065d) (w 0x764127429d8aaa 0xe3c04182170b2a 0x115c099825906de 0x24400e897102b2))) (q (q (w 0x2b3200ec1ed0332 0x2462bb84570a52 0x19741dd8a9305b9 0xc4c29f872a83b3) (w 0x1da20f6c7670ec2 0x1dc0d883eb047a 0x7b435f82830c02 0x1dac27186cb0da2)) (q (w 0x15ec3b387610ec6 0x178403bc24d010e 0x29f210bcbb30af6 0x1d044ec810501f6) (w 0x7b40b581770362 0x32c1c08a590ed2 0x1d843b1876b0606 0x1dbc10b80870b7a))))) (q (q (q (q (w 0x1de3b3824d00ee 0x85e3b180130ec9 0xc9a03bc08700ee 0x1dc5d94017802e) (w 0x8f60d6810480ef 0x93a113c2270395 0x4cc299809d0322 0x175c2ca81110332)) (q (w 0x6c4087807e8333 0x66404e836906da 0x1dbc2eb81110266 0x4dc3b28bb308ae) (w 0xf4203fc24d00ee 0x27606781970dea 0x1f2415686050975 0x1b2c2fa80a70362))) (q (q (w 0x138c20381e70ed2 0x1dac4cd872b0b52 0x21c2f5809d0b3e 0x1dc22b807f049a) (w 0x1dc09b87651766 0x97a03bc7630ec2 0x2d0c2d1407f847a 0x175c00e410f927a)) (q (w 0x7441038596803b 0x13f40d881d50642 0xf4007411180da 0x33c141843f0452) (w 0x270c0d28b5e8267 0xba428f85250a82 0x10cc326865f0c8e 0x10b437f818f0e82)))) (q (q (q (w 0xc4c2f2817f08f6 0x125c3dc81330e56 0x5ac4dc81110ed2 0x15dc18385d10ece) (w 0x21d436a86450026 0x15f436986930d92 0x93403b8bb30b2a 0x6445941118ede)) (q (w 0x2bf417681e70b56 0x1bfc0ca899b0e56 0x11d423d8351070e 0x1b2c3e487670606) (w 0x5ac2cf86d30d26 0x4445d983070ba2 0x1dac2be824d00ee 0xc7c0d7800e8033))) (q (q (w 0xa7a088c0fd01ee 0x46405380cf1336 0x4462cf806d0222 0x1d92099c1871689) (w 0x2200cc0130032 0x442004c077003a 0x1da439584fd080e 0x115c38985eb013a)) (q (w 0x25e439541118ede 0x17ac04e817f9336 0x444281871308ae 0x15f436587c90ede) (w 0x93400c800900ee 0xab42b4820c8013 0x6628084bd096e 0x16aa004c2510011))))))) (q (q (q (q (q (q (w 0x2e64176865f0a12 0x4460cb812a80ef 0x1ec400980090ec9 0x1f2447083ae8013) (w 0x1d8a095c3f9102e 0x1b408840098012 0x744024831e834b 0x6613080188093)) (q (w 0x46a0f3c121042d 0xb2c07c42078c9e 0x70c17984f7025a 0x218419740f988ba) (w 0x13dc036802104e6 0x814007402185e6 0x1044b88621074e 0x10627b893305e6))) (q (q (w 0x6b40e382ff001d 0x180411483730462 0xa0c0678103087e 0x934090800903da) (w 0x78429783c6825b 0xdcc11881ad001e 0x40c21f86010452 0x7b42ba8283019e)) (q (w 0x243b78121025a 0x2eca096cbb3049a 0x2409680218042 0x1d843318768825b) (w 0x2b0c12441c38ece 0x12dc25c8025068e 0x71e24d84f10362 0x934004859f0386)))) (q (q (q (w 0x860048021025a 0x3a096c2310481 0x1d9202dc05b00ce 0x70e0108067800a) (w 0x2ecc28e806d1145 0x6c425b84b9068e 0x7b627b859f0936 0x79c0f686c5042d)) (q (w 0x8412680090386 0x175c071829c8043 0x1dbc071c4570aea 0x71a0e1c0090042) (w 0x93401080e30082 0x17ac04e41ed8012 0x1b840bf8bb308ae 0x38c36388c510de))) (q (q (w 0x8412681ed0082 0x4dc3b281c30012 0x89410d40098042 0x14bc0e0829b010a) (w 0x10602e82c48043 0x182004c0090ec5 0x95c5ac4061879a 0x2163e4881713d2)) (q (w 0x8c422083410b91 0x17e4012409d8aca 0x38e13489c0804b 0x35c2d8803d0bdd) (w 0x2d5431c41378c72 0x1d041c08177049a 0x21c3eb87670ec2 0xbc404c417f8012))))) (q (q (q (q (w 0x70e2bb8aad06d6 0xcbc160824d09e9 0xb5c0e185e10816 0x5fe004857b02fe) (w 0x2eca080c10105f5 0x17c007417f82fe 0x164185405580aa 0x19643b587611336)) (q (w 0x1b2436987c910ea 0x6dc043857d0d96 0xab41dd83eb0ede 0xe7c294865d1226) (w 0xb64590824d0012 0x5fc048809906d2 0x166004839f0aee 0x164004800d02fd))) (q (q (w 0x2a542118a78801b 0x18ba02cc39f058a 0x1f5c162809d035e 0x2ecc02c85e10aee) (w 0x24126800d0af6 0x14a417c81d880b3 0x341268059073e 0x35c549400d8012)) (q (w 0x9345d98059873e 0x34231845f065e 0x334007400d8012 0x246006877080bf) (w 0x2663b68add0ee1 0x46a04ec3f90ede 0xedc10340cd81f6 0x3320bfc18901f6)))) (q (q (q (w 0x5dc56541b78312 0x193c0db8741087a 0x1c4c3b583b70a42 0xe04183876d012e) (w 0x5fc3a041b78496 0x6dc14a876d0e26 0x276183809d0496 0x15cc0bfc35d0ec1)) (q (w 0x1d8c04e876d036f 0x2745578af8813b 0x3bc28c825c813b 0x6740a385d506d6) (w 0x3be2b980970fd2 0x27a0e1c09d0625 0x2b5404fc32f093a 0x3841948367155a))) (q (q (w 0x7661cf81b9046a 0x82c04582630531 0x5fc3b486ff0a42 0x1cac1f880990ed6) (w 0x3f4198846b149a 0xd7426b800f05aa 0x7641c58585018a 0x29e421682ad01de)) (q (w 0xe7c29d87d510b6 0x1db404b85730386 0x22e23783eb013a 0x1cac42d80d115f1) (w 0xc0c3b783eb0802 0x34438f408b8116 0x34439a40998e6e 0x112c392409d8e3a)))))) (q (q (q (q (q (w 0x20c09d841a81df 0x17640a484570912 0x4ee04587668107 0x43a041c0970105) (w 0x3f402f410f80da 0xedc327811b023a 0x4ec57c8197021e 0x2b54160809e80bf)) (q (w 0x6e4070832906ce 0x1f5442d8a79046a 0x8dc2b98097073e 0xc141ee876e813f) (w 0x384203872a81c3 0x17c04583eb013e 0x12043278a56813f 0x29e42c180c5001e))) (q (q (w 0x15cc1cf853b10b6 0x43e3b3876301c3 0xafc5278295047d 0x1cc24b82a3145a) (w 0x100c39b873d0e6a 0x1dbc332840707e6 0x1d9c041838b07ba 0x17c04f8107021e)) (q (w 0x22c1f583c3012e 0x66c0a8405f8eda 0x58c01b815e8107 0x27e258878a8117) (w 0x164c28381fd0115 0x3b4565868b0d26 0x148423c8803012a 0x18c442408b89b2)))) (q (q (q (w 0x3143274095822e 0xb0c19284ac818b 0x118c0da40ed89fa 0x5dc21e812e821f) (w 0x45c060864e825f 0x45419740c18236 0x7ec314410f821e 0x1afc193897d16e6)) (q (w 0x10ec21888750fb2 0x29d417b866b0ce2 0x45615985210702 0x26d409dcb73006d) (w 0x87c43a87d912fa 0x98c23d8a530d16 0x139c3cf41498a42 0xc243f3415189c2))) (q (q (w 0x58e290850306ae 0x1d040a480fb1535 0xe2c085812f0ed2 0x1dc41c083b70c9e) (w 0x2be42c284d700be 0x4be3b3876d0ae6 0x5ac216826f0789 0xef208dc11b151e)) (q (w 0x46c15680fd01aa 0x1dbc3b488c501ca 0x42c1cf864f0716 0x35656e83b70702) (w 0x15cc3b481550ec5 0x1d9c06a8add0716 0x2be43b6805f025e 0x46e2d9811c81ab))))) (q (q (q (q (w 0x38423e84851546 0xedc32785730b06 0x29c09f811c81c3 0x15444a486810176) (w 0x140c4f586bb0aa6 0x1e7c2c582b30142 0x9bc0a887a70f0e 0x1e2c34c80e48143)) (q (w 0x58c3b440bb8f46 0x25c0a880a10176 0x1dbc1db864f0716 0x21ec07085731456) (w 0x2be43b6805f01aa 0x3f41b3405f8ec2 0x64402140a1801e 0x17a021c0fb08b2))) (q (q (w 0x2a5a02fc76d0a1a 0xe7c4f789f30016 0x1f02005c09707ca 0x102419a833d0672) (w 0xb9422288928177 0x11241d980ea81ab 0x153422640e1872e 0x69a075c1df02be)) (q (w 0x4be1c084730c0e 0x9e208dca4d0235 0x17d42f181ff0c92 0x2bc05e80f10f92) (w 0x28fc2128a5f0d1a 0x1413783f902ee 0x9dc20088b081e3 0x526038876a827f)))) (q (q (q (w 0x17c3b2876d012e 0x5563b387610ee2 0x5560aa8add0ed9 0x46a0afc05f0ec9) (w 0xde42a3411b80d2 0x142c28481e50d7e 0x4fc46186910b1e 0x10bc21a818108f6)) (q (w 0xe042708401025e 0x57c3b5876f0cca 0x1cac0aa876d012e 0x46e0c7811a827f) (w 0x4fe3b3813f0ec1 0x1c943a9811b0e15 0x13fc1c241558f16 0x1d0408d86fe82c7))) (q (q (w 0xf3c26c81f7011e 0x1dac3b187130a42 0x1418380970ee2 0x57c125876d1202) (w 0x2aa43b6411b827e 0x46e09f811b036b 0x4fc0da859f02c5 0x1d9c395876d0236)) (q (w 0x1dbc22381f48237 0x45a09fc05f0eda 0x265c3f087ed018a 0x1a40dd40c58322) (w 0x5b437f894b09be 0x1d0422481730d36 0x1c4c27d8585018a 0x167c13685bd0a56))))))))) (q (q (q (q (q (q (q (q (w 0x316084810b05be 0x4242c584190ec5 0x46c3b6813f018a 0x1cc02f824b0eca) (w 0x316125811b0eda 0x1caa084c4ff0a25 0x15741ed40c5818a 0xe041fb874c8237)) (q (w 0x4743bd80e70312 0x193c3d3835d0232 0xf6c0868add0aba 0x1e94125871f0132) (w 0x4fe09880970f2e 0x13ec1358225039d 0x5940c483a282c7 0x67439280ef0ea6))) (q (q (w 0x10b40b2c4270262 0x5ce03888ff0432 0x147c47b82390e81 0x54c28086b90a86) (w 0x16542ea87e90476 0x5dc0c381550ade 0x1384038838102e6 0x45a0b9c42705be)) (q (w 0x24c0b08183027a 0x23dc1a1834d139e 0x5bc2338239065e 0x51c2b7816b012e) (w 0xd421381530fd2 0x45a01ac5950baa 0xd601a817101a2 0x24e216843902c9)))) (q (q (q (w 0x64c1ce8015000d 0xf2c44a87ad0c3a 0xb4345868f0f8a 0x138416f889908f2) (w 0xd40aa40078702 0x5ac0bb818702ca 0x5cc0738093000e 0x46c0bf403580e2)) (q (w 0x4fc00280350e26 0x1d9c3b680c50eca 0x30201ac05f0496 0x23fa049c18901ea) (w 0x10e40b3877f000e 0x344049875102ee 0x92c3b380350e46 0x1db43b280c5027e))) (q (q (w 0x143b1403580be 0xd402f87650237 0x5740a0848a806b 0x12cc02a8162827b) (w 0x124c14b83330722 0x15642ae87eb162e 0xd4c2418141037e 0x1084084813d017e)) (q (w 0x4e406d810d0bb6 0x1401a87630ede 0x3143b6805f0eca 0x1e0038218806b) (w 0x13841f4884d03b5 0x2fe049874c80ab 0x4c404b871f0132 0xc44292802e8213))))) (q (q (q (q (w 0x21d444a846d10fe 0x11c45db86db0dc2 0xbe281838105be 0x1c543a180d10125) (w 0x3bc0498752821b 0x1d2a077c1310e4a 0x4c438e809d0126 0xf040688712813b)) (q (w 0x187c0178b2507d6 0xc0415682b113ae 0x15bc187809d092e 0x138416f826f01de) (w 0x10dc3b68109021a 0x17c3b287670872 0xbe01a80c50496 0x1e7a068c177000d))) (q (q (w 0x161418784d704f6 0xc453186110d1a 0x4c404b80990212 0x84c04e403184de) (w 0x8b41bc409981de 0x7340d185e90cee 0xe54013802b0f5a 0xf041dc80a701b6)) (q (w 0x15415682b70cbe 0x26424b85030602 0xb7c03883eb07fa 0x146c01880d1025e) (w 0x1db43b0826f0702 0x1d9c01a8765018a 0x59c017805f0496 0x9e3b680350b3e)))) (q (q (q (w 0x1c4a017c3cf0e25 0x9c062824b003e 0xc6085876c804f 0x6ac372850b03fd) (w 0x9bc30984a510d2 0x152c301409987f2 0x7fc2d380e30a16 0x19dc33d87c90d5e)) (q (w 0xf7c15784e104de 0xe5c0d3842f0702 0x152c4e4409d87f2 0x19443e488750b4e) (w 0x1a1c01683110ca6 0x187c04c8afb013a 0x10d44eb83270c32 0x69c15782b5085e))) (q (q (w 0x1d8c1cb83f907be 0x9bc27082df0702 0x1d9c01a80270ec2 0xb6018805f0eca) (w 0xd401380cb0ec5 0x14c5da8b30813b 0x29c0d087430226 0x6543098a77054a)) (q (w 0x20ac350869300d2 0x1b8437282ad0e02 0xfe40ff80e505d6 0x136404e87730e2a) (w 0x314018802d0a06 0x1d943b38035004e 0x62a016c05f0496 0xb9c40b87c906ae)))))) (q (q (q (q (q (w 0xcac44986ed06fe 0x35458880af017a 0x162c29083b5086e 0x1d8a018c3f9072e) (w 0x29c05f4053804e 0x20ac3498613054a 0x140c5db86e10dca 0x1fd42ee82130f3e)) (q (w 0x1c7c1fc859f012e 0x84c505409d812e 0xb6457c806d0ee2 0xc00080f30792) (w 0x182430c80990022 0xa940ff80770a06 0x19dc34686e50f5e 0x9c309812b10d2))) (q (q (w 0x13fc1fc839704de 0x1db4062809d0062 0x17c3b3876500a6 0xd401683070496) (w 0x2be404987408003 0x60628001014e 0x14c000843901e1 0xc1c02f87670eca)) (q (w 0x12c0494001805a 0x1c4c3a081970182 0x1cc1cb82df080a 0x57c12580530216) (w 0x1db406280350002 0x39c02887688007 0x1dc40cb80c10426 0x92c029810b0e26)))) (q (q (q (w 0x1db4062800102be 0x1db412580730006 0xfbc1ac40018002 0x4604887648007) (w 0x9e3d3800d0f1d 0xb63c6800d0f39 0xc2a018c0390edd 0xd61bd83fd173a)) (q (w 0x1e0201ccaff13d9 0x1e2a006c775001a 0xe9c051404b8012 0xee2bc803f0076) (w 0x24cc03684f70071 0x612680008073 0x134034896b0dfd 0xd7c04d80a0807f))) (q (q (w 0xe7c02380d70362 0x108c023c00102d2 0x136000876f0c72 0x442a8573026d) (w 0x1dbc00d876480a7 0x41b2404d809a 0x2ecc026c04d0eda 0xb1c115835c80bf)) (q (w 0x1a600084fb0362 0x1daa02fc05f0ed9 0x1d843b3817916c6 0x1a43b284b5012e) (w 0x111c0f8804d0716 0x136000805f0ede 0xcbc00783e31589 0x18e40b4809b06fa))))) (q (q (q (q (w 0x40d880d7008e 0x462023c00100b2 0x3c02b81cb008a 0x8c414582d103d6) (w 0x91400f837d0986 0x167c06b82490cda 0x11600081b1009a 0x13c415e828d0971)) (q (w 0x40d8804d0b3e 0x1a65d9872080bf 0x1c4a039c17711fd 0x127c0174047808e) (w 0xd400a81d6805f 0xc16f83110326 0x4843b5838100ea 0x18143b3826100be))) (q (q (w 0x127c06b80450492 0xc1c0d8804d0752 0x196436587c90d92 0x1c4c00086d30d26) (w 0x560238765005e 0xc1c00a81210af9 0x563b68251005e 0x2b0a017c2850e99)) (q (w 0x156c11584b7059a 0x6c427d830f0cc2 0x400a804d0b3e 0x420e867e802b) (w 0x6600c8678806b 0x1160078063063d 0xf4c023c08d06c5 0x1240ea80fd0646)))) (q (q (q (w 0x1b42e880ed008a 0x6c41be80f909fa 0x4b40f0404d8002 0x7440f481bf0b2e) (w 0x17e000805703aa 0x8a40e881c10b2d 0x17c007804500c6 0x80202fc00106fa)) (q (w 0x60435983ff0702 0x1cac3b084d10a42 0x1a4c35f83130ed6 0x127c2be86d30da2) (w 0x13c43b68011002a 0x1804026805f09ae 0x177c3b281b10ede 0x11a026c00108de))) (q (q (w 0x12410a832310c2 0x174402281d503a2 0xdf407c84fd00da 0x2302023c0010362) (w 0xe2400880010032 0x1b4440b87c90d7e 0x182c043857d0d96 0x6044584019802a)) (q (w 0x1ce42c5838104ea 0x182c3b080190f52 0x74410e81bf020a 0xdf4022805703aa) (w 0x542cf81c70362 0xc0c4ab40198002 0x152c50c40498b3e 0x169c2d58a270246))))))) (q (q (q (q (q (q (w 0x340138085138e 0x984024878b013e 0x414302824903f2 0x1f242cf8015019e) (w 0x1a4c36488750d96 0x36000857d0da6 0x442cf899b12ad 0x1db400a800d0c16)) (q (w 0x167c0e3801909ae 0x11c0d88015009a 0x36000846f0eca 0x5400680090ed9) (w 0xc1c087400d80d2 0x62405280648033 0x9e00080fb019e 0x11e21b858b0b01))) (q (q (w 0x742024c0150235 0x1b43d881050382 0x79c10b804709fa 0x6c41e180150092) (w 0x5400487710002 0x363b68713001a 0x1db400681071765 0x540128248801b)) (q (w 0x84c2ee40258002 0x541c94047969a 0xf62024c001001a 0x423783d70c2a) (w 0x2d240fa8046809b 0x124006846f002a 0x11e0008240801b 0x90a024c0010489)))) (q (q (q (w 0x412440578002 0x1d600080dc80cb 0x34a03bc0010185 0x406f40858002) (w 0x2360008232810f 0x8c2048c00104a5 0x414140938002 0x26e00084128133)) (q (w 0x114204ec001109d 0x4255409f8002 0x28e00084f48143 0x292057c0010b2d) (w 0x40f740a58002 0x2fe0008624817b 0x18d2060c0010c4d 0x431c40c38002))) (q (q (w 0x32e000863a818b 0x1982068c0010cb5 0x411740d38002 0x36e000866681ab) (w 0x18ca03ec00100f9 0x430040dd8002 0x38e000843e81bf 0x1232072c00103e1)) (q (w 0x413e40ed8002 0x3c6000866881df 0x1672079c0010ae1 0x40d440f98002) (w 0x42600083d4820b 0x19b2086c0010b35 0x42e8410f8002 0x4ae00084528247))))) (q (q (q (q (w 0x1452096c0010c55 0x4063412f8002 0x4e6000862c818f 0x155a09ec0010c29) (w 0x4067413f8002 0x35e00080d6819f 0x822011c0010045 0x402e41418002)) (q (w 0x40e000810280bb 0x19d20a3c0010361 0x41d541538002 0xf6000803c82ab) (w 0x52a0aec001035d 0x40d6414b8002 0x586000837c82bf 0x8a20b1c0010391))) (q (q (w 0x40d241658002 0x446000811082cf 0x5ea03fc00100fd 0x406c41698002) (w 0x1e6000807881b3 0x71a0b7c0010659 0x402041718002 0x4de00081368083)) (q (w 0x112000c00100b1 0x51c0b084fd1566 0x34c059822a808b 0x13ec2c2855b00fa) (w 0x17c2d7802480b3 0x960a382bd09e2 0x3a02fc01502e1 0xf4c0de80fd02de)))) (q (q (q (w 0x10b42a584c105b2 0x1f6429087590b86 0x47c1f0407d90ea 0x164422183f50732) (w 0x34e1bb85268167 0x112025c04b0f11 0xb43cc403b8076 0x65c04a8110805b)) (q (w 0x5f44874045819e 0x1c840048724812b 0x1db4004803a823f 0x5400687670716) (w 0x96012805e8077 0xa3c34d80430e81 0x1b24012876b00fa 0x4401d81210afa))) (q (q (w 0xe2c0b0876d0012 0x1c4c1e18015028e 0xfb2012c00d0ece 0xb22012c0250716) (w 0x1f6429083610276 0x7d40a380588077 0x5401283190eda 0x15344ba400d801a)) (q (w 0x5640b87c9124a 0x962de869b06e1 0x3ec5738a8b13dd 0x341cf80d70146) (w 0x57432581128087 0x37c05280cf0312 0x10c390405981f6 0xd9c0a280ca80bf)))))) (q (q (q (q (q (w 0x514275407d822e 0x3f407b80c1001e 0x35c1cf841500fa 0x1d8203ec0a3018a) (w 0x3f407b800f0186 0x35c021807d061a 0x3c06186c7166a 0xf5c18680fd01ee)) (q (w 0x3141f5804300fa 0x1db45d9800d01ae 0x10e3b387650ec6 0x2640d0814f131d) (w 0xfac18980df0206 0x171423a876f0a96 0x5dc34d843d004a 0x1b2c3df87690b7a))) (q (q (w 0x1b4c34986c90fb2 0x1bfa012c00d0afa 0x48c189818f0266 0x9e00686c5004e) (w 0x16418985310e55 0x1d8450183810ede 0x1b2c3a080270c62 0x1d9c3628ad1004a)) (q (w 0x10c1d48bb30ed2 0x186c0824025801a 0xe942f885ed0942 0x2e4056804f0f7e) (w 0x132c1d086eb0d1a 0xacc0c083fb0706 0x96012876c804f 0x1d92021c085001d)))) (q (q (q (w 0x5740324025804a 0x13a051c00f009f 0x28a027c00f010e 0x3c402740878282) (w 0xae428285f0809f 0x286c27c84c68147 0x2b60068768814b 0x2464fa86370121)) (q (w 0x1d92060c3810115 0x942de85dd10aa 0x37e0db87648187 0x2a8c29d85b1009d) (w 0x3043b5404f90aa 0x39404b84ed01be 0x1d94027842d00a6 0x13e06180ad004a))) (q (q (w 0xf62b980cf0079 0x29c0d085cb0dd9 0x16240aa80470f9e 0x14e27385b9131e) (w 0x148426c84970175 0x32428080528177 0x4542cf83eb0176 0xc9c326834f16f6)) (q (w 0x10c421d85050a0e 0xe04159808b0f82 0x1d843b184d90a42 0x2b424b8713030a) (w 0x21c01e802b0262 0x1d94286809901c6 0x1dac02780250186 0x241a01ec025012e))))) (q (q (q (q (w 0x37c012405381f6 0x5ac066804c8177 0x22c2828090809b 0x1343b182b30f82) (w 0x125c2bd808902c6 0x1361c0852109b2 0xdd405c85050929 0xfec10887c111ce)) (q (w 0x1c5c38682b30ac2 0x2ec1c0804d09da 0x2b424b84d90a42 0xf40128765009e) (w 0x1534029802e809b 0x15841fd81630e12 0x1e1c04484e7004e 0x13438f877b0e6e))) (q (q (w 0x13c056850d012e 0x9e01e80250eca 0x1d8c15980b10e55 0x1d9405681b70702) (w 0xf4012804f004e 0x16c404d40258ece 0x13fc2c3855d0196 0xc43b6402786ba)) (q (w 0xf62b589ee805f 0x94017c3c3005d 0xcdc2888852809b 0x80c4de82fd04aa) (w 0xb3c3e487d90d26 0x1b2436985c112be 0x10dc56884e50d96 0x2b43b685030b16)))) (q (q (q (w 0x9a026c04d004a 0x1ac4f3402781ae 0x1c4c0138760809f 0x9e3b780970292) (w 0x22a029c4d901d5 0x1d8427f86ff009e 0x148426c8071011e 0x10dc056805305b2)) (q (w 0x13401381850216 0x1c44094027804a 0x13e2bd80970ed6 0x16f4013859f0bba) (w 0x74a013c04d004a 0x46c0124053844a 0x13c0124027804e 0x9c2cf85dd009a))) (q (q (w 0x45a012c7670b7a 0x344103402781ea 0x1c82026c19101f6 0x13e0228bb3008a) (w 0x1c606b89890189 0x9e0c880d7004d 0x1463a280510e99 0x22e1d681350761)) (q (w 0x140c2cc80c91339 0xf4c0ab847e811f 0x594007882d01fa 0x1afc0f1409182a6) (w 0x18fc320803b0f7e 0x2bc15581f90c7a 0x1bfc111809104c2 0x48c01c819b0ed6)))))))) (q (q (q (q (q (q (q (w 0x1d0414a86c50ed2 0xe60068025009a 0x15341f382f510a5 0x9c4132808b01a6) (w 0x1b2c3df88170552 0x1b4435f86c90fb2 0x2d0c267403b8afa 0x1bfc0cd808300ba)) (q (w 0x196401f803b121e 0x1b2c36986450166 0x1d84318857d0daa 0x1b1414a816d0072) (w 0x1da439587410ec6 0x943b7812d009a 0x94027876d001a 0x1bfc21680408073))) (q (q (w 0x1f643b580950f6a 0x1b9c36d8a2d0c8a 0x266c3a089bd052a 0x9402687690e56) (w 0x13c01c800d0b3e 0xe63b28069004a 0x1c244a4819b050d 0x101c1598095094e)) (q (w 0x1e1c39b86450d42 0x26f451686e70dc2 0xb6c2818025011e 0x1140b18071015a) (w 0x1dbc2c18097009a 0x15cc2c284d707ba 0xaa4516403b804a 0xec389403f9096)))) (q (q (q (w 0x1d9401c850d0ec2 0x1dbc1ee83ec8073 0xee01c8765004a 0xfc15082a7062d) (w 0x343b4876b007f 0xe401d83ed012e 0xe41e180308073 0x1d044cd825a8063)) (q (w 0xc643b48027003e 0x167c01c83c308de 0x345d980250062 0xee130825a8063) (w 0x9401884470ed9 0x1dbc01f80ac8083 0x96c3a6403f8082 0x1c7c00f8027133a))) (q (q (w 0x943b78039012e 0xc6018876c804f 0x2b4018803f004d 0x26f2013c3ed0082) (w 0x135c1308355125a 0xab42c280570342 0xf042ae856b021e 0x9420e8075006a)) (q (w 0x13cc05a8a2c806b 0x266c3b58281062e 0x1dbc0138097006a 0x9e05680390082) (w 0x14201ac11b0071 0x3c3f081530076 0x29743b0806301ce 0x65c0b38111024e))))) (q (q (q (q (w 0xd401c8025019e 0x9c3b48713012e 0xda01dc00d0062 0xa0414982910442) (w 0x266c2798a2d062e 0x25c01d80ad0ed6 0x9c01a859f0062 0xd240638124806f)) (q (w 0xc8c1a28a1100b6 0x15742088aff0636 0x1d8427f835d0ab2 0x1d0419f82d9031a) (w 0x38424b84f30546 0x943b187690ed6 0xd404b80370072 0x9600680270062))) (q (q (w 0x943b184290e55 0x960138039006e 0x42013c06d0bf5 0x4dc06d4031804a) (w 0x15dc2ca836b0ada 0x1ea4390839f0002 0x12fc24e80310eca 0x1dbc017800d004a)) (q (w 0xc402f8764806b 0x3b40b2803c806f 0xbc01b4039801a 0x14008402f806a) (w 0x46012802f0096 0x83c2e9806106d5 0x67c11281cb017e 0x5940ae80af0132)))) (q (q (q (w 0x1ea42ca8577110a 0x203201ac02500da 0x6cc05781bf0102 0xe3418e835b15e6) (w 0x2140cf882d001e 0x6408c80cf00ee 0x48c00e806d006a 0x66012800d0f52)) (q (w 0x264071814b010d 0xe6a00ec0250f52 0x2e4171868d0146 0x844473837508f6) (w 0xacc26c83fb0ac2 0x33c00e40358702 0xd40cc802c803b 0x1df400e873902da))) (q (q (w 0x2b425f874f0032 0x66012800d0f52 0x1b408c80ff0085 0x60401a877d048e) (w 0x3ec02c87670e72 0x15dc00c804d08ca 0x19c00280110f52 0x1dbc017804b023e)) (q (w 0x461f68025015a 0x10aa00cc0310ed9 0x403e80c507ca 0x231424386fe8003) (w 0x760068027032a 0xc4fc85a5002d 0x286c1c0850307d2 0x1a4c35f801d0ec2)))))) (q (q (q (q (q (w 0x1b443df87c910ea 0x15f436586c90da6 0x4424b801f0ece 0x2b426d80130096) (w 0xe0128bb30032 0x27400ec40101a9 0x26a013c4db0026 0x174c2e7855d090a)) (q (w 0x2542a2828f0a3e 0x18fc35d86ff0446 0xcbc13d819b08b6 0x1b409588c5023a) (w 0x94006812f0ee2 0xbe13d86ca805b 0x1d9c016876109d2 0x1cac4cd80bd004e))) (q (q (w 0x2ecc3b8809d0006 0x4c02580110b3e 0x9400c80ad09b6 0x943b840038eda) (w 0x1d040ba86fe8023 0x6240ca86c50ece 0x274036811d02ce 0x3438980090752)) (q (w 0x27400e87688027 0xbba00cc00d0752 0x4ac097832f15fe 0x4c39580190ece) (w 0x1dac38984f700da 0xc400d876f0006 0x28f2009c0110012 0x1bfa00cc43902ee)))) (q (q (q (w 0x1d0403f80210d02 0x1b443b386bf0032 0x1d8439584e9003e 0xc3b4876b0e26) (w 0x24018801b0ede 0xe00680130022 0x1d84274809d005d 0x9d43b487130d8e)) (q (w 0x6c3b780130006 0x4400483a90062 0xe3b683ed001a 0x264dc850f0d19) (w 0x462009c27504fd 0x35c08c4019813a 0x25c00087648037 0x2b742b7835d10f6))) (q (q (w 0x174c18a85388003 0x7605e814d0046 0x1d8434388b50ced 0x3bc1ca810f0342) (w 0xf0c06b80e7130a 0x56c00e401f801a 0x35c0c487e102b2 0x135c00f80ac803b)) (q (w 0x2b7400e82610b0a 0x1dac04b856f10f6 0x2b7408e876f0002 0x25c06b835d0072) (w 0x600180110ade 0x4f40a180b70e05 0x343c280970f0e 0xa2c0e28226803b))))) (q (q (q (q (w 0x24c00e814d033e 0x5940ae811d0092 0x1dbc3b9800f0272 0x14341db80fd01f6) (w 0x21ec04b876515ba 0xc00880190002 0x6000801a803b 0xe041fc80151039)) (q (w 0x343bc87950e6a 0x1a4c3dc89ca802b 0x1b8437288751056 0xa242d582bb0db6) (w 0x267c2fb8777080e 0xac04484d701e6 0x125c1db8085001e 0x1dbc05380cf002a))) (q (q (w 0x15bc1ae876515ba 0x34001801110f6 0x1bc00987328037 0x22426b801b0a06) (w 0x5ac05380cf002a 0xd743b28add0ede 0xc008887b0ade 0x1e5c037877a8027)) (q (w 0x29c06780150026 0x1dbc103811902d6 0x25c3b28add076e 0x442b7835d10f6) (w 0x1d82009c0190006 0x1d9c00280ad0c1a 0xd7443d80190026 0x1600180110ade)))) (q (q (q (w 0x3740c0842d0431 0xf0c04c860f0baa 0x4a406c807a8027 0x1cbc07c80790312) (w 0x1dbc18080ab055a 0x2140b2815d0026 0xb7c0398745110e 0x1e0c3c28773092e)) (q (w 0x21ec04b801d0f0e 0xc008856f06ba 0x3400280e70002 0x2b403787668003) (w 0x21ec56e876f0ec2 0xc008856f06ba 0x21409f40138002 0x136417587e10e02))) (q (q (w 0x1de43bd85f70e86 0xfe42b7835d0676 0xe5c00180e7012e 0x8e42dd4015801a) (w 0x1abc13081f30b4e 0x5940ae80290f92 0x19dc33d80a7085a 0x17fc0d387e1055a)) (q (w 0x1d2c1ef82df0d0e 0x18340a883810f3e 0xe5c1fc833b002a 0x4c3b2876700ce) (w 0x25c00280e70002 0xc008856f10f6 0x58c2c24001801a 0xc008856f0002))))))) (q (q (q (w 0x279406c89f28003 0x16005849913de 0xefc005c0a90829 0x57c2b5809303c2) (w 0x15bc0aa806500ae 0x43400581688027 0x600087128017 0x78400781bf00a5)) (q (w 0x24c046815f02ba 0x6fc0f581e0801f 0x19418f81d103aa 0x25c0848093001e) (w 0x442b7817e801f 0x15bc00240158006 0x25c1f28089073e 0x2b743b74005801a))) (q (q (w 0x179a00cc0030022 0x6841df88b5072a 0x284592800b07d6 0xadc074801304c2) (w 0xc041938741055a 0xb7c17080550872 0x1d40028765000e 0x125c26c872b014a)) (q (w 0x1da43b588c50156 0x41c04b846f030a 0xc008856f0002 0x5418380190b3e) (w 0x5801a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,24),(1,248),(2,1744993),(4,4612140935321771155488),(6,229),(7,5050894440223099846091349710119004),(8,254),(11,405366852517576753),(18,127),(25,4612140935321771122720),(26,31133566534275488576438301),(35,12617924772),(51,14362312789),(67,103364630298758),(75,2040039),(76,16980091037),(79,1153060609606779037),(113,16979828883),(128,74357129229057803783757959),(175,1417381),(219,16711868488),(307,224858516987950),(368,4612172460519565484064),(373,486445940870971409),(403,224306412503116),(421,1148557009912176828),(437,140202699579596),(523,139103053660317),(614,9408979025202096079020),(646,16711868617),(662,309517654397566402960363356180),(777,1531277205459083284),(842,77380661434359819607163038),(863,3481969),(1076,3514709),(1085,17114800353),(1122,15301845101),(1133,37783433354950489835978772)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2714651 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (w 0x14003c87b0ecd 0x163b180030022 0x1a54023856b0201 0x105c0ee815f06d6) (w 0x27c266834b010e 0x16542b9809901c6 0x2e00680030baa 0xc00281b700cd)) (q (w 0xd4005872a8027 0x443b4876b0ede 0xc04b80670026 0x340008185000a) (w 0x151429282668017 0x1b9400b83270b56 0x21a421a858f0d7e 0x184c29688db0ce2))) (q (q (w 0xb84035800f014e 0xbac3b286ff072e 0x2426c850d09fe 0x1da43b58761118a) (w 0xfe40008185012e 0x34001800b000a 0x2401987688013 0x1400081850016)) (q (w 0x1c3b84001801a 0x1280010006 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h27 h28 h32 h44 h56 h58 h59 h64 h91 h96 h108 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u84 := (R (R (R Z4018 u20 20) u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have good : Claims4 f s2714651 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1142 21),Z2345,Z3412⟩,⟨Z332,Z1544,Z2471,Z3735⟩,⟨Z556,(R Z1813 u97 97),Z2753,Z3906⟩,⟨(R u32 Z793 32),(R u56 Z2028 56),(R (R Z3100 u92 92) u122 122),Z4113⟩⟩,⟨⟨(R u65 Z67 65),(R u56 (R u32 Z1197 32) 56),Z2371,Z3505⟩,⟨(R u65 Z441 65),(R u32 (R u28 Z1607 28) 32),Z2548,Z3778⟩,⟨(R Z640 u5 5),(R Z1868 u108 108),(R u56 Z2811 56),Z3937⟩,⟨Z883,(R u121 Z2096 121),Z3166,Z4146⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1336 u92 92) u122 122),Z2395,Z3617⟩,⟨Z486,Z1749,(R Z2615 u59 59),Z3830⟩,⟨Z709,(R u101 Z1933 101),(R u56 Z2869 56),(R (R Z3965 u27 27) u91 91)⟩,⟨(R u84 Z969 84),(R (R Z2169 u108 108) u122 122),(R (R Z3232 u59 59) u64 64),(R u84 Z969 84)⟩⟩,⟨⟨Z180,Z1500,Z2424,Z3666⟩,⟨Z506,Z1774,(R u56 Z2653 56),Z3876⟩,⟨Z771,(R u101 Z1985 101),(R u121 Z2939 121),(R (R Z4053 u27 27) u91 91)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2299,(R (R Z3316 u96 96) u120 120),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1157 85),Z2353,Z3425⟩,⟨(R Z349 u69 69),(R Z1549 u96 96),(R Z2482 u108 108),Z3756⟩,⟨Z566,Z1819,(R u56 Z2767 56),Z3911⟩,⟨Z804,Z2042,Z3105,Z4121⟩⟩,⟨⟨Z87,(R (R Z1232 u96 96) u120 120),Z2375,Z3525⟩,⟨Z463,(R u32 (R u28 Z1617 28) 32),(R Z2563 u58 58),Z3784⟩,⟨Z648,(R u101 Z1889 101),(R u56 Z2815 56),Z3944⟩,⟨(R (R Z904 u17 17) u20 20),Z2117,(R Z3183 u58 58),Z4166⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1340 u92 92) u122 122),Z2401,Z3632⟩,⟨Z492,Z1753,Z2630,Z3858⟩,⟨Z719,(R u101 Z1938 101),(R (R u56 Z2885 56) u64 64),Z3972⟩,⟨(R u84 Z1031 84),(R (R Z2194 u44 44) u59 59),Z3258,(R u84 Z1031 84)⟩⟩,⟨⟨(R u84 Z184 84),Z1507,Z2429,Z3686⟩,⟨Z516,(R Z1787 u33 33),Z2661,Z3880⟩,⟨Z775,(R u101 Z1996 101),(R u121 Z2943 121),(R (R Z4057 u27 27) u91 91)⟩,⟨(R u85 Z1103 85),Z2325,Z3321,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1167 85),Z2359,Z3449⟩,⟨Z402,(R u32 Z1557 32),(R Z2486 u108 108),Z3761⟩,⟨Z602,(R Z1843 u44 44),Z2771,Z3923⟩,⟨Z810,(R Z2060 u120 120),(R u57 Z3117 57),Z4130⟩⟩,⟨⟨(R u1 Z99 1),(R u121 Z1268 121),Z2385,Z3566⟩,⟨Z472,Z1724,Z2583,Z3791⟩,⟨Z671,Z1905,Z2851,Z3951⟩,⟨(R u84 Z924 84),(R (R Z2141 u44 44) u58 58),Z3200,(R u84 Z924 84)⟩⟩,⟨⟨Z159,(R u32 (R u28 Z1413 28) 32),Z2411,Z3652⟩,⟨Z498,Z1758,Z2644,Z3862⟩,⟨Z747,(R u37 Z1960 37),(R u57 Z2926 57),Z3979⟩,⟨(R (R u84 Z1039 84) u92 92),(R Z2217 u108 108),Z3262,(R (R u84 Z1039 84) u92 92)⟩⟩,⟨⟨Z262,(R u32 Z1514 32),Z2439,Z3712⟩,⟨Z530,Z1798,(R u84 Z2677 84),Z3884⟩,⟨(R u32 Z783 32),Z2009,(R u121 Z3027 121),(R (R Z4064 u27 27) u91 91)⟩,⟨(R u85 Z1109 85),Z2333,Z3327,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1171 85),Z2366,Z3491⟩,⟨(R u1 Z414 1),Z1595,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3773⟩,⟨(R (R Z615 u92 92) u108 108),Z1851,Z2799,Z3930⟩,⟨Z818,(R u57 Z2070 57),(R u121 Z3138 121),Z4138⟩⟩,⟨⟨(R u65 Z116 65),(R u28 Z1300 28),Z2389,Z3596⟩,⟨Z477,Z1729,(R Z2591 u122 122),Z3826⟩,⟨Z698,(R u37 Z1910 37),(R (R Z2855 u117 117) u120 120),Z3958⟩,⟨(R Z934 u81 81),(R (R Z2164 u108 108) u122 122),(R Z3209 u122 122),(R Z934 u81 81)⟩⟩,⟨⟨Z176,(R u85 Z1475 85),Z2415,Z3658⟩,⟨Z502,Z1765,(R u56 Z2648 56),Z3868⟩,⟨Z756,(R u37 Z1971 37),(R u121 Z2935 121),Z4039⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2221 u108 108),Z3296,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z290,Z1532,(R (R Z2460 u44 44) u64 64),Z3719⟩,⟨Z543,Z1808,Z2687,Z3896⟩,⟨(R u32 Z789 32),(R u56 Z2019 56),(R u121 Z3039 121),Z4106⟩,⟨Z1129,Z2341,Z3335,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1144 21),Z2346,Z3415⟩,⟨Z333,Z1545,Z2476,Z3742⟩,⟨(R Z559 u91 91),(R Z1814 u97 97),(R u56 Z2764 56),Z3907⟩,⟨(R u32 Z794 32),Z2029,(R (R (R Z3101 u92 92) u108 108) u122 122),Z4115⟩⟩,⟨⟨(R u65 Z69 65),(R u56 (R u32 Z1202 32) 56),Z2372,Z3506⟩,⟨(R u65 Z443 65),(R u32 Z1608 32),Z2551,Z3780⟩,⟨(R Z643 u5 5),(R Z1869 u108 108),(R u56 Z2812 56),Z3938⟩,⟨Z901,(R u121 Z2100 121),(R (R Z3179 u58 58) u64 64),Z4147⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1337 u92 92) u122 122),Z2398,Z3618⟩,⟨Z488,Z1750,(R Z2616 u59 59),Z3833⟩,⟨Z711,(R u101 Z1934 101),(R (R u56 Z2880 56) u64 64),Z3969⟩,⟨(R u84 Z972 84),Z2170,(R (R Z3233 u59 59) u64 64),(R u84 Z972 84)⟩⟩,⟨⟨(R u84 Z181 84),(R u32 Z1501 32),Z2425,Z3668⟩,⟨Z507,Z1775,Z2655,Z3877⟩,⟨Z772,(R u101 Z1986 101),(R u121 Z2940 121),(R (R Z4054 u27 27) u91 91)⟩,⟨(R u21 Z1077 21),(R u101 Z2304 101),Z3317,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1158 85),Z2354,Z3428⟩,⟨Z359,(R Z1550 u96 96),(R Z2483 u108 108),Z3758⟩,⟨Z567,(R Z1839 u44 44),(R u56 Z2768 56),Z3917⟩,⟨Z805,Z2048,(R u57 Z3106 57),Z4123⟩⟩,⟨⟨Z88,(R u57 Z1242 57),Z2379,Z3555⟩,⟨Z465,(R (R u32 Z1630 32) u64 64),(R Z2565 u58 58),Z3786⟩,⟨Z657,(R u101 Z1891 101),(R Z2832 u53 53),(R (R Z3945 u27 27) u91 91)⟩,⟨(R (R Z906 u17 17) u20 20),Z2135,(R (R Z3184 u58 58) u64 64),Z4167⟩⟩,⟨⟨Z139,(R u32 (R u28 Z1406 28) 32),Z2404,Z3635⟩,⟨Z495,Z1754,Z2641,Z3859⟩,⟨Z720,(R u101 Z1939 101),(R u57 Z2923 57),Z3973⟩,⟨(R (R u84 Z1036 84) u92 92),(R (R Z2195 u44 44) u59 59),Z3259,(R (R u84 Z1036 84) u92 92)⟩⟩,⟨⟨(R u84 Z186 84),(R u32 Z1511 32),Z2432,Z3707⟩,⟨Z519,(R Z1788 u33 33),(R u56 Z2664 56),Z3881⟩,⟨Z777,(R u101 Z1997 101),(R u121 Z2944 121),(R (R Z4058 u27 27) u91 91)⟩,⟨(R u85 Z1104 85),Z2329,Z3322,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1168 85),Z2361,Z3458⟩,⟨Z403,(R u32 Z1562 32),(R Z2487 u108 108),Z3762⟩,⟨(R Z612 u92 92),(R Z1844 u44 44),(R Z2778 u53 53),(R (R Z3924 u27 27) u91 91)⟩,⟨Z812,(R Z2061 u120 120),(R u57 Z3118 57),Z4132⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1271 121),Z2386,Z3569⟩,⟨Z474,Z1726,Z2586,Z3816⟩,⟨Z678,(R u37 Z1906 37),Z2852,Z3952⟩,⟨(R u84 Z925 84),(R Z2142 u58 58),(R Z3205 u122 122),(R u84 Z925 84)⟩⟩,⟨⟨Z172,(R u28 (R (R Z1418 u20 20) u27 27) 28),Z2412,Z3653⟩,⟨Z499,(R Z1760 u97 97),Z2645,Z3863⟩,⟨Z748,(R u37 Z1961 37),(R u57 Z2927 57),Z3980⟩,⟨(R (R u84 Z1040 84) u92 92),(R Z2218 u108 108),Z3263,(R (R u84 Z1040 84) u92 92)⟩⟩,⟨⟨Z284,(R u32 Z1515 32),(R (R Z2456 u44 44) u64 64),Z3713⟩,⟨(R Z533 u27 27),Z1799,Z2681,Z3885⟩,⟨(R u32 Z785 32),Z2011,(R u121 Z3028 121),Z4103⟩,⟨(R u85 Z1110 85),Z2335,Z3328,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1180,Z2367,Z3495⟩,⟨(R u65 Z434 65),Z1599,(R u121 Z2516 121),Z3774⟩,⟨(R (R Z616 u92 92) u108 108),(R Z1865 u108 108),(R (R Z2802 u117 117) u120 120),Z3931⟩,⟨Z821,(R u57 Z2074 57),(R u121 Z3143 121),Z4139⟩⟩,⟨⟨(R u65 Z117 65),(R u28 Z1302 28),Z2390,Z3613⟩,⟨Z478,Z1732,(R Z2592 u122 122),Z3827⟩,⟨Z700,(R u37 Z1911 37),(R (R Z2856 u117 117) u120 120),Z3959⟩,⟨Z936,(R (R Z2166 u108 108) u122 122),(R Z3210 u122 122),Z936⟩⟩,⟨⟨(R u84 Z177 84),(R u85 Z1481 85),Z2416,Z3661⟩,⟨Z503,Z1770,Z2649,Z3873⟩,⟨Z757,(R u37 Z1972 37),(R u121 Z2936 121),Z4040⟩,⟨(R u85 Z1060 85),Z2222,Z3302,(R u85 Z1060 85)⟩⟩,⟨⟨Z291,Z1533,(R (R Z2461 u44 44) u64 64),Z3721⟩,⟨Z545,Z1809,(R u84 Z2688 84),Z3897⟩,⟨Z790,Z2022,Z3052,Z4107⟩,⟨(R u21 Z1130 21),Z2342,Z3337,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1145 21),Z2347,Z3420⟩,⟨Z334,Z1546,Z2477,Z3746⟩,⟨(R Z564 u91 91),(R Z1817 u97 97),(R u56 Z2765 56),Z3909⟩,⟨(R u32 Z796 32),(R u56 Z2030 56),(R (R (R Z3102 u92 92) u108 108) u122 122),Z4116⟩⟩,⟨⟨(R u65 Z70 65),(R u84 Z1214 84),Z2373,Z3521⟩,⟨Z455,(R u32 Z1609 32),Z2560,Z3782⟩,⟨Z645,(R Z1870 u108 108),(R u56 Z2813 56),Z3939⟩,⟨Z902,(R u121 Z2102 121),(R (R Z3180 u58 58) u64 64),Z4152⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1338 u92 92) u122 122),Z2399,Z3619⟩,⟨Z489,Z1751,(R Z2618 u59 59),Z3835⟩,⟨Z713,(R u101 Z1936 101),(R (R u56 Z2881 56) u64 64),Z3970⟩,⟨(R (R Z988 u81 81) u91 91),(R (R Z2191 u44 44) u59 59),(R (R Z3234 u59 59) u64 64),(R (R Z988 u81 81) u91 91)⟩⟩,⟨⟨Z182,(R u32 Z1503 32),Z2427,Z3670⟩,⟨Z510,Z1782,(R u56 Z2658 56),Z3878⟩,⟨Z773,(R u101 Z1987 101),(R u121 Z2941 121),(R (R Z4055 u27 27) u91 91)⟩,⟨(R u21 Z1080 21),(R u101 Z2316 101),Z3318,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1159 85),Z2356,Z3430⟩,⟨Z399,(R Z1552 u96 96),(R Z2484 u108 108),Z3759⟩,⟨Z576,Z1841,(R u56 Z2769 56),Z3918⟩,⟨Z807,Z2050,(R u57 Z3111 57),Z4124⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1245 57),Z2382,Z3560⟩,⟨Z466,Z1712,(R Z2567 u58 58),Z3787⟩,⟨Z660,(R u101 Z1895 101),Z2849,Z3949⟩,⟨(R u84 Z920 84),(R (R Z2138 u44 44) u58 58),Z3198,(R u84 Z920 84)⟩⟩,⟨⟨Z141,(R u32 (R u28 Z1407 28) 32),Z2406,Z3645⟩,⟨Z496,Z1755,Z2642,Z3860⟩,⟨Z723,(R u101 Z1941 101),(R u57 Z2924 57),Z3974⟩,⟨(R (R u84 Z1037 84) u92 92),Z2214,Z3260,(R (R u84 Z1037 84) u92 92)⟩⟩,⟨⟨(R u84 Z187 84),(R u32 Z1512 32),Z2434,Z3708⟩,⟨Z521,Z1796,Z2675,Z3882⟩,⟨(R u32 Z780 32),(R u101 Z1998 101),(R (R u121 Z2945 121) u122 122),(R (R Z4062 u27 27) u91 91)⟩,⟨(R u85 Z1106 85),Z2330,Z3325,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1169 85),Z2362,Z3460⟩,⟨Z406,(R u32 Z1563 32),Z2488,Z3763⟩,⟨(R Z613 u108 108),Z1845,Z2796,Z3928⟩,⟨Z814,Z2064,(R u121 Z3132 121),Z4133⟩⟩,⟨⟨(R u1 Z103 1),Z1288,Z2387,Z3570⟩,⟨Z475,Z1727,(R Z2588 u122 122),Z3823⟩,⟨Z690,(R u37 Z1907 37),(R (R Z2853 u117 117) u120 120),Z3953⟩,⟨Z926,(R (R Z2143 u44 44) u58 58),(R Z3206 u122 122),Z926⟩⟩,⟨⟨(R u84 Z173 84),(R u21 Z1449 21),Z2413,Z3654⟩,⟨Z500,(R Z1761 u97 97),Z2646,Z3864⟩,⟨Z749,(R u37 Z1969 37),(R u57 Z2928 57),(R (R Z4034 u27 27) u91 91)⟩,⟨(R (R u84 Z1041 84) u92 92),(R Z2219 u108 108),Z3291,(R (R u84 Z1041 84) u92 92)⟩⟩,⟨⟨Z287,(R u32 Z1516 32),(R (R Z2458 u44 44) u64 64),Z3716⟩,⟨Z539,Z1800,(R u84 Z2682 84),Z3886⟩,⟨Z786,Z2016,(R u121 Z3036 121),Z4104⟩,⟨(R u85 Z1111 85),Z2336,Z3331,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1182,Z2368,Z3500⟩,⟨(R u65 Z437 65),(R (R Z1600 u91 91) u96 96),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3775⟩,⟨(R (R Z617 u92 92) u108 108),(R Z1866 u108 108),(R (R Z2803 u117 117) u120 120),Z3932⟩,⟨(R Z824 u96 96),(R u57 Z2080 57),(R u121 Z3144 121),Z4140⟩⟩,⟨⟨(R u65 Z118 65),(R Z1313 u58 58),Z2392,Z3614⟩,⟨Z479,(R Z1735 u33 33),(R Z2593 u122 122),Z3828⟩,⟨Z703,(R u37 Z1913 37),(R u56 Z2862 56),Z3960⟩,⟨(R (R (R Z957 u17 17) u20 20) u27 27),(R (R Z2167 u108 108) u122 122),Z3211,(R (R (R Z957 u17 17) u20 20) u27 27)⟩⟩,⟨⟨Z178,(R u85 Z1487 85),Z2418,Z3663⟩,⟨Z504,Z1771,Z2650,Z3874⟩,⟨Z761,(R u37 Z1974 37),(R u121 Z2937 121),Z4041⟩,⟨(R u85 Z1062 85),(R u37 Z2278 37),(R (R Z3314 u96 96) u120 120),(R u85 Z1062 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1536,Z2464,Z3722⟩,⟨Z547,Z1810,(R u84 Z2689 84),Z3901⟩,⟨(R u32 Z791 32),(R u56 Z2023 56),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4111⟩,⟨(R u21 Z1131 21),Z2343,Z3339,(R u21 Z1131 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1156 85),Z2348,Z3424⟩,⟨Z346,(R Z1547 u96 96),Z2481,Z3752⟩,⟨Z565,Z1818,(R u56 Z2766 56),Z3910⟩,⟨(R u32 Z797 32),(R u56 Z2031 56),(R (R (R Z3104 u92 92) u108 108) u122 122),Z4117⟩⟩,⟨⟨(R u65 Z71 65),(R u84 Z1220 84),Z2374,Z3524⟩,⟨Z459,(R u32 (R u28 Z1611 28) 32),(R Z2562 u58 58),Z3783⟩,⟨Z647,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u56 Z2814 56),Z3940⟩,⟨Z903,(R u121 Z2106 121),(R (R Z3181 u58 58) u64 64),Z4153⟩⟩,⟨⟨(R u65 Z129 65),(R Z1339 u122 122),Z2400,Z3620⟩,⟨Z491,Z1752,(R Z2619 u59 59),Z3854⟩,⟨Z718,(R u101 Z1937 101),(R (R u56 Z2884 56) u64 64),Z3971⟩,⟨(R u84 Z1019 84),(R (R Z2193 u44 44) u59 59),(R (R Z3236 u59 59) u64 64),(R u84 Z1019 84)⟩⟩,⟨⟨(R u84 Z183 84),(R u32 Z1504 32),Z2428,Z3680⟩,⟨Z512,Z1785,(R u56 Z2659 56),Z3879⟩,⟨Z774,(R u101 Z1995 101),(R u121 Z2942 121),(R (R Z4056 u27 27) u91 91)⟩,⟨(R u21 Z1083 21),(R u101 Z2317 101),Z3319,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1166 85),Z2358,Z3446⟩,⟨Z400,Z1553,Z2485,Z3760⟩,⟨Z592,(R Z1842 u44 44),Z2770,Z3919⟩,⟨Z808,Z2055,(R u57 Z3112 57),Z4126⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1256 u17 17) u27 27),Z2383,Z3564⟩,⟨Z469,Z1723,Z2579,Z3789⟩,⟨(R Z665 u69 69),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2850,Z3950⟩,⟨(R u84 Z923 84),(R (R Z2140 u44 44) u58 58),Z3199,(R u84 Z923 84)⟩⟩,⟨⟨Z148,(R u28 Z1410 28),Z2409,Z3651⟩,⟨Z497,Z1756,Z2643,Z3861⟩,⟨Z724,(R u37 Z1959 37),(R u57 Z2925 57),Z3978⟩,⟨(R u84 Z1038 84),Z2215,Z3261,(R u84 Z1038 84)⟩⟩,⟨⟨Z258,(R u32 Z1513 32),Z2435,Z3710⟩,⟨Z525,Z1797,Z2676,Z3883⟩,⟨Z781,(R u101 Z2000 101),(R u121 Z3026 121),(R (R Z4063 u27 27) u91 91)⟩,⟨(R u85 Z1107 85),Z2332,Z3326,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1170 85),Z2365,Z3467⟩,⟨(R u1 Z408 1),Z1569,(R u57 Z2490 57),Z3764⟩,⟨(R (R Z614 u92 92) u108 108),Z1850,Z2797,Z3929⟩,⟨Z816,(R u57 Z2067 57),(R u121 Z3137 121),Z4134⟩⟩,⟨⟨(R u1 Z104 1),Z1296,Z2388,Z3583⟩,⟨Z476,Z1728,(R Z2589 u122 122),Z3824⟩,⟨Z697,(R u37 Z1908 37),(R (R Z2854 u117 117) u120 120),Z3954⟩,⟨Z929,Z2161,(R Z3207 u122 122),Z929⟩⟩,⟨⟨(R u84 Z175 84),Z1470,Z2414,Z3656⟩,⟨Z501,(R Z1763 u97 97),Z2647,Z3866⟩,⟨Z751,(R u37 Z1970 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4038⟩,⟨(R u21 Z1050 21),(R Z2220 u108 108),Z3293,(R u21 Z1050 21)⟩⟩,⟨⟨Z288,Z1519,(R Z2459 u64 64),Z3718⟩,⟨Z542,Z1801,(R u84 Z2683 84),Z3895⟩,⟨(R u32 Z787 32),(R u56 Z2017 56),(R u121 Z3037 121),Z4105⟩,⟨(R u85 Z1112 85),Z2340,Z3333,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u56 (R u32 Z1191 32) 56),Z2369,Z3501⟩,⟨(R u65 Z440 65),(R (R Z1601 u91 91) u96 96),Z2541,Z3776⟩,⟨Z622,Z1867,Z2806,Z3933⟩,⟨(R Z827 u96 96),(R u121 Z2093 121),Z3158,Z4141⟩⟩,⟨⟨(R u65 Z125 65),Z1331,Z2394,Z3615⟩,⟨Z480,(R Z1737 u33 33),Z2594,Z3829⟩,⟨Z705,(R u101 Z1932 101),(R u56 Z2863 56),Z3964⟩,⟨(R u84 Z968 84),(R Z2168 u122 122),Z3225,(R u84 Z968 84)⟩⟩,⟨⟨(R u84 Z179 84),Z1496,Z2420,Z3665⟩,⟨Z505,Z1773,(R u56 Z2652 56),Z3875⟩,⟨Z762,Z1983,(R u121 Z2938 121),Z4049⟩,⟨(R u85 Z1066 85),(R u37 Z2284 37),(R (R Z3315 u96 96) u120 120),(R u85 Z1066 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1543,Z2465,Z3724⟩,⟨Z551,Z1811,(R u84 Z2693 84),(R (R Z3902 u27 27) u91 91)⟩,⟨Z792,(R u56 Z2025 56),(R (R Z3099 u108 108) u122 122),Z4112⟩,⟨(R u21 Z1133 21),Z2344,Z3341,(R u21 Z1133 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
