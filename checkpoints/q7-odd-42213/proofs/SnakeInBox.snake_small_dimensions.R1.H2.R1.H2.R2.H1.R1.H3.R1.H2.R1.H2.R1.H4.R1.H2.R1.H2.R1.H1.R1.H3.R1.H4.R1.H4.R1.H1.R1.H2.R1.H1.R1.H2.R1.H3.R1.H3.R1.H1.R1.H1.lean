import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138551887888456) (lf 57349) (lf 57349)) (lf 483375) (lf 14027448463) (lf 69826438291535)) (node (lf 13490266249) (lf 12550840499) (lf 51682885550102) (lf 16577781943)) (node (lf 7822230220957683957892) (lf 139100905906333) (lf 69825498701915) (lf 3326211)) (node (lf 6375858199) (lf 1035941177416278150) (lf 61029942616135) (lf 3178861))) (node (node (node (lf 9463472261) (lf 138553766936676) (lf 9463472261) (lf 9463472261)) (lf 11879686285) (lf 53331750363153) (lf 60480119504944)) (node (lf 44533509398543) (lf 12685058213) (lf 8255135771) (lf 68727732019293)) (node (lf 963870385950048390) (lf 105015844192430) (lf 140202833862875) (lf 3227941)) (node (lf 55528357437477) (lf 936859236700815496) (lf 7047274597) (lf 126453501706256))) (node (node (lf 2617434119) (lf 4228243471) (lf 6107603027) (lf 2007251)) (node (lf 3025491222364862709779) (lf 1531963) (lf 53332555767885) (lf 9445872513900345000124)) (node (lf 119859250954395) (lf 125908377215173) (lf 53332488618016) (lf 3244349)) (node (lf 1368103) (lf 7315529805) (lf 860233) (lf 109962437656616))) (node (node (lf 40134925950981) (lf 26941055115281) (lf 522464291522641940) (lf 8389566565)) (node (lf 10182836931262867980292) (lf 33539064504349) (lf 139103053766869) (lf 9445881521099734106302)) (node (lf 121506572181645) (lf 56630687948871) (lf 55531981545509) (lf 3195211)) (node (lf 127005338427527) (lf 15906480269) (lf 8389500973) (lf 126456051843126)))) (node (node (node (node (lf 1106053) (lf 126458065109076) (lf 1106053) (lf 1106053)) (lf 1532079) (lf 16040845519) (lf 140203773452463)) (node (lf 95118293082253) (lf 12550824083) (lf 1108007568553951430) (lf 8389615707)) (node (lf 47832446984211) (lf 1135011022027194524) (lf 6510338135) (lf 3326217)) (node (lf 1318945) (lf 40136939708425) (lf 495453140528414790) (lf 3244399))) (node (node (node (lf 10000375941) (lf 139654889193596) (lf 10000375941) (lf 10000375941)) (lf 15906218149) (lf 123709085573321) (lf 958547)) (node (lf 2951695233922430500872) (lf 34638307581975) (lf 14832853147) (lf 563017031416119356)) (node (lf 10805747849) (lf 46734412161093) (lf 140202699612375) (lf 3227943)) (node (lf 29140078338053) (lf 1044949476249731208) (lf 860263) (lf 100066027552796))) (node (node (lf 10134560903) (lf 11879702671) (lf 14430150867) (lf 2023635)) (node (lf 10403111059) (lf 8254890043) (lf 53332555702301) (lf 2089087)) (node (lf 33537051025429) (lf 117111747289221) (lf 1153045214564942032) (lf 3277119)) (node (lf 30239321546759) (lf 5167947789) (lf 128108608659657) (lf 138549740404776))) (node (node (lf 9731907719) (lf 97318390276241) (lf 1098999269653364932) (lf 7852564533)) (node (lf 99516339626131) (lf 68723570810925) (lf 139103322218709) (lf 9408965512754617893054)) (node (lf 8117414157133615939724) (lf 12027736550504854511622) (lf 4280113054993776934948) (lf 3342667)) (node (lf 1384489) (lf 6376005711) (lf 13429788191944442740780) (lf 1736788)))) (node (node (node (node (lf 1089541) (lf 126458199326806) (lf 1089541) (lf 1089541)) (lf 4094042157) (lf 1712209) (lf 139654017433774)) (node (lf 918828892453707908) (lf 33538661834773) (lf 1108007568553853078) (lf 8255135803)) (node (lf 47832446984199) (lf 8523341883) (lf 69825364451415) (lf 3178773)) (node (lf 1297089471455658000) (lf 468414498119122952) (lf 131407277777095) (lf 3252619))) (node (node (lf 13221666949) (lf 1433647) (lf 114912724066449) (lf 1007667)) (node (lf 7674638247921714299016) (lf 34088551759894) (lf 9224371956933029675162) (lf 563013732344234044)) (node (lf 87970997764232) (lf 55531042086981) (lf 1843297) (lf 3195179)) (node (lf 10773348927599370608644) (lf 181425459019852) (lf 7047274537) (lf 117658213859356))) (node (node (lf 11208351879) (lf 16040452263) (lf 14430134419) (lf 1859795)) (node (lf 1220629) (lf 4501284810151336230938) (lf 68725718556701) (lf 69827176546366)) (node (lf 51131384602653) (lf 1026932878649892996) (lf 1153045214430625952) (lf 3227973)) (node (lf 56628540137479) (lf 14832771277) (lf 128108541542568) (lf 125356405981236))) (node (node (lf 9731907717) (lf 1466419) (lf 9003002017000365523092) (lf 16980549813)) (node (lf 12147990677) (lf 11658900734477227950124) (lf 139103322218653) (lf 17249042656)) (node (lf 4228128795) (lf 127008023060679) (lf 130307497435301) (lf 3178845)) (node (lf 468400752277372964) (lf 5302181903) (lf 130307430383788) (lf 1884262)))) (node (node (node (node (lf 2483200005) (lf 126458870415456) (lf 2483200005) (lf 2483200005)) (lf 7315365933) (lf 53331750395977) (lf 7315529777)) (node (lf 96216999387271) (lf 522450545680990244) (lf 8255152219) (lf 16980598971)) (node (lf 14429642887) (lf 8523341871) (lf 6376054863) (lf 3244321)) (node (lf 15100813457) (lf 110514274869385) (lf 9076843046387410583718) (lf 3309947))) (node (node (lf 1543577607) (lf 7449485359) (lf 941365585509941392) (lf 549502932790951986)) (node (lf 1543675923) (lf 1499317) (lf 53332555816989) (lf 141304224653501)) (node (lf 6107144219) (lf 11953940565911115702276) (lf 53332622934096) (lf 3326251)) (node (lf 125905692565637) (lf 14631420108) (lf 7047258153) (lf 139648446742556))) (node (node (lf 13356032135) (lf 8781505959783715618958) (lf 51132995624981) (lf 1024117)) (node (lf 29139004465157) (lf 12550824091) (lf 105181121517887267174711324) (lf 141304358887647)) (node (lf 88521223397525) (lf 43435608825863) (lf 15504023779) (lf 3211591)) (node (lf 127005338443943) (lf 15906480325) (lf 8389501029) (lf 116560447045686))) (node (node (lf 13490004101) (lf 3959873587) (lf 47834326425623) (lf 17114783975)) (node (lf 14295670933) (lf 139100906021021) (lf 139103053652125) (lf 3227907)) (node (lf 6375612439) (lf 118211393151111) (lf 9003056068993060733092) (lf 3162467)) (node (lf 15637815465) (lf 4058707078566841466894) (lf 7449927759) (lf 117661166649416))))) (node (node (node (node (node (lf 155653) (lf 139651399532616) (lf 155653) (lf 155653)) (lf 163831125229612) (lf 14966972615) (lf 69826438291503)) (node (lf 7379454313395251101828) (lf 12148170899) (lf 122609976631495) (lf 16577650871)) (node (lf 1237015) (lf 851282596235411612) (lf 6510338139) (lf 3350935)) (node (lf 6375858191) (lf 1035945575865442438) (lf 61029808365639) (lf 3309933))) (node (node (node (lf 10000343173) (lf 139653278580836) (lf 10000343173) (lf 10000343173)) (lf 15906250925) (lf 5436416017) (lf 59380607877168)) (node (lf 26940249612297) (lf 9002857884217955877012) (lf 4501428942933745877018) (lf 68727731888189)) (node (lf 1237141) (lf 139650796044470) (lf 123710025162959) (lf 3309861)) (node (lf 29139809902597) (lf 8560226109437932765320) (lf 7047274597) (lf 138548129792016))) (node (node (lf 4764917767) (lf 7449600047) (lf 5704933395) (lf 2007219)) (node (lf 10134659219) (lf 4228358203) (lf 68725987057749) (lf 9445872513899808129212)) (node (lf 119859250946194) (lf 117111478853765) (lf 141302345490653) (lf 3277117)) (node (lf 30239724216359) (lf 5436448781) (lf 860201) (lf 123156577386536))) (node (node (lf 40134926016521) (lf 3288703017) (lf 4280059003001081724948) (lf 8389566549)) (node (lf 10182981046450943836164) (lf 68723570860085) (lf 121510733455517) (lf 9445881521099733975230)) (node (lf 6936696433977169445004) (lf 56630687883271) (lf 59930162274341) (lf 3244363)) (node (lf 127005875298439) (lf 8707854109071898083468) (lf 7315497005) (lf 138550679928886)))) (node (node (node (node (lf 1204357) (lf 139652204838996) (lf 1204357) (lf 1204357)) (lf 12483674284) (lf 14966972559) (lf 131407143362735)) (node (lf 112710479126669) (lf 837769598330101906) (lf 999917328870719638) (lf 8389615675)) (node (lf 3691175943) (lf 1564735) (lf 69825498701903) (lf 3244301)) (node (lf 6509830173) (lf 44535120453641) (lf 495453140528414758) (lf 3285391))) (node (node (lf 11074117765) (lf 12684992653) (lf 114912858284177) (lf 958515)) (node (lf 2951695242168969052172) (lf 34088551858214) (lf 14967070931) (lf 563017031415988284)) (node (lf 1319061) (lf 55531042054213) (lf 140202699579599) (lf 3309863)) (node (lf 55528894341157) (lf 647245) (lf 7047274569) (lf 1277980))) (node (node (lf 11208302727) (lf 16040468655) (lf 14698586323) (lf 2056419)) (node (lf 12013723795) (lf 4228341787) (lf 68725987057693) (lf 69827243663455)) (node (lf 51131384569883) (lf 125907840311429) (lf 1013431976714698912) (lf 3326271)) (node (lf 56628540153895) (lf 7315628109) (lf 128108608659625) (lf 100067638165556))) (node (node (lf 110510650499207) (lf 97318457409704) (lf 990909030104334484) (lf 7852433461)) (node (lf 117108525670547) (lf 68723570810909) (lf 123709890928797) (lf 141304359002337)) (node (lf 8117414155484147122316) (lf 118211393167559) (lf 4280131071041755185188) (lf 3178833)) (node (lf 26940786663461) (lf 7449747535) (lf 139104127590605) (lf 1753174)))) (node (node (node (node (lf 1409359877) (lf 138552827412566) (lf 1409359877) (lf 1409359877)) (lf 7315267629) (lf 53331750412361) (lf 7449976913)) (node (lf 3154255887) (lf 29140480991253) (lf 9076798001593970114710) (lf 13946306041455445753914)) (node (lf 12282159251) (lf 4228309039) (lf 6376087639) (lf 3227925)) (node (lf 10805813393) (lf 468418346611163144) (lf 9076870068535266394310) (lf 3187075))) (node (node (lf 13221798021) (lf 3288719399) (lf 123709085556881) (lf 811091)) (node (lf 7674638256168252850316) (lf 16577454263) (lf 1810525) (lf 141304224768189)) (node (lf 1269787) (lf 55531042021381) (lf 53332690051105) (lf 3244331)) (node (lf 125905692598437) (lf 1695949) (lf 57731273269289) (lf 123155772080156))) (node (node (lf 13355835527) (lf 12819226767) (lf 14698569875) (lf 1859763)) (node (lf 29139004465171) (lf 12819341499) (lf 68725718491165) (lf 69827176415294)) (node (lf 33537050976269) (lf 1630279) (lf 1859683) (lf 3260741)) (node (lf 10846928735012546469894) (lf 15906513101) (lf 128108541313192) (lf 138550545711156))) (node (node (lf 92918464454789) (lf 3691421747) (lf 1098999269653250196) (lf 16443547861)) (node (lf 14295474325) (lf 11658900734477227884572) (lf 139103053717709) (lf 3162371)) (node (lf 6375612443) (lf 118210990497927) (lf 9003074085041039229124) (lf 3277149)) (node (lf 468396903785332744) (lf 7449862223) (lf 138554371571884) (lf 2064508)))) (node (node (node (node (lf 4630683653) (lf 138553498501216) (lf 4630683653) (lf 4630683653)) (lf 3984766962290204639244) (lf 5436448841) (lf 60480388137040)) (node (lf 113261375774854) (lf 522450545680990228) (lf 6241869851) (lf 17114816731)) (node (lf 14429905047) (lf 11732696719070832541742) (lf 8523604055) (lf 3326241)) (node (lf 123156108116112) (lf 128107132035271) (lf 9076870068535266164902) (lf 3342715))) (node (node (lf 2617319431) (lf 4228243495) (lf 1008921229322190992) (lf 2023669)) (node (lf 1812111379) (lf 1499305) (lf 68725718605909) (lf 139104127525053)) (node (lf 10404369013426366930962) (lf 117111747322053) (lf 53332622934048) (lf 3309875)) (node (lf 125906229436549) (lf 1679437) (lf 7047258185) (lf 98967321215016))) (node (node (lf 7305658333200028598407) (lf 1450033) (lf 51132995510293) (lf 958565)) (node (lf 46731190509573) (lf 16845856923) (lf 123709890978005) (lf 141304358756543)) (node (lf 103914654638235) (lf 56630687899719) (lf 15436906723) (lf 3227975)) (node (lf 127005875314855) (lf 13758931085) (lf 7315693645) (lf 117659958689846))) (node (node (lf 110512261111941) (lf 3691405331) (lf 51682885648454) (lf 17114783959)) (node (lf 99516339626117) (lf 103915996946589) (lf 9298167940976811278492) (lf 3252619)) (node (lf 4228128783) (lf 127007486173319) (lf 9003074083391570215076) (lf 3228003)) (node (lf 8560081976655523119240) (lf 14027448519) (lf 7449927727) (lf 123158724870216))))) (node (node (node (node (node (lf 155655) (lf 117661971955796) (lf 155655) (lf 155655)) (lf 1433773) (lf 16040714439) (lf 13503584176538181550126)) (node (lf 9887797121271134789636) (lf 12550856883) (lf 122609976631447) (lf 2056315)) (node (lf 3691175955) (lf 1135011022429913260) (lf 53332690001999) (lf 3178761)) (node (lf 279240770828025870) (lf 1646665) (lf 56631493189671) (lf 3342701))) (node (node (node (lf 11074084997) (lf 138553901154406) (lf 11074084997) (lf 11074084997)) (lf 12684992677) (lf 6510223377) (lf 1007733)) (node (lf 44532435656713) (lf 1499191) (lf 14967087323) (lf 68726792364093)) (node (lf 1319063) (lf 139650796011694) (lf 140202833862871) (lf 3326245)) (node (lf 55528894308389) (lf 1044945627757707400) (lf 57731273498697) (lf 92369446043676))) (node (node (lf 4765048839) (lf 4058562945784431820814) (lf 6107619411) (lf 2056439)) (node (lf 10403094675) (lf 4094124083) (lf 53332555767837) (lf 9335178535360133824700)) (node (lf 1286173) (lf 125907571875973) (lf 141302345490641) (lf 3326269)) (node (lf 25841275035655) (lf 6241755205) (lf 7047028777) (lf 125355600674856))) (node (node (lf 9740061023700435124228) (lf 3288670225) (lf 522468140014665748) (lf 8389566517)) (node (lf 10537312403) (lf 68723570860061) (lf 139103053766813) (lf 9445881521099197104318)) (node (lf 8117288054694580748428) (lf 12027664488512367419398) (lf 4280131071041755430980) (lf 3260747)) (node (lf 819750800968704134) (lf 1695823) (lf 68726792429645) (lf 139650191573046)))) (node (node (node (node (lf 1204359) (lf 123159664394326) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 16040714383) (lf 139654017630414)) (node (lf 112710479093893) (lf 1482805) (lf 1108007568553951382) (lf 8523833435)) (node (lf 5838659591) (lf 4228341815) (lf 6510338127) (lf 3244303)) (node (lf 6509830161) (lf 44535120437257) (lf 468430992672604198) (lf 3309935))) (node (node (lf 13221601413) (lf 15906349229) (lf 123709085573265) (lf 1007715)) (node (lf 6493974569610265067656) (lf 34088551858198) (lf 16846151899) (lf 563017030879117372)) (node (lf 1220745) (lf 46734143692805) (lf 1008928926708973774) (lf 3326247)) (node (lf 55528894275589) (lf 745549) (lf 7047274537) (lf 109961632350236))) (node (node (lf 13355786375) (lf 12819226791) (lf 14295916691) (lf 2056403)) (node (lf 12013756563) (lf 8254906427) (lf 68725718556749) (lf 69827243532351)) (node (lf 33537319477269) (lf 125908377182341) (lf 1153045214564941984) (lf 3350935)) (node (lf 56627600613383) (lf 6241755149) (lf 128108608430249) (lf 1474612))) (node (node (lf 11342520455) (lf 97318457376912) (lf 1098999269653364884) (lf 16980549861)) (node (lf 117110136283283) (lf 68723570745373) (lf 139103322218701) (lf 17249059068)) (node (lf 8117414157133615890572) (lf 127007486189767) (lf 130307766132933) (lf 3293521)) (node (lf 22542605918217) (lf 6375989319) (lf 139104127590573) (lf 1835104)))) (node (node (node (node (lf 2483101701) (lf 139652339056726) (lf 2483101701) (lf 2483101701)) (lf 4094009381) (lf 5436465225) (lf 7449976881)) (node (lf 3154239495) (lf 33538661720085) (lf 1794139) (lf 17114833147)) (node (lf 14429642899) (lf 69823216672815) (lf 8523604059) (lf 3244315)) (node (lf 15100813469) (lf 468418346611146760) (lf 9076870068535266394278) (lf 3219847))) (node (node (lf 7231862348606289805445) (lf 4228259887) (lf 123709085524113) (lf 811059)) (node (lf 7674638256168252850312) (lf 105015642742935) (lf 53332555817045) (lf 141304224719037)) (node (lf 1946378259) (lf 11953868503918762827780) (lf 53332689952801) (lf 3260715)) (node (lf 125906229469349) (lf 1794253) (lf 860261) (lf 126454307012636))) (node (node (lf 11208417415) (lf 16040583343) (lf 1744981) (lf 1728691)) (node (lf 46731190509587) (lf 12685107355) (lf 105180088500219139439820828) (lf 69826371108926)) (node (lf 51131384569877) (lf 47834058006599) (lf 6913040483) (lf 3293509)) (node (lf 10847144907794660253702) (lf 14027432077) (lf 128108407095464) (lf 1490998))) (node (node (lf 110510650499205) (lf 3959857203) (lf 1761367) (lf 16443547829)) (node (lf 12147925125) (lf 103916399665309) (lf 121510330736797) (lf 3187075)) (node (lf 2214780943) (lf 127007083520135) (lf 9003074085041039229092) (lf 3342685)) (node (lf 468400752277372936) (lf 6375989263) (lf 1957999) (lf 2080894)))) (node (node (node (node (lf 4630814725) (lf 139653010145376) (lf 4630814725) (lf 4630814725)) (lf 11879686309) (lf 6510223437) (lf 60480388137008)) (node (lf 26939175854089) (lf 522446697188851732) (lf 6376087635) (lf 17114816699)) (node (lf 118209782145171) (lf 140200551866551) (lf 8523604047) (lf 3178789)) (node (lf 1351717) (lf 114912455614601) (lf 9076870067985174806694) (lf 85771570872336))) (node (node (lf 4764803079) (lf 3154436111) (lf 1728595) (lf 2056437)) (node (lf 3422724115) (lf 1482921) (lf 51133398294557) (lf 9445872513900345131228)) (node (lf 120407060603027) (lf 125907840344261) (lf 436900847076114464) (lf 3326259)) (node (lf 810742502202318980) (lf 5436448837) (lf 7047258153) (lf 100066832859176))) (node (node (lf 1122313) (lf 26941189333009) (lf 522468140014780484) (lf 958549)) (node (lf 46732801187861) (lf 9224227824150620029082) (lf 139103322218715) (lf 140203773386943)) (node (lf 103914386186381) (lf 47833655336967) (lf 1876069) (lf 3342663)) (node (lf 127004935774343) (lf 15906611405) (lf 7315693613) (lf 123157516910646))) (node (node (lf 11342585993) (lf 3959840787) (lf 51682885648406) (lf 17114783927)) (node (lf 117110136348821) (lf 139100905971885) (lf 1826911) (lf 3260675)) (node (lf 6375858209) (lf 127008023044231) (lf 9003074085041038983332) (lf 3309923)) (node (lf 385069) (lf 14966989007) (lf 8523735119) (lf 125357748158536))))) (node (node (node (node (node (lf 141838207991812) (lf 123159530176596) (lf 141838207991812) (lf 141838207991812)) (lf 1532077) (lf 13893165199) (lf 140203773452495)) (node (lf 86321394720901) (lf 12282388627) (lf 122609976533143) (lf 8523849851)) (node (lf 5838659603) (lf 1135011022429913244) (lf 69825498701911) (lf 3211529)) (node (lf 423372451980984334) (lf 44535120453701) (lf 61029808136231) (lf 3211631))) (node (node (node (lf 13221568645) (lf 139653412798566) (lf 13221568645) (lf 13221568645)) (lf 11611185293) (lf 101553310987325458780586000) (lf 958563)) (node (lf 44533509529617) (lf 30239992635415) (lf 16846135515) (lf 563017031416119388)) (node (lf 1237129) (lf 1613893) (lf 140202833862863) (lf 3211559)) (node (lf 55528088969221) (lf 1044949476249747592) (lf 57731273498665) (lf 98966515908636))) (node (node (lf 9597689991) (lf 12819243183) (lf 5839151123) (lf 2023651)) (node (lf 12013707411) (lf 4094124059) (lf 68725987057741) (lf 9445872510601273245884)) (node (lf 18143888236565) (lf 125908377247941) (lf 141302345490593) (lf 3244351)) (node (lf 56628003282983) (lf 7315497029) (lf 7047028777) (lf 126455112319016))) (node (node (lf 9740205138888510980100) (lf 97318524493969) (lf 121510330671253) (lf 7852564565)) (node (lf 14295408787) (lf 33538661785629) (lf 123709890928845) (lf 9445881518900173848766)) (node (lf 8117414157133615939732) (lf 12027736546106405347334) (lf 4280131071041755430948) (lf 3293515)) (node (lf 1035923583082487942) (lf 5436465223) (lf 68726792429613) (lf 1638472)))) (node (node (node (node (lf 9798992004) (lf 125358687682646) (lf 9798992004) (lf 9798992004)) (lf 3288703013) (lf 8781650092566125265038) (lf 131407076245678)) (node (lf 918828891648401540) (lf 33538661834789) (lf 1108003719927611542) (lf 8523833403)) (node (lf 5838921751) (lf 69823216705591) (lf 8523620447) (lf 3326223)) (node (lf 53328528777233) (lf 468418346611163204) (lf 495453140528185382) (lf 3342703))) (node (node (lf 11074183301) (lf 15906218125) (lf 123709085556937) (lf 1007699)) (node (lf 7674566190327676371080) (lf 30239925518358) (lf 14967070875) (lf 4612235521360850026556)) (node (lf 1319049) (lf 55530236715013) (lf 1144037465621479630) (lf 3162411)) (node (lf 10773348923201055662084) (lf 745551) (lf 7047274569) (lf 116558702215196))) (node (node (lf 10134610055) (lf 11745419407) (lf 14698602707) (lf 2056371)) (node (lf 7748434236364146507923) (lf 8254873627) (lf 51132995575837) (lf 69827176546398)) (node (lf 51129505521685) (lf 954875284611965060) (lf 1153045214564843680) (lf 3178821)) (node (lf 56628540203047) (lf 14027432133) (lf 128108474212521) (lf 109963242962996))) (node (node (lf 13490004103) (lf 97318323159184) (lf 1098995421161226388) (lf 16980549845)) (node (lf 10537312389) (lf 11658617006051033448476) (lf 123709890863261) (lf 17249059040)) (node (lf 2214813719) (lf 113812943986823) (lf 130307766132901) (lf 3342673)) (node (lf 26940786663433) (lf 7449731143) (lf 130307497500845) (lf 1867876)))) (node (node (node (node (lf 4630585349) (lf 125359358771296) (lf 4630585349) (lf 4630585349)) (lf 7315234853) (lf 6510223439) (lf 7449747505)) (node (lf 9961593105863934074886) (lf 270245118056103956) (lf 6376104027) (lf 16980599003)) (node (lf 12282159239) (lf 8523341879) (lf 69825364418639) (lf 3326235)) (node (lf 123705863938193) (lf 114912455614661) (lf 8781695141208057757862) (lf 3277179))) (node (node (lf 1105927) (lf 3288719375) (lf 1008921229322191048) (lf 679987)) (node (lf 7674638256168252833928) (lf 9076653868811560468630) (lf 68725987057755) (lf 141304224653533)) (node (lf 3959660571) (lf 11953940561512800755716) (lf 53332555735073) (lf 3309867)) (node (lf 125905424130181) (lf 1794255) (lf 7047258185) (lf 138548935098396))) (node (node (lf 13355901063) (lf 16040452239) (lf 51132995625029) (lf 9224480056518695862450)) (node (lf 46732801122323) (lf 12819325083) (lf 105181121531399715726917660) (lf 141304358985951)) (node (lf 3394471143134332141580) (lf 56630151028807) (lf 194620404039779) (lf 3342661)) (node (lf 10847144912193109417990) (lf 14832738501) (lf 1941613) (lf 109963377180726))) (node (node (lf 11342520453) (lf 3557187603) (lf 52232641470487) (lf 16443416757)) (node (lf 14295408773) (lf 139100906021045) (lf 139103053717661) (lf 3195139)) (node (lf 4228128791) (lf 127008023109831) (lf 8707908163813707907236) (lf 3318163)) (node (lf 468400752277356552) (lf 7449731087) (lf 8523735143) (lf 116561655005256)))) (node (node (node (node (lf 2508919334607006007301) (lf 126459138850916) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 12685025453) (lf 6510223433) (lf 495455339618631728)) (node (lf 44531361898505) (lf 522450545680875540) (lf 8255168603) (lf 2072701)) (node (lf 118209782145159) (lf 140200551833775) (lf 123710025195735) (lf 3195173)) (node (lf 29140078370853) (lf 1044949476249747652) (lf 1908841) (lf 1179664))) (node (node (lf 4764852231) (lf 7449468967) (lf 5839167571) (lf 2007267)) (node (lf 3422740499) (lf 12215287976) (lf 68725718605853) (lf 9445872513900345131196)) (node (lf 102265051635858) (lf 112713432342661) (lf 53332622835744) (lf 3178813)) (node (lf 1026915284316102788) (lf 6241787981) (lf 57731139051561) (lf 1376296))) (node (node (lf 40134925950983) (lf 3288719401) (lf 522468140014780436) (lf 958517)) (node (lf 46732801122309) (lf 1548349) (lf 123709890977949) (lf 9445881521099734106334)) (node (lf 103914654638229) (lf 56629748359175) (lf 59930162520133) (lf 3162443)) (node (lf 127005875364007) (lf 14832738445) (lf 8389501005) (lf 125356540198966))) (node (node (lf 13490069641) (lf 11289668611578937106450) (lf 47834259308566) (lf 16577781975)) (node (lf 117110136283269) (lf 139100905971869) (lf 53332690034775) (lf 3293443)) (node (lf 4228079639) (lf 963883583378350214) (lf 1892455) (lf 3342691)) (node (lf 483373) (lf 16040730831) (lf 8523735087) (lf 126457259802696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ea415c35b08f5 0x14b2416c3610a0a 0x195425582b7090a 0x20be34386d2890b) (w 0x10fc23e4831862e 0x89411381629067 0x1a9c317845c844b 0x20de31786d2906b)) (q (w 0x1b0a047c3db011d 0x1222361c6c70c7a 0xaba363c67b0a56 0x120241cc58d0c6a) (w 0x143c418483b86b6 0x15dc31f857c907b 0xc540e182aa8aef 0x1c7439981af0406))) (q (q (w 0x1bcc37c86f50df6 0x193436f457d800e 0x31409f483f8c92 0xb540a1415982b2) (w 0xab2420c16502da 0x211636988438c62 0x11aa423c63708f9 0x11b2235c4730c82)) (q (w 0x11ce33786bd0c9a 0x43c424c2730559 0x19bc34a86bc9097 0x213e21f845e909b) (w 0x11fa428c67b0919 0x1242429c43f021e 0xdac245c48b0c92 0xd0c23744918a46)))) (q (q (q (w 0xaf43df485581fe 0x21662aa858890af 0x1d8242dc0f908d9 0x1a54360485d8f2a) (w 0x1a5417e86c090bf 0x16a431048618dd6 0x21961b9805a90c7 0x1fba433c6330ad1)) (q (w 0x21a63df87e70b9e 0x1f52435c5cf0ae5 0x21be3df886d8576 0x123a438c3710b31) (w 0x1a1c367487386e2 0x21de139829c90eb 0x21e623d862f0d9d 0x11a2232c65d08c9))) (q (q (w 0x19dc42d487b8676 0x21f61b9848a90b7 0x118a42fc6eb10bd 0x197c43b44638cba) (w 0x90411e82aa90ef 0x21fe19d846a8483 0x220625985d70d89 0xa5e14f862b052d)) (q (w 0x218a14fc8570f99 0x1ddc3b348838bee 0x221610183b10e6e 0xfde1f883f710f1) (w 0x1ce243cc373001d 0x11b239cc2030e06 0x10fc23048878892 0x222e31a85689113))))) (q (q (q (q (w 0x223617f86710d81 0x1eee3dd82bb0f95 0x1eec15e82b90f79 0xe941e783a68f77) (w 0x1f2e32086c08f7b 0xcec27a80eb08d5 0x76c340859a911f 0x224e18e820a9123)) (q (w 0x15a244ac83708c1 0x6543f648978aaa 0x226e2eb86c29133 0x21f2444c65d1111) (w 0x654098487d8a3e 0x227e34686d2913b 0x1182450c6970961 0x1cdc10148a38c6e))) (q (q (w 0x22962fb86d48e6f 0x4f6229813d0961 0x229e2aa85f70b11 0x1aaa454c83708f9) (w 0x1994455c4cb05d6 0x22be2538656915b 0x4c2458c4f510fd 0xd042bc48b380fe)) (q (w 0x22de31b829a916b 0x21761d8885d0f0d 0x1be245cc6950dbd 0x1c39988bb8f22) (w 0x15e411485f2917b 0xbf410548bf8ae6 0x22ec3b142f785ee 0xa6245dc3b1000e)))) (q (q (q (w 0x1e443b148c184e6 0x231631685669187 0x15ca463c50708f5 0x17ac2ba48c98bd6) (w 0x233613982aa9197 0x233e17c83010415 0x1592380c7030e01 0x234622e87038c66)) (q (w 0x16e4469c1a503e1 0x235e21f847a91ab 0x195a46cc6870d4d 0x37422f48db8d2e) (w 0x237e33584c511bb 0x15a2470c3170da5 0x1f9a471c1a50b7e 0x14fa472c7ef0656))) (q (q (w 0xcac22e48e7884a 0x1bec37c800691d3 0xa7431b845e8df3 0x23ae1e386a68df7) (w 0xe4a476c1d90415 0x80a477c41f0b8a 0x18c414d48bd917a 0x23ce20f838e91e3)) (q (w 0xaaa399c7330405 0x18bc35348f58c6a 0x18b42b248f788be 0x1d8e3b183b091f3) (w 0x23ee17d82f50415 0xe3a47ec62f0d55 0x240619588ff8b6e 0xa72481c5ef0ae9)))))) (q (q (q (q (q (w 0x2252482c66b1146 0x334145489589fa 0xa2e043816c819b 0x1182483c5ed0ae9) (w 0x18c43694909864e 0x2436260845c9217 0x1bce37a86f3000d 0x235a37ac4c50a75)) (q (w 0x40c24048d78a0e 0x2446193845c921f 0xaba489c6950dc1 0xd342bc491584e6) (w 0x246631b847e922f 0x246e33085d90d4d 0x40c48ec4fd0919 0x248604480b2923f))) (q (q (w 0xa6c491c6310d55 0x249e1a6846a924b 0x24a622682870cad 0x2b405a808b086d) (w 0x1c4057492b8326 0x24be27b846c925b 0x1232498c18b0a75 0xb6432b49338892)) (q (w 0xba435442db85b6 0x21c49649358bc2 0x24e616a8304926f 0x11ea49dc2eb0f55) (w 0x81c184493d8c5e 0xc9c2354307860e 0x24fe1fd854a8613 0x159a4a0c44908dd)))) (q (q (q (w 0x251614e89438c6a 0x1b3a127c24f0135 0x134422f49478bee 0x4dc09c88849293) (w 0x2536304820a9297 0x12224a7c5230911 0x123a4a8c44f0a3e 0x254e341811d08a2)) (q (w 0x23944aac66708c1 0x15542c549578fde 0x1804301888492b3 0x2576319858c92b7) (w 0x20c24afc5590b29 0x18b42c449618a36 0x13b4217855092c7 0x259e2ec86a892cb))) (q (q (w 0x17d44b4c3530b39 0x25b62ec856a92d7 0xe524b7c4b308d5 0x25ce03189718846) (w 0x25d62aa835b0b19 0x11fa4bbc5f50b11 0x17d4367495d92ba 0x25ee19383a092f3)) (q (w 0x117a4bec51b105d 0x25fe268843f0cb2 0x93415a805503c9 0xad61ad847e83cb) (w 0x25224c0c04d0b31 0x3e423749838cba 0x261e2ce85d2930b 0x16624c4c51b1065))))) (q (q (q (q (w 0x11244c2498b8cf2 0x1c04003498d8cee 0x263e292848a8e03 0xe52111c2230af5) (w 0x108c311499180c6 0x224e18f88929327 0xe9a4cac35308f5 0x1494428499786ea)) (q (w 0x266e2fb861c9333 0x5b24cec1990f3d 0x15542c6499f8056 0x175c34286c49343) (w 0x2696274846c9347 0x252633580dd1291 0x1b8a4d3c2650f3d 0x18c434282ad0616))) (q (q (w 0xec446187509353 0x17642ef88c3866e 0x1b9432286e69357 0x200419588208dcb) (w 0x23e016808e8dcf 0x332028c051049d 0x19c443040cd85b2 0xb6633688ca849f)) (q (w 0x241a430c6731169 0x64c49b48b58cda 0x241e33989169197 0x25d248bc6771309) (w 0x19a447149378b4a 0x1216324848491c7 0x1a9a1fbc51707ed 0x1bfc00349758cc6)))) (q (q (q (w 0x1bde37b80068dff 0x80a003c6fd000d 0x1cc410146fd8e5e 0x80e39a82028e5f) (w 0x9fa398c73b04fd 0x1d7c1d8427f8e7a 0x1cee3b083b08e6b 0xec239ec7650761)) (q (w 0x1da41d8475f8ece 0x1d863bd85568763 0x155a3b2c77f0aad 0x1de42ab47678efa) (w 0x1da63cb86928aaf 0x1a4a3bcc79b0d25 0x1e4c37e46938f32 0x1cd63c987348dfb))) (q (q (w 0x1c7a2abc7930aad 0x1e5437b471f8f2a 0x1cbe3ca872e8def 0x1c4a39dc7950e75) (w 0x1e4439047138f22 0x1ca63c887288e43 0x1d6a3a8c7910ea1 0x1e443b0475b8f22)) (q (w 0x1d4e3c587528ec3 0x80a003c78b000d 0x1e2c39e42038f16 0x1d563bb87548e7b) (w 0x1bfa3b6c7770ed9 0x1ddc3af46ff8eee 0x1d2e3a6874a8ebf 0x1c92387c74d0e1d))))))) (q (q (q (q (q (q (w 0x1d3438b47258e9a 0x1cb63a6872c8e2f 0x1d12384c74d0e11 0x1d3438d47458e9a) (w 0x9fe3a6827e8e37 0xa723a6c5c512e5 0x6944a247778c6a 0x45c089800e8ef7)) (q (w 0x1df60d2856a8227 0x1dfe0d2888b0531 0x1e2e13b82751179 0x1e4614b829b0346) (w 0x259a3bfc6690efd 0x43c15647938cca 0x1e5e33089668f2b 0x1e660ed86810b31))) (q (q (w 0x17c43cdc22d0d81 0x11ac1ec864d1117 0x13a4239866f08da 0x251618b884a88e7) (w 0x3a4b3c2730535 0xc824b9c0e701ee 0x1a5445c86e304aa 0x111c1ae86f8930b)) (q (w 0x1d7a4d6c47d0902 0x1ff24d7c5190a26 0x1af24d8c5b50b82 0x197c3e8488b9116) (w 0xf6444547d18cb6 0x19bc426869508d2 0x17044c949b389d2 0x69433482989327)))) (q (q (q (w 0x26de1938470936b 0x1e4e3c986311369 0x1a142ce85f50da1 0x94c05649b98c96) (w 0x1d3c19a4247848e 0x159c31686a684a7 0x110445d49bb8cc2 0x107c1ca49bd8886)) (q (w 0x270620e8540937f 0x22f24e1c8a30535 0x1b8a4e2c1c7039a 0x72c2c549c78d2a) (w 0x227a4e4c5550bee 0x10741d849cb8a02 0x193424749cd882e 0x27460e58958939f))) (q (q (w 0x22062a088810c45 0x18124e9c5030a75 0x1e0c2f449d58f1a 0x9ec15647838ebe) (w 0x276625a89d293af 0x14ea4edc4b508b9 0x19ec4e349dd8a02 0x2786259889a93bf)) (q (w 0x1b024f1c3dd0be1 0x13044e049e58d32 0x277625c89dc9383 0x1b4a4f3c3db0121) (w 0x72c2c649e989fa 0x1b524f6c55513d7 0xe824f7c3170a1e 0xdac36349f186de))))) (q (q (q (q (w 0x27d6279887a93e7 0xaaa4d1c9a30d9d 0x40c24649f78c62 0x27ee0e482ae93f3) (w 0x186a4fec4b308bd 0x10ac05b49ff8bae 0x280604380750772 0x143c188c3110da5)) (q (w 0x196c2b54a038d1e 0x281e2ec8564940b 0xbba504c6870f2d 0xb24505c6fd0e7e) (w 0x283e286853e941b 0x1a9a508c0d108d9 0xd42506c6b1141a 0x11c4509c3db005a))) (q (q (w 0x285633b80fd02da 0x1aaa50bc2790c71 0x1ba250cc2e50d16 0x19dc42a4a1b8cf6) (w 0x17ec0e3858a90ab 0x8d411c86d0943b 0x8d411c86d4943f 0x8cc4fb8a1e9443)) (q (w 0x6c2b54a23846a 0x19fc1b88488944b 0x28a63808756944f 0x18e2515c01b066a) (w 0x8d41554a2d858a 0x28c62aa8638945f 0x2342519c2110d61 0x1a9a51ac5e50662)))) (q (q (q (w 0x17941de8a3791f2 0x28ee021858c9473 0x28f611c823312b1 0x196c51fc5550acd) (w 0xfb41f985889483 0x28ee0208a3a9487 0xaaa19ac3bd0669 0x15542b24a458616)) (q (w 0x292609d8186948f 0xa8a512c1a71449 0x15aa525c67105ee 0x1b02526c3c50796) (w 0x1592527c2a30c9e 0x19c45274a518796 0x294e1b88592949f 0x15aa52ac5d70d79))) (q (q (w 0x23e43544a578bce 0x292611b8a4894b3 0x28ca52dc01903e5 0x1bc43714a338426) (w 0x297e18586d294bb 0x15aa530c4fd0915 0xd4c5304a63833a 0x1a3c3684a658206)) (q (w 0x11bc1eb84fa94cf 0x1ba40f2849294d3 0x29b6261853a94d7 0x1ba2537c6890d55) (w 0x47c2474a718c96 0x1172539c68306e6 0xddc2ce4a758882 0x27441f7858c94ef)))))) (q (q (q (q (q (w 0x27460e585550b4e 0xe9a53cc449144d 0x132c29d4a7b86e2 0x29fe352853a94fb) (w 0x18724edc44113b5 0x17643114a818c0a 0x40c1a984929507 0x3fe07f800e950b)) (q (w 0x2152543c36b0771 0x1a2435348558892 0x3b607680fe9513 0x3fe1d38027073d) (w 0x22e4545c2550c1d 0x1241d049df93be 0x122c08182b0951b 0xcfc21883a0951f))) (q (q (w 0x47c245407580ea 0x11440074a9186e6 0x2a56045816c9527 0x283a54bc3d906a1) (w 0x290c29f4a998826 0xd9602283649487 0x19842f283311069 0x2a760e882ae9537)) (q (w 0x2a7e1f583e70b11 0xd4c1c74a439486 0x2a8e29484889543 0x50a552c4050701) (w 0x142429d4aa78192 0xc8c10483249553 0xf7c0b080908647 0x2bc05a82210052)))) (q (q (q (w 0x58633e89128053 0x2962110c4e908d5 0x29662ec83258cc2 0x2602555c32b0721) (w 0x175c2b249818096 0x2abe08d848c955b 0x11f23e2c5b50f89 0x107c29f4ab18206)) (q (w 0x2ad6037800e9567 0x123455bc4030701 0x17e41ab85889573 0x2af628488329577) (w 0x1bd255fc10f1065 0x1d3c19b46f58a1e 0x16a44cd4ac18de6 0x2b0e34786d29337))) (q (q (w 0x14e2562c5090a71 0x3bc0074ac7883e 0x142429f4ac981ca 0x2b3633388e89597) (w 0x123a567c5590ae9 0x17f43674ad18892 0xd541fb83f895a7 0x198450343f78bfa)) (q (w 0x2b562248468940f 0x2b4256bc34108d1 0x16842b34ad9823e 0x1a1c3684adb8aaa) (w 0x125c24e845e95bb 0x2b7e2ac8656893b 0x2b86234803108d9 0x18e2571c5590701))))) (q (q (q (q (w 0x6344734ae584e6 0x132c284893095cf 0xdb61b6859295d3 0x285a575c6790c0e) (w 0x148c49f4aed8592 0x2bbe0468840927f 0x2bc629184290a95 0x6f2579c67f091d)) (q (w 0x19fc4394af58452 0x2bde2b8847090e7 0x1b1257cc34108dd 0x269257dc66f09ee) (w 0x8409849a58cde 0x123a57ec0ef02da 0x11ba57fc48d0806 0x11b2580c46d07ae))) (q (q (w 0xddc3634a6994d2 0x2c16273846a9607 0x2c1e24480570919 0x122a584c3d90be1) (w 0x13f42a4437986f2 0x2a2c3714b0b8822 0x19cc57c4a8b8dbe 0x27d633789f495f3)) (q (w 0x3cc4974b0d8892 0x2c3e224892f8cde 0xe923e5c64d0f95 0x7744c54b1186ea) (w 0x2c1a4c5c3750ab2 0x152a589c6450c9a 0xcf41d04b15885e 0x17dc56e4b17885e)))) (q (q (q (w 0x2c6e1a0846a9633 0x21f41dc4b1d81f2 0x1134236487d8922 0x148c08c8378963f) (w 0xdcc58b887c86f3 0x4c258bc06f0232 0x8bc2f94b2181a2 0x2c962268af89647)) (q (w 0x2282593c5590af1 0x1a6c2584b298a3e 0xffc3724b2b8a42 0x1e41d04b2d87fa) (w 0x2cc62278b06965f 0x15da599c45110e5 0xff41d04b35833a 0x2cde08c848b00de))) (q (q (w 0x122259cc06f0261 0x11244f94b3b8702 0x221e07c888693e7 0x123259ec30b056d) (w 0x2bd42b94b3f889e 0x2bd632086510af2 0xada592c0e71649 0x19bc2344b418d06)) (q (w 0x1bac4264b4389d2 0xb4c3614b4589d2 0x2d261da852e968f 0x6f25a5c6831265) (w 0x211c1574b4d844e 0x12341be8a92969f 0x11fa549c67f0916 0x19e42c94b51887e)))))))) (q (q (q (q (q (q (q (w 0x165c33f837e96a7 0x125c1d84b558b2a 0xc544424b578796 0xbfc3d54b59861e) (w 0x16ae2d58aba96b7 0x2aee06b80df0e01 0x2ca626e844f1651 0x2d76214842f0771)) (q (w 0xab20b0c89302c1 0xb4c1054b5f908e 0x2d8636086bd045a 0x2a8a3c5c78b0535) (w 0x22aa551c67b089e 0x63429f48ab8d0e 0x46c2454b638842 0x21ee273887a96cb))) (q (q (w 0x1c8408889fb035d 0x2d9e39b87330dfe 0x183a5b4c2170d61 0xa625b5c257081a) (w 0xc125b4c2e916d2 0x11fa5b6c2050412 0x2dbe08882af008a 0x15da5b8c3e706cd)) (q (w 0x14945b24b73864e 0x257e0ef895e96eb 0x24c2427c65d109d 0x143c4984b77898a) (w 0x2de60cc80b49263 0x2dee33884e9110d 0x21125bec10f055d 0x15645294845862e)))) (q (q (q (w 0x1124275885a94a7 0x2e061c3853896ff 0x1e642ca840506fd 0x2e0e2598aa88f33) (w 0x17c244dc2df1135 0x1d0a5c2c3e1045e 0x2e1e17983370ea6 0x4c2184c0d10611)) (q (w 0xff42a84b898102 0x2e361df84d89717 0xe924afc68112bd 0x168c4d04b8f86a6) (w 0x278616f89e09343 0x2692599c1151665 0x19cc5094b918892 0x2e5602e83949727))) (q (q (w 0x2e5e275867308d9 0x221a591c3e11645 0x168c4ac48878cee 0x2e6e3398ad69733) (w 0x272256cc68315b1 0x168445349c98b5a 0x1df6334877c914f 0x2a6a520c5a31481)) (q (w 0x19944554a9b899a 0x26ce37589b29157 0x23424e1c66b1385 0x198c51a48d18cce) (w 0x18a631488fc946b 0x281a47ec67b13bd 0x19a43bd49df8b6a 0x26e632289b88ef7))))) (q (q (q (q (w 0x29aa503c6611471 0x145c1fb4a398cf6 0x297633c8a5c87ef 0x9b6136820504dd) (w 0x9be2cb86470b35 0x28d22cbc65f12cd 0xefc503459b899a 0xfde20a83f692cf)) (q (w 0xec2503c1a510ed 0x15a251ac4b50982 0x29ae2aa81a50cd2 0x1b0c527864d15ed) (w 0x3f417f84f70d82 0x8a4584847095ef 0x223452786c30c9a 0x19bc27b80fd05fe))) (q (q (w 0x2e762d18a6a9613 0x1dfc56689e10ef9 0x2e140b649e18b76 0x2e7e32f829a970b) (w 0x18e251eca3d03e1 0x6b414e4ba18eca 0x2e8e37588b8835b 0x1eaa5d2c1cb055d)) (q (w 0x13944464ba789e2 0xb14155488d8d2e 0x23d42c54ba98586 0x2eae11c823511eb) (w 0x15545d6c35b0b11 0xe3c21e89b6975f 0x19f432b4bb188f6 0x189c3bb4bb38d2a)))) (q (q (q (w 0x46408a800e8c4f 0x3400481008eef 0x2ede076846c976b 0x2ee633d844f0925) (w 0x2eee1d884bb08b9 0x4245dec27b055d 0x1334475845c977f 0x2f0e11f86049783)) (q (w 0x2f16379871101c1 0x15025e3c20f0361 0x2c8c01a418f831e 0x143c28488149793) (w 0x2f36304826e9797 0x146c454c3171151 0x23143cb4bcf821e 0x19e44a6859c918b))) (q (q (w 0x2e2e5c5854c929b 0x2f125e8c4c30a71 0x1b125e9c1090222 0x8fc3104bd589e2) (w 0x18bc5694bd78466 0x1884109878295a7 0x1642454bd98c36 0x1342454bdb80aa)) (q (w 0x17744424bdd8092 0x2f7e2b48567078e 0x2f8633f837112a1 0x2f8e34685110d9d) (w 0x22125f2c75d06cd 0xee25f3c5110a2e 0x1af25f4c433085a 0x14ea5f5c88b0bda)))))) (q (q (q (q (q (w 0x7525f6c53f077e 0x1dca395c6ff0e56 0x2e365c68bef8e7a 0x294a5f8c4a50a5d) (w 0xd7c2c64a538b92 0x2fd604b818697e7 0x1c125fbcabb0761 0x1bfc3914bf98de6)) (q (w 0x1c545244bfb835e 0x292637f86f90e6e 0x74e399872903a5 0x1b525fec41f0c41) (w 0x2ffe31c87690a0e 0x72c15786350b15 0x1a0c08e848c9803 0x69414e4c0388a2))) (q (q (w 0x8bc116816c980b 0x4645ee8130980f 0x2f6c5ee88649813 0x46c5a548658232) (w 0xa6c00c8bfa9697 0xfa430d4bdb8532 0x15aa5fdc5fd0d9e 0xcac2dd8461052a)) (q (w 0x2aec3b24c0b8cbe 0xc0a606c35b06ba 0x2f12607c2050412 0x13fc3b14c118172) (w 0x3744924c138a0a 0x224c374492589a2 0x305e19488ba982b 0x30661a180f708d5)))) (q (q (q (w 0x16524b4c1c112d1 0x130c22f4c1b8382 0x307e03181f6983b 0x30863b1875b06cd) (w 0xaaa49bc1cb126d 0x72c0fa4c238396 0x308e1398c22984b 0x14e2613c18d0a81)) (q (w 0x17844424c298a1e 0x2f963808be49857 0x167415b8353121d 0x111c31c490f8d02) (w 0x30be3668638985b 0x1202618c10908f9 0x3140074c33821e 0x2b2409840c58062))) (q (q (w 0x242c1554c358326 0x30e60bc82b0986f 0x2b8261dc4491685 0x30f6274866f0892) (w 0x1c0261fc29508c9 0x159a620c3b1020e 0x2102621c2150432 0xe9a622c02d0062)) (q (w 0x9dc4e24c4780fe 0x1c043ae4c4984ea 0x31361958a6a9897 0x19a627c1a303ed) (w 0x4444ae4bf997f2 0x1c84399495d86c6 0x1a2425d86a698a3 0x117c0818b2098a7))))) (q (q (q (q (w 0x30da590c43f1066 0x1ce43c74c5589fa 0x9ae0f4826a98af 0x2b6a62cc5fb1109) (w 0x316e33285d9034a 0x162a62ec6870d51 0x141c29c4c5f83d6 0x2212631c41f18c3)) (q (w 0x25ba632c5dd0bb6 0xbc0de496f864e 0x31a625b853898cf 0x1b3a635c2750531) (w 0x29d2636c50b0c02 0x15a253ac32b0976 0x2682637c1a70666 0x18e24d0c1cd06c6))) (q (q (w 0x17f43104c7184f6 0x31d60e486f898e7 0x125c3534c778e66 0xb8c3544c798d12) (w 0x17fc3994c7b8d16 0x155419589de98fb 0x1884109861a98ff 0x320e1e5861a9903)) (q (w 0x1c9a642c27505a1 0xefc30d4c878e5e 0x322e2ef86a71913 0x32361f483ed071d) (w 0x2f02643cc8703a9 0x9c2354c8f887e 0x324e195877e9923 0x251c64ac62d0b15)))) (q (q (q (w 0x2af264cc5f7192f 0x43c5a74abd821e 0x32760e8895c9937 0x327e11d82430b15) (w 0x328646681eb0531 0x694195862711c5 0x328e10c86228c4f 0x219a652c4410945)) (q (w 0x37c37c48678656 0x32a61f78620994f 0xd9c01e804503e9 0x32b600e81f69957) (w 0x1d746558b711951 0x20cc23d80430e02 0x1bac4e34ca9887e 0xcc4528845c995f))) (q (q (w 0x1d5c19b8bba94a3 0x32c624c86389777 0x32ce39e877309ad 0x11ea1d7c3af09ad) (w 0x12ec5374cb596e2 0x29d41b34cb78cba 0x117253ac75d0762 0x2efc45d4cb98662)) (q (w 0x8cc0eb4cbb8396 0xee265ec1f303ee 0x1cd226fc4df09de 0x1140f94cbf87da) (w 0x330e34586a89983 0x217a662c72d1979 0x1fcc3fa867505fe 0x331e3f787ab0fda))))))) (q (q (q (q (q (q (w 0x7ca349c6930c71 0x1c8c0e58c25178e 0x7d2664c6ff17ca 0x2832665c1f3178e) (w 0x2836311825f1466 0x28ce00b83891581 0x1d0e17982030e85 0x1bfc3984ccd8422)) (q (w 0x1a1c64783b08e63 0x1974647c5110a2e 0x1c9c2c48cbc999f 0x8cc442872f07e6) (w 0x1f52397c1f303ee 0x334e55f8cd18572 0x9e439b4cd58f9a 0x7c42c381d699af))) (q (q (w 0x1614662876499b3 0x33443e64cc583e6 0x2b0400e81f299b7 0x3376519835b0396) (w 0x337e19683551175 0x186a670c265084d 0x2212671c2630bd2 0x18e2672c361038e)) (q (w 0x5c6564ce78592 0x293c2eb8a62995b 0x133c45d4a638d86 0x1882674c0db097a) (w 0x296a671c3ef19c6 0x640fb4a5b8026 0xfbc30d4ceb8026 0x1745904ced87ce)))) (q (q (q (w 0xca41d84b218cba 0x33c612e873299df 0x33ce0cf8211052d 0x1cca188c68f0621) (w 0xec267accf31442 0x1b5436983ef0d1a 0x18d46218a3299ef 0x67c14e829703ee)) (q (w 0x33d467b83190e66 0x84c0fb4cf58622 0x11841e28cf499f3 0x1c0437c865d08be) (w 0x20cc21f847b0086 0x33ee419810719eb 0x15f466f830f113d 0x21dc0d2819f1582))) (q (q (w 0x11ec02182730212 0x117c23083c51066 0x32f267ec43f0cba 0x8cc3998729128e) (w 0x7cc31882750422 0x21dc14e829703ee 0x118467d81a3002e 0x10fc23d80430cba)) (q (w 0x17fc36a4cff9066 0x34060cf87330632 0x15ac3bf821905e5 0xa6418c890a9a07) (w 0x34163a082f30e66 0x33660fe826319b1 0x2f8c26b83cb1911 0xc446808d0519b2))))) (q (q (q (q (w 0x10fc23d80430cba 0x322606e869f1066 0x3404682826303ed 0x22646448b210622) (w 0x37434f865d0f56 0x1c9c55d87750df2 0x11ec02180d70dee 0x33fc06f8833087e)) (q (w 0x336630c81f69913 0x322466982a5057d 0x68c67e4c8999aa 0xd6c65e4cd390ee) (w 0x2ac5fc4cfd8712 0x278619589e099ff 0x15f2680c30f1585 0x33d22bec273033e))) (q (q (w 0x694199829d04ee 0x341632e843f08c2 0xbca2bec1a50af9 0x161c6728875097a) (w 0x1bf4394873f197a 0x9d41198cf30e66 0xa7414b81f303ee 0x11ec02181a3002e)) (q (w 0x117c23083c51066 0x33ec683c43f0cba 0x1d8c25d84a299f7 0x21d45e0817f07de) (w 0x19743f98687105e 0x10c06f80d70df2 0x20cc21f847b19f6 0xba418a873282ff)))) (q (q (q (w 0x2afc0bf4bc1905e 0x32f20bfcc8919aa 0x7cc3998ce50e52 0xf9c0bb853e9913) (w 0x20ac4614cfb99ee 0xb0c3694d09905a 0x1d141794d0b8d1e 0x343668584c3146a)) (q (w 0x342c6868355170d 0x67c67a82770536 0x118446f847b0346 0x117c2618d050982) (w 0x33d25c3c65d087e 0x2e1c14e82771a0e 0x33ec51a4b878cba 0xef467b4cf58982))) (q (q (w 0x117429d853902ee 0x10c5c38abb19ea 0x20cc21f865d08f6 0xbcc10881f0970f) (w 0x318c5f242a98552 0x1b5467b83ef0982 0xa645e082a91846 0x1be43a08d010afa)) (q (w 0x42466980df1576 0x335446f8b8704e6 0x10fc32e847b0086 0x187a0bfc17f1066) (w 0x1ccc12f81f5047e 0x12ec31c85e904ea 0x337c1c387670932 0x28cc560878506b6)))))) (q (q (q (q (q (w 0x67c38086f90dfe 0xf1421f81a3034a 0x7c46728ca88553 0x1ccc179825f097a) (w 0x2b043bd8c430d4a 0x1bdc3a0872719fa 0x117c23083c50df2 0x20cc21f847b0086)) (q (w 0xa7413a8635052e 0x12ec179461f8cba 0x1bf4644873f097a 0x7cc0fb8cf30466) (w 0xa5c13a861f002e 0x11841e282a9053a 0x11ec021865d08be 0xcda154c833087e))) (q (q (w 0x1dcc39a875306aa 0x187e1e284d70ee2 0xd6c3a9c75f0ecd 0xd842ab477386aa) (w 0x1dcc19b88c30e9e 0xf1430f86a30c72 0x1dcc3af8692970f 0x1d9c31c469386aa)) (q (w 0x20cc08382a89783 0x19f415b42a999aa 0x98c12f873298c7 0x33d61e585e899a7) (w 0x33de26684bb0ec5 0x33c267dc89318c5 0x2e9c3f6426184c2 0x33c60c88bf4974f)))) (q (q (q (w 0x7dc59088990f55 0x8cc5fc81f29643 0x341637c873304c2 0x75a635c2e318d5) (w 0x28c610082c91462 0x1aba683cbf91979 0xeba686c68b05ca 0x18c67843af8756)) (q (w 0x80416683bf072a 0x12643bc82cf09ae 0x8f40c34d0f8eea 0x8d40c34d118476) (w 0x344e68881f1046e 0x2fd6689831b17e9 0x6445fa849b0275 0x9d41498cbd00c6))) (q (q (w 0x303467b8d0f0c72 0x10fc23d835506b6 0x1c5438687471576 0x1bdc39386f90e32) (w 0x343e22d80dd01be 0x8dc11a8191030d 0x338430d423784c2 0x126431c85830c3a)) (q (w 0xebc5f284d70bd2 0x5dc0554d158086 0x7d45fc8093048a 0x18e42c182370127) (w 0x1de44e287330276 0x10c37c87190e2a 0x346667f81f49a2f 0x2a60c881750151))))) (q (q (q (q (w 0xb3c166826519e1 0x186a68dc2010c72 0x345c3118d1b0b06 0xf341e583bf0b07) (w 0x67c1498d15075a 0x1c6438687850ede 0x1dd41d78be50df2 0x7c23b7c0b90086)) (q (w 0x188268ac9c51a0a 0x27c31040a5814a 0x2fe42c380a5030e 0x2fd204fc1f703e2) (w 0x27c052c2610322 0x9d468a81fd0636 0x1be438c870d0e8e 0xb0c0c3409f97ca))) (q (q (w 0x7c4051809d04c2 0x18e4662858517f2 0x126424d809f0532 0xebc5f286f909ae) (w 0x3454052821a813f 0x1d1c13a82910276 0x1be438c87150e1a 0x18e42c281f0814b)) (q (w 0x86e17987790422 0x276051809d030d 0x33142c28bf903e2 0xb2416182c70c72) (w 0x29414c821b0e8f 0x27c1d683cd0796 0x1dd41d78be50ede 0x10c05c86f90e82)))) (q (q (q (w 0x2a60548d10813f 0x1be438c809303da 0x8d40c88a488127 0x4ec399809304c2) (w 0xa4c04286390d16 0x1c6438a870b033e 0x32a2049c0b90df2 0x32f45fc86f904c2)) (q (w 0x11ec02186f70e4e 0x24c6358833087e 0xf9c1f783610ece 0x27c26684bb19ee) (w 0x1bfc37c8abb1a1e 0x11ec02180b901be 0x374419843f0cba 0x8dc05481f48127))) (q (q (w 0x18e425086910e66 0x337c0cf8293010a 0xe1c606832919fa 0x1c2c06e843f0712) (w 0x1bdc39386f90e32 0x21605c804301be 0xa4c14a86b10b05 0x1be438c870d033e)) (q (w 0x27e05c804317ca 0x1d0468a82e90435 0x29414c87470df2 0xf1c1e48be5013e) (w 0x2b041d583ad077a 0x2aec049845d010a 0x11ec05c804301be 0x374419843f0cba))))))))) (q (q (q (q (q (q (q (q (w 0x8041618cf0810b 0x135c68180630936 0x324c67b8cbd149a 0xd541ad832b159a) (w 0x1d0438c870d087e 0x1a941d74093834a 0x1df4535877f17ca 0x1dd406f80dd08b6)) (q (w 0x984590409f9576 0x27c0d28cbd17f2 0x1dd437b87270126 0x37406f86f91576) (w 0x11ec021817f010a 0x10fc15488330172 0x84c59040a58cba 0x27c0d28a411a2a))) (q (q (w 0x1dd437b87270126 0x37406f86f91576 0x11ec021817f010a 0x10fc15488330172) (w 0x2fe204fc0a50cba 0xb1c46981f3013a 0x9d414c8a310586 0x2140d28093013e)) (q (w 0x1be437b87750e4e 0x5fc06e80df1576 0x11ec02182a90172 0x3354419843f0cba) (w 0x337c3b38cb0810b 0x117c23081a5078a 0x197421f827310ee 0x7b41ca409386b6)))) (q (q (q (w 0x1cca04fc8cd013b 0x912052c1f10386 0xf1456040a98482 0x1de2109c45f08c2) (w 0x21da10dc4990592 0x27a11bc0df0346 0x135c3bc83bf059a 0x3743ba845b0932)) (q (w 0x233411a81f4813f 0xec43488b670386 0x27c22e83890652 0xd54139843f033e) (w 0x8441c481f6813f 0xb2410d82f308ba 0x9cc21f809f0532 0x33bc22e409f81ba))) (q (q (w 0x18e404f8cf70d12 0x1d0421f8273181a 0xf1c358409f86aa 0xb1e11a87328553) (w 0x2ea415582cb02ad 0x2fe4051826104f2 0xf245f28cc90396 0x1be422d8ac10756)) (q (w 0x55e31886a68147 0x2afc04243898556 0xeb65c0845c810b 0x9dc3498ce70535) (w 0xf3621f877319be 0x130451a8abb08c2 0xeb41aa843f096a 0x20cc23d80430cba))))) (q (q (q (q (w 0x130c1d6449b887e 0x10fc23d865d0936 0x2b045198c4e875b 0x18e468487668937) (w 0x67c3a282f30592 0xa6c14e87570eaa 0xb260018277066e 0x7cc13a82331911)) (q (w 0x68c11b8cf3053a 0xb245608a330936 0x10c46f865d08b6 0xeb4419843f08f6) (w 0x75a164c4c1096a 0xa4c09d81f11a26 0xb340c3449b84ea 0x126c31c8779059e))) (q (q (w 0xa4c1008bfe830f 0x2fe40fa81f703ae 0x1c0c38177031a 0x1bdc39386f90e2a) (w 0xfc43b3810f0172 0x2e437f882d07de 0x341a0c3c47b0086 0x1be413a829304c2)) (q (w 0x186a130c6f70e4e 0x18e43bc81ff19ea 0x1bfc3b3878504c2 0xb3465042618172) (w 0x9cc31c87790436 0xfbc0c3876704c2 0x1bfc51a882d07ce 0x118405c80df1576)))) (q (q (q (w 0x237c32e84b50592 0x20cc21f847b0086 0xef429c4187875a 0x117405c80df1582) (w 0x10c32e818708be 0xeb4419843f08f6 0x2eea0c3c17f010a 0x37c55d83e7077a)) (q (w 0x130c22f845d0a72 0x11ec02183ad030e 0x5fc21f865d1066 0x2f5a0bfccd5010a) (w 0x34143ae88d316e2 0x1c0437f8d150e6e 0xcac10c827704ea 0x1dec14e82970666))) (q (q (w 0x61e32e81a508c2 0x9945fc810f1979 0xf9c1f783550c42 0x2aec22d8a3514d6) (w 0x37c06b86f70e4e 0x11ec4198043030e 0x290210dc1a5087e 0x10945b88bf919b2)) (q (w 0x69410d8acd0a72 0x2aec3ae80d701be 0x10c042817f030e 0x3354419843f08f6) (w 0x1f3452587f2810b 0x61e1ae83cc82ff 0x86e194835d19bd 0xec423f810d1575)))))) (q (q (q (q (q (w 0x35c21f83290436 0x3302130c5190a26 0xb26086847f007a 0x146428983b11576) (w 0xb3e19882cd887e 0x15ec015c02b1699 0xf36086847e875b 0x9dc4618701030e)) (q (w 0x10fc14b829b0346 0xa3c31c43f18762 0x17ec11f876703e2 0x1da43c1825f0c3a) (w 0x1cf417082e70e72 0x26bc1f883b11966 0x12741e2843f0a32 0xfc621f845f08c2))) (q (q (w 0x271c4498ba717d5 0x1fd43ea86950cfa 0x984461849b8776 0x13f433685190a26) (w 0x1fb2250c0df01ba 0x1c2e3fa85838dd6 0x144c22e849b1965 0x19b438584a10a32)) (q (w 0xfc406e87f30fde 0x197428484fd087e 0xb9c14b43f1810a 0x146c1f8449b833e) (w 0x9dc38043f1810a 0x1dec14e833316ae 0x14640d2845f08c2 0x197416784a1887e)))) (q (q (q (w 0xb3e21f81a50592 0x293424b8c1309ad 0x1be43ba82cf08ba 0x37406f80d71576) (w 0xfc40d282c90942 0xb3e042843f0cba 0x1dc423f81090de5 0xfc61e284d70c3e)) (q (w 0x1d9a30fc1090181 0x70c31c83f30b1e 0x2d9c3b480930762 0x1bfc10987010afa) (w 0xb840a5861f000e 0xa6c24e8b6f046e 0x117c23083c504e6 0x21dc0cf843f0cba))) (q (q (w 0x61c084847e800f 0x141c60988c30df2 0xf1400383f10a0a 0x8dc22f8461093a) (w 0x10fc1398b6f0cba 0x24e0e58be4800f 0x1464130847f055e 0x35c139843f021e)) (q (w 0xabc04f8092830f 0x9cc21f810f08fe 0x24e06b86f91576 0xab40e586cd1741) (w 0x146c049409f855e 0x19740c3845d075e 0x1c55d877501ba 0x9cc5b78237010a))))) (q (q (q (q (w 0x21428482cf087e 0x293424b84d6800f 0x61e0c3845c8127 0x3740d2843f0126) (w 0x32e2049cabb0eea 0x24c2828c13146a 0x21dc06b8abb0df2 0x8dc5b78007034a)) (q (w 0x10fc32e82cf04e6 0x14641d84007810a 0x84e13b87010127 0xcdc2c781ed0725) (w 0x31020f6c7570eca 0xa6c5c3847f0a32 0x133426189490426 0x10fc230849d08be))) (q (q (w 0x97c0fa42138cba 0x230c442805f038a 0xcdc3a88cd2838b 0xe4020839303ea) (w 0x7141f683e908fe 0xb3e164819f04ea 0x163c19b87550ecd 0xfcc01c80410726)) (q (w 0x71431c847f07d2 0xa6c17186a3170e 0x84c164819f059e 0x117c26684c31292) (w 0x197421f8461093a 0x8cc644872e838b 0x7dc31a827505d2 0x5c14e829703e6)))) (q (q (q (w 0x13340e280010346 0x197422f8461093a 0xf1c16641c5887e 0xa44318845b0d5e) (w 0x133416642138526 0xa4c109845d0467 0x84e0e2843f0cba 0x2aa148c2950d61)) (q (w 0x19c23f823d02f2 0x341465e836703e2 0xb8c17487371a2a 0x1c1437f82910532) (w 0xf2437b87270de6 0xcdc1d583bd078e 0x2aec3ab875d04c2 0x10fc10980d701be))) (q (q (w 0x2ae0e2845b0cba 0x8f606f82611185 0x155c31c868b19a5 0x163c19b874f0ea2) (w 0xe4020839303ea 0xfb41f483f308fe 0xaa421f80df047a 0x2ac1648295196e)) (q (w 0x197421f821308b6 0x2ae0428007038a 0xe42049cabb0125 0x61211ec35d00be) (w 0x4ec12e82350322 0x1d8431c868b110a 0x1141b1803f03ea 0x1c5c086847f007a))))))) (q (q (q (q (q (q (w 0x10fc67b83b10e36 0x133424b84c30cba 0x8cc0cf80930a32 0x2ac22e8497099a) (w 0x19740e280d70426 0x10fc0038949010a 0xb2416684a0807f 0x197401f81a50b36)) (q (w 0xfe0038085087e 0xfa41f9870103d9 0x18e423f8c410212 0x130c26686a3170e) (w 0x118443b849d0536 0x197411b894908be 0x24e21f827316de 0x33da055c1cb0b1d))) (q (q (w 0x35c09dc6f90a32 0x10fc1398b6f0126 0x2140498187046e 0x2dbc32e8237000e) (w 0x24e01f843f04e6 0x70c46982351199 0xb8c17486ff0e6e 0x69443b829901ae)) (q (w 0x9cc11b8b6f0126 0x10fc32e8007007e 0x30201fccdb000f 0x2f02049c135020e) (w 0xf3209ac6cb0bee 0x1d54391418786ba 0x1041c98ccb066e 0xfb41f4847f0072)))) (q (q (q (w 0x10423f40398002 0x1c8c1ae805f1996 0x401c875f1186 0x11fc1b18caa8073) (w 0xb2411e810d178e 0x1d6406a80db19d2 0x1d7c39d8cb30e46 0x22ea0e2c45b087e)) (q (w 0x7b628985190072 0x84e0f6827b0125 0xc1968cdd06cd 0x32cc39d82130eb2) (w 0x43c28c847f0072 0x117c23083c5093a 0x2e8a001c43f0cba 0x84e17b86790c12))) (q (q (w 0x1fc2119c10913ad 0x84e338885f0426 0x8f613d8c2f0465 0x7cc1b382a708fd) (w 0x1c0400e832d002e 0x10fc3b3823d0c72 0x5c0f9423d8a2e 0x5e5df8701003a)) (q (w 0x97600d821b17c9 0x28c0be818319fd 0xef41e482b11992 0x7b410d81cb06c6) (w 0x331c3f680d50426 0x10fc087847f0f9a 0x13f428d85190a26 0x1a4a130c0030036))))) (q (q (q (q (w 0x230c05e8233061a 0x144c28c851b03da 0xa4600d810f08fe 0x1e7c3f882651849) (w 0xe840cc85c900ba 0x1f9c214854f073e 0x1c2c26e87ef0772 0x98414884ed0652)) (q (w 0x11fc3fa87ed06a6 0x146c32e843f021e 0x98619384fd0006 0x12cc0e284cf198d) (w 0x19743e6826108ba 0x144c28c851b0006 0x332a001c7f3087e 0x9860e481c5807a))) (q (q (w 0x4440e481c508fd 0x6f20e2c71f0dee 0xc01f42918bda 0xa9e04280070527) (w 0x32ac13c872119a5 0x86c3ac8b6f04c2 0x6c21f81c504ba 0x7a434f82a6838b)) (q (w 0x2efc52d80e08437 0x214284821a84bb 0x1424042421b83d2 0x5340c2426183d2) (w 0x7a401f41498292 0x181412f8622807f 0x98c31042a78c36 0x70c18682a98e6e)))) (q (q (q (w 0x2efc11983871786 0x26bc0f688c30f1a 0x144c28c851b0036 0x11fc0f48085000e) (w 0xb3621f803f021e 0x146450680d50389 0xef4087847f0a26 0x98400182cd078e)) (q (w 0x1c01f845b010a 0x71621f865d03d2 0x1a8439b82630c39 0x2f41198639061a) (w 0xb3e3458a16859b 0x38219bc26319d5 0xb3c39b8337059a 0x1e3412e8bc30386))) (q (q (w 0x33dc4d787130ec2 0x146400184d1099a 0x117413080070a36 0x197421f803f038a) (w 0x3462001c1e9010a 0xf240be81830146 0xac415a847f077a 0x21421f810f03da)) (q (w 0x7a40038a5b178a 0x11740e58bbf12ba 0x257452d8bc509a2 0x10fc01f81cb177e) (w 0xc0f480070cba 0x1c04282610526 0xb3c154400383d2 0x2f0c1b38767070e)))))) (q (q (q (q (q (w 0x1d6c00b81c30396 0x11fc67b83b10f1a 0xe40878519135e 0x86c3f9845f099a) (w 0x1974001849d08c2 0x7a40428007007e 0x72c11e40a3887e 0x33dc3af80170eb6)) (q (w 0x28c28b8687199e 0x118424e84cd0072 0x10fc3f9803f08be 0x7a400380850cba) (w 0x213a001c0030436 0x43460840398986 0x11fc11a8caa8147 0x2544d0810d0292))) (q (q (w 0x1d8c442875b0df2 0xb243988638812b 0x127c63c85630abe 0x158c04a86b08293) (w 0x1d8c37c82c90342 0x1c0a485191432 0x36c06a81e9010a 0x11740018acd0b36)) (q (w 0x25632e8a19087e 0x22120a4cc4305dd 0x28f20c1cce5147a 0x60c61041c599ca) (w 0xb24608847f07da 0x1ac434585630bce 0x1c0428cb70d56 0xccc566859b03d2)))) (q (q (q (w 0xc32e843f08ba 0x18e434581488307 0x1405e8c210aaa 0x1c4c3a2847f01c2) (w 0x28e3b183b10146 0xb2431c80bd1789 0x127c63c85630abe 0x2f428c80a2817b)) (q (w 0x7a404280070306 0xccc566859b012a 0xc32e843f08ba 0x29640014095909e) (w 0x612051c09508b6 0x61204bc191012e 0x18c0fa80a1014e 0xb0c51880971322))) (q (q (w 0x1d1438d82ef0402 0x29d4610870f0e5a 0x2e405d847f07da 0x21424b843f000a) (w 0x15942aa8635099a 0x116c352856b0342 0x1c04a84c309a2 0x25e001865d03d2)) (q (w 0x38438885190e69 0x28c3528a25012e 0x133404284970cba 0x7a4003800309a2) (w 0x8ec56e4097812a 0x287c0f880a1847e 0x185c1ca40a38d0e 0x9f40e28736814f))))) (q (q (q (q (w 0x159c35085e70c72 0x17ec4ac40b98aaa 0x28b466140bb838e 0x158c05d88850d16) (w 0x30842aa80b90342 0x125c3af810708fe 0x13340428519000a 0x10fc04b84610656)) (q (w 0xc32e81e9012a 0x32ac67082a68177 0xb24086856308fe 0x1be43c6876b1342) (w 0x1d8c3af87350eb6 0xc1958333087e 0x21424b80bb0a32 0x10fc04b8461099a))) (q (q (w 0x19740f480950986 0x1aa42b180b88177 0x9f405f814908fe 0x7c205cc5550c72) (w 0x32f40eb806704ca 0x2fc31c85610146 0x1405c8c2108fe 0x9fa033c75f0d0e)) (q (w 0x158c31c86a9058a 0x19c38082c90ac2 0x323c39687090e8a 0xcac05d85170d0e) (w 0x133404b84610666 0x10fc04a849709a2 0x7a400380850cba 0x144c61040678006)))) (q (q (q (w 0x145df81cb012b 0xc0338acd0b36 0x7a404283ed087e 0x68416381f4812f) (w 0xb2401e82790562 0x2f143898b6f0392 0x2f4c23f809701c2 0x10fc22f845d0666)) (q (w 0x19c0f480070cba 0xc3444240978006 0x28c0d08a568147 0x72c1f68c210656) (w 0x2efc119847f0386 0x197421f80050212 0x125c00180670b36 0x4ea05cc1e9010a))) (q (q (w 0x7a4042843f0592 0xc19980970172 0x7a409d80848177 0xc19980970172) (w 0xfb418980a2817b 0x4440e4847f0562 0x10fc05d81a1017a 0x125c00180670b36)) (q (w 0x2ee0f48085012e 0x19c2cd80a30f29 0x296c0e185190006 0xb242f38635178a) (w 0x125c003856b0ad2 0x25c05c81e9010a 0x19c21f80bb08c2 0x1c4205ec65d0006)))))))) (q (q (q (q (q (q (q (w 0x2f4c070847f197e 0x2ec23080bd0032 0x10fc04b84970172 0x7a400380850cba) (w 0x25e00180670b36 0xb3c052cd050149 0x2e637c855f0bce 0x1aba052c6f90149)) (q (w 0x159c052862d05da 0x29616480b91a1a 0x166c2b18c790ec5 0x36c05286f9010a) (w 0x2b3422e898301aa 0x19740f4809709a2 0x2e60338003087e 0x2ee32e84d10d61))) (q (q (w 0x54c68c82350711 0xfa41fa80bb029a 0x1be439981c30172 0x158416781a1010a) (w 0x35406d80a50ac6 0x11740f48acd1306 0x19c04b84d1087e 0x2dba05cc65d0006)) (q (w 0x2942b180b902ae 0x2b3422e80d501b6 0x10fc04b84d11306 0x19e00180670cba) (w 0x11fc0e583ed0129 0x10fc0028109177e 0x14642898762800b 0x144c05140958662)))) (q (q (q (w 0xfb46558235012f 0x268423f82b10342 0x1be408881c90592 0xccc00280950eb6) (w 0x1974566845d0662 0x21401f8003087e 0x31bc65d400583d2 0x15544e889a114a2)) (q (w 0xe001865d087e 0x1f343f982130fe9 0x19c27e80070fda 0xfc00182610966) (w 0x7a40428005092e 0xe0f480850a36 0x1b141f08c070be1 0xbfc34a867102da))) (q (q (w 0x1e5b78bf6800b 0x1a01fc27316dd 0x2aea003c2730b36 0xc42b4067807e) (w 0x10fc003886e810b 0x2143e6884f0006 0x1e28c85130fe6 0xb8c39983131095)) (q (w 0xfc5b486f917b6 0x1f3406b886f04e6 0x10fc22e801b10ae 0x1c3f980030cba) (w 0x22642a64007909e 0x117c06e87ab174e 0x142438587ed053e 0xc32e843f000e))))) (q (q (q (q (w 0x10fc033400789fa 0x216318829880cf 0x75204ac5cb164d 0x21435540a58b0a) (w 0x2ee1ae847e8173 0x2f60818b8f08fd 0x2ea070c5f50dc9 0x27fc35e40bb8222)) (q (w 0x526001829e8277 0x53633a81b50129 0x165c18982e90145 0x54e1d880671096) (w 0x1eaa0c1c5090fd9 0xc4374185832a 0x125c28c81528323 0x5240c88007099a))) (q (q (w 0x1c9c052863882a7 0x35c03386f70ef2 0xc341e2846101be 0x32cc157847f0626) (w 0x54c28c810f1096 0x14c400384970006 0x9cc21f803f0306 0x19e0a4865d0322)) (q (w 0x1c7431c8561035d 0x187c38086f30ef2 0x74170814b05ce 0x134443b829b08c2) (w 0xfc139806701ba 0x197421f81490322 0xe00384970006 0xee2003c4050dbd)))) (q (q (q (w 0x10943cf406789ca 0x2960c481930a7e 0xe0018abf0321 0x128a0a5c10f0f75) (w 0x13143dc41538d12 0x71660583248307 0x26220f6c5fb0c41 0xcb460b4201821e)) (q (w 0x86e47d82a28427 0xa6211ac5ff0da1 0x17fc30e423d842e 0x9861df838e84bb) (w 0x6440a489450005 0x52618f8b608007 0xe820c8cbc90aed 0x166213ec42f067e))) (q (q (w 0x6cc45a427f8aa6 0xaa602e89708527 0x82a15ac5f712c5 0x17d42ca42c78bda) (w 0x287c12e42cd8da2 0xcc63318c1c85df 0x17ec19bc1cf0b15 0xe1e2ef8c2a86cf)) (q (w 0x2f7a1c4c66308b9 0xd3c45f43ab8c5a 0xefe2088aa0875f 0xf2630386791745) (w 0xee21e6c36f0771 0x9ba1f4c4dd09da 0xd6c45343ed8bea 0xdfe303837e87e3)))))) (q (q (q (q (q (w 0x173c0db83450aed 0xfd60db83451792 0x188224bc01d1385 0x101c1d0449d84b6) (w 0x128665a8538893f 0x22f226bc1ab1109 0xd4c1f644e583a2 0x157e2e7898a87db)) (q (w 0x99e13482670415 0x217a134cc51035d 0x1d0a2b0c4f1119e 0x106c6594565842a) (w 0x19e27c80668b0b 0x26422bec1a30af9 0x10244e344218842 0x11f22cdc6950dc2))) (q (q (w 0x1ca4669461f821e 0x1e42349ccbd03ee 0x226c3bd46a18936 0x19ac57246af852e) (w 0x17fc2fe83aa8d97 0xeae18886d50da6 0x19b42b982910af1 0x1b362e187c48523)) (q (w 0x1f02100c20110dd 0x170c3e347058b86 0x1c362da88168e13 0x252387c6090b29) (w 0x2afa04ac345036e 0x257a389c4751796 0x18b44a3424b8496 0x1c5e2d4881e8e2b)))) (q (q (q (w 0x80600185c30401 0x19e410588ed0e1d 0x1c6619e88c88e1f 0xa2432b84530772) (w 0x3c1498aeb0e1e 0x157c33c8559012a 0x16a43f787f10cda 0x8043fa86950b6a)) (q (w 0x170c3df85c10fce 0x28fa04ac0030b3e 0x8bc0b142018b4e 0xa4e30789128513) (w 0xa62163c699058d 0xf4c44545a78afa 0x1b0416386c28e1f 0x166c14942c7919e))) (q (q (w 0x1c6e16983028527 0x23ba387c70f0d79 0x18244af471f80be 0x1c9e2fc8c588e47) (w 0x13e4218808b07c5 0xa6219ec5eb067a 0x3bc145472f833e 0x1cc625781428517)) (q (w 0x279a39ec05f03e9 0x14a45dc4741805a 0x1d5633f8a528e8f 0x23623abc67515ed) (w 0x19a40d647698cb2 0x1dae2d88c24835b 0x31323b7c67d1829 0x199c63747738b7e))))) (q (q (q (q (w 0x1de633289348eeb 0x25b2049c4470125 0x1ec1fa47958cc2 0xfd62878ae680f7) (w 0x2da2163c66d058d 0x19dc5db47bb8cca 0x1bee33586fa8f83 0x1aaa3e2c6651249)) (q (w 0x73c5d547c78cb2 0x215e3338568909f 0x226244dc66714a1 0x49c05e40a5814a) (w 0x1d5e3ab8b08817b 0x1f1245ac5a5175d 0xcac4aa47c585d6 0xc9c1a9839e9187))) (q (q (w 0x23661fd85929193 0x22ee20d80611175 0x1af2476c30b1845 0x193c15b43d787ae) (w 0x22ec1c849138c8a 0x181245dc5c5071e 0x1c4098492598ae 0x1ea606e87a8926b)) (q (w 0x3a382c5c10e09 0x160423d494986ea 0xbdc4f2820a8b03 0x16d438b49558ce2) (w 0x192c31f86c08e2f 0x257e2d487fe92bb 0x8d2357c1a50d5d 0xec0eb49638c62)))) (q (q (q (w 0xa4401782208077 0x15642e4834110c2 0x25b619d83b883af 0x241c4c4c02f08d5) (w 0x1e6c426498b869a 0xa723cdc66f0d2a 0x2732349c69304ea 0x128629c84a1088a)) (q (w 0x175c4e1c5bd0ef5 0x27461858234938f 0x21824ebc1a31979 0x188a430c5590b92) (w 0x1e624f2c217041e 0x241a0edc1db0d02 0x2f9a3ccc559036e 0x8d42b48567078e))) (q (q (w 0x18c431a828f1216 0xa3e14b829d04ea 0x279e17082e70e6d 0xada4ffc3cf06a1) (w 0xa6a506c893050a 0x19a46024a1784ea 0xabc0228480944b 0x320c5ec4a2d8222)) (q (w 0x192c34282cc9463 0x170430d42cd8c8a 0x1a144bc890e9467 0x1a1452f864b0c9e) (w 0x25e61a383b8921f 0xee251ec1df121d 0xb541814a3f827a 0xb401380ae9493))))))) (q (q (q (q (q (q (w 0x11f2528c3511497 0x17d409d4a53888a 0x1bcc38880e28277 0x18842f18c7c81c7) (w 0x1d8c669841b0c46 0x1be408689ac8bc7 0x1c462238c30821b 0x295e18a81c31199)) (q (w 0xa3a52cc4c91109 0x152a147c271167a 0x167420889790812 0x260402683950baa) (w 0x45c0f1813100ba 0x11ac19383850d02 0x16e206805a822f 0x26e42ea837b12f1))) (q (q (w 0x2a5a166c697059a 0xb3432b86c50ab2 0x1a0433782b70616 0x92c05642cd83c6) (w 0x82c4c0879f0132 0x15b43df874d0e82 0xa143628a970bda 0x19bc166864f0ca6)) (q (w 0xc9c1c284e90d02 0x1a844e882b68497 0xa6c3df82710c62 0xdc340824b05be) (w 0x1672125cb4303c6 0x1fba02dc37b00b6 0xb362eb85eb1386 0xb7c14d89630d41)))) (q (q (q (w 0x16c1dc82cd0d8a 0xadc096886f0616 0x193432a86510896 0x34415287f50496) (w 0xdc15d80f30f56 0x3dc32f800f03c6 0x19bc34084e901ce 0x170c147424b8256)) (q (w 0x126c3f781a5144a 0x1fd43f387bf03ae 0x78c15d865f0d02 0x3cc3d580d1001e) (w 0x48c12580e701ee 0x1d344ce811683af 0xa9415d886f0e0a 0x1d343cf4117870a))) (q (q (w 0x4c443781990497 0xa9408b800f004e 0x112c226865109d2 0x9e1108327134a) (w 0x1bc19d805b0771 0x16e34081e30fce 0x16c0078c190fcd 0x194411084e9004e)) (q (w 0x9e4d2844b089a 0x11f402dc51b0fe9 0x269421e80270206 0x9e3e687ed03ae) (w 0x9c3ea8bcf0fe9 0xf3c1ff83b8804f 0x27c11d8738822f 0x4245df82330e22))))) (q (q (q (q (w 0x197c503857d088e 0x21dc2cb821504e6 0x44608889fa813f 0x4d204fc273013e) (w 0x8cc0e484770dfe 0x2ea45338d0b055a 0x281c0d1809f061e 0x27e139865f10ee)) (q (w 0x4d619382df0efd 0x6940ebc9431369 0xa3e06889b68467 0xb3633786af0efe) (w 0x6943bf8309052d 0x34c06c86fe8613 0x3640d6447793ce 0xa5c13b8a2a8adb))) (q (q (w 0x138422584688c9f 0xc4c64347418cde 0x9cc5d24943945a 0xa3e147877c92c7) (w 0x267610282070641 0x213444583d908d5 0x1df24dcc6950cde 0x44423b49c3864e)) (q (w 0x27461398a5710ee 0x11c24f3c64d08d1 0x22a24fdc57b18ce 0x26dc53148a9821e) (w 0x69c1978568936f 0x13cc1dc41a78b7e 0x3e44dc456989c2 0x24bc5244a2b89d2)))) (q (q (q (w 0x217c2258b2b10b6 0x1c6a524c66f09d2 0xffc596883f10b6 0x149c5c58549032a) (w 0x7841bd859c94bf 0x17044af41e18c16 0x182e095855086f7 0x57c38d8c0f0525)) (q (w 0x13a4337885f0f36 0xa4e29383c882bf 0x1c440718ccd19d5 0x141c52b89d11a16) (w 0x2ad21e4c2730222 0x1c6e2368131089a 0x213416f85d703ad 0x1a540d2866f0d82))) (q (q (w 0x1c6e60c871a83af 0x3cc38d8c190225 0x19bc0c587ab09ee 0x7ac5cc495f8312) (w 0x135a100c65b0402 0x27462aa8a411486 0x169a520c18b0f71 0x9cc0888711061e)) (q (w 0x444561857c8b4f 0x9cc38885a70532 0x290e0c587aa8b4f 0x1fba531caf90fcd) (w 0x175c36682df0466 0x8ce3e887bf0f9a 0x7c2535c94510dd 0x2b6c01dc1f70076)))))) (q (q (q (q (q (w 0xc4439c81a104c6 0xb343f74a759152 0x19343df87cd05be 0x1b3433782330d7a) (w 0xf6407c846a8467 0x1fd434a884d1116 0x17dc10042cd8cde 0x1cb453a42019336)) (q (w 0x196c4ee853f139a 0x62c118c5070462 0xb343f789550bae 0x1b345ad82fd0f7e) (w 0x14fc30982309117 0x1a14367818b0a0e 0xb34283888b0d7a 0xbf43f787bf12aa))) (q (q (w 0x1b34337823316b6 0x8ce521853a8463 0xb3625984f70a12 0xa3c35742318462) (w 0xb34360428f8cde 0x19bc3fa82cd8d2a 0x1f3407c89b685fb 0x1b042eb864d051e)) (q (w 0x1fbc32d866f0d86 0x12cc27b8232851f 0x1efc17e8507051e 0xe82118c6cd0462) (w 0x27d403f843d132a 0x44406c87008467 0xa3e38882730b2e 0x17d40b089cd0faa)))) (q (q (q (w 0x1e6c29f82df0c3a 0x14ec25c884d0bae 0xa3c4e642fd8b86 0xc0c1608884851f) (w 0x97c13181450f36 0x14fc20b8bed05fa 0xbf63e6853b0972 0xa6408881a301c5)) (q (w 0x197c38882730b2e 0x19f4449859a9117 0xb7c04a888a8b37 0xee42cd87d50f9a) (w 0x1a7c17e8b8d092a 0x105c5f6853b012a 0x21342f5879b0a7e 0xbf458e87e685fb))) (q (q (w 0x1f3217ec7f51566 0x142417e459b96b6 0xbf65c182310f7e 0x1a446118c9f0e6d) (w 0x111425184a10c5a 0x53c29c841f051e 0x1bfc0cf8597028e 0x1c4437b87590e02)) (q (w 0x44432f82990346 0x1b920a3c5c304e6 0x17d411c860511da 0x14d43c6861b0c46) (w 0x51c37f84fd0a0a 0x68c088859701a6 0x170c32f82730532 0x8e638880e2828f))))) (q (q (q (q (w 0x4440d181470a12 0x25413985970532 0x197c42685d705be 0x257c20f87e6828f) (w 0x1f540b085f50c36 0x175c3cd85c3028e 0x62c2cd4147909a 0x51e3fa8147051f)) (q (w 0x51c250c4f71485 0xb320a3c7bf05fa 0x1b020a3c1470cde 0x51c3fa42cd93ce) (w 0xbf63428a54828f 0x1d041d083cd001d 0x1fc59282331832 0x10443cf87e70682))) (q (q (w 0x14ec29f88e70966 0x14d628382339566 0x77c487813b0b39 0xd6c3f885590d02) (w 0x3cc20f8bb106a6 0x1eac3f384f7058e 0x141c337818b12be 0x141c32f85a70faa)) (q (w 0x1efc2e1853505be 0x167209dc231028e 0x5c23881c10c92 0x15640308395064e) (w 0xd742fa87f10df2 0x1d8c1d8835306b6 0x1f9c1fb8bb117b2 0x12cc26484b9163a)))) (q (q (q (w 0x1c4407c855d0a72 0x10f455840178a0e 0x14d409d828e858f 0x20aa09dc231028e) (w 0xf22147c9470c5e 0x170c2d3809f052a 0xb3204fc65f0a0e 0x72c64c42cd8cde)) (q (w 0x17d42e4836c8793 0x251c36783b90fe2 0x17ac32286850d2e 0x12cc36186c112ba) (w 0xdb6559853b0fce 0x1eac531841f002d 0x27c3e6875701f2 0x82c3f88a3d0faa))) (q (w 0x19343428699128e 0x1a7c36186c10bda 0x170c283866f012a 0x19bc283836d0942) (w 0x8c40a3813b0f7e 0x2f 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,6980034645),(2,631425893006340754539971584148),(3,77380661420849020725223623),(11,9445872493554278604887),(19,76776124638478873618284631),(20,66800826099900788803485832),(21,98967322140813),(28,563003285574426644),(29,727940178934492593807220351012),(31,391858251249393671),(40,13825794191),(45,17046429783),(51,139103053660317),(58,923348437818286213),(61,9298190447976543060101),(66,554006529867948068),(71,108313439240333),(73,391840657318248467),(74,16979255381),(75,235234904478833254124061311020),(78,31435023117832311015792677),(80,69827377356839),(81,27203708975712865108738092),(82,10805813342),(83,4095645598861505208328),(84,33247747683392912806502438),(85,4058752127206894788649),(92,4612208486565724725284),(93,391858252457369607),(94,8560194581488607092818),(98,108312298430598),(102,100067639189659),(112,1153061707239112815),(113,3099179116718851145732),(118,117110136283270),(127,1044949476249747589),(134,14647138180724011712516),(136,391843407506776071),(137,12282159236),(139,131406270963909),(154,7268868402552519434281),(158,9224371956933029240979),(164,633902378470293668717298966711),(165,47832245796887),(166,1040457421158785193),(169,4612109407376003186714),(171,563013732344234035),(172,102265387180181),(175,42540468506038256411704352203871625365),(176,9445881522748464226476),(191,6567824606745649446964),(193,9371648620262064889941),(194,15100813340),(195,47834259333127),(199,436899746758762513),(200,623991905946860888497117528197),(211,4280099542543949438981),(214,454892702778163205),(226,2535568626940742380267085696106549),(233,17531416839961858464342022),(235,42540468506030397766196606320041697321),(237,574474002033391393988452622470),(240,9076838540037728886919),(242,105014636109975),(246,468430991464464431),(256,572016533216993321),(257,220455974060076),(265,27203967239142594794635270),(269,73751153519583464705466516),(272,1139534415078654100),(273,73752924623199418436657316),(274,6383316631413488566420),(281,76473007658731107527614496),(282,69827176153135),(283,382836208453361669),(284,232759024621528827622867386372),(286,4280135550448905371693),(288,30239925592079),(291,7047444454062500708488),(293,79169736704041),(295,9408979012007419617453),(297,14315051745353585434628),(302,572016533283668015),(304,3837341644433029382212),(307,102266461036689),(308,30225285519868054475153412),(309,97318457409577),(310,11879645328),(311,1071984270166769830),(318,8301958181607116439685),(319,9076843046385531273315),(324,71635791567149200395419796),(325,8117414157133615865989),(327,572013783833829449),(328,626467786025566774630070681732),(329,1148557008704381135),(331,32988905898004),(335,426024),(339,906210193905181372408134221865),(340,617050328453906449),(346,572024779621326918),(355,116008610938967),(356,3837314625581896466439),(358,9445872497405590012092),(359,4612208489865736052791),(364,9335097462319832735908),(365,9076897086833086128283),(375,572024230133956655),(379,139100905971886),(382,9445872510600198709357),(387,138551150149788),(388,66498778860209895488528425),(392,8523595835),(401,17047216310),(402,4612172464368527114300),(408,563003285440184340),(410,11953868506667541897220),(411,4058752127208773836847),(414,9335083938325132976273),(434,12027664488512367419431),(435,468430992672481327),(444,123709488226439),(445,15436677225),(447,77077839584549018143350918),(451,4612176960270029504558),(452,563000536661114948),(469,314471832664633096647481999396),(470,604186074244249544311061151885),(471,5111771404985539376773186914418820),(472,224306412503116),(479,941361730507317316),(484,4685941425714630156329),(486,981896882443313287),(491,77380587633871627314897093),(500,139103322218702),(502,1044962118283944007),(504,572013784303591497),(506,8523620369),(507,69824827482185),(528,3837359656632179826705),(561,414377900465750036),(562,50583239688212),(565,120960574849172),(569,9445872501804441968788),(571,2250741493063529701382),(578,67708074096648892068585638),(581,122060220711062),(584,1013428127551529110),(587,3136216737647807332357),(589,238715522013962260),(590,97314161885264),(591,7674777890300112265352),(619,250091091644622525645818544165),(623,123709890871453),(626,255033179546521786635035754500),(683,213861857525859),(687,9408879935013365555335),(688,9408979022453115568285),(690,4575067281746162917404),(692,139103053717710),(694,454892702778236933),(699,1062977070777794724),(702,314454301432251563378183651334),(704,4095650118955552137298),(705,141304359002208),(706,307038147393944825487071715356),(715,32989040254996),(717,139100904914972),(725,56631426146377),(753,980486898346122076380306292777),(773,1153045214430625941),(783,51682885648439),(787,3726625148993387438100),(788,68725651431484),(807,1703910595355922367403968960954374),(841,19275915562036150399151205651964821510),(848,287220224957064503152223617030),(855,633901772789241148365995319316),(865,1153060608667254972),(867,1148536116574019782),(869,4501446953483360460853),(870,15302197353),(882,1153061708313116862),(883,9298185943824139460677),(889,213856219611140),(890,572010484694515741),(891,216055242866692),(892,218254266122244),(893,414377898519330836),(894,213858904293420),(895,222652312633348),(896,224851335888900),(897,4280131071041755308100),(898,13423149161),(900,126455112343654),(901,141304223744096),(902,125359358812256),(903,77380587633871626778149073),(904,51682885427219),(905,1143967637505220663),(906,69825901387870),(907,15436906601),(908,76473561146694288360972489),(909,73752592523262044146942100),(911,436889300727308295),(912,3252517),(913,9408884439714383716527),(914,3350821),(915,4095641104608263618604),(916,3252519),(917,30829305680793252013326340),(918,3350823),(919,4279914870218672152617),(920,122608030015634),(921,217707194990636),(922,213861052039244),(923,222105241501740),(924,224854020571180),(925,216060075294796),(926,3837251556495415623687),(928,139102919499972),(929,4575067281746162974748),(930,3350845),(931,1148538315932745878),(933,3350847),(934,40136738152465),(936,3252549),(937,3763586205431351590988),(938,1071983720276877513),(941,3252551),(943,222657145061452),(944,218259904036963),(945,217709342736460),(946,224307217989731),(947,222108194734179),(948,69827377856604),(949,463901001410486280),(950,3318097),(951,9408965508355497320620),(953,3800484189480675614761),(954,3837377684775725506565),(955,14429642884),(956,68727664451629),(957,3984965149811403989012),(958,3984965149812410720297),(959,3837377668281373466665),(961,37480722248671019093557292),(965,287220224957064504800886964228),(968,287220224957064504802296365062),(969,563005482785480745),(970,563007134804508708),(971,68727664844860),(972,8560329707623531487365),(973,9445881522747256512685),(980,6715317451105015078933),(989,563000534513369133),(990,1044947826982305928),(992,990909030104211590),(994,68725181423645),(995,68727664771132),(997,1153060607593439420),(1000,15302295669),(1045,463922444504809545),(1046,463924093772251215),(1047,69827377741886),(1048,69827377741879),(1049,51682885672982),(1050,4612208495363965493316),(1051,69825297276990),(1052,3837386676579804168214),(1053,463922444504735766),(1054,69827377766455),(1055,1153061708313116883),(1056,66498963579883003948712076),(1057,67624126308374),(1058,69825297047574),(1059,51682885394454),(1060,34088551882774),(1061,47832917008437),(1063,468430989786751023),(1064,1148539965200285846),(1065,47834460635191),(1066,968391031363379333),(1067,3837377684775725727780),(1068,495453140528439366),(1069,120960574963893),(1070,201766424133708),(1071,9408979022453115945148),(1072,1040457422299799716),(1073,60480052396080),(1074,999917328266281095),(1075,35062686146501874832449572),(1076,128099816112168),(1077,73753182891143743537709225),(1078,1384502),(1079,442408),(1080,74357498236005668642955430),(1081,1040449725517078678),(1082,69827377872990),(1083,30240126828564),(1084,968384434159108228),(1085,9003024534998502449353),(1086,8302003219252859027591),(1087,990909029768831124),(1088,5132068673494926748087891515539488),(1089,69825901232176),(1090,3320765255823988736044),(1091,120960709206197),(1092,47834460618772),(1094,1153060607526084765),(1095,959379434061930643),(1096,8781695141206178586793),(1097,140200551833772),(1098,67402300438974589299048468),(1099,4280113056093489889316),(1100,10805813344),(1101,3837377684775725842509),(1102,1013396237888684168),(1103,69825297342526),(1104,9335052421375286984858),(1105,522464290582978580),(1106,69825901346878),(1107,69825901404230),(1108,69825297309751),(1109,572025878662783005),(1110,563017030140600349),(1111,74357940935342691024781490),(1112,959379434061930644),(1113,905311496099233937),(1114,495452590638293065),(1115,522463190534496276),(1116,9445881522749001547998),(1117,222852783818390858872406556678),(1118,2140029502323630850052),(1119,76171329691790631067287748),(1120,522450545815232548),(1121,454910297112125460),(1122,37783211994028203464687652),(1123,572010484829143110),(1124,1044949476248707141),(1125,936835043887792261),(1126,34088551882790),(1127,139100905914525),(1128,3984965149814021595204),(1129,3837377660034230853670),(1130,454892702644117542),(1131,572010484829167686),(1132,74357719601440902302277839),(1133,76473634987712128990462130),(1134,4280059003001081602077),(1135,436895898602479645),(1136,69827176415287),(1137,3726683695789549985833),(1138,125357748035653),(1140,4280099539246220197961),(1141,4612235521359776161861),(1143,436889300727308296),(1144,554006529867948052),(1145,468427692459999300),(1146,4058752127206357917734),(1147,4612208495363965493268),(1148,4538421519069932724292),(1149,103915996954781),(1150,77380661434351023514378446),(1151,454907547729051716),(1152,454910296977907782),(1153,73753035317191154129543332),(1154,382843355278901268),(1155,8560320698775009263749),(1156,887272903971323924),(1157,69825297104947),(1158,4280081520999218651204),(1160,887272904441110610),(1161,1130507972356915350),(1162,30240126844950),(1163,117112082825397),(1164,47833453846550),(1165,68727664844892),(1166,1108003719927218271),(1167,1108003719926767639),(1168,62870636653085369849487502),(1169,563013731270230067),(1170,38085258954455229361668140),(1171,1031445275242299525),(1172,75566940623001156706558099),(1173,554659404659050865896937603208),(1174,7674566190327676371077),(1175,139102516822173),(1176,69825498677277),(1177,1108007568553975958),(1178,720658413684662405),(1179,3800484190580187258921),(1180,1135011022027194523),(1181,85770296074293),(1182,67626274054214),(1183,8302025743298712887456),(1184,1098996520874180756),(1185,16949563708181030193928527322701692967),(1186,69824827285557),(1187,69827176489054),(1188,1040442028197036164),(1189,2878034374362090676251),(1190,77077544414117043620905126),(1191,9076811512392852299974),(1192,1108009218089869510),(1193,118210789040275),(1195,1026930671908175892),(1196,495453140528439334),(1197,38387490413869084560539692),(1200,69827377684535),(1201,463901001746030614),(1202,9445872500153832251552),(1203,563007134804615245),(1204,9076870067985173766183),(1205,9076838540034976899143),(1206,981901830581199045),(1207,117107921231941),(1208,468414497984487432),(1209,14295408774),(1210,563017030879117397),(1211,1076417492459208774),(1212,1031444175731146949),(1213,936859236700323909),(1214,69827377684542),(1215,562997787881611284),(1216,9076843046387410083975),(1217,562996688168656916),(1218,77380661434359819607163062),(1219,609138439011874827515152629926),(1220,990909029164556421),(1221,8560320698775479427205),(1222,118211795779765),(1223,1148541614467629206),(1224,3837283095438514528273),(1225,59378527240209),(1227,8560329696077853819015),(1228,1148541614467727510),(1229,69826236964912),(1230,12819284141),(1231,66497856797758229383905413),(1232,463926292795170823),(1233,626471412470813050467133530206),(1234,1139534415078768788),(1235,9664077865),(1236,77380661402821421431185430),(1237,37782953658532082641051652),(1238,14647138180724011745284),(1239,222657480679500),(1240,15302459497),(1241,9408979013657022865618),(1242,454896551270432809),(1244,77380661434349923868516500),(1245,4612172464368527310884),(1246,3136320334185749331972),(1247,468427692459982856),(1248,53332018831392),(1249,7268503610982702424105),(1250,31131979875570177766735876),(1251,1067408640581115924),(1252,572013784303329321),(1253,69825498669118),(1255,1130538760830238870),(1256,147019264563128902506355162277890297806880),(1257,53332488708128),(1258,14905536726140107472942),(1259,5963285945831363350983996258435077),(1260,53332421550112),(1261,522470889196527684),(1262,572010485097168925),(1263,68726255534148),(1264,633901768398830479986183807017),(1265,130307430523052),(1266,57179973722149),(1268,122604070322238),(1269,3837386691973973729321),(1270,3837386693623241170985),(1271,69826371133495),(1272,7674777890300112208007),(1273,1148536116775346377),(1274,1139527817807634633),(1275,67624126308390),(1276,1108007568553951255),(1277,332154806985943009991273135773549839351976),(1278,995359295028215828),(1279,1026935627428962436),(1280,539803519761609985081052635269),(1281,8523620411),(1282,486445941139210276),(1283,454893802491289620),(1284,69827377799228),(1285,2250764014361342476316),(1286,77078097640790622163222678),(1287,53331683303456),(1288,1098999269653364757),(1289,125357748953229),(1290,4624934147632914851794182187778205),(1291,522450546083667988),(1292,563013731270221853),(1293,9408965508355497582782),(1294,468430992672415785),(1295,69827176046639),(1296,69825296998447),(1297,69822679752751),(1298,454892702778335252),(1299,1040453574143393993),(1300,178671847522308),(1301,77380661434349924204060853),(1302,423386197420032007),(1303,247725470584791078),(1304,307042379040186888904942157902),(1305,60480387940425),(1306,1837521980522930254),(1307,37783211994028203464949828),(1308,5172633490890096238072543470485671),(1309,468430992672219143),(1311,75566055071188231870718099),(1312,1144000075715584033),(1313,10469777441),(1314,105007051849766),(1315,4280131071041889673284),(1316,9408979012007352770732),(1317,7674732831760427630725),(1318,4280113054993441464356),(1319,77380587498732848476881044),(1320,564563529583925776382690467982),(1321,51683154124822),(1323,571987392802971689),(1324,240188478467435059386320781341),(1325,468396903785209861),(1326,77078319285472674971369662),(1327,633902377437140875557440299180),(1328,118210788769887),(1330,118203875909655),(1331,69826370846779),(1332,623995532539951397781544075412),(1333,69824827269160),(1334,563003286044188704),(1335,563013731270484028),(1336,9408947493957323702462),(1337,968389382095954055),(1339,74357719596934553157623974),(1340,1040453574143418569),(1341,8560329699926614810760),(1342,563003286043754525),(1343,4612176964119393968160),(1344,906210193905181372407999758382),(1345,563007134804607024),(1346,9076798001593969074199),(1347,981902929958609095),(1348,563013732344234075),(1349,77380661420849021262217422),(1350,7674750867053080666247),(1351,8191322751502737924134),(1352,999917328266616967),(1353,1040453574142902404),(1354,66498484090639526938181777),(1356,53331616145440),(1357,68726255427661),(1358,463901001544548359),(1359,468430992672694351),(1361,140202431144134),(1362,1076486768202145926),(1363,119859250946199),(1364,53332488675360),(1365,3837377677628094857224),(1366,8744279165676485886020),(1367,1108007568553951415),(1369,53332622778400),(1370,110510717608068),(1371,1035950523265114246),(1372,609136020496080754009288392838),(1373,1842018980395655174),(1374,53332153114679),(1376,30225949719762040749342724),(1378,53332488675408),(1379,53332622934089),(1380,10537312390),(1381,53332153073696),(1382,454914145604223049),(1383,9003074085041173471396),(1384,1108003720128938134),(1385,69825297277007),(1386,1098999269787607236),(1387,9003042553245503996105),(1388,968391031162069127),(1389,522476937315917860),(1390,69827377872958),(1391,75566940623003906559590578),(1392,1098999269653364869),(1393,8449631216137508806790),(1395,6510329873),(1396,68725987008541),(1397,9408884439714182586569),(1398,4280086022948169146423),(1399,544759511306622050728527675525),(1400,8302025743298712903840),(1401,1040449725517054102),(1402,70126147096801536703266948),(1404,1031441426750709908),(1405,9335178530960543547549),(1406,8117414157133615906949),(1407,1108003719927685270),(1408,1098995421161300116),(1409,1148544913002610895),(1410,1013427027905642644),(1411,1108007568553951367),(1413,1153045214429700177),(1414,1139528917520589001),(1415,139102651064477),(1416,8560329692229227577479),(1417,138003609215111),(1418,8302034753246612496544),(1419,1031448024156020871),(1420,69827377815614),(1421,1031445275242733716),(1422,1031445275242733749),(1423,1098999269652856979),(1425,16913375373),(1426,125908377215123),(1428,1139534415481462938),(1429,9408852908469007302810),(1431,936859236700815493),(1432,1108007568822427783),(1433,127008023060627),(1434,1062977070777794597),(1435,7933032307332180639879),(1436,905311496099233927),(1437,609136020754357694537387278470),(1438,9076622340864584368191),(1439,1108007568822427798),(1440,7932955736241568268438),(1442,1148557009039925461),(1443,9445872506202152755387),(1444,1144037465621381325),(1445,122060220833975),(1447,423386197419933718),(1448,47834460635158),(1449,9408911461862038323398),(1450,589329584920792348176835461254),(1452,38386715538020300621275180),(1454,123709689569481),(1455,423386197889835030),(1456,77380587633871626241040558),(1457,53332622778385),(1458,122060220711095),(1459,16617114660564635238629881849370001412),(1461,16040902799),(1462,138551150149807),(1463,391858251249369095),(1465,1062977070777532485),(1466,1148541614467629239),(1467,53332622876701),(1468,8301971678658546483336),(1469,1139534415213011125),(1470,47832447205414),(1471,1013428127954018461),(1474,71637267518359673010102420),(1476,905316444572663956),(1480,1139534415213011092),(1481,1103499020117516429),(1482,617050328923709508),(1483,8449622212787215507604),(1485,1031445275242807497),(1486,463926291520200745),(1487,32988906012692),(1489,9408979023553500029150),(1491,139103052759068),(1492,33539064520742),(1494,4058752127208774099017),(1496,40545916528959928319303275651009159238),(1497,77078356151936474907336882),(1498,954862087519248519),(1502,30239120080915),(1506,1918587496001439842308),(1510,9408884439712303276198),(1511,8523538487),(1512,563003286044188752),(1514,76473782561670216627486877),(1515,57179973738535),(1516,307042379040186887255003611212),(1517,2353007120167293719528285115924486),(1518,122060220211335),(1519,2353017036080758040749745209983012),(1520,1040455223679312073),(1521,69826371084375),(1522,30830486416546749686530052),(1524,123709689569425),(1525,77380587633871626241147053),(1526,53332622811168),(1527,191870819483724),(1528,1144037465621504206),(1529,3837386691974174916615),(1531,27203967239144242988359686),(1533,572024230133956687),(1534,495453140125556784),(1536,4058752127205888040982),(1537,122060220588179),(1539,8744747577974843482260),(1540,999917325514866823),(1544,1918587497101152796676),(1548,120960574890117),(1549,9076870068535266394151),(1550,4612208489316181753876),(1551,3837251556495415607313),(1552,30830929165428868883472390),(1553,463904850171043881),(1555,53332488618001),(1556,69825498677328),(1558,4501528025423814213651),(1561,51682885550135),(1562,707147614601150598),(1563,572008833883758630),(1564,427876053151957025),(1565,1139534415213011140),(1566,1139534415213011077),(1567,3394583752918373408805),(1570,66498963746517840032841861),(1571,1044949476249747601),(1572,31131795439656287464644612),(1573,179771359150084),(1577,563013732344225877),(1578,1004372540053184550),(1581,563006585048571945),(1582,572025879938302012),(1583,33249297426094274868748325),(1584,572010485164728400),(1585,9408695262138332397718),(1586,4021845121114304888878),(1588,563003286044237904),(1589,563013729055580196),(1590,572024229798355023),(1592,4501528025423478710291),(1593,572014332650053680),(1594,14646962515047495122948),(1595,143617668984422448746939432964),(1597,563013732343963701),(1599,563006585048834121),(1600,60480119504941),(1602,4501284810151336255514),(1603,30829748429675369062522886),(1605,4612235521360984342605),(1606,468426593351049284),(1608,990909025943101573),(1610,554003234286264358),(1611,4685968447862754492454),(1612,572014334193680422),(1613,51682885427238),(1614,468430991934283783),(1617,468418345805676589),(1618,4501428942933745901594),(1619,14647097629632178044934),(1622,468412297619251205),(1623,9408979023552627589310),(1633,563013732343971899),(1640,1482806),(1641,217707195015209),(1643,1819484489450373164),(1645,442420),(1649,7383104136294711827751480903393321),(1650,2089311044680134223620899460161575),(1654,59380607868999),(1658,13429788191944442880044),(1659,1783494178157273166),(1660,4021858607171692167176),(1661,9408663734191759081622),(1664,69825297080375),(1669,69825297096763),(1674,17282053211673979174780475922614108164)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x266a04fc2030e91 0x1c0209dc94705fa 0x7c406980d9039a 0xec43c1819f0936) (w 0x266c5f186210782 0x5c3f641478bee 0x80e2fb8c00802f 0x8c627b80fd0009)) (q (w 0x41e4d681070219 0x1362086c0d90669 0x43414b42fd97de 0x1c6a086c1a50efe) (w 0x1b12163c46d058e 0x43416f8155138e 0x10f430f410d8966 0x1f3415c885b0faa))) (q (q (w 0x1a543b18751021a 0x1fbc3778ab3082e 0x14ec29f84b30972 0x5c337809517da) (w 0x43636687bf0a62 0x6944da864f0efd 0x14240c5810c866b 0x18419789be821b)) (q (w 0x128611c8a0686db 0x2bea26cc1df1799 0x1f5426c88cf170a 0xd6c3f8836d0942) (w 0x107c5d8835306ba 0x8c43f385d50f9a 0x13dc07980a5058e 0x25437787ab0d2a)))) (q (q (q (w 0x1efc29880170cde 0x1fbc284810d0d9a 0x10742648538821b 0x17e41b088588463) (w 0x2c7460c8290858f 0xf341d042918682 0x11f40218c2086db 0x18419c43cd88f6)) (q (w 0x128620f88ef071e 0xa9c30281fd0f05 0x1d3c3c384a106b6 0x107c5ec87350e76) (w 0x1424119810c8993 0x1366079846a8467 0x15642b986b70521 0x19bc38287090682))) (q (q (w 0x26b43c442918b3e 0xf2c4df82a700c2 0x11e423884c9064e 0xd6c1aa843d088a) (w 0x107c29c84b31762 0x15dc2ac85d288e3 0xc9c2eb819d0af6 0x18c4c8862303ee)) (q (w 0x28a223cc38504ca 0x1284223806100be 0x13241aa847b11de 0x107c29c82310972) (w 0x155c05f86388463 0xce619c874f0de6 0xce400d801d0d25 0x12640878cdb0cbe))))) (q (q (q (q (w 0xd544df83c505fa 0x14e42598bb106ba 0x11c423e882b083e 0x1b2411887ab01e6) (w 0xbf634f80950cde 0x253219cc1070f11 0xc0417c88cf03be 0xce415385d70d8a)) (q (w 0xbf4030810f0faa 0xd4c1aa87f10ab2 0x11c45d8882b08fa 0x12cc11887ab01e6) (w 0x1bbc29c86c90d2a 0x19bc04a869f083e 0x4342ae8531002e 0x1362118c5090f7e))) (q (q (w 0xd040c587ab09ee 0x8c4119810d0fce 0x5c2d482908463 0x170c3df42338a62) (w 0x43411982308523 0x5440a78596821b 0x546073800e829f 0x319442d89d10f99)) (q (w 0xc3421e84451842 0x11f424080450626 0x2fb40878b4f16be 0x14fc20b853b0966) (w 0x4344368ab30fde 0x11f421e892e8463 0x62c119c10f0f56 0x8c6086886d0462)))) (q (q (q (w 0x181420f8a310a71 0xd540ea872d0f1e 0x11411d844506b6 0x11f44238481055a) (w 0x1a7c454810f169e 0x8c4086855d03d2 0x1f9a0eac10d10da 0x43c23e843d15ae)) (q (w 0x173c1d442f98cde 0x14ec25982f885fb 0xbf20eac1d50462 0x752118c3410102) (w 0x43443682330316 0x8ce325859c83ab 0x1c620eac50903a9 0x16a40ea42f98ca2))) (q (q (w 0xd044a483a485fb 0xce63cc8081164a 0x1f9a1aec5c11005 0x16d42e087ef0672) (w 0x43417e87f10b3e 0x17043eb410d83aa 0xf4c1e7857283ab 0xee417c89f485fb)) (q (w 0x8c43a083a507f6 0xbe61a0866f0102 0x1fc219cc5c10f59 0x16d43f743cf8b52) (w 0x126628d828e88e3 0x4343fd80170e16 0x1fd200bc10d1032 0x1fbc3e683f103ae)))))) (q (q (q (q (q (w 0x1c143f387d109d2 0x75e3df80170fe2 0x17ac52f8a490771 0x19bc5a2885f0f36) (w 0x16c14744a189d2 0x1f9c02dc4a10fea 0x75e00b81d70fe2 0x1fc4147c4990fcd)) (q (w 0x75e08681d70e16 0x1f542fa824f02c1 0xfc449b88b50fea 0x58402d87ee82c3) (w 0x13a43df87f10fce 0x334200bc1d7002e 0x1f9c2fb835b0156 0x5c38587bf0fe2))) (q (q (w 0x5e382810d03ae 0x152a02dc0f908e5 0x3dc57a41618332 0x19240af855083af) (w 0x26cc4dc8a2b0e1e 0x13a433786950dd6 0x93e08687ec82bf 0x188428b8715153d)) (q (w 0x1f320a3c5f7028e 0x3443f786af00b6 0xfc627485a908e6 0x299c16183350f99) (w 0x2f8c3ea8ce50572 0x268445389c912b2 0x17dc10085dd0bb6 0x2541f8870b0fde)))) (q (q (q (w 0x1efc2d48385021a 0x18821f8c017049e 0x4ee2fb813b1616 0xe7e1d4804d073d) (w 0xa6c31a8c5f0275 0x12662fb865f052e 0x34541e183bd003d 0x1a3c0498a9f110a)) (q (w 0x7ac0f786310c5a 0x13f464c8947039a 0x2f8c30d84110a92 0x4ec12f82630bee) (w 0x12843fa84990b36 0xb3435e82df0bae 0xd042d483850cde 0x2c6c0688b9b0c9a))) (q (q (w 0x2de43cf401f89d2 0xe8412d826500a6 0x1eac0378b5d028e 0x2c7426c800f0f9a) (w 0x1a7c00f870b1832 0x1d042ae85a9021a 0x13a45cd844d0682 0xfc412780170f7e)) (q (w 0x7e02582b6802f 0x2f7a00bc0170fe1 0xd8c11d81d30356 0x25645f188a50622) (w 0x17dc28d8945114e 0x7a416385550cb6 0x57c14f87f50fde 0x1c5c127801703d2))))) (q (q (q (q (w 0x93c25087f48127 0x24e049810d0e16 0x5c0f4886f062e 0x5c28d88a4802f) (w 0x11ca00bc7f10126 0x1a54375870f0c16 0x13a4086866f004e 0x1c2a049c24f002e)) (q (w 0x1f54086805b179e 0x16e12780930572 0x43401385830941 0x1b12013c05b002e) (w 0x78417b817f0ae2 0xd1c1a6800f0772 0x193432a844d0896 0x3e442d82210c92))) (q (q (w 0x13a42ac866f0d3e 0x16c1278027051a 0xd342bd4017802e 0x227c1d540278376) (w 0x24e08d887280b7 0x215a086c5250911 0x16c42c4413b8656 0x57e2248488828f)) (q (w 0x117a0bfc6410911 0x70c63b41d3916e 0x33dc25f80e283c3 0xb420f5c6f90ec6) (w 0x75c2344221826e 0x17145fe41d788d6 0x17642dc861c849f 0x18ec32388be859b)))) (q (q (q (w 0xd8e37588fc85ef 0x32416a815b027d 0x8a40ac803482b7 0xe740078207045e) (w 0x122458385f1072e 0x1b04361863b0cda 0x10e20acc0c902b6 0x1c3a0adc3b5076e)) (q (w 0x137434b815b1736 0xc0a0adc66f0896 0x2fac16a85790542 0xe5c1cd86c10e1e) (w 0x1234245863b0c8e 0xed42278b2902b2 0x15340ca85490d2e 0x56604a87eb09ba))) (q (q (w 0x10e2150cb070701 0x15241da83b70332 0x56416ac4dd0a9a 0xc0e00b87ea82b3) (w 0x56c3f443978fd2 0x152416a8159086a 0x16415b415989ba 0xb561b5848882b7)) (q (w 0x1b421cdc32b148d 0x148c16a439d992a 0xd4c2fa898685ab 0xf0e18c82348757) (w 0x12241f8c6510b39 0x19ec5d144398cfe 0x12661fd83b888e7 0x165a250c51f02b1))))))) (q (q (q (q (q (q (w 0x18ec0bf44c981ba 0x43633d810c82ff 0x55a27bc645139d 0x189435841578c56) (w 0x12ac29745178d5a 0x1b52255c48b091e 0x2d4a29ac50b0bfa 0x11ea29fc60706ee)) (q (w 0x1fb21f6c87507da 0x32ba2b8c7e71566 0x1bba2c1c67b0a4a 0x169e36186c50d2a) (w 0x1cba2f8c4e708d1 0x1954580460b85d2 0x474067461d8c86 0x1f6208ec451050e))) (q (q (w 0x1faa30fc7db012a 0x11e21cbc3970006 0x1e142f444798846 0x1a241c345e98e72) (w 0x132c50c86ab0c57 0x18ae345862a8c8b 0x193e04a8017100d 0x1a4629585290771)) (q (w 0x11ca130c3c504c1 0x12cc28b44738a4a 0x2adc247469388d6 0x1124341811b1696) (w 0xc9c2b186928d5b 0x1abe2f5857a8d27 0x2c521b1c52506c5 0x17ac5c246b189de)))) (q (q (q (w 0xafa35bc4f90d8a 0x35c65346bd9712 0x1b36221845e8d87 0x5f629c817d0a81) (w 0x20d2385c50d0a71 0x1622387c3290bbe 0x2a221b2c58b06ca 0x196447b4715896e)) (q (w 0x11aa38dc4c30e33 0x1494499472d89d6 0x1336266870e8e5f 0x130c387c6871235) (w 0xf262d683c88e83 0x1de417481ab0109 0xcac0e240858cd2 0x87610e8222838b))) (q (q (w 0x88e5cf86310f8d 0xb9417682ef1109 0x14e2318c4d3097e 0x1d2620f866989fe) (w 0x2c1a3a7c523160d 0x18bc23f47518a3e 0x56637581588eaf 0xf4c0de80250745)) (q (w 0x9645f85730452 0x1ce41c382ed0d51 0x18bc31288e88453 0x1e2607b846e8747) (w 0x1da45fd86310f2d 0x26d2318c5d90d0e 0x219c22e478f9246 0xcc4c447998cce))))) (q (q (q (q (w 0x2dc20080ac8f37 0x25e42f883b88803 0x19cc22485230a3e 0x129420189788be3) (w 0x19fc2248a93091e 0x1014204848a8fa3 0x13d427183b88ff7 0x19fc1bb894e900f)) (q (w 0x139c26d83b8906b 0x15023cdc79b108f 0x215e3dc884d8316 0x1dde1bb8777091d) (w 0x216606180c902c5 0x5b442fc4a90285 0xbb42f0851690cf 0x59449c816c90db))) (q (q (w 0x1d8c0f58a6e82cb 0x161620a85849117 0x1e2244fc51f167d 0x138c23647898686) (w 0x1cb6079872c914f 0x13ea454c4eb0a95 0x2c1245ac3b3076e 0x13bc57748b7868e)) (q (w 0x3bc09848e7876a 0x95e12b809a91d3 0x1e4215849f1195 0x232e031876a893f) (w 0x17744cd820f15b5 0xdf456c420f8cb6 0x23de13c81e091db 0x282a1d1c3a312e9)))) (q (q (q (w 0x188a47ec30f062a 0x195a487c5c504c6 0x30c063848d095a 0x1f4406586568187) (w 0x30c236846f094e 0x156433f86730892 0x31e2e087ce8187 0xe02061c00b0185)) (q (w 0x95a065caa31662 0x19cc1a84257881a 0xe063418aae86a3 0x18dc22181e1055d) (w 0x1f3e2088ac4895b 0xee23e8c31715b9 0x20fc36349238856 0x277a41fc3ff07f6))) (q (q (w 0xd44236492f8aaa 0x28ec54e493988d6 0x2536262884c9293 0x12242c4c3530b11) (w 0x16624a7c43d0c66 0xdc42ac85c904a2 0x183630686110cfe 0x122a308c06f0741)) (q (w 0xf641eb495586e2 0xf5e32084830742 0xb42241c0791569 0xecc5a4495d84f2) (w 0x2436194890c92bf 0x1b3c1f7c3ef071d 0xe424bac50b0826 0xf41b4498786d2)))))) (q (q (q (q (q (w 0x14e21b4c38f072a 0x2bca4c4c50b0826 0x3dc648499186fa 0x16262c4848a932b) (w 0xee244ec0f31139 0x8542b5499b89ce 0x11a406284b08ad7 0x268632c8c5c818b)) (q (w 0x22e24d6c69b1515 0x1a543718b6104aa 0x26de0cb854a9367 0x65400580ef11cd) (w 0xb41ed834e91cf 0x176438188c29373 0x111c45d47038656 0xeb41f14447888a))) (q (q (w 0x1c563308714875b 0x236a229c453115d 0xd2c35748af889e 0x1abe33a81bb0772) (w 0x3a45dc4f30d89 0xada074c0e901f6 0x1fca36ec59d0dba 0x25e42b948db9276)) (q (w 0x2736506820a938f 0x273e3f580030fd1 0xdd41be89d18e0a 0x271e33989c693bf) (w 0x15644e382bb13bd 0x273400783b90bde 0x15c0f186810e46 0x27ec0804723801e)))) (q (q (q (w 0x2bc04583e107b6 0x151c2a285430262 0x82c12c826d0a5a 0x1b843218655050a) (w 0x224c48982b70dd2 0xee415c85590d02 0xaec029804d06fa 0x164400781e300ae)) (q (w 0xd1c4e742598e46 0xdd415d870506fa 0x4ac235426d801e 0xf6e05880ad07a2) (w 0x1f9c3cf8265183d 0x67401583db0f7e 0x2744339857b043a 0x1341be82b90ab2))) (q (q (w 0xdd415d870500a6 0x96413685ef001e 0xcac468402b8772 0x2ee31b80ba843b) (w 0x1cba12cc67315bd 0x25dc374426d8cf6 0x21d21edc6850c5a 0x1c22296c82f0486)) (q (w 0x14840ac45438b52 0xa2e0c9828a82b3 0x31ea013c675004d 0x113c3a845458cca) (w 0x1a06295883e8c87 0x314a370c66f1175 0x16ec55547098cc6 0xe6e333839a8e47))))) (q (q (q (q (w 0x1ada305c6650c15 0x199405c46b78d2a 0x1cbe19587988173 0x1e3a0ebc67303ad) (w 0x16b410147518cc2 0x18c62da86308407 0x178a1ebc64d07ad 0x7a423c45c58b8a)) (q (w 0x2bc124809a88f3 0x2041d345e3816e 0x2c8c60381648f1f 0x23e04781648f33) (w 0x1ba2148c2910005 0x3c2af899d0c1e 0x81431d863d147e 0x20fe1e780028abf))) (q (q (w 0x1ec0d9855f159d 0x23c376883f08e2 0x10a421a87990a9a 0x11743c787bd0966) (w 0x20cc193835309fa 0xaec08180bd16a2 0xc2cf843f1712 0xaf4040865d012a)) (q (w 0xdd41e7407b8522 0x22240078327074a 0x1ec06880e501de 0xa4404080030b3e) (w 0x2e2419380bc80f7 0x25fc26880d108ba 0x1974001859f087e 0xaf43d3408f8522)))) (q (q (q (w 0x23c15e87d2817b 0x1ec1488095017a 0x1fcc3e287aa811f 0x1ee03d8095011e) (w 0xe941a9814b08fd 0x1f14268845d064e 0x1974001859f087e 0x1fcc148808103d2)) (q (w 0x1ee04a807b030a 0x2002047c58110e9 0x24440a640bd8b82 0x26c438287c5018e) (w 0x214a0a5c4d106f6 0x1c1415d81d506a6 0x86a0a6c00300f6 0x31c33a81b501d2))) (q (q (w 0x26c4382827104e6 0x7040ee81d916fa 0xaec0ea814d0b32 0x19e405e814b0672) (w 0x1c144d8837b0ab2 0x167c21f865d012a 0x752063c07b0006 0x1c1423a81db12c2)) (q (w 0xdec4d885590b3e 0x52e0018095017a 0xfb20a6c7530c71 0xd740a581dd0a36) (w 0x254382837b017a 0x2f6001859f087e 0x230203dc07b018e 0x196417489a1042e)))))))) (q (q (q (q (q (q (q (w 0x8a426a8768818f 0xec43438659070e 0x1dba0a5c7350ee2 0x6d610382090c1e) (w 0x1fa40edc07b0fd5 0x8a651781f08437 0xa4643a86130a71 0xaf616282c30559)) (q (w 0x19fc2ac85c910e1 0x19ec2928b06858b 0x3ae0758b1e8673 0xdd604a80171011) (w 0x152a1f6c5e90c35 0x2042214c42d0a46 0x47c5a0437586ea 0x10940c68aca823f))) (q (q (w 0x8ec121858e886b 0x153e340854e89ab 0x23a2150c2a102fd 0x72c41c455f80f2) (w 0x1ac454345818b62 0x112c26d8b9a8b1f 0x18e632f88c08c1f 0x197c460847710ed)) (q (w 0x21841a0802488ef 0x216a012c6730ab2 0x84a382c44b09b6 0x119422f84410886) (w 0x45422889988ea7 0x196c2d18a468ee3 0x230c1e589bc8b47 0x309a1e5c32b08ca)))) (q (q (q (w 0x1cd4129478f884a 0x1e66676847a84a7 0x11aa3d3c9190559 0x190415043498692) (w 0xdcc03f8c348543 0xddc2918b648fa7 0x186c20a87349013 0x1a5437847358e12)) (q (w 0x20ce07789349023 0x131c29c83c10d4d 0xabc542858c8783 0x163631b843d0c66) (w 0x257241fc41f1851 0x243a187c68f061e 0x172401248538bc2 0x105c2828538804b))) (q (q (w 0x218627589b690b7 0x2d62438c3b71359 0x20dc36782e707d6 0x18bc22083bd0b2e) (w 0x14e406e88df08ca 0x70c11443bd898a 0xfae17585968453 0xf14475488981ba)) (q (w 0x190c3a783b8878b 0x19e434d86e28c87 0x2ee05d81108e9f 0x446098807d057d) (w 0x22ee41b8ad316b1 0x1882460c41f17a1 0x251a461c38f12d6 0x30f40a842b5856a))))) (q (q (q (q (w 0xd22468c449134a 0x4644c8434989ce 0x23ae13d88f691d3 0x11b4235844b12d9) (w 0x2446294887091ef 0x180c0e7884f0489 0x912489c3150482 0x180c0e789199446)) (q (w 0x21e249ac3150482 0x4f634d8529027a 0x251e171868b0f8d 0xab415e823b0ac9) (w 0x12cc3a8495d855e 0x1a944e1846a92d7 0x8cc374496d8966 0x158c01b8ac08467))) (q (q (w 0x3c22183c7003a 0x21dc60e871908ca 0x197c06880e501de 0x184400743c78986) (w 0x13922b1cb3306e2 0x9cc42482af0476 0x157c55a813089cb 0x19ec2948b3e8abf)) (q (w 0x1c66273887e8c23 0x1114251487f81f2 0x9dc61649778d12 0x16402583a092ff) (w 0xdac291840e9323 0x205403d880a881f 0x26b61938b34902b 0x130c3b4850f0521)))) (q (q (q (w 0x219e43381628523 0x1eba4e1c5451109 0x3a4e6c4c30996 0x193c40649d18046) (w 0x15d411682888c9f 0xffc21b4225844a 0xa261a583b8845b 0x25b21a5c5d90745)) (q (w 0x6944dd877b01a2 0x8b61ea822c8747 0xc221eac4330aa1 0x25b44dd430992d6) (w 0x19844624437834a 0xe43f9477b8bb2 0x1a40074039812a 0x294a462c1311066))) (q (q (w 0x198451b496b89fe 0x45c1d3496d8bb2 0x270a08bc3a504de 0x11640e249bb8ef2) (w 0x16dc2ec896d0e06 0x16de08c800e838b 0x1c0e15688eb0561 0x2a4a475c5b71525)) (q (w 0x1eaa475c8eb022a 0x112c45348ab9156 0xc94349877a914f 0x26044cb43258bb2) (w 0x13e627c88408d27 0xe1a3bdcb5d01fd 0x15408b498184f2 0x65c1ea40558092)))))) (q (q (q (q (q (w 0x65e21989b6822f 0xf563f480950fd5 0x265e303852b1171 0x55a27fc4ff18d1) (w 0x26de15687030bc2 0x1aa24e1c5210771 0x8f633282e9047a 0x18f40bf80070541)) (q (w 0x3aa150c525000f 0x17643f740eb89d6 0x45e27781168d53 0x11b24efc51f0771) (w 0x1a5c270866f018a 0x13864bc8468818b 0x14ac36384051171 0x17943b146978cf6))) (q (q (w 0x3645b786f917b6 0x145c317868901a6 0xbac3dd87c70b2e 0x24f22f2c65904e6) (w 0xbac2f287c707ce 0xc2c4fc884887cf 0xfe61ab83f88d8f 0x2122458c0f31161)) (q (w 0x22e62a0817d02f2 0x279e20f893d8a72 0x2b24fac8071831 0x193423749f984ae) (w 0xdac59b49fb8c7a 0x17fc5108620941b 0x75e1a081d69443 0x1f32511cb7f0f99)))) (q (q (q (w 0x3c43e640fd81fa 0xedc29480ca81e3 0xa0e14187cc8197 0x18821a4c0f70691) (w 0x1eba514c5ff143e 0x107c42947af8316 0x11fa0a5c8850296 0x1354223814d017e)) (q (w 0xb341c5838d0df2 0x8d451485c51916 0x19642e385ff143e 0x18402f83f70d0e) (w 0x1df43b2897e817f 0x17dc4878a0b0e72 0xf14645841b09a6 0x1da42e2814b0df2))) (q (q (w 0x171c05f83871342 0x17c1fb86870cb2 0x41c39940bf80c2 0x11ec296838b10a6) (w 0x18405f84450a22 0x52e17d87cc817f 0x1f3207cc0f90f99 0x3ec3e6414d8546)) (q (w 0x406146810081f7 0x1f3207ac0f50f99 0x19dc3e642358ce2 0xbee33a87cc8547) (w 0x1f3215cc2b90f99 0xbd43e642818502 0x6ee0dd87cc85eb 0x6f215fc28d057d))))) (q (q (q (q (w 0xa3418341bd851a 0xc161468304860f 0x1f3217fc2ff0f99 0xa34066438b91f6) (w 0xe3648b87cc819b 0x1f32223c98d0f99 0x293c3e6447b942a 0x144658e87cc88ff)) (q (w 0x2db2338cb7b0f99 0x21543e64675851a 0x1df644387cc8cef 0x1f323e0c7c10f99) (w 0x3b43e64855911a 0x221e1468bb481db 0x1f32002c0050f99 0xa3435e4027804e))) (q (q (w 0x59614681648d7b 0xeb2357c6af0f99 0x3a43e643ad851a 0x1c1638287cc81d3) (w 0x442012c28d0049 0x21fc3e64111851a 0x75e14681d68f9b 0x6b619988a30359)) (q (w 0x7da053c213014d 0x135a0fbc5c304ca 0x19742da805b1136 0x17f4369862d106e) (w 0xd9202dc6d50bfe 0x26ea146c5550bee 0x17645fd870905de 0xbbe2da8a9b0d0e)))) (q (q (q (w 0xa5a199ccad1355 0x15da1b2c0df092e 0xe4c31f81c10756 0xc9c0ce85d70c42) (w 0x264c211847903ea 0x994031897103ee 0x7de0f485c1070a 0x1b921d5c19f052d)) (q (w 0x125e33c86e91022 0x192c3288a3904dd 0x14ac29f86071122 0x132c2f2426f86ee) (w 0x14141f3853889af 0x1dba1f3c4cb09ae 0xbd40a644d78bea 0x19cc27042818502))) (q (q (w 0x2cbc2b142f58892 0x79437444e186e2 0x2bac30385cd0872 0x1224328864d0916) (w 0x249a0f2c3710cfe 0x2a34568443981ee 0x30640a8456386e6 0x1c6443d863b0ac6)) (q (w 0x546224842f0676 0x176c39d87590519 0xa3628e85150b46 0x21f2217c92f1051) (w 0x3064073800f0232 0xd0c00740e782a2 0x11b431d864308d6 0x158e0a8844901ce))))))) (q (q (q (q (q (q (w 0x147c59f80c90961 0x18f416a85630772 0x544073846d0c76 0x1c3c40f40e78892) (w 0x22920a8c825104e 0x208a146c317051a 0x24bc3f1442f885e 0x45424844b18fbe)) (q (w 0x39c27384db0772 0xe845ee89d08ac7 0x11241a08af90bb7 0x119e23385da8bcb) (w 0x10bc14687d11041 0xe1423a87170962 0x11bc19385e513e6 0x17d40a8844902fe))) (q (q (w 0xd0c007804f081e 0x1a0c2f2846708de 0x148c41a82d502fe 0x2d7454389f30922) (w 0x13a425984490772 0x158c07384e709b6 0x13742768a86809f 0x5465e7880481cf)) (q (w 0xa36155863513d5 0x1fca05cc2eb0171 0x18343aa440f812a 0x119e092848a885f) (w 0x11be1a98587151d 0xa32258c5250a9d 0x384055428d8396 0x1cba070c28d0616)))) (q (q (q (w 0x19ac0e944dd8b7e 0x5bc0b882ac83a7 0x72408582ae82df 0x13a60cf8cf882e3) (w 0x4c2276c78f0fd9 0x23322a7c06f0232 0x9a22b1c23f0486 0x1eec28b868b0bb2)) (q (w 0x1aec2f942698f8e 0x16fe0798af88b0f 0x6e42bd822f0069 0x8be3b782be8373) (w 0x1cb405cc0b90f55 0x15ec0ce87ed0fe6 0x1fac00b88c70be6 0x10f43fa84b30ce6))) (q (q (w 0x8bc58d83b306a6 0x3c33986510372 0x10141b7840312e6 0x120c11883410742) (w 0x8be3268449164a 0x6ec01385870299 0x3c58d81b9045e 0x19cc1d9836f12e6)) (q (w 0x120c1d086510caa 0x7c2013c341164a 0x72c05585410c2e 0x21a43f887ed0faa) (w 0x4c42bd8189033a 0x3e43e684b307ba 0xe142ae82b90a22 0xd4c2cf86510ce6))))) (q (q (q (q (w 0xe0c02b844b0772 0xea42e48449004e 0x2c9424183410742 0x12cc05c87f28373) (w 0x13cc1ee857b033a 0x19cc0dc834109ea 0x194422580270772 0x1fac4be87f28173)) (q (w 0xadc67d830b0fea 0x112432a8649057e 0x2e41d685ef0bd6 0xe0c4c880570372) (w 0xe842e480270772 0xd0433982310752 0x120c224844b0ca2 0xf4427d4027964a))) (q (q (w 0x17dc36f87f48173 0x1fc437889a710c6 0x19242ae838510d2 0xffc5ae84110c9a) (w 0x194445f83fd0856 0xfec01286730682 0x9c22583d10772 0x1e4431a8a1c804b)) (q (w 0x1ecc175849b0536 0x6e632f87c31032 0x68c31a8a1d0f15 0x6ee14b829b033e) (w 0xe1a0f6c25f03d9 0x248a117c6a50cd2 0x994442879d0776 0x7b4117862309fe)))) (q (q (q (w 0xb8c17487b1105a 0x104421e81bb05d6 0x132c11143838cbe 0xe0c3d243ad85d6) (w 0xe0e0dc83ad0f6a 0xb8442684b914b1 0x126c41681bb03da 0x1f2441287b71036)) (q (w 0x172401b83831026 0x136400780d10b3e 0x9460c8b1b03ae 0x1044224843d0682) (w 0x2c94225802716ba 0xf4c24c40258cbe 0x19cc2e7886b074a 0x120c22586510682))) (q (q (w 0xc0a0ebc027164a 0x960eb80250892 0x206440e89a71105 0x31843fa43838f86) (w 0x1fac25984110706 0x1fac00b86f08707 0xe942e483830dbe 0xffc21583fb07fa)) (q (w 0x9428883d10772 0x120c0138b5d03ae 0x1924326844b0892 0x22d2012cb250682) (w 0x9e1e8843b0606 0x20343d883ad1025 0x7b4117862283af 0x1e7442d842504ca)))))) (q (q (q (q (q (w 0xeb417187b50f4a 0x10940c7422f8446 0x8bc3d187b7031f 0x6e60dc881a845f) (w 0xdbc2b481d7045e 0xdc25980270742 0x139c5ae836c804f 0x1bc5cd83410c1e)) (q (w 0x943c48b25001e 0x10ac4f8422f8ce6 0xdbe0c48aa886db 0x1f3c1d080530051) (w 0x15a40eb81b906de 0x12cc068802706da 0x2c42013c06f006e 0x129405c40298b92))) (q (q (w 0x283424583a10ad2 0x6e6037811906e6 0x9e0dc8543004d 0x7ec05681b30121) (w 0x4ac19182dd04ce 0x194c378830710e2 0x22fc25284a9094e 0x164029843b05ee)) (q (w 0xe9445a83d10172 0x173c15d82f90462 0xa457c838d004e 0x2c94007822f00de) (w 0x16fc5cd86730f12 0x56a012c341004a 0x191c538402780ae 0x16632c86a68053)))) (q (q (q (w 0x522035c06b06d9 0x21ba048c6950db6 0xdc6434149854a 0x56e01e8700806f) (w 0x24c20dcc5630da1 0x2d742a441d78966 0x8c621e8460845f 0x99e04380fb02d9)) (q (w 0x117215dc30b1091 0x107c51942dd96e6 0xbe62218c7085ef 0xc1e1948419071d) (w 0xc8e28a851d0761 0xd0646680411091 0x110c01e80df1895 0xc1c23289bf06d2))) (q (q (w 0x107c3358329121a 0x19ac3618752860f 0x3c1a28b2e86db 0xe0e20f858486df) (w 0x1b120d6c0df0359 0xe36342862d155a 0x1cba1e8c2190ad5 0x56411743dd987e)) (q (w 0x5820acc5250dd6 0x171c39e41618866 0x2ca406688ae845f 0x100e1ff88d887fb) (w 0x1b02219c30d1095 0x6e221dc6bf13c6 0x27145f941b9862a 0x9d413b81a30376))))) (q (q (q (q (w 0x16cc14d82970c6a 0xc1616983048377 0x56a1cdc5a50735 0x4e1ca838f0026) (w 0x56e2ca837f0b31 0x1f743ec807b0fb5 0x152c19383be86ff 0x120e1b8810c877f)) (q (w 0x12661ec83d30741 0x1bfc50c886d0e6d 0x13143d644a581aa 0x2a9437444a78fee) (w 0x129633184a48953 0xa1bfc96106fd 0x216c32244b98b86 0x136632c84cb0a2e))) (q (q (w 0x145a036c06d0f7d 0x3a27dc2eb0996 0xb0c53345119666 0x11641ee877e8a87) (w 0xf764f0832b0c4e 0x2a1a2b5c7bd0771 0xdcc2248b0d018a 0x22442c8866818b)) (q (w 0x5b20a5c2070296 0x5c30f40e981d2 0xed427c45858fb6 0x13e63418b3c876b) (w 0xb1a1cdc3cb0735 0x64c41942c78b42 0x161e33d89108797 0x265a2d0c66518d5)))) (q (q (q (w 0x19ec06545a58cf2 0x65e27781968197 0x28720f2c52b03c9 0x1d0420744ef8b5a) (w 0x7b62d681ec8b67 0x6b210ec5bb0439 0x18ec00341ad8cd6 0xa8633d82a0800f)) (q (w 0x31120adc67902b5 0x198c26645ad8016 0x16ee0c988c4899b 0x7121c6c6250719) (w 0xf1c07841c58cca 0xe8e1d18308878f 0x1efa2dfc5cb0f7d 0x7e43df45cb8b9a))) (q (q (w 0x1f603e87be83f3 0x1efa040c0810f7d 0x1cc3df407780ee 0x7660ec87be80e7) (w 0x1efa0eec1dd0f7d 0x6dc3df41b38366 0x7ee0fd87be836f 0x6fa0f3c1e903cd)) (q (w 0x7a40de41bf83d2 0x17360f485d4837b 0x17422e7c1e90ba5 0x7a404145d183d2) (w 0x7a60f482be8107 0xafe17484e91341 0xe92274c4b713a5 0x943f443a58102))))))))) (q (q (q (q (q (q (q (q (w 0xcda2e9c7ef0fce 0x1a942b343378ac6 0x199414e82970c6a 0xcd431b82c88bab) (w 0x197436643358532 0xe6e1ab839a8bb7 0x22122f2c2a30299 0x17043fc45ef9452)) (q (w 0x262c17e800f073e 0xd1c2348651089a 0x19cc56a859f0ce6 0x2ca1cfc4e7068e) (w 0x275a023c0b7008e 0x1cca059c001017e 0x2cc08340b78ef2 0x14b43bc87330e52))) (q (q (w 0xc441cb87f30d0e 0x2ce2e084750a36 0x41c000806113ad 0x2cc0a440bf8e52) (w 0x1a3405b40b3854a 0x21bc28d80bf0b8a 0xc442c287e30a5a 0xfdc059851b128a)) (q (w 0x1b2405e84750b82 0x6ba059c28f0fce 0x247c41840b78032 0x26a05ec3171092) (w 0x17641d141078412 0x13f431685888413 0x212445286d10206 0x1caa147c5f7062e)))) (q (q (q (w 0x3fc007439781be 0x156430683ff0d26 0xdc433f87550b92 0x2a8c271813c81ff) (w 0x82209ec9f313ea 0x1b7424543a38b7a 0x24c1b886550ca2 0x15aa049c11b0cf6)) (q (w 0x11aa1fbc1e51546 0x29721a3c4f5068e 0x291450d43ff8616 0x2ac4f585f50c6a) (w 0x23c407c444d8396 0x138e192879701a2 0xc962cb80d10649 0x241a273cab915a1))) (q (q (w 0x13d62df8559036e 0x11aa28dc34d1281 0x2ccc07f435186a2 0x15ae1a684468a5b) (w 0x2b42273c44909cd 0x234a024c049009a 0x8fe12f82cd047e 0x6e00e801b10ed)) (q (w 0x186a2c4c2e3142d 0x1622e4c853124a 0x159a02cc5df04c2 0x6ae33285e70356) (w 0x1bea2f3c8e508c9 0x17ce0d280dd098a 0x10ea2ffc5091935 0xb4e190899d05a6))))) (q (q (q (q (w 0xdba190c1cb11e9 0x2d1a1b7c45110ca 0x15241dc898507a6 0x19042c183810942) (w 0x19ec2d283e91366 0x1cc4fc43d38a4a 0xdbc16940738012 0x1a0412a869516ea)) (q (w 0x11cc1f4840d0d2e 0x564073852502fe 0x11bc19040e78b06 0x2cea0acc317051a) (w 0x5fe33d85250672 0x182410581b31205 0x1b9431e869d0772 0x6ce2ac86e30e9e))) (q (q (w 0x270a146c5270771 0x8b405642d38a4e 0x2dac431825b016a 0x233c3d540ad8bea) (w 0x2d625984c50d8a 0x1b60368077001d 0x1de3ec80030fb5 0x8b606b845b0025)) (q (w 0x1c041098015137d 0x2574085810506df 0x28d4116859710ee 0x15044ec8a99098a) (w 0xec2206c41f04e6 0x13041168c810bf2 0xc340be84e5096a 0x35c1b2841f02ee)))) (q (q (q (w 0x17e41fc443b8b2e 0x2aec29c8a3507f3 0x21241a0817502f2 0x10ee20f85970876) (w 0x1d0a108c2111945 0x28d2237c30d0626 0x24121b7c4b506de 0x28d4109836f045a)) (q (w 0x41429c84b507f2 0x21241a0817502f2 0x62c21d821108de 0x1f9c0bac41f081a) (w 0x21bc34f87e90fe2 0x22e4460421386f6 0x1f9c21dc4c3083e 0x84c3f987e908df))) (q (q (w 0xe0c1ca421390de 0x119423080150882 0x197c06f801b10ee 0xa7c10987ec802b) (w 0x2c4c55284888427 0x19ec37186e50c9a 0x1286209870a8707 0x12cc5d3843d11b9)) (q (w 0xd8c00389b30d2e 0x1fcc292867b0dd6 0x197410985310436 0xf940f58268800f) (w 0x21241dc823b03a2 0x3c08188e7122a 0x34406b8c090262 0x1b41b286390b2e)))))) (q (q (q (q (q (w 0x1cd438e426984e6 0x1a9400d81af0e4e 0x117c23088770976 0x2664098843d01a2) (w 0x1dc40368c7f0cba 0x12ee17182e9099a 0x1c7436181af10ed 0x74400886fd0e66)) (q (w 0x2454424800f0476 0xb8c25d81030232 0x1eac0c2826905d2 0x13340a487d51112) (w 0x14943b880cb18fe 0x84c003821b0fe2 0x27c18d400786f6 0xa7c00387e6813f))) (q (q (w 0xfa44d940078fd2 0x42c0e888388427 0x17d450d423b86be 0x12ee24c85a684d3) (w 0x286c44285f51901 0xee403384ba8a93 0x122c247852b0c82 0x165c308887905be)) (q (w 0x34409180e501de 0x127403941238cf6 0x178c50d84110bea 0x311a039c36b090e) (w 0xee4500842b03f2 0x21c1da80731546 0x4542a786950102 0xf1c09187f280e7)))) (q (q (q (w 0x14342a44123870a 0x2b9c25a84c109fa 0x1cc3cf84ed084a 0x176a039c0070d2a) (w 0x1eec39984e50d86 0x4403987f30986 0xc2c189830d03a2 0x4544248915001e)) (q (w 0x48c35e854f0206 0x2044378273054a 0x116c44b4073800e 0x6740db88770fde) (w 0x3c046833f006a 0x12341b98a8708a2 0x1e7c27e84ed0916 0x64c0958611014a))) (q (q (w 0x19ec32f8073024a 0x1fc4003808110de 0xd9c4a488bc80e7 0x18cc17382e10036) (w 0x237c26485db08ca 0x1fc43d580dd098a 0x1fb4437807304e6 0x105c507401b879e)) (q (w 0x39e37580e680e7 0x4427284430181 0x2cac08188790266 0xee4227889f12a2) (w 0x48e139867b15e2 0x137c22f843d05a9 0x162417481230966 0x1ac433d865f0b2e))))) (q (q (q (q (w 0x33b41ed41238a4a 0x1de42f087bb19ee 0xc340e884e50d86 0x40c42489150616) (w 0x34406b80df0d7a 0x5243ea82730246 0x1fcc3e287ab030a 0x149433d83cf01ce)) (q (w 0x1c00d87710fe2 0x110c36540078fd2 0x1fc42d489ce8037 0x1f9a003c29f000e) (w 0x4140604123881a 0x1c1c37b80d70886 0x5bc0c6803d00ca 0x5420f88ff137e))) (q (q (w 0x48c3f388e50fde 0x13142f3406584e6 0x11bc03240c181ba 0x167c2df80658182) (w 0x95a091c7d50fda 0x1442ca859906fa 0x1e7c03e892a8267 0x10340c5818d0f56)) (q (w 0x2d20b7c7e70876 0x165434a866d03b2 0x188c2fa87f30bae 0x107c5fe843b127a) (w 0x4cc0b7825b0fce 0x5be2ac853f0cf2 0x1f520e8c3070f05 0x48e003812302de)))) (q (q (q (w 0x48e09185c10fcd 0x1f5409189b100c9 0x17044e740658fda 0x52403281238fce) (w 0x1904144857880cb 0xf4a0b7c9990c22 0xefc0c841d98dd6 0x70407784df0b32)) (q (w 0x1f1448a87ab030a 0x6dc0b787f30206 0x1dc447581d900da 0x14fc2e085250cf2) (w 0x5be3ea85590b7e 0x1fbc0e281d90fe5 0x1c3f3816f11ca 0x524032821b00ca))) (q (q (w 0xe941a2851080cb 0xb140ee83710b96 0x172c04083f682df 0x646003806506e2) (w 0x1fac0a48abd0fa9 0x3a0c8c1910fda 0x263c3bd845100aa 0x1565f083710906)) (q (w 0x86a0dbcb5d0aa1 0x1942e5819100aa 0x5dc2064055800e 0x19613982af119a) (w 0x230a02ac055053d 0x84a0c8c41f0656 0x19e437582350526 0x1543f441c58a4a))))))) (q (q (q (q (q (q (w 0x84e116829a80ab 0x33d413a82c30f0a 0x32040f6817d013e 0x17d420f87730c36) (w 0x197436486e90fce 0xc2c2e186950d3e 0x9d416182128437 0x5f41fc809f146a)) (q (w 0x15c420f817b03da 0x27e2e1865d0fce 0xfe418d874b1469 0x5ec0ff81fd02fa) (w 0x1f9c2b8809f083e 0x19ec364821b09fa 0x17b426b861a813f 0x2e520bdc6950bae))) (q (q (w 0x1dbc14d80ad08b6 0x2d42d3820505be 0x107c34a865d0966 0x18bc16e40ad8fce) (w 0x9d414c82d1033a 0xa744d68464840b 0x19ec3fd86e88427 0x300c42f421b8236)) (q (w 0x86c449808902c6 0x1b14033821301a2 0x14e40b9820505be 0xb0413a80ad0a82) (w 0x5ec33685cf0d2a 0x7dc3cf8193083e 0x1542e187730fde 0x2b63f3867b0cba)))) (q (q (q (w 0x1a82102c35f0e3d 0x2b43d580dd05c2 0x81420f81ed0cba 0x1d0a056c0550fce) (w 0x1ccc36181bb129a 0x107c0f68205015a 0x1a7c32e87e70faa 0x320204fc055013e)) (q (w 0x27c20f820d09ae 0x170c34a87e70faa 0x338c1c7409f80aa 0x8b422d836f0f0a) (w 0x9d40dd829901ae 0x2b6102841f03fe 0x28d20ffc72707d9 0x320414b85f9045a))) (q (q (w 0xb7c05681ff033e 0x12d433685eb0b4e 0x19c0f685390fde 0x1f9c3d5841f0ee6) (w 0x14a45bb83b90776 0x197404f84fd0a56 0x27e02a85c30d3e 0x233c3b7825119f5)) (q (w 0x2b24046816b0602 0x6d43d5814300ce 0x3c543836b11be 0x300c5488655087a) (w 0x184434a83810916 0x17441d3408d8236 0x1fc3e9833d0862 0x2b9c1dc87ab0f3e))))) (q (q (q (q (w 0x23427e852b16ee 0x1543ea811b0c22 0x7a2046c7f1013e 0x23404fc055054a) (w 0x1d8a046c0950fd6 0x814250850306da 0x25626188c1099a 0x123c068843d0661)) (q (w 0x2543f387d31166 0x46c3c7879f0326 0x19ec26187c50f56 0x1fc43f587d50fe6) (w 0x23602a84b9011a 0x221455d819f10ed 0x27044ec853b146a 0xc4c0bb818100e6))) (q (q (w 0x5c46118963061a 0x23402a87f104e6 0x19341a9844c811b 0x25633d848d0916) (w 0x1fb2056c0d70bb5 0x1ea44fe408d811a 0x15844d9894f16ea 0xa842fa8255080a)) (q (w 0x2e8c1b1858301ce 0x5ae292867b0dd6 0x1fca0bbc197075d 0x23402a85b102d6) (w 0x9440f341818cba 0x9e01386e918c6 0x7dc07781770f3d 0x163c2e787e7044a)))) (q (q (q (w 0x50c0c287ab0fde 0x113c013831d1126 0x193432086550ca2 0x1f545ba83810236) (w 0x5ac3b885250cf6 0x316c3e2808d0b62 0x9e02a865d0302 0x258c0b5c1030129)) (q (w 0x16c40468525004e 0x1ec3f587f100aa 0x12c41b14027811a 0xb8c642408d8dd6) (w 0x7d412f83870c56 0xa9c02f88ef008a 0x1d7c3b1878d06da 0x12840be850302e6))) (q (q (w 0x107c2a088c1099a 0x23943bf40458b86 0x140c0e841738fde 0x19b405a85390942) (w 0x5de2eb841f0aba 0x4ec0e085530321 0x5dc3f781a511aa 0x125c3b7831f041a)) (q (w 0x15fc12786230bea 0x1fb420f86950cf2 0x18240bb861a8303 0x107c34a857f0bea) (w 0x140c183885c8323 0x186c29c84a10c0a 0x125c18f8177016a 0x1b24336817b0322)))))) (q (q (q (q (q (w 0x1fb420f86950afe 0x174099892a82ef 0x9bc1ca87ab0aa6 0x239406081a50276) (w 0x98c0bb87ef0b9a 0x60412d825f134e 0x1542e180270cf2 0x1f9c3f6841f08ea)) (q (w 0x1f5408d89550faa 0x3441da40c1804e 0x4ce13882870536 0x12120bbc1931529) (w 0x2ecc04880b503be 0x156433685eb0a72 0x1a543f38173083e 0x78c564409189fa))) (q (q (w 0x4cc04888b30126 0x294033879f0116 0x14a41dc84fd0236 0xa1467d40918a56) (w 0x5a40f18731040e 0x5dc04580e51592 0x19c04882df0f3e 0x2b9c5bb87ab014a)) (q (w 0x1542e180270cba 0x14a41dc84fd0236 0x1f5406087ed0a56 0x130c02240918fe6) (w 0x1b244aa87e70fda 0x1e2a022c11b0afe 0xd641c940c18d86 0x178a099c41500be)))) (q (q (q (w 0x22c03f809303c6 0x6243d587e70f3e 0x14e429d8411084a 0xee43f684c31182) (w 0x11427e852b0a52 0x9c3ea80910f8a 0x116c04e404580aa 0x9cc32e85970532)) (q (w 0x1d1c1be800e8123 0x112049c3b9147e 0x107c5604045813e 0x2b449e89c10346) (w 0x62c2f9887708ca 0x9cc0b880dd098a 0xee434d8092813b 0x1ccc3b282ce8127))) (q (q (w 0x165c0608abb08b2 0x6c37c409f8cba 0xb8c35187330ec2 0xc4c054401b813e) (w 0x9cc0e1856304be 0x1be44a38732813f 0x116c3ca40a9815a 0x2a400d8a07034a)) (q (w 0x182c11b8171013e 0xe3a00dc2730b86 0x1d9c6718aed08ae 0x4ec1a9827e82d3) (w 0x15740d289010b9a 0x1bfc3c0876302d2 0xaf408286f30df2 0x24425a82110e86))))) (q (q (q (q (w 0x107c032893d0382 0x8dc2bf865d070a 0x27413985c302e2 0x239c3d54065813e) (w 0x46c30883b90f8a 0x6c3f987d51012 0x23ac2bf80550fe6 0x114292802703b2)) (q (w 0x6e02a84b90fd6 0x82c0f8819d0501 0x1d1a013c1c1049a 0xee451f82670b6e) (w 0x64c35b869500ce 0x166c11a87ab01e2 0x30041858268808b 0x5ac048c1cb0562))) (q (q (w 0x27e3f885c30d2a 0x1eac07880a50d6d 0x1a445bb82350b36 0x336c04f80a589fa) (w 0x6c02a87ed0fe6 0x2f6412f89d4813f 0x27044ec88810ebe 0x29dc033407380e6)) (q (w 0x125c362899d004e 0x2ff431185f50bae 0x107c11a86950cf6 0x13042fa83ec804f) (w 0xc2c186817d1436 0x19c13380928277 0x14e2049c7ab0b36 0xac42b78179016a)))) (q (q (q (w 0x19540e0824d029a 0x14fc24b84930b3a 0x4ec049860706ee 0x1cc013825f04c6) (w 0x11e43cf81930d6e 0x1a54364855d0ab2 0x1f542bf80550b86 0x19ec11a809f0572)) (q (w 0x1eac07887f30b36 0x1ce00d87ed083e 0x124c02286510a7d 0x240421083530f3e) (w 0x1cc3f785cd11ca 0x1542e187f30cf6 0x1fb43f3841f013e 0x4ec38140738036))) (q (q (w 0x1564013825f04c6 0x1542e186950aba 0x166c04f82b90faa 0x107c3d580f10fe6) (w 0x40c00d87ed0fce 0x45408c800f0022 0xb5c553402780e6 0xedc3038163092e)) (q (w 0x1e7c0228193010e 0x2394480842106a6 0x46400780270fde 0x1f9c20f8073022a) (w 0x27c3f680550b86 0x1eac07887f30b36 0x49400240278036 0x2a8c32880670d5e)))))))) (q (q (q (q (q (q (q (w 0x255451388eb03ca 0x1eac078802706e2 0x1604f801b0fe6 0x79455180750771) (w 0x1f9c013c37111d6 0x63c2a0879f083e 0x1fb400284c50316 0x1fcc3f680a5013e)) (q (w 0x153c2f140058036 0xd4c4bd8388808b 0x1f540e580e10b1a 0x1f9c3cf807f0572) (w 0x19ec208841f084a 0x19e02a85c30986 0x12945e28c111779 0x1dac30a815680e7))) (q (q (w 0x10c01e8c01055e 0x16341988a5b00e6 0x7b466d81cb01c2 0x6c3f886f100ce) (w 0x1a7c02a85c30cf6 0x30e2021c0050986 0x112033c53902fa 0x14e43f3841100fe)) (q (w 0x1e7c078808b1182 0x130c0c5818d0f56 0x1a4429d818909fa 0x6c02184fd0a56) (w 0x1e7a021c0050986 0x107c21287e7004e 0x10c00284c30a82 0x119430c8332804f)))) (q (q (q (w 0x170c20f84c30e36 0x11620b83310882 0xab45eb89810d4d 0x19c0be850d1352) (w 0x19ec29c81790a06 0x1ce261865d0b86 0x23ac0f2802d0bc5 0x344270807f0a9e)) (q (w 0x109402287e70f3e 0x336c0398411083e 0x1a7c02a801b0de2 0x9c0c48043000a) (w 0x9e41c38156804f 0x14340bc8bd7055a 0x14e4033817d0a06 0x153c03a851080cf))) (q (q (w 0x3443f3879f06e2 0x230429c8425008a 0x13f42618a6d0312 0x15402180270d22) (w 0x267c0a64005800a 0x143f6402781f6 0xc341898732800b 0xb5c50d40438e06)) (q (w 0x137c42f86070d3a 0x2429280e902c6 0x20d41dc4045810e 0x286a039c64d0d36) (w 0x1141c58609048e 0x1dc42928071010e 0x116473807301ea 0x1d65f081e50771))))) (q (q (q (q (w 0x232049c01b19b5 0x232c3f3408d838a 0x9aa04fc2650fe2 0x2fa4200892d0492) (w 0x25403880870296 0xee404f87f10f3e 0x3c47385c30196 0x1dc429280f11812)) (q (w 0xd4c326810c810f 0x24629285810122 0x21c2af81030fe2 0x21e3b880f10b86) (w 0x1f9c4c981f70d51 0x269c3cf8075014b 0x24c33d8087008a 0x239c04687f300aa))) (q (q (w 0x6c0788c09001e 0x11600287710a4a 0x300406d85fb0949 0x13442c6810308be) (w 0x1eac11d81cb012a 0x170c33d87f10fce 0x99405240758cba 0x78402f81f2810f)) (q (w 0x1c8406a84a50362 0x10c18989830696 0x4c408189b7095a 0x21b4043879f00e2) (w 0x1f9c3d584d11432 0x1d4475801101ea 0x10e32e85c30cf6 0x149404a81030121)))) (q (q (q (w 0x1e413e83b880eb 0x23ac1b88be103ca 0x149402180750fe2 0xf43b540438b86) (w 0x1ccc2c586f90c2a 0x18d413d81570022 0x20e4157800f0626 0x21b408181190562)) (q (w 0x72c04a84d11432 0x19742e187f10f56 0x1fcc0228042807b 0x1400d8055011a) (w 0xc843d040438126 0x39c04f85f50616 0x6c0e284730b06 0x66402a85c30126))) (q (q (w 0x1e7a00dc0050086 0x119a022c199010e 0x1fcc01e804506e2 0x19ec02181950036) (w 0x143b8852500aa 0x15425c87eb0126 0x8a423b40058fd2 0xbac26c401b84e6)) (q (w 0x10e4b38426807b 0x1163e382190d4d 0x12a202ac1a50669 0x112433d815f160e) (w 0x165c16f86e080eb 0x2c0423480d107b2 0xaea043c66f09e6 0x1a4424680750206)))))) (q (q (q (q (q (w 0x14224867b010e 0x1f5414f80758d2a 0x1b1c1c1408d8de2 0x24600284490cf6) (w 0x22c09881151081 0x1f4403809381e6 0x6240c5879f0f56 0x15c43f687e716c6)) (q (w 0x24427e86910a56 0x1f5404680050196 0x3140af408d853e 0x25633d8b0d0d22) (w 0x45400780f713f5 0x19ec4998b071516 0x161c1dc833b0892 0x2c204fc00513e6))) (q (q (w 0x7e40a0819b020e 0xdcc24380cf0d7a 0xd41d083a910f2 0x187423583df0172) (w 0x165c31c80d1033a 0xcec22380810892 0x27c45888db1162 0xee419d84470faa)) (q (w 0x27cc04a86f10b0e 0xd60a48005011a 0xc9c1a6892f0fdd 0x21241858a1b13f6) (w 0x1dc44b9800f0faa 0xce43f887f30d5a 0x10145d1826d0206 0x140af844902fe)))) (q (q (q (w 0x15ac3f7408d8cf6 0xc9c4b68771001e 0x3e423689410966 0x2e8c04682a30fe6) (w 0x5fc19c815f080a 0x14224867b006a 0x13c01a408d86f6 0x2b8201ac005011a)) (q (w 0x11244758b030ad2 0x1401a808d8cde 0xc9c4fd8a5c813f 0x1f5442488f30616) (w 0x40c3f687e7000a 0x23ac246835301ee 0x29e4224867b02be 0x27e04f8005006a))) (q (q (w 0x22841dc85eb138d 0x1a542b48259019a 0x40c42840a58ab2 0xc2c00284491092) (w 0x14fc05286f10366 0x167c0ea89b10ab2 0x29e4224867b013e 0x8ca04fc005006a)) (q (w 0x212448a830b0382 0x181c1bb84930206 0x29600284490cf6 0x4942a584110c41) (w 0x17d42c881fb04b6 0x245418581c10dd2 0xee426d87d51092 0x1b41a4879b00e6))))) (q (q (q (q (w 0x19ec0af877111d6 0x40c01a8449106a 0x1b6002809f04da 0x13d41dc80c3001d) (w 0x20d403689b1073e 0x112423a809f0672 0x2d2c002803514f2 0x2a1a01ac29f000a)) (q (w 0x27d409e8879111e 0x2864272406d93e6 0x165c06c80d30f76 0x132c3ea87f104e6) (w 0x1fb432f87ab05d6 0xa45aa40738fe6 0xab448a830b0382 0x19ec474848d0206))) (q (q (w 0x9cc0028a790892 0x114c5344029814a 0x3b403687c10506 0x2c1c244855b10f2) (w 0x1f5204fc0250cee 0x24203ac7f300ea 0x1d434f87d50de2 0x254036807280eb)) (q (w 0x57c246810300ea 0x1b600284490cf6 0x107c479896f1279 0x1ce2e188010fc6) (w 0x1f7a03ac6730a35 0x23ba048c5c30412 0xe8c3fe824f03de 0x24448a80290bea)))) (q (q (q (w 0x57c1a9808d00e6 0x19ec224848d0206 0x23ac07b80750b9a 0x140368a79006a) (w 0x205c1d1881a8053 0x23ac07b80750052 0x1b401a8005011a 0x23ca014c0051696)) (q (w 0x57c2238353064e 0xd42e3867b000a 0x1fca036c7e70052 0x19ec0368489018a) (w 0xffa036c0050892 0x9ec1dc82ad0d36 0xec43f8870106ee 0xa8c580869f09d2))) (q (q (w 0x1b4081858101f2 0x454583800f0022 0x10642098449091a 0xc9c1c8805f071e) (w 0x57c1a98029088e 0xd42e3867b000a 0x6241bb85e280e7 0x104403987f10f3e)) (q (w 0x16042108127005a 0x40c08a800f071e 0x12345838353064e 0x112433d815f088e) (w 0xd42e38029000a 0x27a016c7e70faa 0xa8c224867b14f2 0x1cc5a5802c80e7))))))) (q (q (w 0xa4002806d0d3e 0x7a401a40298fda 0x664525800e805b 0x1f542c087a10ee2) (w 0x9b4081839100c6 0x250419383fb080e 0x2c041dc883506a6 0x3b4151846d09b6)) (q (w 0x19ec0af8339005a 0xa42e380050892 0xa402787e7006a 0xa60028b4b000a) (w 0x1fcc0028695010d 0xee400284490faa 0x524014852b0a52 0x5b))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6980034645),(2,2089172),(3,140203169316904),(9,123616502338691271628070930),(10,307040564950359574077073752069),(11,16980287575),(13,31434100690541789248200710),(15,74355948493304302285168775),(18,15369674953),(19,604181237028121879175312220212),(20,17114579159),(21,5172586446448372684998147017162884),(22,1148536110801395752),(27,40805009809018841502908455),(28,53332153114644),(29,727940178934492593807220351012),(30,4612122915423555797021),(31,391858251249393671),(33,6815199143272580592188348768518160),(34,563017031415988269),(35,7674638256168252833927),(36,1108003720128438407),(39,123709488275657),(40,13825794191),(42,19275915559570245102448044143702089769),(44,4612235514761699729478),(45,314467298823825115768303337525),(50,40878446414043055957848768089306865705),(51,37782769222624240055279649),(53,932355636938809479),(59,963886880704495670),(61,15100207189),(62,9731907624),(64,13490004008),(65,7379346223155702169641),(66,68726255165485),(71,38388006931717495716503634),(73,4462669919648117959655864788983944),(75,235234904478833254124061311020),(78,3579051186508106375197),(80,69827377356839),(81,27203708975712865108738092),(83,18445148034969387133320539038059397126),(84,309512818251381413798393987076),(85,4058752127206894788649),(86,50583239565331),(89,109959686316085),(91,10773348923201055662101),(93,391853303446970375),(94,74356870952077138476851253),(95,8052374135008961297316442509058089),(96,8052403840430714881346622436982788),(97,8523427206779434082451),(99,572025875844210733),(113,3099179116718851145732),(117,1099002018432000147),(120,10537312308),(124,14295408692),(126,117108525670452),(127,9371986446866886238354),(128,7822122130718134927413),(136,6715335501243961450549),(137,12282159236),(139,1153045213423575185),(142,968374535534575763),(143,7932955736241568268423),(145,14363033800),(153,468417796855111687),(154,7268868402552519434281),(163,495452590436827177),(164,1499176),(166,9002857882567748780084),(167,418865005472260125),(168,963886877013344311),(169,4612109407376003186714),(172,67103315660577948496748585),(173,631419546256495281921452195974),(176,1013431976714674321),(178,623988277066311086771828523061),(183,1040457422434017320),(184,30239925542919),(186,307040565614550463615691317301),(187,8117490733720443977873),(193,9371648620262064889941),(194,15100813340),(195,47834259333127),(211,4280099542543949438981),(213,4612154448320548741165),(214,55531041890309),(219,9445746396616359223456),(220,572024226576769071),(221,287233221647558180357093531668),(222,774709854475821097),(223,1026915284114505769),(233,414377898989232148),(234,109963377451062),(235,121504558489629),(237,15101247573),(238,127004801294376),(240,17531453724441157293981700),(244,12214247465),(245,309513120224685469469543284740),(246,56630217924649),(251,1108011407313805329),(256,572016533216993321),(257,572013781216206870),(258,463924092832391175),(260,7858875982535073374249),(263,69825901404205),(264,57179973853229),(270,486444291267928137),(272,4501284810151336230941),(273,563000534983155732),(278,1012666387638228292889693560853),(279,328789163828887559),(280,950323298754396180),(282,16980549684),(284,232759024621528827622867386372),(286,563017027187785773),(287,4612154448317528793129),(288,30239925592079),(293,79169736704041),(295,495449290224042025),(297,27203930345656096844718084),(302,572016533283668015),(304,468425493705203782),(318,8301958181607116439685),(325,990895282651799685),(326,1148541615004664012),(327,7932671966029300555829),(328,69827377766485),(331,32988905898004),(335,426024),(337,16443416628),(340,617050328453906449),(346,572014334193680454),(348,1499188),(350,33539064520726),(351,38388006927186405009727496),(355,56631627538511),(356,3837314625581896466439),(358,563010433339228201),(361,140202833862860),(362,9076811512392852299977),(364,9335097462319832735908),(365,9076897086833086128283),(375,572025878931480629),(378,8449599697538193727694),(379,60480388079689),(380,4501528025423680036883),(381,16443547700),(382,9003056068993060839629),(383,139100905775156),(385,16980295893),(386,1135012122142801973),(387,17282032991171654906570473737214828597),(388,64379912048927321551708201),(391,571990141984759834),(392,8523595835),(401,224308895670348),(402,64379912048927321551724597),(411,3837386691972967079983),(416,34088551882759),(419,1031441426414805140),(424,74054823978167353392398468),(430,139651399532649),(434,46733271146501),(436,807168341448901064183173947460),(442,139103657705574),(444,123709488226439),(445,15436677225),(447,64685353588594873255854167),(454,626471412470813048267707555908),(459,2069016245399113288403397306892294),(461,255046176606008900353307754500),(462,4685968447862754230310),(465,959335446885081129),(466,1044945627757707304),(469,270245117720600596),(470,563003283292266516),(472,224306412503116),(478,38386973864499873858363421),(480,4612235521360111845453),(481,8523825199),(482,563017031415865413),(484,572013783833567273),(485,86321730297989),(486,252568181091784311385539313736),(487,1884265),(488,4280113054991763611693),(490,16980295892),(491,5192923323600253524790751226568840),(494,633901768509583003671746486313),(499,37782510923150869070675997),(500,139103322218702),(501,562980193548083220),(503,4095645602710534299716),(504,9076870067984168173734),(506,8523620369),(510,5132058769976014962597928430387253),(513,9076843046387410673871),(519,8322211925),(532,8302025743298712567953),(535,9371986446866886279369),(537,47832715681845),(538,6510272529),(539,4320519713612351100969108315217961),(540,125908847075461),(547,118211795779636),(561,414377900465750036),(562,50583239688212),(565,120960574849172),(568,1867881),(571,2029380564179484909574),(572,9003042489464432959505),(573,4624934147632914851794180778467380),(575,77380587498732847335899188),(584,1013428127551529110),(588,1067465825119158408),(589,238715522013962260),(591,7637857377803532640389),(595,7822320292946741272648),(597,76775866352537745550262422),(604,5839167529),(614,68725181620297),(618,468430990793498671),(622,3726656680789190975524),(623,123709890871453),(624,1040449725382860996),(625,7858875989132344860732),(626,255033179546553311831286497284),(627,74357424376964631934189702),(631,56631425884201),(634,1040457422299242536),(635,138003139313814),(636,7932924208294592167999),(637,563009333559205917),(639,563003285842878544),(648,1040449724912550020),(651,68726725247036),(662,1144041314314805449),(666,69825498570814),(673,69826370838587),(674,68726724976693),(683,213861857525859),(689,61026586763311),(690,4575067281746162917404),(693,1031442526463107124),(694,454892702778236933),(699,1062977070777794724),(702,314454301432251563378183651334),(704,463909248217456662),(706,139102583701558),(715,32989040254996),(717,139100904914972),(720,68723436593188),(721,59380540940356),(723,9335151509363517784252),(725,56631426146377),(726,8117549285463603519621),(729,572012684523528277),(733,707147614802559121),(735,128108608659496),(738,119688342020209862838272041),(740,171523084306344884449166919560154700955689),(741,128108608430120),(743,128108541313065),(744,128108541542441),(745,6711574600),(746,37782769240639186508480532),(754,7859159749997756579892),(756,37480722248663321169739820),(759,2576168108468739860872858805157932),(760,1031448024693006549),(767,53332152868902),(787,3726625148993387438100),(788,68725651431484),(792,69827377799197),(796,32989040255012),(807,139103255052384),(824,1139534415213010996),(826,138551150108725),(862,7416410860734418944053),(869,4501446953483360460853),(883,9298185943824139460677),(890,572010484694515741),(892,218254266122244),(894,213858904293420),(896,224851335888900),(897,2287643987311497232388),(898,123709756710964),(902,125359358812256),(903,69827377799260),(904,51682885427219),(905,1143967637505220663),(906,563009333828001883),(907,15436906601),(913,454910296508121096),(914,3350821),(916,3252519),(917,30829305680793252013326340),(918,123709353918621),(919,3837377681477190885412),(921,217707194990636),(923,222105241501740),(924,224854020571180),(925,216060075294796),(930,3350845),(932,436899747497435209),(934,40136738152465),(936,4612140932571314167849),(939,67625804152854),(941,3252551),(943,222657145061452),(944,218259904036963),(945,217709342736460),(948,69827377856604),(950,3318097),(953,3800484189480675614761),(954,3837377684775725506565),(955,9076838533990616522884),(956,68727664451629),(958,120960709206068),(959,3837377668281373466665),(961,37480722248671019093557292),(969,563005482785480745),(972,3984965145965395329103),(979,391851654649405462),(983,954848889419759649),(989,563000534513369133),(994,68725181423645),(997,1153060607593439420),(998,1013427027905683508),(1001,7933005284632152948881),(1028,1040455223410811063),(1034,1144038014773264510),(1045,463922444504809545),(1047,69827377741886),(1048,69827377741879),(1050,1040455223410835663),(1051,69825297276990),(1053,463922444504735766),(1054,69827377766455),(1055,69825498677321),(1056,66498963579883003948712076),(1057,67624126308374),(1058,69825297047574),(1059,123709890928846),(1060,34088551882774),(1061,47832917008437),(1063,468430989786751023),(1065,562993938785738793),(1066,1153060607525888052),(1067,9371648620262064881744),(1069,53332488675407),(1072,8302034749398522765457),(1078,68725651120157),(1079,442408),(1081,1040449725517078678),(1082,69827377872990),(1083,30240126828564),(1084,968384434159108228),(1090,3320765255823988736044),(1091,954848892909838389),(1093,65799321379779458139407478663365574660),(1098,67402300438974589299048468),(1100,10805813344),(1102,1013427024684040328),(1103,1108009218089869462),(1107,1098998719897116820),(1108,8302034749398522790045),(1109,702631369247563829),(1110,563017030140600349),(1112,117111747322013),(1113,905311496099233937),(1115,1031448024021835924),(1117,38386863166019934989246508),(1119,76171329691790631067287748),(1124,1044949476248707141),(1126,34088551882790),(1127,139100905914525),(1128,1139534415213011078),(1131,572010484829167686),(1135,436895898602479645),(1136,69827176415287),(1137,3726683695789549985833),(1138,125357748035653),(1140,127008023134343),(1141,127008492937348),(1142,1040449725718257799),(1147,9003002017000097128596),(1148,4538421519069932724292),(1150,38385719337267581029810204),(1152,454910296977907782),(1156,887272903971323924),(1157,69825297104947),(1161,4685941425712012869679),(1162,30240126844950),(1164,38387453335714109019439118),(1165,68727664844892),(1166,1108003719927218271),(1168,62870636653085369849487502),(1170,38085258954455229361668140),(1172,75566940623001156706558099),(1175,68726389776452),(1176,69825498677277),(1178,572013781216280623),(1179,3800484190580187258921),(1180,66498779337648090234650756),(1181,85770296074293),(1182,436899746758975541),(1183,8302025743298712887456),(1185,16949563708181030193928527322701692967),(1189,2878034374362090676251),(1193,118210789040275),(1195,1026930671908175892),(1196,495453140528439334),(1197,38387490413869084560539692),(1198,37478951158555966760517654),(1199,139653010940109),(1200,69827377684535),(1202,9445872500153832251552),(1204,9076870067985173766183),(1205,53332421566486),(1206,563007134804705348),(1209,14295408774),(1210,38387896246746154290192452),(1211,4612109407376003227674),(1212,1031444175731146949),(1219,6612323053149397508778612607746054),(1220,572010485164662857),(1226,120960574365829),(1229,1013431426824708302),(1232,69827377856572),(1233,626471412470813050467133530206),(1234,1139534415078768788),(1239,222657480679500),(1240,15302459497),(1242,454896551270432809),(1244,116561655931021),(1246,3136320334185749331972),(1250,31131979875570177766735876),(1252,572013784303329321),(1253,69825498669118),(1254,954848891298914397),(1255,14363033704),(1261,522470889196527684),(1262,572010485097168925),(1263,1013432526134952140),(1266,57179973722149),(1267,436899746289213493),(1268,122604070322238),(1270,3837386693623241170985),(1271,69826371133495),(1274,959379983817744517),(1275,67624126308390),(1279,1026935627428962436),(1281,8523620411),(1282,486445941139210276),(1284,69827377799228),(1285,2250764014361342476316),(1288,1098999269653364757),(1289,125357748953229),(1292,563013731270221853),(1295,69827176046639),(1296,572014333589585967),(1297,1013428127953821748),(1298,454892702778335252),(1302,423386197420032007),(1306,1837521980522930254),(1312,1144000075715584033),(1313,10469777441),(1318,4280113054993441464356),(1320,564563529583925776382690467982),(1323,571987392802971689),(1328,118210788769887),(1330,118203875909655),(1331,69826370846779),(1333,69824827269160),(1337,968389382095954055),(1341,8560329699926614810760),(1342,563003286043754525),(1343,4612176964119393968160),(1344,906210193905181372407999758382),(1345,563007134804607024),(1352,999917328266616967),(1369,53332622778400),(1373,1842018980395655174),(1379,53332622934089),(1382,454914145604223049),(1384,1108003720128938134),(1389,522476937315917860),(1393,8449631216137508806790),(1396,68725987008541),(1406,8117414157133615906949),(1407,1108003719927685270),(1408,1098995421161300116),(1414,1139528917520589001),(1415,139102651064477),(1419,1031448024156020871),(1420,69827377815614),(1429,9408852908469007302810),(1433,127008023060627),(1436,905311496099233927),(1440,7932955736241568268438),(1445,122060220833975),(1447,423386197419933718),(1452,38386715538020300621275180),(1454,123709689569481),(1455,423386197889835030),(1457,53332622778385),(1459,16617114660564635238629881849370001412),(1467,53332622876701),(1480,1139534415213011092),(1481,1103499020117516429),(1483,8449622212787215507604),(1486,463926291520200745),(1491,139103052759068),(1492,33539064520742),(1494,4058752127208774099017),(1496,40545916528959928319303275651009159238),(1511,8523538487),(1514,76473782561670216627486877),(1515,57179973738535),(1520,1040455223679312073),(1522,30830486416546749686530052),(1524,123709689569425),(1526,53332622811168),(1528,1144037465621504206),(1531,27203967239144242988359686),(1533,572024230133956687),(1537,122060220588179),(1540,999917325514866823),(1548,120960574890117),(1549,9076870068535266394151),(1552,30830929165428868883472390),(1561,51682885550135),(1563,572008833883758630),(1565,1139534415213011140),(1572,31131795439656287464644612),(1578,1004372540053184550),(1581,563006585048571945),(1590,572024229798355023),(1593,572014332650053680),(1594,14646962515047495122948),(1600,60480119504941),(1605,4612235521360984342605),(1606,468426593351049284),(1611,4685968447862754492454),(1613,51682885427238),(1614,468430991934283783),(1618,4501428942933745901594),(1622,468412297619251205),(1633,563013732343971899),(1641,217707195015209),(1643,1819484489450373164),(1654,59380607868999),(1664,69825297080375),(1669,69825297096763)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x14a41dc84f30ef9 0x1fcc00280290a56 0x1f4049402d805a 0x62c259879f0f56) (w 0x2acc0338189031a 0x143f685c1083e 0x14ac29483b909fa 0xa4292802d0faa)) (q (w 0x3e4580402d8292 0x2aca01ac2a30892 0x1eaa031c02909fa 0x18c0c587f3161e) (w 0xd1c3f74063800a 0x62c3d5820901e6 0x13f400280631566 0xa429585290772))) (q (q (w 0x1401a802d0b8e 0xa429585290772 0xd618487ee805b 0xa4292802d0fd9) (w 0x18e45887e6805b 0xee43f38b0d0fe5 0xb4014852b0a52 0xb43f34067800a)) (q (w 0x13f453e87aa80db 0xee403688b100ce 0x14014852b0a52 0x19c0318a4280cf) (w 0x14ac29483b9000a 0x1fb2016c02d0052 0xa601680290a4a 0xa4559850f0fe9)))) (q (q (q (w 0x202c0ba8826805b 0x19e0c1880a80c7 0x1b6014850f1005 0x1ce3d684a71261) (w 0x165a016c02d0fcd 0x1fd203ac8770aca 0xe6c1b4407d8052 0x2ea419589010082)) (q (w 0x844179895d035e 0x1d6c116859710ee 0x28d43b187250e8a 0x9cc26084b5083e) (w 0x14d2020c4c3002a 0x1060208087862e 0x165c43b821505e5 0x102046c745045a))) (q (q (w 0x158c36a4041828a 0x1044374091862a 0x1d2020c07d08ea 0x30dc1a08105072e) (w 0xc5c42285630c02 0x23451a8d0113de 0xd045fb408d9a02 0xa4418b80751396)) (q (w 0x24404ac4190127 0x51428785391a02 0x104437807d1312 0x24404380928083) (w 0x51429984c11a02 0x24a043c0291006 0x200c0a2841d082e 0x340404885390052))))) (q (q (q (q (w 0x5243eb808700da 0xb401480411006 0xa452040418fd2 0xb4020850f00db) (w 0x14cc4e6808c810f 0x1b4253814f0a6e 0x236016804110de 0x14e43d684130129)) (q (w 0x21c1de8d010122 0x104437806d011a 0xb402087af005a 0xb40a481d4805b) (w 0x1b6014835c8083 0xc5c2fa8c1b186d 0x19fc2ac850f13de 0x1b42cf837b1362))) (q (q (w 0x1182016c041005a 0x26f41d8845d045a 0xe541dd835700c2 0xc9c1a789db071e) (w 0xce2ba85730066 0xb2c28084b50945 0x1e0c4de868f14ce 0xe54194832d0bd2)) (q (w 0x154c2d5858b03de 0xbdc64085d70066 0x8142fb81ed049e 0x1fc420f855d0cbe) (w 0xb42e7866d005a 0xa443f987e700fa 0x1dcc411403380fa 0x1fba020c803104e)))) (q (q (q (w 0x1bbc1ee406d8ee6 0xa4298806d103e 0x20943b9882080db 0x2712036c06d0522) (w 0x289414c80d70a86 0x83c0d689591892 0x1ffc3fe85f7034a 0x197c019804100da)) (q (w 0xbda019c029005a 0x67c01d40419346 0x1714442872904c6 0x12d426080410bfa) (w 0x280c29c8a210966 0x242a01dc41f0a1e 0x302020c27109f2 0x67c39988850266))) (q (q (w 0xd940ef80410532 0xb7c46784b50982 0x280c01d85391442 0x107c2bf865f0a1e) (w 0x1f433687d50236 0x1fca01dc033005a 0x1f401d806d8522 0x117c21e8afe8077)) (q (w 0xee01d87e6810f 0x8b431689751469 0x69431388e309ba 0x1bbc1ee87ee811b) (w 0xb401d85310052 0x2084373808c813f 0xb420f809f0522 0xee3f3803b00fa)))))) (q (q (q (q (q (w 0x17ba046c06710ad 0x18bc220830705c2 0x126c46f898903a6 0x1eac20f84c501ba) (w 0x107c04684750afe 0xa401680330076 0x1ce03988028067 0xce014803b0066)) (q (w 0x18041ab862d028d 0x7340f9403b98da 0x19fc032405f80be 0xa4016803300c6) (w 0xfba031c4c10986 0x1d4049845b0826 0x130426189ef1406 0xb4031806594ae))) (q (q (w 0x24f2031c1450066 0x2364c48a03012a 0x18e019806313cd 0x27bc50185fd0125) (w 0x200c52b84c10127 0x24a04ac1450052 0x295c0a2893d083a 0x18c0148803012a)) (q (w 0x192031c02d0066 0xcc0148067098a 0x1ee2032c063005a 0x24c40464067813a) (w 0xa4032806714ae 0x1cc031802d0066 0x2d02019c02900c6 0x64c45940638caa)))) (q (q (q (w 0x19e24d888480cb 0x1fa43f684c30fe5 0x23617483aa80e7 0x24e28f852305e9) (w 0xddc2c984090911 0x2f5c48c40958cfe 0x1cca04ec3150482 0xee204fc2e305d2)) (q (w 0x1be2052c491113e 0x24a058c10b020a 0x2d2c049c5231336 0x2e63e9848e816b) (w 0x2d6200ec01d04a5 0x4e40a940c18832 0x14845f440c58a26 0x6ea065c54d0aa2))) (q (q (w 0x2fa4429844b1422 0x4fa066c6650822 0x1a6c59582db1252 0x26a067c67d0896) (w 0x87c0448921008e 0x11e0b681650cea 0xae0f1802b0b39 0x19cc08980eb0b75)) (q (w 0xedc2058a510b5a 0x1cb443081950766 0x97c12e408981e6 0x2340dd409b8f06) (w 0x9cc2b1809c811b 0x12dc5fd875e813b 0x1c3c2ec8737098e 0x1b3a070c68705c6))))) (q (q (q (q (w 0x1d72073c5fd0a16 0x2092009c3690026 0x12dc3a440e986ea 0xbf420183b881db) (w 0x19b42ac85bf07fa 0x26e04d888481eb 0x3de3f58b910fd1 0x23207dc3850165)) (q (w 0x2840fa408d8cbe 0x1faa050c687143e 0x11b2083c7f50052 0x42e224846b1726) (w 0x21da086c5850fc5 0x20aa08ac597042a 0x18bc0f58bad07e6 0x8f40d482610c5a))) (q (q (w 0x45431c81090f76 0x16bc1ad8273193a 0x1d5c11e410985d2 0x4261ad82730212) (w 0x2de31c80b70b2d 0x46646683410e55 0x197c13a82e10535 0x49e5ae8a7a824b)) (q (w 0x5c3f4413397c2 0x4ee32787eb00f6 0x180c0e383190739 0x71c64b413d8b62) (w 0x14405413f8c06 0x1e4c11f80e0828f 0x38634387790b86 0x197c3a88a4d00a9)))) (q (q (q (w 0x23a02ac5bd034a 0x250c425408f887e 0x52e13985091936 0x10bc07f845105a9) (w 0x299405540ff8cfe 0x13d42f888ea8157 0x203c0408132829f 0x16d42cf89b10e1a)) (q (w 0x1fac0b787e68267 0x4ce1e785c10266 0x2f8404085cb024d 0xbbc22487e8824f) (w 0x19fc43787ef017a 0x112447488d082a7 0x46464680a282af 0x18bc22188bb0786))) (q (q (w 0x4544ab84cf097a 0x9cc2b680dd08ca 0x45647287e70fde 0x24404e841b0645) (w 0x212408281190e02 0x45400a83170682 0x1f9c3f981570fd2 0x54c0a487d5024e)) (q (w 0x41c3f887eb0266 0x27c05b40158fda 0x1b2c2ab87610e3a 0x31c05e87e9087a) (w 0x21bc33f86870372 0xc9c1188834813b 0x67416c85790772 0x19b42ac865f10ee))))))) (q (q (q (q (q (q (w 0x13f40488118813f 0x6145d3854b062e 0x27c06b80df01ba 0x1fcc33680f507fa) (w 0x21bc2ac867f0b7e 0x157404e87e90292 0x1fc400a87eb029e 0x29ac00ac7ed020e)) (q (w 0xc4c01b81208123 0x40c42580c9122a 0x13ac079889d02ce 0xb7c175893b030a) (w 0x176419280850a8a 0x5c23a87ef0fe6 0x20400a82a50fda 0x206509816c806f))) (q (q (w 0x614275872d01e6 0xc9416f82eb1276 0x11c401b87ef0fe6 0x2440a3801710de) (w 0xde00a87ed00f6 0x5401b80250165 0x77402b8598810b 0x34c4f28b6680af)) (q (w 0x165c18683130032 0x108c2e0884b0c72 0x1e7c3f987e705d6 0x2461398199030a) (w 0x34407983eb0f55 0x4c4154879e813b 0x56a04fc5c10222 0x40c02b89150382)))) (q (q (q (w 0x22dc45f8327013e 0x1fcc3f38679013a 0x19cc2ac85bf0fea 0x21bc04880250292) (w 0x11d400b8025010a 0xdc2ae80150fda 0x543f6807b0fd2 0x11d44b080e8806f)) (q (w 0xdc3f840578fc2 0x645168238806f 0x197c139829b0532 0x6601b83e70a12) (w 0xb8c174814b006d 0x5c3f984550032 0x66437857f020e 0xda042c86f179e))) (q (q (w 0x24600c857f107a 0x23a44b981d708d9 0x19bc58784490f56 0x15fc01b87f30fd6) (w 0x21bc04880850032 0x1fd2042c1230033 0x37c5f24091800a 0x235c01c80ad007e)) (q (w 0x1fa403987eb087e 0x1a7c048868701ce 0xf543f940398a62 0xdc04283850072) (w 0x24201cc0190afe 0x280c02d403f8032 0x1fbc4ed83170a1e 0xc9c01f865f0fd2))))) (q (q (q (q (w 0x5bc2e58371074a 0x15fc01b8039005a 0x1fc400cc86f0032 0x43c41d87e68073) (w 0x91201fc0390a12 0x904427856309aa 0x28a02dc273039e 0x1464289875700b2)) (q (w 0x16c084810f1096 0x1f9c1ad8c3306b6 0x1fcc01b801906f6 0x30ca01bc03f002e) (w 0xdc3f5403f8a12 0xec431783c0806f 0x1ce423e896b06c2 0x10cc284810f007e))) (q (q (w 0x174c2aa83370356 0xe1422a865f0e2e 0xfe01c8019004a 0x1eac3968327125d) (w 0x1661c284550ba6 0xfac2b680d309c9 0x6ac219810f00b2 0x115438b85d30aaa)) (q (w 0xe4012838504e6 0xdc01f87ed0032 0x21bc3f580170fe6 0x1f9438987ec806f) (w 0xdc003880b102a 0x6402b40078032 0x23c03b4039800e 0x141c01c8bcf0fb2)))) (q (q (q (w 0xdc1bf8007006e 0x2f3c0864037800e 0x1fac0a48007006e 0x20f401bc07d000f) (w 0x6a437c40398faa 0x256c08284770ec6 0x27745f683410c02 0x143c4f78a03108a)) (q (w 0x2c3c3d58a43062e 0x9cc49a80390fe6 0x6400387f10faa 0xa3c3ea4039806e) (w 0x1c23a8039002a 0x6245f64037806e 0x34455d86bd0762 0xef430080750206))) (q (q (w 0x280c15683411396 0xb418b850f13de 0x9cc48980370fd2 0xa43ea87f10fea) (w 0x1fd41488019000e 0xdc00380290fd2 0x11d41478014805b 0x41c01687d5000e)) (q (w 0xf3a003c00708ea 0x2e5a003c0070032 0x1a00ac44901e6 0x660f480078292) (w 0x12bc60c811d10f1 0x25cc5a5852f17e2 0x2bfc568802914e6 0xd44453402d8892)))))) (q (q (q (q (q (w 0x1a0c016403781e6 0x19a016c0190236 0x290c3d580d117da 0x280c24a80371272) (w 0x1c4af852f17e2 0x2409f803b09fa 0x1c01484e70fe2 0x1a0c08d844915fe)) (q (w 0x1f9c00c8b4b09fa 0x22ac3f94009805a 0x11b43cf866f0796 0x257c5f88b631272) (w 0x23b44b987e709fa 0x2d2c57f802d0012 0x46c34180290892 0x242403540098032))) (q (q (w 0x394255843d001e 0x1f4c05c83cb01a2 0x1eac1fa879f00ca 0x1a0c014850f16ee) (w 0x1fa432f80190236 0xcc3f4402d8012 0x41c3f68009005a 0x11c041400988ea)) (q (w 0x2bfc085899513fe 0x13ac39689a50092 0x1c224804f002a 0xee200ac1950262) (w 0xb60ca842902ee 0x13dc24c864117a9 0xce007887914e6 0x11442918ae30cad)))) (q (q (q (w 0x1a0c4a98c03050e 0xdc34c8140806f 0xada01cc00f023a 0x59c32a814305ae) (w 0x13402584df091e 0x1a0c44f800d06f2 0x46c29888990262 0x137c25980868077)) (q (w 0x14c444c865f15fa 0xfe08d86830012 0x2d7426f86ed0aa1 0xa400380830922) (w 0x46c0988683113e 0x17c05080a8809f 0x12cc40482950fe2 0x2bf426f803f0fce))) (q (q (w 0x14c444c801100f2 0x17415f811b0012 0xb7c00380290fea 0xb429184de807f) (w 0xfc007804f1806 0x4c444f82df0076 0x1a0c08d80150fd2 0x2429888990032)) (q (w 0xc1408f403f8fe6 0x2104247822b0caa 0x34026804b0076 0x46c0988683113e) (w 0x2429888990032 0x1a1c01f86ab0966 0x197c01487f50fe6 0x2c010884080af))))) (q (q (q (q (w 0x10a40ae80468017 0x13c08e8be9005a 0x12cc02b800b001e 0x1fcc343803f0d56) (w 0x227c32f80290fea 0x64341811b0262 0x8600485311132 0x13f401fc2b50fe1)) (q (w 0x13e599804786a6 0x3c04189531806 0xa43fa803b005a 0x84278800b000e) (w 0x46c341889f0262 0x2429888990032 0x26d42bd87ee805b 0x26e41f086410ca2))) (q (q (w 0xee427e848f0082 0x3024026804b1082 0x1fd400683791672 0x6f416f80150052) (w 0x2c003802d0602 0x227c098802109e2 0x226400c811b0d06 0xf8a006c0090a62)) (q (w 0x2d744b283990d72 0x1acc01b87ee8077 0x1f9c08b87230d6a 0x5741dc803b0106) (w 0x254c08e8353127e 0x2c016800d001e 0x1743f4802109e2 0x227c0038131002a)))) (q (q (q (w 0x226400c811b0d06 0x118a005c0090a62 0x10f419381a50baa 0x2c5c53983a10fde) (w 0x227c0038b5d06e6 0x36004811b0d06 0x18a00ac1f7000d 0x144417848f0616)) (q (w 0x22c05784fd00a6 0x543cf8be902c2 0x343f386270fde 0x34400380290fea) (w 0x137c09680f30fd2 0x1a0c44f83790772 0x14c444c80190236 0x3bc072800f0012))) (q (q (w 0x4d43f7400d8016 0xdcc58b80330742 0xee4096800716ba 0x46c341889f06f2) (w 0x39400780090032 0x343f9800b01de 0x13dc4678bd4802b 0x22c05780530132)) (q (w 0x17ac0fb879f17d2 0x1f9c31387ef0cda 0xee400687f3002a 0x3c3f48379025a) (w 0x34407280ef01e6 0x1a0c08d889f0016 0x14c444c80070032 0xb84110400b8012)))))))) (q (q (q (q (q (q (q (w 0x6c082857d0d1e 0x9cc18b8171055a 0x7dc4ab400d800e 0x123c3cf80dd087a) (w 0x13403487e90fce 0x1eac00380491672 0x46c09886830016 0x1fa405a8034802b)) (q (w 0x1eac003893b0f8a 0x46c341889f0016 0xd4c01f401b8012 0x152c02789528043) (w 0x1e45ae83e9001e 0x227c01487f50922 0x1fcc004811b0d06 0x7dc3cf402d8036))) (q (q (w 0x1a0c00380710067 0x189c3f7866d0072 0x4c400a802d0fce 0x46c341889f000e) (w 0x6c3f980f701ba 0xa43fa800d0faa 0x2c3d584750012 0x29cc2a383d6802b)) (q (w 0x1fba01acb5d1522 0x1c01cc62703ee 0x1e7c00587ab01ba 0x1bc01a403b8d06) (w 0xde41dc803b0fce 0x1fcc08d8683113e 0xd600481990036 0x4f439c83230569)))) (q (q (q (w 0x9f41a983710fe2 0xeec003849b024a 0x1f5408d8683014a 0x1fd400587ab001a) (w 0x300a01dc0090052 0x3c2888953008e 0x5401a80dd0076 0x2400d87f301ee)) (q (w 0x1eac00687d508ea 0xd601487f50016 0x1c01a80390fcd 0x6643cf80dd0d06) (w 0x6c3f980f7002a 0x343ea84750012 0xa43fa800b0f56 0x1fc200ac015025e))) (q (q (w 0x23b419387ef173a 0x1c4438c3b016a 0x2408d8683113e 0x343ea801b0fe6) (w 0xa43fa800b0f56 0x844a94035802a 0x152c080851109fa 0x12445ae803b07d2)) (q (w 0x2408d8683113e 0x343ea801b0fe6 0xa43fa800b0f56 0x5401a897301a2) (w 0x252c25e8ca48043 0xeec18c85fd0136 0x1a141dc86d30d9e 0x300c01b84fd0a46))))) (q (q (q (q (w 0x2408d8683113e 0x1fbc336849b024a 0x1fa43f380070c4e 0x54068803512e6) (w 0x343ea801b0fe6 0xa43fa800b0f56 0x15dc2ac85ce806f 0x1c1dc85eb0af6)) (q (w 0x173c2bc40398cda 0xe44048aff0ca2 0xdc0078031005e 0x1f9c31387ef0cda) (w 0x1a0c44f80070042 0x6c3f980090236 0x2c3d5800d0faa 0x1fa406880290fea))) (q (q (w 0x4ac00a803512e6 0xdc0804009802a 0x240118129005a 0x1f5400a803512e6) (w 0x1eac01487f5001a 0x2600385c30016 0x23aa005c3f110e5 0xb24071400d93be)) (q (w 0xa5c31b8277065e 0x1c0d289b50efe 0x1be432f888a802b 0xd5405f87628037) (w 0x12cc2638bb106b6 0x127c4fa4021958e 0x243f540238686 0x19cc4538978805b)))) (q (q (q (w 0x13ac2168088805f 0x195400f889c8063 0x11b4089800f0c92 0x3cc339834d01d6) (w 0x8200fc4eb0e5a 0x13fc00c82a50a12 0x1f9a010c02d000e 0x5c3f94035804a)) (q (w 0x8401cc02d006f 0x1fb43398035083e 0x29fc21b402181e6 0x174c3cf8055031a) (w 0xb428480070006 0x4c401181128077 0x64c07987e700fe 0x1fcc079803a8047))) (q (q (w 0x64011802d002e 0x18cc28287988077 0x316c2d085670b92 0x69407085d9047e) (w 0x107c01680070cbe 0x8401d87f30fde 0x1eac01687ed002e 0xc1d185d28043)) (q (w 0xb400b87f3000e 0x5416f80808077 0xb41c280030fde 0xacc01880328007) (w 0xe14001801f005e 0x3cc39684eb0076 0x840c28019000e 0x14241e640038f56)))))) (q (q (q (q (q (w 0x177c316868909de 0x22b401e885b0c52 0xe417584cb09f6 0xb43f68003000e) (w 0x97c117801a802b 0xf442d85df17ae 0x13ec06c80d3083e 0x1fcc49d84cb075a)) (q (w 0xc0a28017000e 0x5600a802d0fda 0x7e01680fb0075 0x3442a588b705a5) (w 0x19cc003808d019a 0xac00740218332 0x1b5c36c85271252 0x15640678be90a96))) (q (q (w 0x32c21c80210fe2 0xc01c82eb028a 0x1fd43cf81990cfa 0x19cc23c8019003e) (w 0x6600a803b000e 0x34c2ef81870035 0x145c31483e501b2 0x6425988470446)) (q (w 0xb4001803905d6 0xc243f780150076 0x1c001803905d6 0x1c2e18009139e) (w 0x1dda003c29f0007 0x290c2a040098cfe 0x1fcc58787e7083e 0x1fb4001877d0966)))) (q (q (q (w 0xc3f98671004a 0x5418187f2802b 0x25e200cc83d002b 0x23a400780c30012) (w 0xc2b584470892 0x24c0ac87f08013 0x1fb42e380090e0a 0x157400c85d30fd6)) (q (w 0x2f3c001800708aa 0x131c1aa80a28013 0x2b1c2408b5f0386 0x3b40878509169e) (w 0x1722007c41f10a6 0xd200cc62304be 0x1c0838015001e 0xd6c2c0400f8012))) (q (q (w 0x1e9c4b482b08037 0x26bc4bb8884803f 0x1cdc3428c8b1296 0xc2c18986e9124a) (w 0x156433c8607003e 0xf94087801b0fe2 0x286443687f50b8e 0x152c3d584b30cb2)) (q (w 0x1e7c0cc8be910c2 0x171c3fa852708f2 0x1c1445b83b9006a 0xbec083800f0fda) (w 0x1c07c8009002a 0x33b461040098006 0x17fc4b584810392 0x3e2e1810f0a12))))) (q (q (q (q (w 0xc4c1e28519012d 0x1e9c1c787570902 0x286400c4015821e 0x335a00cc5df09a6) (w 0x6e15882ad0386 0x6c18683130e71 0x31200dc3b10ebe 0x6a00fc445097e)) (q (w 0x214c00a83550032 0x17845404015821e 0x6c3c381fd04c6 0x5420d84150e76) (w 0xae200ac10f003e 0x6e3ea80198006 0x2541dc40098012 0x11fc0bb87cb0ade))) (q (q (w 0xbfc07882fb0b4e 0x7e001855910aa 0x17dc1e480ab0405 0x1429680218fe2) (w 0x1fa2012c5c30012 0x1fc2015c10700da 0x175c30d801f0bee 0x13142cd87ab0b4e)) (q (w 0x1bbc3f482fb0966 0xc2988009000a 0x119406a8012803f 0xac00f883e8027) (w 0x1f9c20f84790f3e 0xbec00385c3004a 0x1fac00481070faa 0x12e414f401f8006)))) (q (q (q (w 0x7c00180090fd2 0x96001814c803f 0xbc2015c00301f9 0xc11a402d8006) (w 0xc600182a2805f 0x111a019c00305fd 0xc23d40358006 0xee001877c8073)) (q (w 0x282a01ec0030b35 0xc511403f8006 0x11e00188fc8083 0x1f32024c00301f1) (w 0xc338404b8006 0x13e0018704809b 0x1792028c00301e1 0xc01340538006))) (q (q (w 0x9e62a81588007 0x14414581770019 0x2c4381400d8852 0x9e0e5802680a3) (w 0x20da02ac01f0fd9 0x9202bc43d123a 0x170c010402584e2 0x4dc1874021800e)) (q (w 0xf45d3800c80b3 0xb201ec1990f56 0x29a016c6fd0e7e 0x41428a851d03de) (w 0xc445d4854302e2 0x98c0168279057a 0x2254475402d84be 0x16e00880db065a))))))) (q (q (q (q (q (q (w 0xb4028805919a5 0xf0a016c31704c6 0x41439981e113ee 0x14618b870300a2) (w 0x210c15882f918e9 0x17632e87610162 0x12f422081390945 0x31ca02fc68d0a2a)) (q (w 0x133c0094063882a 0x18c3b1841b0652 0x16c016805d00be 0x1fcc3cf8317007a) (w 0x11d42e1857f0aba 0x19fc32e800703ee 0x1b2401080ff0fce 0x7c00487e900aa))) (q (q (w 0x98c12f87368027 0xc5c58c87f08043 0x3fc3f3402d8026 0x16e02a86c9005a) (w 0x261a02fc0090fd1 0x1740008061065a 0x147428a87630eb6 0x17c26683171062)) (q (w 0x170c016857f00b6 0x4c00384750aba 0x400481508003 0x6000805503b6) (w 0x4e002807b1039 0x41a006c1990019 0x51c00f80130002 0x643ea80090002)))) (q (q (q (w 0x14f430988f88003 0x143c4f783170da6 0x2c3c00087ef1486 0x12cc3f7896d0fe6) (w 0x401a83270076 0x196c23887ed0faa 0x1fa43f580010fde 0xdc400540098032)) (q (w 0x40c3f881c10cfe 0x211461b80270bea 0x1fbc2de831713de 0x1b43f6400b8002) (w 0x12cc1c688e08027 0x30441b401f805e 0x14e44c4872f042e 0xcc00f821d159a))) (q (q (w 0x1f9c47289db0026 0x16f433387ed0016 0x143c00087ef000e 0x2e00487ed0faa) (w 0x1eac3f68a430de9 0x1fac00c80090016 0x2e00087ee8013 0x103c3f480370011)) (q (w 0x8c3cf40138012 0x1eac21a87d5083e 0xf0444286310422 0x90c50487151a16) (w 0x16d45fd882f10ea 0x176433086870a0e 0x107c6568252803f 0x131c131821107a2))))) (q (q (q (q (w 0x2fec3188047096e 0x141c41789a10ed2 0x1fbc2ec86610d0e 0x170c22a80130012) (w 0x2a011c001000e 0x4c0048023003e 0x1fa42d9800a8027 0x1f52004c0090026)) (q (w 0x2934022401392c2 0x198439987630342 0x243f6401f8b7a 0x23ac31689e88013) (w 0x462de80110eea 0x6fa011c13b0fe5 0x5b40018053044e 0x1954000802b0062))) (q (q (w 0x177450240038072 0x55423040278342 0x27243ea402b88ba 0x3402016c00b000e) (w 0x1c0c028810314c2 0x2d742708327004e 0x242dc8be106e2 0x15c015402f862e)) (q (w 0x14401e810300b2 0x1d34013879f0e06 0x4401787e711ca 0x196c2dc8531062e) (w 0x1343f4867f0016 0x1fcc3f880010012 0x1f5401680070fd6 0x6140db40118032)))) (q (q (q (w 0x1b243f886ed17c2 0x9e008869f0012 0x1f9c472800d0495 0x2402087e90fe2) (w 0x18c43d580270002 0x282416f85d90402 0x1c005870f0966 0x8a005c7eb0022)) (q (w 0x2c23a80090a62 0x24009800a8013 0x7456d40098032 0x2e2ec892f058e) (w 0x22a2006c2e51985 0x13c0258b5d051a 0x211c47b4011832a 0x400140138062))) (q (q (w 0x69c37c4003800e 0xd543178633003e 0x120423e8711061a 0x14240e1896b16be) (w 0x2ec32d85ff021e 0x243fa401d800e 0x8e2e18006803f 0x196c38a800b001d)) (q (w 0x5c3f985d90fda 0x51c00f80290fd6 0x400387d50fde 0x1a2c01f400b8012) (w 0x246c28b826304be 0x2c20e84c71506 0x51c00b87f30bb2 0x1fac3f780230fda)))))) (q (q (q (w 0x4003801f0052 0x5c3f98ae90012 0x51c00f80290fd6 0x2e00c80090fda) (w 0x51c00b801d0fe5 0xa43f587ed0fde 0x4004800b003e 0x4400f400b8036)) (q (w 0x27b42e888c8801f 0x1c011857f0b46 0x10c30d40118002 0x99401089250eda) (w 0x242ec802304be 0x6740124019800e 0x70c12181f10556 0x4400c82cd124a))) (q (q (w 0x2d7416f82ed07ca 0x12402784e30026 0x1eac00685310062 0x8c00587e7001e) (w 0x1fcc3f785d90cb6 0x7c01487eb002e 0x40048007028e 0x61416f8002801b)) (q (w 0x8c3d584eb09c6 0x24dc00a80010fde 0x5c3f9800d070a 0xa43f5800b028e) (w 0x1fbc32d8023003e 0x6c0008009000e 0x1400f400188aa 0x2)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h32 h44 h59 h60 h64 h76 h92 h96 h108 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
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
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u56 := (R (R (R Z4075 u32 32) u96 96) u120 120)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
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
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4112,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1050 21),(R u101 Z1988 101),Z2823⟩,⟨(R u76 Z187 76),(R u121 Z1268 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3040 121)⟩,⟨Z510,Z1546,Z2385,Z3327⟩,⟨(R u15 Z743 15),(R Z1814 u97 97),Z2600,Z3810⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4146,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1105 85),Z2029,(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨Z363,(R u92 Z1325 92),(R u37 Z2296 37),Z3166⟩,⟨(R Z564 u79 79),(R (R Z1600 u79 79) u96 96),Z2411,Z3491⟩,⟨Z896,(R Z1866 u108 108),(R u56 Z2648 56),Z3911⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1143 21),(R u57 Z2070 57),(R u121 Z2933 121)⟩,⟨(R Z429 u137 137),Z1447,Z2340,Z3207⟩,⟨(R (R Z668 u69 69) u79 79),Z1752,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3601⟩,⟨Z936,(R u37 Z1908 37),(R u60 (R u56 Z2664 56) 60),Z4022⟩⟩,⟨⟨Z157,Z1194,(R (R Z2141 u44 44) u170 170),(R u57 Z2951 57)⟩,⟨(R Z480 u12 12),Z1506,Z2361,Z3259⟩,⟨Z715,Z1782,Z2551,Z3663⟩,⟨Z981,(R u101 Z1941 101),(R u56 Z2768 56),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4117,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1066 85),(R u101 Z1998 101),Z2850⟩,⟨Z287,(R u121 Z1280 121),(R Z2217 u108 108),(R u57 Z3111 57)⟩,⟨Z528,(R Z1552 u96 96),(R u15 Z2389 15),Z3359⟩,⟨Z777,Z1822,(R (R Z2615 u59 59) u179 179),Z3821⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4167,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1109 85),Z2042,(R u57 Z2917 57)⟩,⟨(R Z376 u136 136),Z1358,(R u101 Z2311 101),(R (R Z3180 u64 64) u190 190)⟩,⟨(R u76 Z602 76),Z1723,Z2420,Z3501⟩,⟨Z900,(R Z1870 u108 108),(R u60 (R u56 Z2652 56) 60),Z3945⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1158 85),(R u121 Z2093 121),(R u121 Z2937 121)⟩,⟨(R u65 Z443 65),(R u21 Z1456 21),Z2344,Z3211⟩,⟨Z677,Z1756,(R Z2482 u108 108),Z3610⟩,⟨Z944,(R u37 Z1912 37),Z2676,Z4032⟩⟩,⟨⟨(R u76 Z172 76),Z1220,(R Z2164 u108 108),(R u57 Z2955 57)⟩,⟨Z491,Z1518,Z2367,Z3263⟩,⟨Z721,(R Z1791 u33 33),(R Z2565 u178 178),Z3670⟩,⟨Z989,(R u37 Z1960 37),(R Z2778 u53 53),(R (R Z4068 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4126,Z35,Z35⟩,(R u21 Z1078 21),Z2011,(R (R Z2856 u117 117) u120 120)⟩,⟨(R Z298 u69 69),Z1294,(R Z2221 u108 108),(R u57 Z3124 57)⟩,⟨Z532,(R u15 Z1569 15),Z2394,Z3412⟩,⟨(R (R Z803 u12 12) u32 32),(R (R Z1842 u44 44) u164 164),Z2626,Z3854⟩⟩,⟨⟨(R u65 Z70 65),Z1129,Z2050,(R u57 Z2925 57)⟩,⟨Z402,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2325,(R (R Z3184 u64 64) u190 190)⟩,⟨(R (R u76 Z613 76) u108 108),Z1729,Z2435,Z3519⟩,⟨(R Z908 u17 17),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u60 Z2656 60),Z3951⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1168 85),(R u121 Z2106 121),(R u121 Z2942 121)⟩,⟨Z459,(R Z1470 u157 157),Z2348,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z687,(R Z1761 u97 97),(R Z2487 u108 108),Z3635⟩,⟨Z956,(R u101 Z1933 101),(R (R Z2695 u120 120) u124 124),Z4042⟩⟩,⟨⟨(R u76 Z178 76),Z1235,Z2168,(R u121 Z2979 121)⟩,⟨(R u76 Z497 76),(R Z1522 u32 32),Z2371,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨(R u15 Z727 15),Z1799,Z2586,Z3742⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1971 37),(R (R Z2802 u117 117) u120 120),(R (R Z4072 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4134,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1085 21),Z2022,(R u56 Z2875 56)⟩,⟨Z332,(R (R Z1310 u28 28) u154 154),(R u37 Z2284 37),(R u121 Z3138 121)⟩,⟨(R u76 Z547 76),(R u15 Z1573 15),(R u15 Z2400 15),Z3471⟩,⟨(R u76 Z821 76),Z1848,Z2644,Z3871⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1133 21),(R Z2060 u120 120),(R (R (R u57 Z2929 57) u59 59) u185 185)⟩,⟨(R u1 Z408 1),(R u92 (R u76 Z1423 76) 92),Z2333,Z3199⟩,⟨(R u15 Z622 15),(R Z1737 u33 33),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3525⟩,⟨Z928,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u56 Z2660 56),Z3960⟩⟩,⟨⟨(R u65 Z130 65),Z1180,Z2124,(R u60 (R u57 Z2947 57) 60)⟩,⟨Z476,(R u85 Z1490 85),Z2354,Z3245⟩,⟨Z698,Z1772,(R u121 Z2516 121),Z3644⟩,⟨Z969,(R u101 Z1937 101),(R u56 Z2764 56),Z4054⟩⟩,⟨⟨(R u76 Z182 76),(R u57 Z1248 57),Z2185,(R u121 Z3036 121)⟩,⟨(R u76 Z501 76),Z1536,Z2375,Z3321⟩,⟨(R u15 Z731 15),Z1809,Z2591,Z3765⟩,⟨(R u92 Z1033 92),(R Z1983 u167 167),(R u56 Z2812 56),Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4113,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1995 101),Z2824⟩,⟨Z190,(R u121 Z1271 121),Z2207,(R u121 Z3041 121)⟩,⟨Z512,(R Z1547 u96 96),(R u15 Z2386 15),Z3328⟩,⟨(R u15 Z744 15),(R Z1817 u97 97),Z2606,Z3816⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4147,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1106 85),(R u56 Z2030 56),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨Z370,Z1339,(R Z2299 u173 173),Z3168⟩,⟨(R u92 (R u76 Z594 76) 92),(R (R Z1602 u79 79) u96 96),Z2413,Z3495⟩,⟨Z897,Z1867,(R u60 Z2649 60),Z3916⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1144 21),(R u57 Z2074 57),(R u121 Z2934 121)⟩,⟨(R u65 Z434 65),(R u21 Z1449 21),Z2341,Z3208⟩,⟨(R (R Z670 u69 69) u79 79),Z1753,Z2464,Z3602⟩,⟨Z941,(R u37 Z1909 37),(R u60 (R u56 Z2665 56) 60),Z4025⟩⟩,⟨⟨Z160,(R u56 Z1195 56),(R Z2142 u170 170),(R u57 Z2952 57)⟩,⟨(R Z481 u12 12),Z1507,Z2362,Z3260⟩,⟨Z718,Z1785,Z2560,Z3665⟩,⟨Z982,Z1957,(R u56 Z2769 56),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4123,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1999 101),Z2851⟩,⟨Z288,(R Z1282 u81 81),(R Z2218 u108 108),(R u57 Z3112 57)⟩,⟨(R u15 Z529 15),Z1553,Z2390,Z3375⟩,⟨(R u15 Z781 15),Z1825,(R (R Z2616 u59 59) u179 179),Z3823⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1110 85),Z2044,(R u57 Z2918 57)⟩,⟨(R Z377 u136 136),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2313 101),(R (R Z3181 u64 64) u190 190)⟩,⟨(R u92 (R u76 Z603 76) 92),Z1726,Z2425,Z3505⟩,⟨Z901,(R u37 Z1873 37),(R u56 Z2653 56),(R (R Z3946 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1159 85),(R u121 Z2096 121),(R u121 Z2939 121)⟩,⟨(R u65 Z446 65),(R u21 Z1461 21),Z2345,Z3225⟩,⟨Z681,Z1757,(R Z2483 u108 108),Z3612⟩,⟨Z945,(R u37 Z1913 37),Z2677,Z4034⟩⟩,⟨⟨Z174,(R (R Z1230 u96 96) u120 120),(R Z2165 u108 108),(R u57 Z2956 57)⟩,⟨Z492,Z1519,Z2368,Z3293⟩,⟨Z722,Z1796,(R Z2567 u178 178),Z3689⟩,⟨Z990,(R u37 Z1961 37),Z2796,(R (R Z4069 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4131,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1080 21),Z2016,(R u56 Z2862 56)⟩,⟨(R u15 Z308 15),Z1296,Z2222,(R Z3129 u53 53)⟩,⟨(R u76 Z541 76),(R u15 Z1570 15),(R u15 Z2395 15),Z3415⟩,⟨(R u76 Z814 76),(R (R Z1843 u44 44) u164 164),Z2641,Z3866⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1130 21),Z2052,(R u57 Z2926 57)⟩,⟨Z403,(R u92 Z1374 92),Z2329,Z3188⟩,⟨Z618,Z1732,Z2439,Z3521⟩,⟨Z922,(R u101 Z1889 101),Z2657,Z3952⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1169 85),(R u121 Z2109 121),(R u121 Z2943 121)⟩,⟨Z465,(R u85 Z1475 85),Z2349,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z688,Z1765,Z2488,Z3637⟩,⟨(R Z957 u17 17),(R u101 Z1934 101),(R (R Z2698 u120 120) u124 124),Z4048⟩⟩,⟨⟨Z179,(R u57 Z1239 57),(R Z2169 u108 108),(R u121 Z2980 121)⟩,⟨(R u76 Z498 76),(R Z1524 u32 32),Z2372,Z3317⟩,⟨(R u15 Z728 15),Z1800,Z2588,Z3746⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1972 37),(R (R Z2803 u117 117) u120 120),(R (R Z4077 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4139,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1102 u150 150),(R u56 Z2023 56),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨(R (R Z352 u69 69) u79 79),(R (R Z1311 u28 28) u154 154),(R u37 Z2285 37),(R u121 Z3143 121)⟩,⟨(R u76 Z548 76),(R Z1575 u32 32),(R u15 Z2401 15),Z3475⟩,⟨(R (R Z827 u79 79) u96 96),Z1850,Z2645,Z3872⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1140 21),(R Z2061 u120 120),(R u121 Z2930 121)⟩,⟨(R u1 Z411 1),(R u92 (R u76 Z1428 76) 92),Z2335,Z3204⟩,⟨(R Z643 u5 5),Z1749,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3560⟩,⟨Z929,Z1905,(R u60 Z2661 60),Z4017⟩⟩,⟨⟨Z139,Z1182,Z2135,(R u60 (R u57 Z2948 57) 60)⟩,⟨Z477,(R u85 Z1493 85),Z2356,Z3247⟩,⟨Z700,Z1773,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3645⟩,⟨Z971,(R u101 Z1938 101),(R u56 Z2765 56),Z4055⟩⟩,⟨⟨Z183,(R u57 Z1251 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3037 121)⟩,⟨Z502,Z1543,Z2379,Z3322⟩,⟨(R u15 Z732 15),Z1810,Z2592,Z3769⟩,⟨Z1038,(R u101 Z1985 101),(R u56 Z2813 56),Z4105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4114,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1060 85),(R u101 Z1996 101),(R Z2832 u53 53)⟩,⟨(R Z272 u5 5),(R u121 Z1274 121),Z2209,Z3105⟩,⟨(R u15 Z524 15),(R Z1548 u96 96),Z2387,Z3351⟩,⟨(R (R u15 Z745 15) u143 143),Z1818,Z2610,Z3817⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4152,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1107 85),(R u56 Z2031 56),(R u57 Z2915 57)⟩,⟨Z371,Z1341,(R u101 Z2304 101),Z3178⟩,⟨(R u92 (R u76 Z597 76) 92),(R (R Z1604 u79 79) u96 96),Z2414,Z3496⟩,⟨Z898,(R Z1868 u108 108),Z2650,Z3943⟩⟩,⟨⟨(R u1 Z104 1),(R Z1154 u151 151),(R u57 Z2076 57),(R u121 Z2935 121)⟩,⟨(R u65 Z437 65),(R u21 Z1452 21),Z2342,Z3209⟩,⟨Z671,Z1754,Z2469,Z3604⟩,⟨Z942,(R u37 Z1910 37),(R u56 Z2666 56),Z4026⟩⟩,⟨⟨(R Z162 u12 12),(R u56 Z1201 56),(R (R Z2143 u44 44) u170 170),(R u57 Z2953 57)⟩,⟨(R u76 Z486 76),Z1510,Z2365,Z3261⟩,⟨Z719,(R Z1787 u33 33),(R Z2562 u178 178),Z3666⟩,⟨(R Z983 u81 81),Z1958,Z2770,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4124,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,(R u101 Z2000 101),(R (R Z2853 u117 117) u120 120)⟩,⟨Z291,Z1288,(R Z2219 u108 108),(R u57 Z3117 57)⟩,⟨(R u15 Z530 15),(R u15 Z1565 15),(R u15 Z2391 15),Z3385⟩,⟨(R u15 Z786 15),Z1831,(R (R Z2618 u59 59) u179 179),Z3824⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1111 85),Z2046,(R u57 Z2923 57)⟩,⟨Z400,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2316 101),(R (R Z3182 u64 64) u190 190)⟩,⟨(R u92 (R u76 Z605 76) 92),Z1727,(R Z2430 u79 79),Z3506⟩,⟨Z903,(R u37 Z1875 37),(R u56 Z2654 56),Z3949⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1166 85),(R u121 Z2100 121),(R u121 Z2940 121)⟩,⟨(R u65 Z449 65),(R u21 Z1462 21),Z2346,Z3227⟩,⟨Z683,Z1758,(R Z2484 u108 108),Z3613⟩,⟨Z946,(R u37 Z1914 37),Z2683,(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z1233 u96 96) u120 120),(R Z2166 u108 108),(R u121 Z2977 121)⟩,⟨Z495,Z1520,Z2369,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨Z723,Z1797,Z2579,Z3694⟩,⟨Z992,(R u37 Z1969 37),Z2797,(R (R Z4070 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4132,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1081 21),(R u56 Z2017 56),(R u56 Z2863 56)⟩,⟨(R u15 Z317 15),Z1305,Z2276,(R u121 Z3132 121)⟩,⟨(R u76 Z542 76),Z1571,(R u15 Z2398 15),Z3445⟩,⟨(R u76 Z816 76),(R (R Z1844 u44 44) u164 164),Z2642,Z3868⟩⟩,⟨⟨Z87,(R u21 Z1131 21),Z2055,(R u57 Z2927 57)⟩,⟨Z404,Z1384,Z2330,Z3197⟩,⟨(R u15 Z619 15),(R Z1734 u33 33),Z2444,Z3522⟩,⟨Z924,(R u101 Z1891 101),(R u60 (R u56 Z2658 56) 60),Z3954⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1170 85),Z2117,(R u121 Z2944 121)⟩,⟨Z466,(R u85 Z1481 85),Z2351,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z690,Z1770,(R u57 Z2490 57),Z3639⟩,⟨(R Z959 u17 17),(R u101 Z1935 101),(R (R Z2699 u120 120) u124 124),(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨Z180,(R u57 Z1242 57),Z2170,(R u121 Z2981 121)⟩,⟨(R u76 Z499 76),Z1532,Z2373,Z3318⟩,⟨(R u15 Z729 15),Z1801,Z2589,Z3749⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1973 37),Z2806,(R (R Z4078 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4140,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1103 85),(R u56 Z2025 56),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨Z359,(R (R Z1312 u28 28) u154 154),(R u37 Z2287 37),(R u121 Z3144 121)⟩,⟨Z554,Z1592,(R u15 Z2402 15),Z3488⟩,⟨Z883,Z1851,Z2646,Z3896⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1141 21),Z2064,(R u121 Z2931 121)⟩,⟨(R u1 Z414 1),(R u92 (R u76 Z1434 76) 92),Z2336,Z3205⟩,⟨Z651,Z1750,(R (R Z2459 u64 64) u176 176),Z3561⟩,⟨(R Z930 u81 81),(R u37 Z1906 37),(R u60 Z2662 60),Z4018⟩⟩,⟨⟨Z141,Z1188,(R (R Z2138 u44 44) u170 170),(R u60 (R u57 Z2949 57) 60)⟩,⟨Z478,Z1496,Z2358,Z3257⟩,⟨Z705,Z1774,Z2541,Z3651⟩,⟨Z972,(R u101 Z1939 101),(R u56 Z2766 56),Z4056⟩⟩,⟨⟨(R u76 Z184 76),(R u57 Z1254 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3038 121)⟩,⟨Z504,Z1544,Z2382,Z3323⟩,⟨(R u15 Z734 15),Z1811,Z2593,Z3773⟩,⟨(R u21 Z1044 21),(R u101 Z1986 101),(R u56 Z2814 56),Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4115,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1062 85),(R u101 Z1997 101),Z2849⟩,⟨Z284,(R u121 Z1277 121),Z2214,(R u57 Z3106 57)⟩,⟨(R u15 Z525 15),(R Z1549 u96 96),Z2388,Z3352⟩,⟨(R (R u15 Z748 15) u143 143),Z1819,Z2613,Z3820⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4153,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1108 85),Z2033,(R u57 Z2916 57)⟩,⟨Z373,Z1355,(R u101 Z2310 101),(R (R Z3179 u64 64) u190 190)⟩,⟨(R u92 (R u76 Z599 76) 92),Z1712,Z2416,Z3500⟩,⟨Z899,(R Z1869 u108 108),Z2651,Z3944⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1157 85),(R u57 Z2080 57),(R u121 Z2936 121)⟩,⟨(R u65 Z440 65),(R u21 Z1455 21),Z2343,Z3210⟩,⟨Z672,Z1755,Z2471,Z3609⟩,⟨Z943,(R u37 Z1911 37),(R u60 Z2667 60),Z4027⟩⟩,⟨⟨(R Z163 u12 12),Z1214,Z2161,(R u57 Z2954 57)⟩,⟨(R u76 Z489 76),Z1517,Z2366,Z3262⟩,⟨Z720,(R Z1788 u33 33),(R Z2563 u178 178),Z3668⟩,⟨(R Z985 u81 81),(R u37 Z1959 37),Z2771,(R (R Z4067 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4125,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1077 21),Z2009,(R (R Z2855 u117 117) u120 120)⟩,⟨(R Z296 u69 69),Z1293,(R Z2220 u108 108),(R u57 Z3118 57)⟩,⟨(R u15 Z531 15),Z1566,(R u15 Z2392 15),Z3390⟩,⟨Z792,(R (R Z1839 u44 44) u164 164),(R (R Z2619 u59 59) u179 179),Z3825⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1112 85),Z2048,(R u57 Z2924 57)⟩,⟨Z401,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2317 101),(R Z3183 u190 190)⟩,⟨(R u92 (R u76 Z608 76) 92),Z1728,(R Z2432 u79 79),Z3517⟩,⟨(R Z906 u17 17),(R u37 Z1879 37),(R u60 Z2655 60),Z3950⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1167 85),(R u121 Z2102 121),(R u121 Z2941 121)⟩,⟨Z455,(R u21 Z1467 21),Z2347,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z684,(R Z1760 u97 97),(R Z2486 u108 108),Z3632⟩,⟨Z954,(R u101 Z1932 101),Z2689,Z4038⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z1234 u96 96) u120 120),(R Z2167 u108 108),(R u121 Z2978 121)⟩,⟨(R u76 Z496 76),(R Z1521 u32 32),Z2370,(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,⟨(R u15 Z725 15),Z1798,Z2580,Z3696⟩,⟨Z995,(R u37 Z1970 37),Z2798,(R (R Z4071 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4133,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1083 21),(R u56 Z2019 56),(R u56 Z2869 56)⟩,⟨(R Z323 u5 5),(R (R Z1309 u28 28) u154 154),(R u37 Z2278 37),(R u121 Z3137 121)⟩,⟨(R u76 Z546 76),(R u15 Z1572 15),Z2399,Z3449⟩,⟨Z818,Z1845,Z2643,Z3870⟩⟩,⟨⟨Z88,(R u21 Z1132 21),(R Z2058 u120 120),(R u57 Z2928 57)⟩,⟨Z405,Z1393,Z2332,Z3198⟩,⟨(R u15 Z621 15),(R Z1735 u33 33),Z2450,Z3524⟩,⟨Z925,(R u101 Z1895 101),(R u56 Z2659 56),Z3959⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1171 85),Z2122,(R u121 Z2945 121)⟩,⟨Z469,(R u85 Z1487 85),Z2353,Z3240⟩,⟨(R Z695 u142 142),Z1771,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3641⟩,⟨(R Z962 u17 17),(R u101 Z1936 101),Z2753,Z4053⟩⟩,⟨⟨(R u76 Z181 76),(R u57 Z1245 57),Z2183,(R u121 Z2982 121)⟩,⟨(R u76 Z500 76),Z1533,Z2374,Z3319⟩,⟨(R u15 Z730 15),Z1808,Z2590,Z3756⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1974 37),(R u56 Z2811 56),Z4103⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z4141,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1104 85),(R u56 Z2028 56),(R (R u56 Z2882 56) u184 184)⟩,⟨Z360,(R (R Z1314 u28 28) u154 154),(R u37 Z2290 37),Z3158⟩,⟨Z558,Z1597,Z2409,Z3489⟩,⟨Z894,(R Z1865 u108 108),Z2647,(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z101 1),(R u21 Z1142 21),(R u57 Z2067 57),(R u121 Z2932 121)⟩,⟨(R u1 Z420 1),(R (R (R u92 Z1442 92) u96 96) u124 124),Z2339,Z3206⟩,⟨(R (R Z665 u69 69) u79 79),Z1751,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3598⟩,⟨(R Z932 u81 81),(R u37 Z1907 37),Z2663,(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨Z151,(R u56 Z1189 56),(R (R Z2140 u44 44) u170 170),(R u60 (R u57 Z2950 57) 60)⟩,⟨Z479,Z1500,Z2359,Z3258⟩,⟨Z709,Z1775,Z2547,Z3661⟩,⟨Z980,(R u101 Z1940 101),(R u56 Z2767 56),Z4057⟩⟩,⟨⟨(R u76 Z185 76),(R Z1256 u17 17),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3039 121)⟩,⟨Z505,Z1545,Z2383,Z3325⟩,⟨(R u15 Z736 15),(R Z1813 u97 97),Z2594,Z3774⟩,⟨(R u21 Z1046 21),(R u101 Z1987 101),(R u56 Z2815 56),Z4107⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
