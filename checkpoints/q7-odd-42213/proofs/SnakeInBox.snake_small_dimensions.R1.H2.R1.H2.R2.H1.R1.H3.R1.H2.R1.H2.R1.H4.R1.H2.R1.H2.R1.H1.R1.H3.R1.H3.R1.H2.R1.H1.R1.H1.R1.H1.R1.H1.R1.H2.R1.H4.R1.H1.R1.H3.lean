import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2297848 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 106114751783057) (lf 23757373539) (lf 141838207991812)) (node (lf 6493974569610265067656) (lf 69823350956087) (lf 208915397443676) (lf 6493974569610265067656)) (node (lf 1794203) (lf 181425459019852) (lf 3473717) (lf 1794203)) (node (lf 127005875314855) (lf 1540282755446259734) (lf 3457393) (lf 127005875314855))) (node (node (lf 4764803079) (lf 3959873587) (lf 16175177933) (lf 4764803079)) (node (lf 204821) (lf 12819292335) (lf 141304358772929) (lf 204821)) (node (lf 999903581619568790) (lf 8707854109071898083468) (lf 3506497) (lf 999903581619568790)) (node (lf 385069) (lf 1810525) (lf 3383707) (lf 385069))) (node (node (lf 84122371432583) (lf 101167352037526) (lf 132507191861423) (lf 84122371432583)) (node (lf 10268893319) (lf 9445602264933327044768) (lf 3547567) (lf 10268893319)) (node (lf 12953329809) (lf 53331750395921) (lf 3424597) (lf 12953329809)) (node (lf 12684992653) (lf 69825498701903) (lf 12684992653) (lf 12684992653))) (node (node (lf 11611021453) (lf 104466222637210) (lf 1153054011731607728) (lf 11611021453)) (node (lf 1261025489527685128) (lf 15503909063) (lf 3227941) (lf 1261025489527685128)) (node (lf 3020201989) (lf 16174948497) (lf 3490145) (lf 3020201989)) (node (lf 16040452239) (lf 17114587351) (lf 16040452239) (lf 16040452239)))) (node (node (node (lf 4630585349) (lf 97318390276241) (lf 13208364209916567371814) (lf 4630585349)) (node (lf 7674638256168252833928) (lf 11732417495893935570990) (lf 2089087) (lf 7674638256168252833928)) (node (lf 12684845205) (lf 1679437) (lf 3408183) (lf 12684845205)) (node (lf 819750800968704134) (lf 122060220711062) (lf 3391859) (lf 819750800968704134))) (node (node (lf 13355786375) (lf 169328146415636) (lf 1957999) (lf 13355786375)) (node (lf 1237015) (lf 35738356260897) (lf 141303352131776) (lf 1237015)) (node (lf 35736342700049) (lf 7449747535) (lf 3293509) (lf 35736342700049)) (node (lf 12483674284) (lf 6510321741) (lf 3539327) (lf 12483674284))) (node (node (lf 10268778631) (lf 101717107875993) (lf 1080995317645164718) (lf 10268778631)) (node (lf 118207768879239) (lf 1679557) (lf 3375385) (lf 118207768879239)) (node (lf 12953329817) (lf 16174948559) (lf 3359063) (lf 12953329817)) (node (lf 1433647) (lf 12913288357382577635406) (lf 1433647) (lf 1433647))) (node (node (lf 13758734477) (lf 499771) (lf 1007667) (lf 13758734477)) (node (lf 119309428007049) (lf 1035945575865442438) (lf 3522857) (lf 119309428007049)) (node (lf 11342749829) (lf 6107619411) (lf 3342691) (lf 11342749829)) (node (lf 35737416622097) (lf 53332689952801) (lf 35737416622097) (lf 35737416622097)))) (node (node (node (lf 10000343173) (lf 106114751733905) (lf 15503769766) (lf 10000343173)) (node (lf 10134659219) (lf 12953575611) (lf 1720444884831944766) (lf 10134659219)) (node (lf 846764701211852940) (lf 6241755205) (lf 3522871) (lf 846764701211852940)) (node (lf 26940786663461) (lf 15101272217) (lf 3219847) (lf 26940786663461))) (node (node (lf 13355901063) (lf 34638307581975) (lf 69826572574799) (lf 13355901063)) (node (lf 47830433718279) (lf 1441187618913386528) (lf 3227907) (lf 47830433718279)) (node (lf 1297089473536073744) (lf 16040730831) (lf 3195211) (lf 1297089473536073744)) (node (lf 7315267629) (lf 15101305051) (lf 1490998) (lf 7315267629))) (node (node (lf 92919001325701) (lf 105565532782744) (lf 62129856946257) (lf 92919001325701)) (node (lf 118209782145171) (lf 56630687948871) (lf 3490073) (lf 118209782145171)) (node (lf 15101075617) (lf 15101206733) (lf 3539287) (lf 15101075617)) (node (lf 7449468967) (lf 123710025162959) (lf 7449468967) (lf 7449468967))) (node (node (lf 11745239183) (lf 499757) (lf 1666398938913718322) (lf 11745239183)) (node (lf 7969822186296669536392) (lf 14564237449) (lf 3260715) (lf 7969822186296669536392)) (node (lf 30239724216359) (lf 186923151409172) (lf 3228009) (lf 30239724216359)) (node (lf 62126769446957) (lf 1585320401323032608) (lf 62126769446957) (lf 62126769446957)))) (node (node (node (lf 11074183301) (lf 8855301943827497320616) (lf 1941613) (lf 11074183301)) (node (lf 1677893651) (lf 12953575599) (lf 1153061708313116862) (lf 1677893651)) (node (lf 990895282853150860) (lf 14832771277) (lf 3309887) (lf 990895282853150860)) (node (lf 10920940892388331913224) (lf 6376087635) (lf 3441021) (lf 10920940892388331913224))) (node (node (lf 22541666164743) (lf 101717107859607) (lf 13503521126143398363182) (lf 22541666164743)) (node (lf 10256632912558071889926) (lf 141300197695665) (lf 3350935) (lf 10256632912558071889926)) (node (lf 1843361) (lf 8781650092566125265038) (lf 3342667) (lf 1843361)) (node (lf 11879686309) (lf 53332690034775) (lf 1884262) (lf 11879686309))) (node (node (lf 10268844169) (lf 94905178124558541550665754) (lf 13577312605488510795824) (lf 10268844169)) (node (lf 1253401) (lf 1468229558850871302) (lf 3244321) (lf 1253401)) (node (lf 123708011454609) (lf 123709085556881) (lf 3375457) (lf 123708011454609)) (node (lf 12819226791) (lf 17114603743) (lf 12819226791) (lf 12819226791))) (node (node (lf 13892968591) (lf 1564735) (lf 8523833435) (lf 13892968591)) (node (lf 155037179535378) (lf 118760544960648) (lf 3211569) (lf 155037179535378)) (node (lf 56628540203047) (lf 52232641372183) (lf 3285391) (lf 56628540203047)) (node (lf 62126769446929) (lf 9445746397716005191840) (lf 62126769446929) (lf 62126769446929))))) (node (node (node (node (lf 9798992004) (lf 132504104607919) (lf 15839297700) (lf 9798992004)) (node (lf 7674566190327676371080) (lf 69823350956079) (lf 208915397443644) (lf 7674566190327676371080)) (node (lf 14698111123) (lf 1695949) (lf 3506485) (lf 14698111123)) (node (lf 127004935774343) (lf 999917878962077846) (lf 3482023) (lf 127004935774343))) (node (node (lf 4764917767) (lf 4094058533) (lf 132507057627309) (lf 4764917767)) (node (lf 172037) (lf 17114325175) (lf 141303419248833) (lf 172037)) (node (lf 999903581619568782) (lf 1695823) (lf 3522881) (lf 999903581619568782)) (node (lf 483375) (lf 6510321755) (lf 3408255) (lf 483375))) (node (node (lf 92918464454791) (lf 104465886920854) (lf 140203773452495) (lf 92918464454791)) (node (lf 12282175639) (lf 9445602263833815416992) (lf 3383707) (lf 12282175639)) (node (lf 15100813457) (lf 62128917192721) (lf 3473749) (lf 15100813457)) (node (lf 15906349229) (lf 69825364451415) (lf 15906349229) (lf 15906349229))) (node (node (lf 13758505101) (lf 1548349) (lf 1153054011597390000) (lf 13758505101)) (node (lf 1261025489527668744) (lf 14430036103) (lf 3309861) (lf 1261025489527668744)) (node (lf 1315075283132653572) (lf 132506252353681) (lf 3514795) (lf 1315075283132653572)) (node (lf 8781505959783715618958) (lf 17114587343) (lf 8781505959783715618958) (lf 8781505959783715618958)))) (node (node (node (lf 2483200005) (lf 106114751766673) (lf 13208364209916567142438) (lf 2483200005)) (node (lf 1204243) (lf 11732696719620923932718) (lf 69826438225983) (lf 1204243)) (node (lf 14832328853) (lf 5436448837) (lf 3424567) (lf 14832328853)) (node (lf 1035923583082487942) (lf 15101272279) (lf 3252619) (lf 1035923583082487942))) (node (node (lf 10134610055) (lf 1387141673934684180) (lf 69826572574823) (lf 10134610055)) (node (lf 30238247673875) (lf 1441187619047702576) (lf 3162371) (lf 30238247673875)) (node (lf 53328528744465) (lf 6375989319) (lf 3227975) (lf 53328528744465)) (node (lf 1417261) (lf 794717) (lf 1179664) (lf 1417261))) (node (node (lf 84122371432581) (lf 106115288604825) (lf 1144046262788145326) (lf 84122371432581)) (node (lf 118209782161559) (lf 13758931077) (lf 3408153) (lf 118209782161559)) (node (lf 15100813465) (lf 14027448465) (lf 3408215) (lf 15100813465)) (node (lf 4228259887) (lf 123710025195735) (lf 4228259887) (lf 4228259887))) (node (node (lf 918828891648401540) (lf 4362575917) (lf 811091) (lf 918828891648401540)) (node (lf 6789122479188201341064) (lf 14564253893) (lf 3162411) (lf 6789122479188201341064)) (node (lf 11611185285) (lf 5839151123) (lf 3359079) (lf 11611185285)) (node (lf 62126769446959) (lf 1585320401457348688) (lf 62126769446959) (lf 62126769446959)))) (node (node (node (lf 13221568645) (lf 132504104607913) (lf 130857387475110) (lf 13221568645)) (node (lf 84672462880915) (lf 106115691372719) (lf 1720444884026638398) (lf 84672462880915)) (node (lf 990879889287708812) (lf 7315497029) (lf 3391803) (lf 990879889287708812)) (node (lf 57727112224777) (lf 123159866687640) (lf 3375485) (lf 57727112224777))) (node (node (lf 13356032135) (lf 1396149973036711974) (lf 69826572574767) (lf 13356032135)) (node (lf 47832447000599) (lf 141300197744825) (lf 3252619) (lf 47832447000599)) (node (lf 1319065) (lf 16040714439) (lf 3244363) (lf 1319065)) (node (lf 4094009381) (lf 15101305037) (lf 1572928) (lf 4094009381))) (node (node (lf 10268778629) (lf 1531963) (lf 62129856946225) (lf 10268778629)) (node (lf 12282159239) (lf 56630151012359) (lf 3522841) (lf 12282159239)) (node (lf 106113677861009) (lf 16174948557) (lf 3359067) (lf 106113677861009)) (node (lf 7449600047) (lf 15101321431) (lf 7449600047) (lf 7449600047))) (node (node (lf 13892722831) (lf 12953559227) (lf 1040507) (lf 13892722831)) (node (lf 7969822190145161576584) (lf 118761216065732) (lf 3309867) (lf 7969822190145161576584)) (node (lf 56628003282983) (lf 186922480205844) (lf 3178861) (lf 56628003282983)) (node (lf 35737416572945) (lf 123709890961617) (lf 35737416572945) (lf 35737416572945)))) (node (node (node (lf 13221666949) (lf 450611) (lf 7584194637) (lf 13221666949)) (node (lf 172051) (lf 17114341567) (lf 140203706269886) (lf 172051)) (node (lf 14966546575) (lf 14832738501) (lf 3375425) (lf 14966546575)) (node (lf 792726454291169416) (lf 104576584825608357357961242) (lf 3506557) (lf 792726454291169416))) (node (node (lf 13745036271621) (lf 855785096552431766) (lf 140203907735783) (lf 13745036271621)) (node (lf 10268893331) (lf 7121298999747529801888) (lf 3416479) (lf 10268893331)) (node (lf 10805780625) (lf 1712209) (lf 3178833) (lf 10805780625)) (node (lf 12685025453) (lf 69825498701915) (lf 1966192) (lf 12685025453))) (node (node (lf 11342585993) (lf 12819341499) (lf 13577312605488242360368) (lf 11342585993)) (node (lf 18143619768329) (lf 14430101703) (lf 3277089) (lf 18143619768329)) (node (lf 1351717) (lf 132505178579089) (lf 3408225) (lf 1351717)) (node (lf 11745419407) (lf 14967070935) (lf 11745419407) (lf 11745419407))) (node (node (lf 927837190414786694) (lf 35738356244535) (lf 8523833403) (lf 927837190414786694)) (node (lf 155037179789339) (lf 118761216065672) (lf 3375413) (lf 155037179789339)) (node (lf 56628540137479) (lf 1540282755446358086) (lf 3342703) (lf 56628540137479)) (node (lf 91882494582086001678942224) (lf 9445746397716005126304) (lf 91882494582086001678942224) (lf 91882494582086001678942224))))) (node (node (node (node (lf 1089541) (lf 132503030849681) (lf 1892455) (lf 1089541)) (node (lf 7674638256168252850316) (lf 69823216705591) (lf 208915397312572) (lf 7674638256168252850316)) (node (lf 12550627475) (lf 1794255) (lf 3522869) (lf 12550627475)) (node (lf 127005875364007) (lf 122060287959190) (lf 3539313) (lf 127005875364007))) (node (node (lf 10134560903) (lf 169328817618980) (lf 15906480301) (lf 10134560903)) (node (lf 10268876947) (lf 17114325167) (lf 141304291786976) (lf 10268876947)) (node (lf 999903581619536014) (lf 5436465223) (lf 3547567) (lf 999903581619536014)) (node (lf 163831125229612) (lf 6510321755) (lf 3441023) (lf 163831125229612))) (node (node (lf 9731907719) (lf 106115288719529) (lf 140203773452463) (lf 9731907719)) (node (lf 14429659287) (lf 1613893) (lf 3358995) (lf 14429659287)) (node (lf 15101075617) (lf 12396716465226540220432) (lf 3490133) (lf 15101075617)) (node (lf 15906218125) (lf 69825364418639) (lf 15906218125) (lf 15906218125))) (node (node (lf 112711552868493) (lf 4362575931) (lf 1007715) (lf 112711552868493)) (node (lf 101715094462613) (lf 15503777927) (lf 3408169) (lf 101715094462613)) (node (lf 95119098552453) (lf 712787) (lf 3539297) (lf 95119098552453)) (node (lf 1450033) (lf 9371954918371161194702) (lf 1450033) (lf 1450033)))) (node (node (node (lf 4630683653) (lf 132504104607917) (lf 15973802182) (lf 4630683653)) (node (lf 1543675923) (lf 11732696719070832541742) (lf 1720444884832075870) (lf 1543675923)) (node (lf 12684845197) (lf 6241787981) (lf 3473719) (lf 12684845197)) (node (lf 1035927981531652230) (lf 123709622509721) (lf 3449251) (lf 1035927981531652230))) (node (node (lf 11208351879) (lf 169328817504276) (lf 62129856897103) (lf 11208351879)) (node (lf 47830433718291) (lf 1441187619047702560) (lf 3187075) (lf 47830433718291)) (node (lf 53330676293649) (lf 7449731143) (lf 3342663) (lf 53330676293649)) (node (lf 3288703013) (lf 6510321741) (lf 1245208) (lf 3288703013))) (node (node (lf 92918464454789) (lf 105565532897448) (lf 1144045712428351662) (lf 92918464454789)) (node (lf 12282159251) (lf 1613957) (lf 3424537) (lf 12282159251)) (node (lf 12953329809) (lf 132506252353743) (lf 3424599) (lf 12953329809)) (node (lf 7449485359) (lf 140202833862875) (lf 7449485359) (lf 7449485359))) (node (node (lf 9731956871) (lf 532541) (lf 811059) (lf 9731956871)) (node (lf 7969714099905612644488) (lf 14564253833) (lf 3195179) (lf 7969714099905612644488)) (node (lf 94569275629700) (lf 6241689621) (lf 3424615) (lf 94569275629700)) (node (lf 35737416605737) (lf 1585320401457348640) (lf 35737416605737) (lf 35737416605737)))) (node (node (node (lf 10000375941) (lf 132503030800529) (lf 62129454243881) (lf 10000375941)) (node (lf 1220629) (lf 12953575607) (lf 140754603065534) (lf 1220629)) (node (lf 990895282853200020) (lf 7315628109) (lf 3211583) (lf 990895282853200020)) (node (lf 10920688686960707141640) (lf 1794139) (lf 3391869) (lf 10920688686960707141640))) (node (node (lf 7305658333200028598407) (lf 1396149973036711958) (lf 69826438291535) (lf 7305658333200028598407)) (node (lf 47832446984211) (lf 106115557171377) (lf 3293443) (lf 47832446984211)) (node (lf 1319057) (lf 14966972559) (lf 3260747) (lf 1319057)) (node (lf 7315234853) (lf 123160135155916) (lf 1753174) (lf 7315234853))) (node (node (lf 11342520453) (lf 4228358203) (lf 13577312605488510992464) (lf 11342520453)) (node (lf 14429642887) (lf 56630687883271) (lf 3195163) (lf 14429642887)) (node (lf 123705863905425) (lf 14027432081) (lf 3211615) (lf 123705863905425)) (node (lf 11879702695) (lf 140202833862863) (lf 11879702695) (lf 11879702695))) (node (node (lf 11745222791) (lf 12953559213) (lf 1007707) (lf 11745222791)) (node (lf 7969822190145161560200) (lf 972891882010476680) (lf 3326251) (lf 7969822190145161560200)) (node (lf 30239321546759) (lf 186923151294484) (lf 3309933) (lf 30239321546759)) (node (lf 62126769446953) (lf 141302345474257) (lf 62126769446953) (lf 62126769446953)))) (node (node (node (lf 7231862348606289805445) (lf 483379) (lf 7584194605) (lf 7231862348606289805445)) (node (lf 1677893637) (lf 12819325111) (lf 141304358904033) (lf 1677893637)) (node (lf 855771900466610318) (lf 14832738445) (lf 3408193) (lf 855771900466610318)) (node (lf 828759099802173576) (lf 14832853147) (lf 3539325) (lf 828759099802173576))) (node (node (lf 22541666164741) (lf 104465954168998) (lf 132507192058063) (lf 22541666164741)) (node (lf 100615582834835) (lf 9445602264933595545760) (lf 3449251) (lf 100615582834835)) (node (lf 12953329817) (lf 62128917192783) (lf 3375445) (lf 12953329817)) (node (lf 15906250925) (lf 53332690001999) (lf 2080894) (lf 15906250925))) (node (node (lf 11342651529) (lf 12685107355) (lf 13577312604388730732592) (lf 11342651529)) (node (lf 1261025489527685140) (lf 15503843527) (lf 3293473) (lf 1261025489527685140)) (node (lf 3020234789) (lf 16175079633) (lf 3440993) (lf 3020234789)) (node (lf 16040452263) (lf 17114587355) (lf 16040452263) (lf 16040452263))) (node (node (lf 44532435656713) (lf 69823350956091) (lf 8255283261) (lf 44532435656713)) (node (lf 1269907) (lf 118761216049288) (lf 3391797) (lf 1269907)) (node (lf 100617059377319) (lf 1540282755446358038) (lf 3375473) (lf 100617059377319)) (node (lf 91882494649641645491191824) (lf 9445746397715736690848) (lf 91882494649641645491191824) (lf 91882494649641645491191824))))) (node (node (node (node (lf 2483101701) (lf 106114751766697) (lf 13208364209916567371846) (lf 2483101701)) (node (lf 7674638256168252850312) (lf 69823216672815) (lf 208914457788476) (lf 7674638256168252850312)) (node (lf 14698111123) (lf 14631420108) (lf 3359031) (lf 14698111123)) (node (lf 127005875298439) (lf 118761685827734) (lf 3359091) (lf 127005875298439))) (node (node (lf 11208302727) (lf 169328817618964) (lf 131957301805228) (lf 11208302727)) (node (lf 10268876933) (lf 1581121) (lf 141304291786944) (lf 10268876933)) (node (lf 1318945) (lf 6376005711) (lf 3178821) (lf 1318945)) (node (lf 1433773) (lf 761947) (lf 3506559) (lf 1433773))) (node (node (lf 92919001325703) (lf 106115288719513) (lf 1144046262788341966) (lf 92919001325703)) (node (lf 100615582834823) (lf 178125984538628) (lf 3211543) (lf 100615582834823)) (node (lf 10805780625) (lf 15101206735) (lf 3539285) (lf 10805780625)) (node (lf 8707709976289488437388) (lf 12913288357932669026382) (lf 8707709976289488437388) (lf 8707709976289488437388))) (node (node (lf 11610988677) (lf 4362575931) (lf 1007699) (lf 11610988677)) (node (lf 101715094446217) (lf 127008023044231) (lf 3457321) (lf 101715094446217)) (node (lf 11611218085) (lf 745555) (lf 3228003) (lf 11611218085)) (node (lf 62125695688745) (lf 1843297) (lf 62125695688745) (lf 62125695688745)))) (node (node (node (lf 4630814725) (lf 132503030833297) (lf 15973802150) (lf 4630814725)) (node (lf 82814444134824463330082835) (lf 106115691405495) (lf 1720444884832075838) (lf 82814444134824463330082835)) (node (lf 14832607387) (lf 7315529805) (lf 3506487) (lf 14832607387)) (node (lf 1384489) (lf 14564384921) (lf 3187075) (lf 1384489))) (node (node (lf 11208417415) (lf 1499191) (lf 62129856897071) (lf 11208417415)) (node (lf 30238247673863) (lf 1441187619047604256) (lf 3195139) (lf 30238247673863)) (node (lf 1297071879269580816) (lf 7449862223) (lf 3162443) (lf 1297071879269580816)) (node (lf 4094042157) (lf 761933) (lf 1376296) (lf 4094042157))) (node (node (lf 9731907717) (lf 101717040758936) (lf 1974385) (lf 9731907717)) (node (lf 14429642899) (lf 1630279) (lf 3473689) (lf 14429642899)) (node (lf 15100813457) (lf 132505178595473) (lf 3490135) (lf 15100813457)) (node (lf 4228243495) (lf 15101321435) (lf 4228243495) (lf 4228243495))) (node (node (lf 113809185431687) (lf 4362575917) (lf 679987) (lf 113809185431687)) (node (lf 7969822190145161576596) (lf 14564335813) (lf 3244331) (lf 7969822190145161576596)) (node (lf 1368103) (lf 186923151409220) (lf 3457383) (lf 1368103)) (node (lf 35737416605713) (lf 1585320401457250336) (lf 35737416605713) (lf 35737416605713)))) (node (node (node (lf 11074117765) (lf 132504104607889) (lf 197919610052710) (lf 11074117765)) (node (lf 1677893651) (lf 140200686117047) (lf 140754602934462) (lf 1677893651)) (node (lf 990895282853200012) (lf 14027432133) (lf 3277119) (lf 990895282853200012)) (node (lf 10920940892388331929608) (lf 6376104027) (lf 3416479) (lf 10920940892388331929608))) (node (node (lf 1122313) (lf 1396146124410372118) (lf 69826438291503) (lf 1122313)) (node (lf 47832446984199) (lf 141300197728441) (lf 3326211) (lf 47832446984199)) (node (lf 1581217) (lf 16040714383) (lf 3293515) (lf 1581217)) (node (lf 7315365933) (lf 1826911) (lf 1835104) (lf 7315365933))) (node (node (lf 92919001391241) (lf 4228341787) (lf 13577312605488510992432) (lf 92919001391241)) (node (lf 14429905047) (lf 1468220762757849094) (lf 3277083) (lf 14429905047)) (node (lf 123708011454617) (lf 132506252353741) (lf 3318163) (lf 123708011454617)) (node (lf 11879702671) (lf 15101321423) (lf 11879702671) (lf 11879702671))) (node (node (lf 13892706439) (lf 105565801365676) (lf 1007675) (lf 13892706439)) (node (lf 155035032051730) (lf 114362498449544) (lf 3178801) (lf 155035032051730)) (node (lf 56628540153895) (lf 1761367) (lf 3211631) (lf 56628540153895)) (node (lf 62125695639569) (lf 8302034753247350751392) (lf 62125695639569) (lf 62125695639569)))) (node (node (node (lf 2617319431) (lf 417811) (lf 1639371844329504812) (lf 2617319431)) (node (lf 1677893637) (lf 17114325179) (lf 141304358904001) (lf 1677893637)) (node (lf 999887088542466190) (lf 15906480269) (lf 3440961) (lf 999887088542466190)) (node (lf 828759099802157192) (lf 122060556427418) (lf 3359103) (lf 828759099802157192))) (node (node (lf 22541666230281) (lf 104465954168982) (lf 140203907735759) (lf 22541666230281)) (node (lf 118207768879251) (lf 9445602264933595480224) (lf 3514795) (lf 118207768879251)) (node (lf 15100813465) (lf 62128917192781) (lf 3391829) (lf 15100813465)) (node (lf 15906218149) (lf 69825498701911) (lf 15906218149) (lf 15906218149))) (node (node (lf 9731940485) (lf 12819325083) (lf 1085498367919390896) (lf 9731940485)) (node (lf 1261021641035644936) (lf 13893165191) (lf 3178789) (lf 1261021641035644936)) (node (lf 2751766533) (lf 15101206673) (lf 3473761) (lf 2751766533)) (node (lf 12819226767) (lf 14967038159) (lf 12819226767) (lf 12819226767))) (node (node (lf 97316511015053) (lf 35738356211759) (lf 7315628093) (lf 97316511015053)) (node (lf 1532059) (lf 647245) (lf 3424565) (lf 1532059)) (node (lf 100616656707719) (lf 1540278906820018198) (lf 3408241) (lf 100616656707719)) (node (lf 106114751783081) (lf 9445746396616225063072) (lf 106114751783081) (lf 106114751783081))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1576266858d0ab9 0x2841d580dd07da 0x170623984908b7f 0xffa2e1c36506f9) (w 0x28411345c58942 0x15222e4c21b0b8f 0x168428345cb8b42 0x37411a84c90b9b)) (q (w 0x165c2ca45cf8436 0x8ca2e9c55b0ba3 0x58c0d2828702e2 0x12b425984df09de) (w 0x175600084ab0962 0x123a2ebc1e100f5 0x172c26445d98856 0x8d22eec37d0bb7))) (q (q (w 0x1694287849108d2 0x15342a784bd097e 0x1786237837c8bbf 0xdc22f1c21b0469) (w 0x3141c245e586ca 0x17a62d0859e8bcf 0xb6c1c145eb8b26 0x17442bf45ed87a2)) (q (w 0x6a22bfc4550902 0x16da14cc2910532 0x168429e45ef8722 0x5142d945f18a92) (w 0x165c28e45f38b6e 0x17de2c885308beb 0x16cc125c24b0b5d 0x17ee2d085588bf3)))) (q (q (q (w 0x161c23845fd8b3e 0x12841fc45878986 0x18062c684fe8bff 0x14fa301c5cd09f5) (w 0x181e2ad86058b2e 0x10422fdc5fb0a91 0x158c2b0460985c2 0x182e1f785618a42)) (q (w 0x8a2306c5f509f9 0xe1a307c4bb09fa 0x17e42d6461185c2 0x18562c685408c27) (w 0x124230bc4670919 0x168428d46198502 0x13562c884d48c37 0x47205cc4c70171))) (q (q (w 0x4cc08f44c78266 0x187e10d82288c3b 0x14da310c5a10af9 0x69418084f30aae) (w 0x189617180028c47 0x189e09e829b0581 0x13d60d284b909e9 0xbea2f3c3e10bcd)) (q (w 0x13f218bc2f9062e 0x158c28146298b2e 0x167a316c5450c57 0x158c2a2461b8c36) (w 0x18c62d0856a8c5f 0x692319c46f06e5 0x29407644f389e6 0x4fc1ec83fc8c6b))))) (q (q (q (q (w 0x167e310859e8c6f 0x1662081c103073d 0x188624286018c02 0x8ca31cc05901d9) (w 0x17d42ca463b8502 0x18f605380f48beb 0x10e418085f70aed 0x18fe2c6854c8aef)) (q (w 0x142a320c37b0b4a 0x8cc285c5a50b1a 0x162c25846438922 0x1212322c00109de) (w 0x1212323c4bb0b2a 0x141c11b46498ba6 0x86c11245078986 0x19361df837a8c97))) (q (q (w 0x1242327c21b0465 0x12e425b46518bfa 0x12e62b1854e896f 0x149c163454f8a1e) (w 0xc042978527895a 0x121415485c08ca7 0x15642c985a507da 0x15242a684c3097a)) (q (w 0xeac239836506f6 0x130e140864e8553 0xaf232ac4730909 0x15841564657851e) (w 0x1664240465987da 0x196e1b88541097a 0xab232ec36506f5 0x179232fc2270c1a)))) (q (q (q (w 0x19241f646618142 0x19962fd83ec8cc7 0x9b415885f50905 0x153e2a782368ccf) (w 0x134a334c41d0905 0x9d414c44d38982 0x19ae09b82c30582 0xdc2336c6150b31)) (q (w 0x16642a2848508ce 0x13fc28184bd097e 0x12cc2588000897f 0x12f42a083708963) (w 0x1214113859908de 0x56c20144b3897e 0x3fc09044bd8832 0x28413684b289ff))) (q (q (w 0x151627a857a8a83 0x107a2bdc3130901 0xc0429784ad0ae6 0x13a626084e88cdf) (w 0x13042884671832e 0xaec13c848e8a23 0x45a339c1e508a6 0x28430f467581fe)) (q (w 0x130626085048c3f 0x89a282c6450349 0x284322c469097e 0x6922a0c54104da) (w 0x11b411944ef89de 0xdc423384808467 0xc0233bc53d0b26 0x17d424345338a66)))))) (q (q (q (q (q (w 0x19ee23384848cf3 0x12ec29f859506de 0x16062c185808a7f 0x19f627e85970995) (w 0x132a33fc4690921 0x12ac00046818c0a 0x3f409044ad895a 0x1a162e584fa8d07)) (q (w 0x12aa273c58309cd 0xdfa255c0010a4e 0xefc15445278bb6 0xdc434080dc8553) (w 0x1a0634083708bb7 0xaea343c3dd0935 0x145414446898282 0x13362c684cc8d17))) (q (q (w 0x1932346c0dd0a3e 0x1932332c3bf0cca 0x86c11b464d86ca 0x1a46151849a8d1f) (w 0x1212349c0610109 0x13f42ca822708d2 0x18ac11344bb8976 0x3f404944fd89a2)) (q (w 0x18ae14f849a8b2b 0x10e234ac1330249 0xca40e984398a8a 0x17040db845104d2) (w 0x120424283eb091a 0x16342c985590b4a 0x19342a4854d0b42 0x6de1df83ab08e6)))) (q (q (q (w 0xca620e82710905 0xf2418085f70aa9 0x97612e82768793 0xac203dc1db00f5) (w 0x180c113427783e6 0x15261e983f68a8b 0x12122a6c68d0561 0x11ac20345f78cda)) (q (w 0x17dc1b8446b86fe 0x180e03880868bef 0x116a336c42b0919 0xdc22cfc48d0b3e) (w 0x6a22f8c5c30be2 0x125a13ac27304ea 0xcc120468d87b2 0xccc22540318062))) (q (q (w 0x10d421b86228067 0x7660ec818a8667 0xa1414383c30c45 0x1234193830f083a) (w 0x169422d8457091e 0x15b42d0858d0afa 0x11cc0bb840b0ad6 0xc40ec456b8856)) (q (w 0x32c1c38241047e 0xb0c14982748063 0x9d432b41d98582 0x76410682030352) (w 0x906239859e83b3 0xaf4161820d0531 0x15be2c1856e8b3f 0xfe22c1c3b307fd))))) (q (q (q (q (w 0x18f232bc3cb0762 0x44077469780a6 0x82c14c469981e6 0x8f2161c2bd0586) (w 0x3fc130423d830a 0x1a6e014841084c3 0x49225bc4b70001 0x1b4043469d80e2)) (q (w 0x1a8617282fa8d3f 0x148a351c4290935 0x76c09245238a4a 0x8ea292c2a10476) (w 0xd8c04441d583aa 0xce603983388d4b 0x15b2353c35d05f5 0x754160456d8b1a))) (q (q (w 0xd942f841d58526 0x17c6239848e8b1b 0x194a353c2e50d4d 0xa7c24b46a98836) (w 0xcdc2eb46ab8352 0x1ee016807a8baf 0xb0a2f6c38b0bd9 0x10542b542c38282)) (q (w 0x12d625a80008ad7 0x23a000c4af0001 0x13ac0d2408f898a 0x131627681a4895f) (w 0x9620d2c4f10349 0x14bc18042598a26 0x13b6298830089d7 0xc02278c5350601)))) (q (q (q (w 0x14e418045138a6e 0xe6e2a9839a8603 0x1002297c5670801 0x162423844018ad2) (w 0x23e2d0808e88e3 0x9621cdc5a10735 0x165c23842598b2e 0x13462b184d088e3)) (q (w 0x13aa257c58f095d 0x164400044eb8b1e 0x13162c884c48003 0x1382276c59109d9) (w 0x162c29544e18b16 0x14c62c585708a57 0x692297c58b0a5d 0x15e427841a58af2))) (q (q (w 0x13762ab84dc89e3 0x12d2294c5570a51 0x155c28944b58aae 0x14d602486a68a27) (w 0x57c10f821d0a09 0x147229bc22d044e 0x144411a45398976 0xd5404445538b52)) (q (w 0x181431982268aaf 0x191425945638c52 0x82c10081a88967 0x15a605584b08acf) (w 0xc022b8c2790575 0xac22bcc33d067e 0x33c049458983ea 0x163e2fe83ec8b17))))))) (q (q (q (q (q (q (w 0xe8e1d183bb07d9 0x16461ef83db060d 0x2222cbc175046d 0x1a7a2d0c05f009e) (w 0xa6c15f4633808a 0x1a7e1a580888c8b 0x15a2353c33f07e1 0xeac1f84569815e)) (q (w 0xa2c0d285168d5b 0xf7c1c1428b84aa 0x1abe23b848487bf 0x18ce2d086330005) (w 0x1ac606780d50005 0x1ace0e581cd091d 0x191235ac1370c89 0x12bc27b4645893e))) (q (q (w 0x13ac29d41fd83fa 0x6bc2434345868a 0x99e13386ae835f 0x1242275c1370c89) (w 0x10ec24c44f788f6 0x1ade170840c8a77 0x2120d7c1b1035d 0x125a0d8c073069e)) (q (w 0x18ca1a7c49f0536 0x145c1464633826a 0x1ae61318654851b 0x1336266851f0559) (w 0x147e35885910705 0x1aee1a48353060d 0x198a2c7c58f0b81 0xeec28946bd88e6)))) (q (q (q (w 0x15841f646bf8782 0x1b061d583ec8ac3 0x6a2361c34107e1 0x8d2362c20d0406) (w 0xbf2363c51b0b9a 0xac2364c3550596 0x19e6137841d0cf2 0xbca364c04f0d91)) (q (w 0xdc2009c2fb0026 0xbd2365c3ed0c0e 0x1b3602782cb06aa 0x17f61f685fd0919) (w 0x202367c4730919 0xb3c17d46d180da 0x1b56198844a8da7 0x107c16385290ae9))) (q (q (w 0x14a60f782b0858f 0xff22bac26d0905 0x1b661eb86d7868e 0x15fe21584730afd) (w 0x100a36dc0cb01dd 0x9c34d46dd8832 0x1b7e21084628d37 0x17ee1f685fb06f9)) (q (w 0x3ca1c3c0cb070d 0x10409d86e18182 0x198c23385fa8083 0x189e24f862688cf) (w 0x19aa371c2ff05b1 0xfb2139c2730ace 0x2841b846518ca2 0x9ce13982c28dcb))))) (q (q (q (q (w 0xb0e0a085670575 0x11ae2e5863108d5 0xac2373c3b70b85 0xff20d7c26f035e) (w 0x1bae1c586e986ba 0xe661cb839906e1 0x1baa376c0b306fd 0x1bae251815107a6)) (q (w 0x492377c21b044d 0xfda378c49903c2 0xb7420646f38286 0xf5424c46f58886) (w 0x18da37cc43f0def 0xb3417a4637893a 0x1bf61ec84988df7 0x10fe21f83e30931))) (q (q (w 0x89a24cc13b0c71 0xaba31cc58709f6 0x11cc30c42af83e6 0x11c610d84708dff) (w 0x1722380c15107f5 0x3541c4470384da 0x1c1e1df86fe8e0b 0x49217cc2e505f1)) (q (w 0xd441fb470980ee 0x1c361ae83fa8e17 0x109a387c3d907f5 0x18a411341c5838a) (w 0x104e17084128e23 0x19a2389c13f07ed 0x4e41fb466984de 0xa0411a47158766)))) (q (q (q (w 0x2cc38cc21b0e2f 0x70e0e184268e37 0x2221cfc3b1073d 0x1c7e1ad871d80c6) (w 0xbf2390c3db0709 0x124079472386ba 0x1c9e15182428e4b 0x3ca014c029070d)) (q (w 0x9b4156472980ba 0xc541cb83008e57 0xa1414386228e5b 0xce61a583388e5f) (w 0x1cc61d584730bf9 0x1cce04d80a3096d 0xc1a39ac3ab0a7d 0x1ce61a3873786a2))) (q (q (w 0x121212dc25b0351 0x164075473b84e2 0x2dc2cb81628e7b 0x13cc27784b509c2) (w 0x1d060da84868e7f 0x7860f083370891 0x18a413887410449 0x133406e44498ba2)) (q (w 0x6160c2840e899b 0x1d061b18155010d 0x38a30bc61706f9 0xa40794743807e) (w 0x153e2a7837c8053 0xa043a2c50b091d 0x11cc1df848c8e8f 0x17961d585e48e93)))))) (q (q (q (q (q (w 0x1a9a22ac42908a9 0x17407643a98752 0x11cc2ce84848d4f 0x1d361d584b28e97) (w 0x7123a7c0bf0c21 0xe3c3a741c5863e 0x14d61c88534863f 0x16aa33cc1f10cf1)) (q (w 0x8b23a7c5af00b6 0x2cc2c6462d8c5a 0x8ce11984088ea3 0xf1a3a9c0ad06f9) (w 0xdba1e3c4ed0aaa 0x174430283af0af6 0xd5c1d983fa89db 0x155614d868c86af))) (q (q (w 0xaaa294c1290a51 0xa0410d857b8d8e 0x77c0e0825a8d8f 0x48430e8113022a) (w 0x11e41e1848c8383 0x96e29682d883bf 0x11e61e183c50c45 0xa246c21d0b8d)) (q (w 0x188a2e3c0a5014e 0x117a30ec34503de 0x138a0dfc1bf0372 0x1022271c163096a) (w 0x1444318823708da 0xa1c3a2864e88db 0xe120bcc179086e 0x2c271443781a2)))) (q (q (q (w 0x100a271c225044e 0x405c416b82d6 0x2e60d2828c8003 0x6961de83b90a65) (w 0xa3610d80b30469 0x1d16299852b05b1 0x3d2382c2e70e09 0x193a048c0f30122)) (q (w 0x11cc2ec475582ee 0x1d5e20e86228bb3 0x96a0acc15907fd 0x11bc376425b896e) (w 0x29c0754759846e 0xbc01686948eb7 0x1b6e12386da805f 0x3b23aec0a50005))) (q (q (w 0x4523afc1470b8e 0xaaa3b0c117002a 0x1ccc396460d8c1a 0x120c32a817b086a) (w 0x193c2478619044e 0x17342f486290ba2 0x86c155851b0a3a 0x10d613684730502)) (q (w 0x1a3230cc3ab0a81 0x26c000468d8546 0x1d8e21786228003 0x89c11a808d09c5) (w 0x19a40bd821b0eaa 0x1444239826d0986 0x168c2e885a90982 0xac2046c2810bb2))))) (q (q (q (q (w 0x17842a9417b8ac2 0x2cc37f84e38bbe 0x190433645538502 0x176430d82aa8ac3) (w 0x190613c828c8bbf 0x15222b9c4af0ae5 0xd7c1fb45498716 0x13bc0ba84b08cd3)) (q (w 0xfbc1d285788ecb 0x2c425b43a587da 0x9a424143ef815a 0x19b23b3c62308ee) (w 0x7c3ac476988e6 0xfea00fc0b30042 0x9f4279475986be 0xd94276476b8506))) (q (q (w 0x1026232840889db 0x1b0a336c42b0cda 0x2dc25846c3875a 0x193c0c882248edb) (w 0x148c28884c10556 0x1ca61c787288323 0x1a9a157c12d055d 0x28c25846a7871e)) (q (w 0xe405880de8edf 0x12dc16a837e8ee3 0xcb4367477387de 0x6623bac3c506f6) (w 0x2b42554777807e 0x2432947798162 0x1dee1bf80df0656 0x1dea3bec0ff0239)))) (q (q (q (w 0xdcc18885c30732 0x8fa188c36506e2 0x10421ccc247052e 0xa4c0d4477b830e) (w 0x2147c23f051e 0xa5415e40018146 0x13de14284f68eff 0x175610d815d0ba9)) (q (w 0x124201ac06d0069 0x3ba12ac47b04aa 0xe9c299447b848e 0xe443744781875e) (w 0x1e0e0bb840a8dd3 0x13ca3c2c1e50575 0xa940d4478784fe 0x1e2e02f801c8f13))) (q (q (w 0x8923c6c26d090d 0x9ac279478f88d2 0x1e3c242479184ca 0x1e4e0f081248f1f) (w 0xbda152c2a50de1 0xa9435546f185ba 0x2060388080854b 0x58a355c0ff0351)) (q (w 0xa740d4479589be 0xd0c09742a18542 0x70607e81c08f2f 0x601180a10001) (w 0x7023ccc42f08b5 0x27c25b41c18176 0x10cc24740998132 0x1e760da82248f37)))))))) (q (q (q (q (q (q (q (w 0x6a20ecc4a303b1 0xaaa3cfc2a109fe 0x10cc22b47a18d66 0x1a2e262868a8f47) (w 0xa0d9c1b302c5 0x103a3d2c0d3019a 0x71400e40338066 0x78409141c58806)) (q (w 0x2ec06080028f4f 0x1eae1eb83068f53 0x16aa3d6c3dd060d 0x12e418847af810e) (w 0x1424287860509a2 0x1e8e35987a28623 0x176a3d8c73907ed 0x106c3ab47b38756))) (q (q (w 0xec41d983068eaf 0x7460e8848e8f6b 0x100a00ec0670039 0xc1a3dbc4210592) (w 0x1eb21eac3cd07aa 0xa0c3d047ad87c6 0x1ee6167837a8f43 0x1eee05983110519)) (q (w 0x1ef609281e10935 0x1ec22f0c5e1044d 0x1ec609f810b0202 0x1efe1d783a70c45) (w 0x8dc3e0c1cf0515 0x107e2b9841e8f87 0x11cc3a484510cb5 0x156c1f583ab06ca)))) (q (q (q (w 0xdc429e86050bd2 0x15ce1df83ab06ca 0x1f16095834307e1 0x1c1a27fc29f09fd) (w 0x16c22f5c6550bd6 0x181c1f547078546 0xd4c231460786e2 0x1f0613887c088c7)) (q (w 0x1e1a3e3c2cf0cb9 0x57c2ea478784f6 0x1f2614c81208bab 0x1d0a3bfc1490efd) (w 0xa6415f47438256 0x1eee05087ba8f97 0xc4610d8311046d 0x6a23e6c67d01bd))) (q (q (w 0x5d42a7407580ea 0x61c0014175816e 0x75606181d48f9f 0x3aa3adc0530eb5) (w 0x12400147d18092 0x1f562ad83ea8fa7 0x752336c5a90cd9 0xcc20841d5827a)) (q (w 0x187c0d985c88067 0xe8434041b389be 0x180e102860289bf 0x19fa30fc0530fa5) (w 0xa7c3c446818c36 0x1e261a58082853f 0x3ca3ebc2a1047d 0xe407047d98186))))) (q (q (q (q (w 0x1f6e10e862281c3 0x1d8a0c2c4450309 0x1e4c3484445885a 0xac23b1c2a30186) (w 0x892305c12d0c16 0x1a0432f479382ba 0x18a433f82268d03 0xaac28d851d0bd2)) (q (w 0xa0430682268cff 0x12842aa460d8436 0x7660a881d88aab 0x7023d8c3910f61) (w 0xd9436541c1814a 0x1b6609f86d88d97 0xd261a4844108c1 0x1b4a230c3cf0f55))) (q (q (w 0x1a743cf46d3806e 0x110c19c469d8542 0x141c264433987c6 0x1f7608081208f57) (w 0xab23efc15f0451 0x1cc3c446818d02 0x1f8609c83fa8f13 0x1f8e0f881eb09e9)) (q (w 0xdac05685dd01b9 0x17763b582ac815b 0xb9406980450069 0x157406e4187830e) (w 0x1f9e03981248fcb 0x87411347e987ae 0x8b40d682b08fd7 0x8412d41ad84d6)))) (q (q (q (w 0x38605880e084b7 0x9ae10d815d0e7d 0x96a39fc103060d 0x96e1be837f077a) (w 0xf0c3f6c36906f9 0xa1c0b8864e8fdf 0x1fce03680828fe3 0x1dfa2cbc0b70b2d)) (q (w 0x1eb4090477f848e 0x37433e86ee8feb 0x13f627e80dc8cfb 0x132431485cb0bc1) (w 0x10fa2f0c0dd0996 0x1444320443f8536 0x17160ab85c48c83 0x6a22a2c5450519))) (q (q (w 0x91c0ea4205840a 0xab40f8878683ab 0xf41f747f78562 0xdf401187448ff3) (w 0x1cc34a47fb86f6 0x1ff621581de8d2b 0x1fda3b6c0b50ed9 0x78a3c8c5130f22)) (q (w 0x1d4a0f1c44100f2 0x53c334436b86d6 0x11ac118840a8883 0x7dc3bb42318c62) (w 0xfcc1ce83b48817 0x22408c81110632 0x127c21d849487e7 0x1032235c2970877)))))) (q (q (q (q (q (w 0x28406e443d887a 0xd4c22681be892b 0x1d92226c1a70606 0x10642ba463182e2) (w 0x123c22985748cd3 0x13ec26085e90b3a 0x11cc10d82270c1a 0x1304135822488a7)) (q (w 0x6a2306c21b0a22 0x47c3a0825f041e 0xd3430187e900e6 0x50c3ac425f82aa) (w 0x45400a806a8287 0xf4436b4015822e 0x241ba406b8716 0x1594269809f01c6))) (q (q (w 0x22208bc55b0c0a 0x15ea1a6c361041e 0xb7421e43d18f0e 0x15ee1388792887b) (w 0x7a60f481eb0689 0xaaa049c0d10125 0x86c2a2434584da 0xd661ac87148a8b)) (q (w 0x126a301c3b30e15 0x93236bc125066e 0x1dba353c0ef0d4e 0x1a14376470b8136) (w 0x7e409482b08d0b 0x12840a2870e8e2b 0x35c14a8242828b 0x1d061d384848e1f)))) (q (q (q (w 0x104420681dd0895 0x14442b7866c8ea7 0x1c413a466d8a1a 0x17fe0ab85fe8eb3) (w 0x1b3a3b2c35505ed 0xd8c0ac476f8862 0x1143f941598946 0xd9434285c886c7)) (q (w 0x11a423785f68d0b 0x9da115c4bf0456 0x17443c74277825a 0xeb41f844bf8c52) (w 0x1a3e0bb868e8bef 0x18c234fc14d0d3d 0xcac3a2463184d2 0x70609981c08eef))) (q (q (w 0x44e089825d0231 0xa211ac7c30469 0xf2c1c24029848e 0xe16211846284bb) (w 0x3b21e5c3bf0d79 0x15b41194463814e 0xefc2c642338a22 0x1af61d586ca8adb)) (q (w 0x19261d5864907d5 0x164a365c275057d 0xd3a236c59d08da 0xcfc1e4434f87c2) (w 0x16921b3c367067a 0x8ce24785a90466 0x48a1e4c4e30b81 0x80c13a44e38202))))) (q (q (q (q (w 0x80e33581370b3e 0x4822cfc3530dbd 0x48a36fc0d7026e 0x100a3acc2bb0eb2) (w 0x1e9c24d41c38386 0x1e3e00686528f0f 0x112c17081dd0821 0x3ec04741dd888e)) (q (w 0x54c10b8088811f 0x188c137828881f7 0x124436781d304aa 0x54e289851908e6) (w 0x19d2042c06d0109 0x956100856704ea 0xaba223c49f0a75 0xc5428942af8502))) (q (q (w 0x120c24283c50ed6 0x16740ef86cf091e 0x11cc27d84c10bd2 0xd8e1aa836283bf) (w 0x4d42b382910ef9 0x90c03d811c8523 0xb943bd424381fe 0x7ac0f880b88923)) (q (w 0x7c61a982fc8173 0x121c0e5830f0c45 0x6bc13382b1055a 0x17040e986ce835f) (w 0x1466316837286a7 0x10fa091c0ff0245 0xe4436c443f893e 0x18b61f186d68a77)))) (q (q (q (w 0x1b7a014c0c70051 0x4d434e40c7852a 0x9560a682548ceb 0x1a9a12fc3d704bd) (w 0x7a430e43d7871e 0x1e3425e84be83d3 0x9b42e882c506da 0x128c0ab86e886db)) (q (w 0xdbc3c78370897b 0xec41e787e08c3b 0x1a761c887128763 0x1872137c26f0a51) (w 0x128438044ed89da 0x187608083068a53 0x1a9e23a83970909 0x108e03484230641))) (q (q (w 0xdf21b1c06306c5 0x1b5e05986ed0eee 0x27e01e809f01bd 0xf7436cc1330fb9) (w 0x118e02984628dbf 0xc421cfc101073d 0x105a188c0b302ee 0xb243b244178eaa)) (q (w 0x1bb608087868dd3 0x1c92380c3dd092d 0x1bfa389c0c9071e 0x1fe40714725876e) (w 0x15e42fb476581ba 0xe941de83b90602 0x17de1ae8636874b 0x1d4a31bc3bf06a5))))))) (q (q (q (q (q (q (w 0x8123a9c37b059e 0x4e42c14205841e 0x45418e81108b07 0xb8c02c875e8eef) (w 0xc141da43838706 0xd941b743038606 0x3f404943058756 0xe0e1c783828127)) (q (w 0xeb41f5830f0901 0x9fe13f84ae876b 0x12be08880ff0585 0x20613a82550101) (w 0xcbc311879b0cdd 0x1f5212ac5c1091e 0xdc432d860508a2 0xa6409144518756))) (q (q (w 0x1b823afc5670416 0xeac1b846e18092 0x1d36050874c8ef7 0xa34138856d0f85) (w 0xeac10d86ef0166 0x17942a384c10a22 0x180439d456d8142 0x2842c646018af6)) (q (w 0x132c237860e8e77 0x183e05084950f66 0x141235ec3bf0d79 0x9c413481d30046) (w 0x17ec04d80a30ca2 0x199423983cb0e62 0xeac1b283bf0d7a 0xe7e1e7839e83a7)))) (q (q (q (w 0x3b2163c313058d 0xc21e5c4630fa6 0x1ca434c8003063e 0xc6065838f0e26) (w 0xc7e09083350239 0x1c8a106c20d0709 0xb2e165839100a6 0x9601380250475)) (q (w 0xb5a013c1b50459 0xcdc34940218042 0x69e0d386d50896 0x14fa132c2650919) (w 0x2842f242d786da 0xcde1ee87dc866b 0x1c421b6c5e90e91 0xe16333851d08d2))) (q (q (w 0x125a246c4690ae9 0x123411343cd879a 0x18bc260859b091b 0xdb2282c26d0a8e) (w 0xcd4050853d08a2 0xdb623983bf06ca 0x15b2228c6470a95 0x7c06f456d8c32)) (q (w 0x17342e584d10dae 0x13ec28183af074e 0x2cc05085c90a82 0x1fb200fc26d06ca) (w 0x1f0411345fb8772 0x143c281828d046e 0x1bba287c21b0166 0x7e4305464784da))))) (q (q (q (q (w 0x194619487668c17 0x12ca229c28108a5 0xb5e1d5826d05ae 0x17ae1d5826d0bd5) (w 0x19962bb81a10cdd 0x642221c4430ded 0xcbc33241918436 0x1bfc2478397062a)) (q (w 0x16742d486550aea 0xcbe13684730322 0xe5e11282710c61 0xce21efc0c507bd) (w 0xa04197433985ba 0x123e34d86a0865f 0x15d623987470e31 0x14442608397046d))) (q (q (w 0x1f9435642378436 0x1d0c2ae87c4872f 0x114e13684528abb 0x18c6138879d0905) (w 0x115c22e830d0889 0x11162398666861b 0x15021fec14b07f9 0xa0432f44578742)) (q (w 0x9ec13f465f8436 0x6f60de816a84ff 0xcf619e83bd07d5 0x19960a682170e39) (w 0xa6c1f080cf0d05 0x3f418f4667826e 0xd9430284ec8d27 0x13ae36284ea89db)))) (q (q (q (w 0xf7a1f1c3e30fcd 0x54a16dc2db071e 0x6ba0a9c5c10e5e 0x1ee417941af8d4e) (w 0xf7e13684b285e7 0x72c0d687db044d 0x22234dc2ad0562 0x1e8c32846a186b6)) (q (w 0x18c16483208d4f 0x5760ae822c8d7b 0x162204ec09d0fbd 0xe1438a45398a72) (w 0x7e6136812903f2 0x1b41c2c0fd0005 0xa8c3d281250242 0x195c39b83fe8b13))) (q (q (w 0x1ae035838b0f6a 0x195e19d83430f5d 0xd0c32b82910b55 0x17442464657826e) (w 0x974183448d8c52 0xd5e09c835684bb 0x3b21fec34707f9 0x1b56024838f0192)) (q (w 0x1434119856f0811 0xa04261842b0467 0x9fe13f87948813 0x8ce0bb82330ea9) (w 0x19f2261c1e70f31 0xb3c2b5467d8166 0x1d9407080988daf 0xefc30b4099874a)))))) (q (q (q (q (q (w 0xc1a070c5e90b96 0x127437c434b8696 0x15c62b885e2874b 0xca22f1c0d50e11) (w 0x13040ef83298b3a 0x3441c441df88e6 0xc9c13681ae81a3 0x17a40e8864e835f)) (q (w 0xa0e8c2870b9a 0x185e2d7804d0086 0x6fa327c4750e81 0x2bc25641bf86c2) (w 0x13040d940ab8156 0xfc41cb85650156 0x1ec26340ab8142 0x16ba0d9c133063e))) (q (q (w 0x324001419f833e 0x174c1f540c9817e 0x131e06087d0895b 0x16ba2e9c13d0dc1) (w 0xc641834047808e 0x44434f8089073a 0x17c15b82b90232 0x106c1d6857e8633)) (q (w 0x15fe1c885f6873b 0x16521b1c13506c5 0xd6c33245f7819a 0x130e20a84c28ccb) (w 0x123237bc1370ebd 0xa74121448d84da 0xa761ee86ec8487 0x202376c4730f41)))) (q (q (q (w 0xd0c30540818282 0x9ae0af826a8c17 0x12ba37cc1410eb1 0x86c1e844af826a) (w 0x81e10385ae87a3 0x16ba104c2090b5d 0x7fc2d7416582ca 0x84610885ae83ff)) (q (w 0x16ba109c2130b5d 0x8542d74245848a 0x15e02b85ae842b 0x16ba02dc05b0b5d) (w 0x1442d7405d80ba 0x13602685ae80a3 0x16ba021c0430b5d 0x5f42d742498492))) (q (q (w 0x60e0c185ae82fb 0x16ba0c0c1810b5d 0x5a42d7416782ce 0x15602a85ae82d3) (w 0x16ba0bfc17f0b5d 0x66c2d7419d833a 0x6260c781888337 0x5b20c5c18f0315)) (q (w 0x63c10c416d831e 0x9460c782508433 0x932127c18f049d 0x604208418f831e) (w 0x5f60be8274849b 0x35c14a823b0576 0x91416045af848a 0x177237fc2130583))))) (q (q (q (q (w 0x1a92137c12904de 0x53e02f8215029e 0x1e322eec2150d41 0xb8c1c346a18756) (w 0xe3c06580f10b8e 0x172078c24900ba 0xb8e07780ed031e 0xe1e0b482cd0389)) (q (w 0xa352c05d05f5 0x1d72012c7d9004a 0x52436d86990052 0xa014c0cb048e) (w 0x774198848f0026 0x8a2009c2e10d6e 0xb020eec097043e 0x1db41e84229852e))) (q (q (w 0x11d420d85330a26 0xb061368485090e 0x5b2198c1e50335 0xb240f843d1889a) (w 0x5fe0bf800283e3 0x3f407f80750005 0x77a03ac121024a 0x9a43f5444d8856)) (q (w 0xdfc195837c88eb 0x2f605e83988657 0x1b42247c315083d 0x1f3411646d18086) (w 0xb5429387708db7 0x5dc20442d58162 0x5940cd4409882a 0x111e14d844682cb)))) (q (q (q (w 0xf3622183cd060d 0xa293c1510d95 0x1ef2023c04700a2 0x1c261f086cb8546) (w 0x9fa388c7e30601 0xcdc183400b8016 0x9243ec427f8c5a 0xb4e16984068c5b)) (q (w 0x21c031806f060d 0x3042eb406f810a 0xe943808306810b 0x1cc18343a5893a) (w 0x11dc1108258880f 0x13e426a84c501f2 0x13400140f983f6 0x43c08686d10102))) (q (q (w 0x53410882bb0df2 0x4360a4863c8103 0x43e1cf87390a91 0x12320fdc3a10272) (w 0x5fa110c475083e 0x3ac11d875b014a 0x17412482a30186 0x174316417f8266)) (q (w 0xc1a124c3910296 0x96609d86df07c6 0x193c299841b090d 0x19ec3bd439f8f02) (w 0x13161d586050ba2 0x8442d0806f0005 0x1bc1aa834a80df 0x12ac21682d280df))))))))) (q (q (q (q (q (q (q (q (w 0x121420d86a908ca 0xeac39a864f090e 0x84434442d38ba2 0xd2c0be819c8697) (w 0x5f6122821100b6 0x22213fc6e904fd 0x10b609a80610412 0x60c02180d50069)) (q (w 0xbb421b403585ce 0x13c022800301a2 0x116038818a8087 0xc62068c0d70e11) (w 0x1e2c1c240d5809e 0x8640dd81b90222 0x60e044808303ae 0x472012c6990049))) (q (q (w 0xc07e8727008a 0xc1c1b182e90d9a 0x1b32022c29d07c6 0x17c3c4830705d2) (w 0x34c0668003009e 0x1a82022c29d008a 0x107a069c449058e 0x3416341b98626)) (q (w 0x17442628735090e 0xd5c1d2400d8756 0x75e10d857a8377 0x1a8439a82670371) (w 0x6e613685d10756 0xa133c2690d5d 0x1b407e80890096 0x484034835b040a)))) (q (q (q (w 0x96427f81250cea 0x962025c1350186 0x46c08842e78186 0x127415181ba8237) (w 0x64613681908377 0x67a028c0510219 0x8a2174c05502d2 0x101c0434229893e)) (q (w 0x854043c1350e3e 0xbb63c2845a826b 0xd5e10380d7051d 0xbb613c848b05d9) (w 0xaea0d9c0ff0365 0x107a125c1490496 0xa7c03a435b8af6 0x194a1c2c05f00c2))) (q (q (w 0x18a42b1822d001e 0xf8e1b185c6874b 0x134431485210d35 0x4d42d544078996) (w 0x16da09ac6bb0e9e 0x188a0fdc3ab03f6 0x10de377847504e2 0x1d20aec27102b9)) (q (w 0x1252224c2990b22 0x76c09280a90f56 0x11220edc21b02de 0x9c4397444980c2) (w 0x119609b85ae88b7 0x4408c82b7047d 0x82c15c828e8023 0x5441fd80110112))))) (q (q (q (q (w 0x13434f411980be 0x1cc09286b100be 0xe22026c211026e 0xd5c232428f819e) (w 0x2aa1abc5b1048a 0x15e41d480ab822e 0x11cc2fe83bb0d7e 0x71c20c86768753)) (q (w 0x17640b380610bd2 0x84415f82790532 0x13cc1d4812b0b56 0x98c134827109ea) (w 0x10ac0bc80a10e9a 0x11cc2dd81fb0b72 0x2ac35641c7826e 0x84421687ca8157))) (q (q (w 0xcec1a185ab0e9e 0x1d3413181370156 0xa640d386b68753 0x4ac2d58211057e) (w 0x71c3a682630752 0x7ec24484a5026e 0x69e2d685b70b76 0xd0c2d582110c65)) (q (w 0x16ec33380ab0676 0x185c03740ab83f6 0x16ac14d8667053a 0x16dc05581270256) (w 0x1be0d385bd0b5a 0x2ae1f082e10711 0x176c2df8367072d 0x2841bb80ab0152)))) (q (q (q (w 0x16f42d685bb03f6 0x1b742838676838f 0x2ac0cd80a902de 0x125c18c801b0032) (w 0x185c04080a10006 0xa6c3338211006a 0x49c09585ab07c2 0x69c2de806f038e)) (q (w 0x16dc2d681fb0436 0x1884377401986ae 0x140b1860e8037 0xd60ed81e2800b) (w 0x59200ac6ab0029 0x1a4c001406f80aa 0x178c0c6806f0d62 0x8bc1818035002a))) (q (q (w 0x1435840158b22 0x13400a40058152 0x16440908101060e 0x15a200ac1370426) (w 0xd62df83ed022e 0xcec2d5874f0859 0x15a408b86ad0d86 0x5413c82990b9e)) (q (w 0x1401a86bf0612 0x13bc27084f304c6 0x9a42dc817904e2 0xd3c2de84730036) (w 0x1f2200ac1fb0b6e 0xf6c080842d019e 0x4d43a783610c66 0x16b400a812b0b56)))))) (q (q (q (q (q (w 0x4dc00c82130b6e 0x1ec2eb8412802b 0x10f418384e30e0a 0x2a41c4404d826e) (w 0x1d2037c2e10b9e 0x13842d0842d000a 0x134277836100b6 0x16440378279050e)) (q (w 0x9c413481370426 0xd3c2de84730036 0xd2002c1fb0b6e 0xd627784f30d7e) (w 0xa1c2c783b700dd 0x9a40028309006a 0x16f4239801b04e2 0x160fd85b7069e))) (q (q (w 0xd8431983db051d 0x1409585ab026a 0x16dc2d6801505c2 0x13ba002c0190426) (w 0x1200ac26904e2 0x161ab85ad0142 0x16dc2d686190b65 0x1adc0c54005800a)) (q (w 0x1cc036844b0e1e 0xa5415f82910402 0x534139824f01ae 0x16ac252874d04c6) (w 0x16ec0fd80a10aba 0x16b400285b30b6e 0x7840c486088033 0x80437b862b00da)))) (q (q (q (w 0x53412782bb0586 0x9fa01ac3e10536 0x34406b804305c2 0x53414d83e1006a) (w 0x16ac00c874d04c6 0x7ec2d980a10aba 0x16ec00285b70b5a 0xd630c85ac8033)) (q (w 0x15c200cc5b70032 0x19ba021c5b1049e 0xfc41d1830b0782 0x15941ba84810d82) (w 0x132c26986050ba2 0x1684224404d88e6 0xd8410b86650112 0x38c05485ab006e))) (q (q (w 0x4dc05084950e86 0x28422781fb009a 0x1d34138834f0b7a 0x11bc04e82c6809b) (w 0x17441b883750902 0x16e05086290c0a 0x9e429884170331 0x36c2ea84ef03fa)) (q (w 0x10c05787f10576 0x16cc2d685b1049e 0x7f40e584928087 0x5b40df81950852) (w 0x1edc0b7803702b6 0xedc2c8870f0cca 0x13942d18043018e 0x16b40fd805b0a12))))) (q (q (q (q (w 0xd3c2de8473089e 0x3f404581370b42 0xd842d982170c66 0x98c026812b0b56) (w 0x143a6826904e2 0x16cc2d685b70032 0x162db85ad0c32 0x661c585ed04b9)) (q (w 0x43c16683f505f9 0x64358805500d6 0x141c583d30c06 0x109a021c00502a2) (w 0x5a41748403037a 0x10c2d9404d859a 0x15602a83868087 0x1e0c1938021032d))) (q (q (w 0x16a4176852b0ce6 0x1204273856f0b02 0x1434288866d002a 0x1a3c0bc823308da) (w 0x11cc215841502ee 0x4c2dc402184c6 0x6405480cf0042 0xe2c2dd81fb06ee)) (q (w 0x54403584a10b7a 0x6c127838b0c06 0x1ac25085bd08e6 0x16b405085b102a2) (w 0x141e981fb000a 0x180c2f6861c8027 0xe2c1e980c701ae 0x10c002801302a2)))) (q (q (q (w 0x93c10140138b66 0x16cc37580048037 0x7ec2a040058026 0x314002c0050b5a) (w 0x861c785e68027 0x7c43db805307a1 0xe3c06286108087 0x1ae14c82bc80b7)) (q (w 0x3cc07780a5008d 0x324023810c80db 0x140a4806d017e 0x16cc00280d90c26) (w 0x9041ce86be808f 0x105421581f70686 0x12641f1859080df 0x13cc03785ab0706))) (q (q (w 0xa1414384730c02 0x11c20a80130466 0x16cc01485b10436 0x10ac002838f03f6) (w 0x16c2014c5bb0b7a 0x1be00280f1011a 0x12407380930005 0x14e409685aa80e7)) (q (w 0x2542e3826d06c6 0xc4183807301da 0x4cc16d872108c6 0x1bc20480130b62) (w 0x16dc0fd85bd0052 0x842dd8005071e 0x147a009c0050b72 0x118c05286250086))))))) (q (q (q (q (q (q (w 0x5240238013018a 0xa6002838f0b66 0x1b5400180fd0b15 0x52406284630052) (w 0xd3c002838f0b66 0x147a014c0130b66 0x118c0528625062e 0xe3c09980c507ae)) (q (w 0x1402e80f1000a 0x1a5c3124031854e 0xd840a3809105f6 0x146c15785ab00b2) (w 0x5dc0c7863b0b9a 0x141c7822f0436 0x10c1834047854e 0x32c1c782db0e42))) (q (q (w 0x16f402385b1000a 0x16dc00980290062 0x8400240138b72 0x180c00c40138026) (w 0x52c1c680c507a6 0x92a009c0050026 0x660848075040e 0x4a010c2a305cd)) (q (w 0x1aa002c00500b6 0x4e3358137040e 0x12ec25f800b0559 0xfc42b2855b0a46) (w 0x1d2a005c26d0cf2 0xa6140826d0322 0x142da836d0b79 0x130419440318b76)))) (q (q (q (w 0x5e43dd84370e5e 0x1a9a023c0a108e6 0x133c2e885e90b02 0x16e23984cb0992) (w 0x17a423a82890bb1 0x19442ce85930982 0x1ae278851708e6 0x6a43d280ff0ec1)) (q (w 0x9d415d82070f3e 0x1e92037c295048a 0x1bc0ff852505d2 0x8fa037c245076e) (w 0x18fc1be80a9052a 0x91403787690b4a 0x16f41d080470b62 0xebc00285b506ca))) (q (q (w 0x16dc2d98151074e 0xb441e28560808f 0x16d41b2804700e7 0x11e2de8473000a) (w 0x86c3dd845b0c71 0x1d61b280a108e6 0x60401982930479 0x14bc03a85b1048a)) (q (w 0x16d42dc85bd0a66 0x9342d84081800a 0xcac1bd80b3059e 0xf1436785a50c7e) (w 0xd941d780810862 0x16ec2de80050b6a 0x142c2f840818b72 0x11c0404089851a))))) (q (q (q (q (w 0x16b42dd85b30062 0xfc3384031874e 0x1d9418681310b0a 0x68c0d081e702e6) (w 0xc0420a806b00b6 0x102a023c4f109b6 0xdcc098865302be 0x139c268862f0eca)) (q (w 0xd9405085010a06 0x16e27884db0602 0x8b410f815f0961 0x11c23f805b044e) (w 0xb54188836d082a 0xe9c29983650142 0x16d41b28073075e 0x16e42de8473000a))) (q (q (w 0x57423c40478b76 0x19442ce84c108ea 0x1bc403d405b88e6 0x19c1fd81190022) (w 0x4040018739059a 0x4943cf812101fa 0x4614a849102a2 0xb343b081bd0d55)) (q (w 0x4411c87a50576 0xa540a882750066 0x1d5c10e86388023 0x440e4805b08fe) (w 0x11cc1d085bb076e 0x142da83650b7a 0x14cc29783ab0b6e 0x4620283af074e)))) (q (q (q (w 0x11d40ae83530f7d 0x154425c84c10b4e 0x1d42d880110ff6 0x10142de85330a5e) (w 0x142da83650142 0x1d4a008c3a7075e 0xf1436785a50c7e 0xd9400883230862)) (q (w 0x16ec2de80050b6a 0x16b42d98031008e 0x5842a587728023 0x87c2ef876b074a) (w 0x994113822d0e22 0xd94050826d089a 0x1fea018c3010a26 0x16ac2a58143076e))) (q (q (w 0xd9405081f9091a 0x18642db80050b6a 0x186c1a240478b5a 0x18e410e871104aa) (w 0x11c20e852f0ed6 0xe9c3c085130062 0xe840508365075e 0x9b415384a708e6)) (q (w 0x16b400285b50b7a 0x1de2018c5bb0022 0x170c2b1822d001e 0x168c2d2863f0142) (w 0x10c41e281df0d9e 0x44136803105fe 0x16d42de85bb0b5a 0x1184379400f800a)))))) (q (q (q (q (q (w 0x10cc044401186c6 0x9a41e284790e5e 0x1dbc0a9403184e2 0x12da018c2710062) (w 0x6043b88195007a 0x161c10f82230066 0x1acc29781cf0b62 0xc0412a80310392)) (q (w 0x99c24286230a66 0x172c2f4859b0eea 0x14f431784d309d2 0x196c1b8841d0a8e) (w 0x16d42d680a106ca 0x11cc2dd800f000a 0x196a019c5b90b7a 0xcc20d80a106ca))) (q (q (w 0x3c2d680050b6a 0xce2de84730b76 0xa2428a84d501ed 0x17041a982570166) (w 0x17a41cd87ef06d6 0xf0c23985930b96 0x11e00285b506d2 0x17a42e083530d15)) (q (w 0x11c242405b8786 0x11e2de84730b5a 0xdc4059805b0a79 0x9a413880a10e76) (w 0xcc1e18369008e 0x3c00285b50b5a 0x185433040338b7a 0x11e00285b50b32)))) (q (q (q (w 0x81c3cf804d0f49 0x91403782bb0766 0x1f4098404d876e 0x10542618765032e) (w 0x1acc0e784db009a 0xc0413c85b10392 0x1da4018875709e2 0x17a42c087750bb2)) (q (w 0x150c26984e90b96 0x16dc2f985470a7a 0x2841b6836506e2 0x121424082630836) (w 0x11cc2d6804704ce 0x16d400780330b66 0xc62dd85bd000a 0x1ff42d186050dc9))) (q (q (w 0x16b4019803106d2 0x16f400780050b6a 0x11c32a40318b76 0x16f4007803104da) (w 0xa6c1e6400f8b5a 0xce2b685b08063 0xc2023c0050b6a 0x3c250852906a2)) (q (w 0x19042a340318b66 0xe843da83710886 0x16d405083650062 0x3c25085ad000a) (w 0x11c2db83d90b66 0x16e400785ad0b62 0x1d3c108819c8063 0x11e2d58181048a))))) (q (q (q (q (w 0x1d14206841b08a9 0x1361b2837f059e 0x1340c981dd04b5 0x13041b2809f01be) (w 0x150c2c0853d0b96 0xee40508771067a 0x151c269809907d2 0x13619a86050ab6)) (q (w 0xc1c07e86c90005 0x13405483370242 0x1f142d58339076e 0x16e419a86050ab6) (w 0x37a026c0050b6a 0xbca033c3810da6 0x2a419b83070592 0x134303833b00ce))) (q (q (w 0xce40a08187008e 0x172c2ad87c50b56 0x151c29e860509a6 0xeac0508365066a) (w 0x16ec2d683e70726 0xa5c00285b50b72 0xc62d9800f0062 0x11e03484250641)) (q (w 0x3c01885550b6d 0x138c39c40318b66 0xf6437e814503c2 0x9e4026c1510942) (w 0x15b42db84050f76 0x132033c0050b6a 0xe84033404d8536 0x16b400780310b66)))) (q (q (q (w 0xdc4317850e80cf 0x16b403380a106ca 0x142da800f0912 0xeac02685b680cf) (w 0xc420285b30742 0x1140be404d801e 0x1f141c985ab0282 0xc420285bb07ce)) (q (w 0x3c03385b1052e 0xdc4302855b0b66 0xd9402685ad0142 0x1a32018c0050b6a) (w 0x16c401885b70942 0xc600785b300ce 0x2e2022c5ad0c32 0x13f4266854d043a))) (q (q (w 0x2cc3838120809b 0xf1c2e140678152 0x1a1427d82d10b96 0x1a42034c26d0e06) (w 0x13c02f808303c2 0xa742d587390b12 0x16c402682a30252 0x12242dd85b900d2)) (q (w 0x9b41d383af0142 0x16d42a0813907b2 0x194a027c5b7000a 0x152c06f80090656) (w 0x141424683730996 0xe9c1d783650142 0x5a43d240698a82 0x10b417586750806)))))))) (q (q (q (q (q (q (q (w 0x1ae2d5824d0e9e 0x18cc166816b0431 0xc1c09081030f4a 0x106403586bd0c3a) (w 0x15041d0818500d2 0x4a42d583390546 0x122413680a1009a 0x101400f85b10b76)) (q (w 0x110400282a70b6a 0x13409485ab06be 0x16ec0278405003e 0xe8413680a10912) (w 0x16d42a0813907b2 0x16c200fc5b7000a 0x13605480b30d96 0xc18382cd008d))) (q (q (w 0x61424886f50352 0x3f40808739009a 0x2cc03384ff0b62 0xf6409c801f0152) (w 0xe8402285b7001e 0x16d401885ad0a82 0xc7c121400f800a 0xa5410b86c501fe)) (q (w 0xcc2d6401f826e 0x1b9a018c0050b6a 0x1ed427d870d0b96 0x149c13183490b92) (w 0x84c25180b3057e 0x16b400285b5001e 0xcc13c87ba8067 0x142d885ad0b6a)))) (q (q (q (w 0x16dc2f984a30036 0x6e2d9800f0062 0x8a415d86b90b79 0xcd4317859b026e) (w 0x16d410982450756 0xa5400785ad000a 0xcca018c5b30036 0x11cc3a48395076a)) (q (w 0x9d432285bd07ca 0x48408e83b700e2 0x18cc3d280fd063e 0xd8410b81410b42) (w 0x1d0c0ae84750b56 0x13042f4855b0b36 0x14f4302862f09a6 0xc405083350a8e))) (q (q (w 0x6c14a800f0b72 0x16d42d683e70b66 0x16c3a24031800a 0x9a41388325061e) (w 0x181c32d853d0046 0xcd40db873b0e9a 0xefc1d580a106ca 0x101423585bd08e6)) (q (w 0x16b400285b50062 0x6c11785b3001e 0x167c1a483068047 0x1d82018c4a30a4e) (w 0x2a43d280df09be 0x16ac07f803f003e 0xc410b86c5056a 0x1bfc1ae81d90762))))) (q (q (q (q (w 0xd9405082950946 0x16b400285b5001e 0x6c01185b70be6 0x18c407c401b8b66) (w 0x73431485d1012e 0x1b1c2ba85090a8a 0x86c059871b0502 0x13d200fc47304da)) (q (w 0x11d439681b50dda 0x12ec24685e90a42 0x132c26484d10c52 0x8e13680df0db6) (w 0x123429081ad091d 0x132c26886290976 0x53a018c26d01c6 0xce06687a50c2e))) (q (q (w 0x57418a83530441 0x18a425d848d0bd2 0xfe13684cb0992 0x132a022c3cf0ce9) (w 0x11e05080e3074a 0x1462026c26d080d 0x3741f780070012 0x2841368047009a)) (q (w 0x15041d7830106ca 0xbc4211873e800f 0x83c1a681b10c66 0x16c433a800980c2) (w 0xe841fb80a90166 0x1c09485ab0a82 0x16dc1ae83b70272 0x3c1e183c5077e)))) (q (q (q (w 0x6c2d680050b6a 0xa843d28120808f 0x10b40a781010b62 0x16ac2278135003e) (w 0xdc1e180070252 0x2841e280470046 0x16dc1ae83b70272 0x1400785b5077e)) (q (w 0x23a00fc5ad0036 0x89c10284fb04a6 0x12c4045821f0c66 0x8c00f8039007a) (w 0x1c09485ab008e 0xebc3c084f109ae 0xd7405083650a82 0xefc1e183c50b6e))) (q (q (w 0x3c13685ad0b6a 0x6a003c01b000a 0x6ec2d8401f806a 0xedc2d685b50cfa) (w 0x6c002800f04da 0x7c2db80070b7a 0xfea011c5ad0142 0xd7400d812708ae)) (q (w 0x16f400f85b7093a 0x16b400783b7000e 0x85431940078046 0x18a4013402386c2) (w 0x9bc0f7851d088a 0xec25884b509de 0x10b4022402784da 0xd62d5835d026a)))))) (q (q (q (q (q (w 0x12c427781ab0fad 0x9c01a8251007a 0x2a40588031006e 0xa9c22785e1015a) (w 0x16dc00285b5001e 0xa0c32f85b1003e 0x9b42d6868104fa 0x9e2de801b000e)) (q (w 0x16ac3a780330069 0x19d400483f68063 0x4e42a083a106ba 0x3c01381290b56) (w 0x142da85530b62 0x16b400f85b7000e 0x1af2004c01b0b7a 0xe8400484610842))) (q (q (w 0x4a42d5835d0a82 0x7c2db85ad004e 0x14da004c01b001e 0xa0c2a884c102ba) (w 0x18cc0f2867f0b86 0x1dc400480a9019a 0x154c2d88031007e 0x16dc1ae826d089e)) (q (w 0x142da800f003e 0x4a42d585bd000e 0x2600d85ad004e 0xfec2d883a10ea1) (w 0x16d409c83d90376 0x3c002849d06ba 0x7c2db80070b5a 0x1e2d680a10012)))) (q (q (q (w 0x19ac00981ff04e9 0x4843ad80188013 0x3e09e805d01d6 0x1ea4009c0a700a9) (w 0x129414d83b7001e 0x1c2fc83e70012 0xcf435440198b66 0x14fc2ac864f090e)) (q (w 0x28c2a585cb0ba2 0x16d400c858d0b86 0x662dd83ab000a 0x11cc1d584510b85) (w 0x189c00dc5bd077e 0x16d42fc80190426 0x662d98007000a 0x7e3bf81d504e9))) (q (q (w 0x1424286856f05a5 0x28c04d84150d1e 0x165a013c3ab0966 0x194c38587350a12) (w 0xeac25980a3034a 0xc61de83b90436 0x1ea406083190bad 0x1b7c380868709c6)) (q (w 0xedc0188309060e 0x91c2d8829b027a 0xeac2598095000e 0x1832019c0050b6a) (w 0x152c0b885d104ce 0xcc2e1854f0aa2 0x86c01385b90dea 0x12cc2d8809b0146))))) (q (q (q (q (w 0xeac1b28007048e 0xce00285b50036 0xb340e2815b046d 0x3ac24387a90b3a) (w 0x25404d80a30836 0x16ec00384b30062 0xd61d580050b6a 0x3ac11d802f0b8d)) (q (w 0xedc01a85b10186 0x11dc238402f800e 0x15442a584010c1a 0x1ccc0b8809b0146) (w 0x153c2c680270b86 0xeac1b2821b02ea 0x181c0168656804f 0x3ac11d80950b8e))) (q (q (w 0xbc01385b10186 0xeac00d829b0066 0x142da85bb06ca 0x1a0a017c007027a) (w 0x6c2da4033876e 0xcc0134037800a 0xdc14d80bd0b62 0x1c09e80050b6a)) (q (w 0x14c02487a90006 0x16cc2dd8007005e 0x111c2de402f8032 0xd6a019c3b7077e) (w 0x13ec2ac8483076a 0xeb430040398b26 0xe0419685770872 0xe42e580e10bf6)))) (q (q (q (w 0x11cc1e48287050a 0x127c10140398436 0x18a40eb800c8077 0x91c2d8868f0a12) (w 0x362dc844f000e 0x16f424f80330406 0xce00285b5077e 0xe42de829b0875)) (q (w 0x91c00685b1080a 0x113c00380050b6a 0xec01b400d8066 0x16cc00c802f001a) (w 0x100c16487ac801b 0x121c20c829b001e 0x16f4317815b0b36 0x2542b985e50456))) (q (q (w 0x16d41d5814901d6 0x1c02e80a9000a 0x3ac04a822a801f 0x56c003813d0756) (w 0x3c2dd8213033e 0x16cc00385f900ba 0xa92007c00d0152 0x192200cc20b0572)) (q (w 0xefc23981d30f2e 0x56c162801c805f 0x192c1b780030352 0x185403b807901d2) (w 0x166418383cb0982 0xe7c18480fd0b3a 0xc4090812509fe 0x2541b283b7077a))))))) (q (q (q (q (q (q (w 0x1c36f83ab0966 0x7600285b50b76 0x156c2cd833d073d 0xeac18287350c5e) (w 0xcfc25684868063 0x7401884ab0626 0x136401785bd0536 0xeac259870b0146)) (q (w 0x3c05480d90b76 0x16c409e80b7016a 0x142da800d048e 0x9aa00ec0070b66) (w 0x17a40e8864b09ee 0x16742c985110982 0xefc23983ab090a 0x91c2d880050b6a))) (q (q (w 0x29c088402f800e 0xad40b6801701fe 0x167c3db820d0d8a 0x10fc14d86df060e) (w 0x7401785bd093e 0x91c2d880b5027a 0x16cc00380050b6a 0x5e007800d0152)) (q (w 0x2d427b826b0449 0x4326401d8436 0x18541a9801d0bca 0x144426085cb0bd2) (w 0x12142ce85930b32 0x16f41df84730756 0x3c00680050b6a 0x3f418487f4801f)))) (q (q (q (w 0x131c01880030956 0x25438580a30eb6 0x2dc09e829b0966 0xeac00285b5016a) (w 0x1a001c0070152 0x16ec00185b10732 0x5c00680a90b66 0x5c007803b001e)) (q (w 0x142c3f840038b66 0x6cc362400d8c6e 0x30c11d82bb042e 0x48a007c149052a) (w 0x5e27f849b010a 0xac03f85c7095d 0xaec16186f709fe 0x6a200ec1490536))) (q (q (w 0x8440ff8207002e 0x4f413185f90576 0x5e2d9829b000e 0x13b42c0847d08b9) (w 0x15f2015c5090a1a 0xa2c261842f0462 0xac347875506f2 0xef41dc84150756)) (q (w 0x16f400b81f704e2 0xedc00285b5077e 0x1162015c3430006 0x1604276847d0d46) (w 0x175a017c5090a1a 0x1ec207841105ca 0x2a411a40318dea 0x16e4018802f024a))))) (q (q (q (q (w 0x7dc1a183ab0056 0x4f41de83b90b56 0x9c42d9829b000e 0xefc2de80170436) (w 0xc1db80050b6a 0xe1400c85568057 0x16414d813d04b2 0x44407f85668033)) (q (w 0x1ea406a805f0d6a 0x4f400e801901ca 0x8ec3ad87ce8033 0x91c05e87630186) (w 0xa6c00c802b0b62 0xedc1df85bd027a 0x16cc00380050b6a 0x762dd800304c6))) (q (q (w 0x1c2a004c5f90011 0x86c1b2857302ea 0x16c4004800d09de 0xf9c2de84a5003e) (w 0x7400285b50b76 0x9c413480070b66 0x2543bb40098006 0x6a41a1860701fe)) (q (w 0x81c2d583650756 0x92c1a587ad03fe 0x16ec13185f9002e 0x4f400e80050b6a) (w 0x2414d8003000e 0x1b8c25540178b66 0x16041b7865d0986 0x5429686050b96)))) (q (q (q (w 0x1ccc2ad85590abe 0xfac04d80a30e16 0xd941d5860702ea 0x142da80030436) (w 0x16ec1a18017003a 0x16c40618398802b 0x16cc0048007002a 0x20c2e3811a802b)) (q (w 0x1eb4031835506c6 0x542d580590032 0x16cc003813d0012 0x190a004c00304c6) (w 0x92c0ce827902de 0x98c2fc821300ba 0x1c2d980030012 0x11cc00285b5077e))) (q (q (w 0xd0420f40158436 0x4bc38586070cb6 0xd941d581d302ea 0x24227800701b2) (w 0x13bc10d8473077e 0x5400684f309ba 0x9c400285b50b7a 0x3a006c00304d2)) (q (w 0x98c00685b1048e 0x1c2d980030012 0x13ac14d8260801b 0x98c004800d0b66) (w 0x16f42f580038006 0xf7a004c0050b6a 0x9b41d5801b0002 0x16f400285b50552)))))) (q (q (q (q (w 0x1772000c0030012 0x41c0d4830700ca 0x4940908071020a 0x2602b813b0d2a) (w 0x156c0e581ed0371 0xeac360865902f6 0x17d4160400d84da 0x1e42007c26d0562)) (q (w 0x2c19f82d70a3a 0xef400781eb0772 0xeac1ef80a30cf2 0xc00285b50b62) (w 0x7ac3b684ee8017 0x198c0bd846708ee 0x7d400740158cf2 0x19e400a83bd0016))) (q (q (w 0x16c41ef80a304da 0x142da83ab0006 0xc2c30a83048017 0x9ec0d781e90b32) (w 0x156c39582b107e2 0xee413683ab0a3a 0x34c29f400f877a 0xf7c051826d0ba2)) (q (w 0x3c36040158756 0x86c00580150ab6 0x142da80030b62 0xd5417781c28017) (w 0x824216816707e6 0x1ea424c82a5070a 0x3e02c813300aa 0xd400bc0a90e79)))) (q (q (q (w 0x41db800f031e 0x4cc1ef809504da 0x16ac02c85b10756 0x12a4003800b025a) (w 0x6600182a707ce 0xb5c374854b0f8d 0x254000800f0f5a 0x1642da83ab07be)) (q (w 0x1c005812d0b56 0xc15383e70952 0x9a007c019000a 0x64007818f002e) (w 0x25413682a70b76 0x16c41d5813307be 0x16ac00380050b6a 0x3e001800b025a))) (w 0x10b405d829f0011 0x261b080590046 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2080865),(1,794688),(2,215),(3,152),(4,9408924967158127140904),(5,12214607904),(6,4132507573356203417632),(7,16107618401),(8,8302025743848535367815),(9,131951664078888),(10,1878062623774744626),(16,1148530067447685265),(18,534847527736942039470343110802),(20,572007734573457449),(24,140203235868815),(32,972878684850626695),(33,76775681912119155907305513),(37,77077913330979721054462097),(40,7969862735735947305000),(46,10268778536),(54,7969822190145161576488),(67,8892312542607792283784),(125,72845455346594921403482248),(137,8117432178129396465804),(154,132505781207056),(172,8892344074404938391697),(179,11611185192),(191,140200014716968),(193,326705636147819032390841785167193213812777),(199,105565532897321),(224,122060555886739),(292,123707340300328),(303,72846082598943822647009416),(315,11806353092076122742801),(335,17114325164),(357,1085491219012984965),(363,27985190977),(369,65289078628657383282491540),(371,9408758316381741719697),(380,1040450274332835975),(407,4685977453959947149353),(408,747687707224186920),(418,175926223028272),(428,1013431976446238865),(433,13758505095),(485,7969714099905612644498),(490,140202833862860),(495,6174547988),(510,9445746397715736682649),(538,572013781887410224),(553,572019279445549076),(560,15101321420),(573,65289115526649130328965268),(606,1085491220154163353),(630,15385134047211880636494),(657,3547457),(666,1085494518890045575),(669,140752589545625),(682,17114603713),(693,314470925933311833936910221353),(698,572017630178107414),(703,140203907621017),(705,1153045214162190541),(714,10067542163),(715,11437373169107428777991),(720,936845490254913669),(737,188022797295638),(738,77077323026176458423279769),(739,10268876934),(744,3416445),(745,972883634733392007),(756,3383679),(759,14563876960),(763,12282134675),(764,101715093749800),(767,77077323035185857238147225),(773,4169401061503622676497),(783,10268852361),(788,3416373),(793,114361021644945),(794,7969714099905612636296),(803,169329153204244),(810,208915732856892),(820,208923115077697),(833,999903581619536019),(839,1396172513025007638),(843,972878685320454277),(846,1013431976714698905),(850,972891882010124328),(861,16175022289),(867,4685765761687045406742),(875,492738523199782193138573377577),(876,999919526551429270),(879,1148538314254655638),(880,972878685320454279),(893,972891882009985157),(907,11437553318590417354774),(914,1720497661725384759),(921,27447697414),(924,15101280465),(926,6789122479188201341073),(945,77077876473537962840424601),(980,10268893316),(984,1013431972352172181),(986,15101305038),(988,1540340480276619346)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2297848,get4 s2297848 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2297848 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x14b41bf868f05b1 0x165c39e87330152 0xedc1de8009031e 0x2541b28001054e) (w 0x1c1d5813307be 0x1424005812d0b56 0x3c22780150a96 0x142da85b10436)) (q (w 0xf7400440178006 0x2a4075818f026a 0x542a580170b86 0x16ac02c800f089e) (w 0x254099800b025a 0x16c410d83ab07be 0xc00082a7000e 0x125a004c0050b6a))) (q (q (w 0xf9c1db82a30952 0x40048003054e 0xd8c16481828017 0x164173806306aa) (w 0xf7c30580950b56 0x9b4151817f0266 0x1c2dd800b0756 0x240018001054e)) (q (w 0x40bf80068017 0x11a400a400f8012 0x16ac13b851d09da 0xedc1dc83bd0096) (w 0xeac005844f000e 0x16d4001800f04da 0x2400082a3000a 0xbdc2a587b8802b)))) (q (q (q (w 0x83c089831b05ae 0x164173808700c6 0x54006812d0b56 0x30c09986df0d76) (w 0x2415380070546 0xd94005844f0002 0x3c1d583df012a 0x600285b50006)) (q (w 0x17e403680510f51 0x16dc00385b302ae 0x400385ef0002 0xd140b383308007) (w 0x47c13c829f005a 0x16f41ec87b10242 0x191c314851d08a6 0x1ea417180950b8e))) (q (q (w 0x52c2dd82a70026 0x17400085b70722 0x262d88003000e 0x1ed42f487250d39) (w 0x171c32382df09f6 0x42db8007012a 0x1744334845e8017 0x15d428481e50852)) (q (w 0xb8c05487170d8e 0x16f413684730016 0xa9c10d813f0afe 0xd7435285b10006) (w 0x16dc00383910012 0x9242db40038002 0xe00380030002 0x171c0858077023d))))) (q (q (q (q (w 0xa5405280248013 0x2e061824708f6 0x1ea42e982b30db1 0x452006c0a70b8e) (w 0x40400680f5056e 0xfdc0e087390c3e 0x360a5839107f2 0x2605387a90011)) (q (w 0x3bc1e582b30d05 0xb742b585b8801f 0x1ea430f86fb059e 0xd1c004800f0176) (w 0xc00687b50a76 0x142da85bd0722 0x42db814b0b76 0x1ea4171400d800e))) (q (q (w 0x63c37086970b8e 0xe44001800d001f 0x1c00085b70296 0x1b5c2dc400d8b62) (w 0x12416482f905ea 0xc00285b50b8e 0x16dc003839106a2 0x1ea42ca40058002)) (q (w 0xe4417e80530c3e 0xb2400085b7000e 0x1400085b706a2 0x16f42d8800d08c2) (w 0x1600085b70b76 0xfe41ff835108c1 0x2c253853b0f6a 0x14005c14b0722)))) (q (q (q (w 0x1c00185bb03ee 0x362d580010b6e 0xaac30f82790d05 0x1674061852301da) (w 0xa432a80090b62 0xe843da81f304da 0xc25e869d0b66 0x16dc0a5835d0722)) (q (w 0xcba004c0070002 0x14d40214013886a 0x2423080030b8e 0x16dc1c885bd0b56) (w 0x56003800d0002 0x5407685f70c3d 0x16cc0f980130b62 0xb2c2c187a90946))) (q (q (w 0xe44001800908c2 0xd7422785ab0b7a 0x3400085b70296 0x1ea431a4009800e) (w 0x140f285a10c66 0x1641af83910016 0x42db800902aa 0xc742304005800e)) (q (w 0xe4425e815901f6 0x3d2005c05906be 0x171a006c0410b8e 0x97c07687b50022) (w 0x2c006818f0186 0x1641af83910006 0x42db800902aa 0xa002c005000e)))))) (q (q (w 0x16dc0a58391001e 0x1d8a001c0070002 0x30c15181250062 0x141ec85550006) (w 0x1c00085b70296 0x17fc1fe87b48013 0x1712005c4a10722 0x2c1ea83510766)) (q (w 0xd64010400b8722 0x2c1c883d90006 0x1c00085b7000a 0x16dc003857f0012) (w 0x50002 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h28 h44 h58 h59 h64 h78 h79 h100 h114 h116 h122 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u26 := (R (R (R Z4047 u60 60) u90 90) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u42 := (R (R (R Z4121 u60 60) u106 106) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u62 := (R (R (R Z4165 u60 60) u124 124) u126 126)
  have good : Claims4 f s2297848 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1216,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z400,Z1560,(R (R u62 (R Z3179 u58 58) 62) u64 64),Z400⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3568,(R u79 (R u78 Z648 78) 79)⟩,⟨Z971,(R (R Z2195 u44 44) u59 59),Z3829,Z971⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1248 57),(R u114 Z2791 114),(R u1 Z92 1)⟩,⟨(R u42 (R u26 Z475 26) 42),(R u79 Z1596 79),Z3300,(R u42 (R u26 Z475 26) 42)⟩,⟨(R u79 Z773 79),Z1957,Z3618,(R u79 Z773 79)⟩,⟨(R u21 Z1044 21),Z2329,Z3881,(R u21 Z1044 21)⟩⟩,⟨⟨Z172,(R (R Z1391 u89 89) u123 123),Z2842,Z172⟩,⟨(R u79 Z543 79),Z1657,Z3339,(R u79 Z543 79)⟩,⟨(R u79 Z811 79),Z2026,Z3710,(R u79 Z811 79)⟩,⟨(R u85 Z1110 85),Z2390,(R u85 Z1110 85),(R u85 Z1110 85)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z1496 u89 89) u125 125),(R Z2910 u116 116),(R u78 Z287 78)⟩,⟨(R (R Z590 u28 28) u44 44),(R u100 Z1799 100),Z3491,(R (R Z590 u28 28) u44 44)⟩,⟨(R u26 Z900 26),(R u100 Z2056 100),Z3762,(R u26 Z900 26)⟩,⟨(R u85 Z1171 85),(R u79 Z2427 79),(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1220,(R Z2616 u59 59),(R u1 Z39 1)⟩,⟨Z405,(R Z1574 u15 15),Z3211,Z405⟩,⟨(R u78 Z703 78),Z1905,Z3574,(R u78 Z703 78)⟩,⟨(R Z983 u81 81),(R (R Z2222 u105 105) u123 123),Z3835,(R Z983 u81 81)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R u26 Z1312 26) u28 28) u58 58),Z2806,(R u65 Z118 65)⟩,⟨Z512,Z1609,(R (R Z3316 u124 124) u126 126),Z512⟩,⟨Z794,(R u37 Z1961 37),Z3639,Z794⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u42 Z2340 42),Z3886,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u100 Z176 100),Z1428,(R Z2855 u117 117),(R u100 Z176 100)⟩,⟨Z547,(R u114 (R u100 Z1750 100) 114),Z3432,Z547⟩,⟨(R u78 Z815 78),(R u100 Z2043 100),Z3716,(R u78 Z815 78)⟩,⟨Z1129,(R Z2408 u15 15),Z1129,Z1129⟩⟩,⟨⟨(R u78 Z293 78),(R u62 (R u26 Z1507 26) 62),(R u57 Z2925 57),(R u78 Z293 78)⟩,⟨Z611,(R Z1817 u97 97),Z3515,Z611⟩,⟨(R u114 Z925 114),(R u57 Z2076 57),Z3774,(R u114 Z925 114)⟩,⟨Z1190,Z2444,Z1190,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1225,(R (R (R Z2644 u113 113) u116 116) u123 123),(R u65 Z63 65)⟩,⟨(R u65 Z434 65),(R u79 Z1582 79),(R (R Z3234 u59 59) u64 64),(R u65 Z434 65)⟩,⟨(R u78 Z718 78),(R u37 Z1910 37),Z3579,(R u78 Z718 78)⟩,⟨Z990,(R u100 Z2267 100),Z3868,Z990⟩⟩,⟨⟨(R u65 Z129 65),Z1358,Z2814,(R u65 Z129 65)⟩,⟨Z521,(R (R Z1632 u28 28) u64 64),Z3321,Z521⟩,⟨(R (R Z801 u14 14) u15 15),(R u101 Z1987 101),Z3663,(R (R Z801 u14 14) u15 15)⟩,⟨(R u21 Z1080 21),(R u78 Z2359 78),(R (R Z4062 u60 60) u124 124),(R u21 Z1080 21)⟩⟩,⟨⟨Z181,(R (R Z1446 u90 90) u124 124),Z2862,Z181⟩,⟨Z554,Z1782,Z3437,Z554⟩,⟨(R u78 Z819 78),(R u100 Z2048 100),Z3724,(R u78 Z819 78)⟩,⟨(R u21 Z1142 21),Z2413,(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩,⟨⟨(R u79 Z334 79),(R u62 (R u26 Z1518 26) 62),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u79 Z334 79)⟩,⟨Z615,(R u100 Z1859 100),Z3522,Z615⟩,⟨Z941,(R (R (R u42 Z2140 42) u44 44) u58 58),Z3795,Z941⟩,⟨Z1197,(R (R Z2461 u44 44) u64 64),Z1197,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1230,Z2753,(R u65 Z69 65)⟩,⟨(R u42 Z463 42),(R u79 Z1587 79),(R Z3261 u125 125),(R u42 Z463 42)⟩,⟨(R u78 Z723 78),(R u101 Z1933 101),Z3611,(R u78 Z723 78)⟩,⟨(R Z1015 u28 28),(R u37 Z2287 37),Z3876,(R Z1015 u28 28)⟩⟩,⟨⟨Z149,Z1375,(R Z2829 u53 53),Z149⟩,⟨(R Z533 u15 15),Z1650,Z3328,(R Z533 u15 15)⟩,⟨(R u79 (R u78 Z807 78) 79),Z2009,Z3670,(R u79 (R u78 Z807 78) 79)⟩,⟨(R u85 Z1103 85),Z2383,(R (R Z4151 u60 60) u124 124),(R u85 Z1103 85)⟩⟩,⟨⟨(R u100 Z185 100),Z1470,(R Z2883 u64 64),(R u100 Z185 100)⟩,⟨Z565,(R (R Z1788 u33 33) u36 36),Z3471,Z565⟩,⟨Z823,Z2052,Z3758,Z823⟩,⟨(R u85 Z1166 85),(R u79 Z2418 79),(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨(R u79 Z346 79),Z1553,(R u57 Z3117 57),(R u79 Z346 79)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R u100 Z1868 100) u116 116),Z3546,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨Z954,Z2188,Z3823,Z954⟩,⟨Z1202,Z2484,Z1202,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1217,(R (R u114 (R Z2590 u113 113) 114) u116 116),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z401,Z1562,(R (R u62 (R Z3180 u58 58) 62) u64 64),Z401⟩,⟨(R u78 Z651 78),(R u101 Z1889 101),Z3569,(R u78 Z651 78)⟩,⟨Z972,(R Z2218 u105 105),Z3830,Z972⟩⟩,⟨⟨(R u1 Z103 1),(R u26 Z1293 26),Z2795,(R u1 Z103 1)⟩,⟨(R u42 (R u26 Z479 26) 42),(R u79 Z1598 79),Z3310,(R u42 (R u26 Z479 26) 42)⟩,⟨(R u79 Z774 79),Z1958,Z3619,(R u79 Z774 79)⟩,⟨(R u21 Z1050 21),(R u42 Z2330 42),Z3882,(R u21 Z1050 21)⟩⟩,⟨⟨Z173,(R (R Z1393 u89 89) u123 123),Z2849,Z173⟩,⟨(R u79 Z544 79),Z1658,Z3341,(R u79 Z544 79)⟩,⟨(R u79 Z812 79),Z2031,Z3712,(R u79 Z812 79)⟩,⟨(R u85 Z1111 85),Z2394,(R u85 Z1111 85),(R u85 Z1111 85)⟩⟩,⟨⟨(R u78 Z288 78),Z1500,(R Z2911 u116 116),(R u78 Z288 78)⟩,⟨(R (R Z591 u28 28) u44 44),(R u100 Z1800 100),Z3495,(R (R Z591 u28 28) u44 44)⟩,⟨(R (R Z906 u17 17) u50 50),Z2057,Z3763,(R (R Z906 u17 17) u50 50)⟩,⟨Z1180,(R u79 Z2428 79),Z1180,Z1180⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1222,(R Z2619 u59 59),(R u1 Z43 1)⟩,⟨Z406,(R Z1577 u15 15),Z3231,Z406⟩,⟨(R u78 Z704 78),(R u37 Z1906 37),Z3575,(R u78 Z704 78)⟩,⟨(R Z985 u81 81),(R u100 Z2254 100),Z3854,(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z125 65),(R (R u26 Z1313 26) u58 58),Z2811,(R u65 Z125 65)⟩,⟨Z515,(R (R Z1628 u28 28) u64 64),Z3317,Z515⟩,⟨Z795,(R u37 Z1969 37),Z3645,Z795⟩,⟨Z1076,(R u62 (R u42 Z2341 42) 62),(R (R Z3915 u60 60) u124 124),Z1076⟩⟩,⟨⟨Z178,Z1437,(R Z2856 u117 117),Z178⟩,⟨Z548,(R u100 Z1751 100),Z3433,Z548⟩,⟨(R u78 Z816 78),(R u100 Z2044 100),Z3718,(R u78 Z816 78)⟩,⟨(R u21 Z1131 21),Z2409,(R u21 Z1131 21),(R u21 Z1131 21)⟩⟩,⟨⟨(R Z296 u69 69),(R u26 Z1511 26),(R u57 Z2926 57),(R Z296 u69 69)⟩,⟨Z612,(R u100 Z1846 100),Z3517,Z612⟩,⟨(R u114 Z928 114),(R u57 Z2080 57),Z3784,(R u114 Z928 114)⟩,⟨Z1191,(R (R Z2456 u44 44) u64 64),Z1191,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1226,(R (R Z2645 u116 116) u123 123),(R u65 Z65 65)⟩,⟨(R (R Z455 u89 89) u105 105),Z1584,(R (R Z3236 u59 59) u64 64),(R (R Z455 u89 89) u105 105)⟩,⟨(R u78 Z719 78),(R u37 Z1911 37),Z3591,(R u78 Z719 78)⟩,⟨Z1005,(R (R Z2272 u106 106) u124 124),Z3873,Z1005⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1363 u28 28) u59 59),Z2815,(R u65 Z130 65)⟩,⟨Z522,Z1639,Z3322,Z522⟩,⟨(R u79 (R u78 Z804 78) 79),(R u101 Z1996 101),Z3665,(R u79 (R u78 Z804 78) 79)⟩,⟨(R u21 Z1081 21),(R u78 Z2370 78),(R (R Z4076 u60 60) u124 124),(R u21 Z1081 21)⟩⟩,⟨⟨(R u100 Z182 100),Z1447,Z2863,(R u100 Z182 100)⟩,⟨(R u79 Z555 79),Z1784,Z3439,(R u79 Z555 79)⟩,⟨Z820,(R u100 Z2049 100),Z3733,Z820⟩,⟨(R u21 Z1144 21),(R u79 Z2415 79),(R u21 Z1144 21),(R u21 Z1144 21)⟩⟩,⟨⟨(R u79 Z335 79),(R u78 Z1529 78),(R u62 (R u57 Z3106 57) 62),(R u79 Z335 79)⟩,⟨Z616,(R (R u100 Z1865 100) u116 116),Z3524,Z616⟩,⟨Z943,(R (R (R u42 Z2141 42) u44 44) u58 58),Z3810,Z943⟩,⟨Z1199,Z2472,Z1199,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u57 (R u26 Z1239 26) 57),(R u62 Z2767 62),(R u65 Z70 65)⟩,⟨(R u42 (R u26 Z469 26) 42),(R u79 Z1589 79),(R (R Z3263 u123 123) u125 125),(R u42 (R u26 Z469 26) 42)⟩,⟨(R u79 Z765 79),(R u101 Z1936 101),Z3614,(R u79 Z765 79)⟩,⟨(R Z1038 u116 116),Z2299,Z3878,(R Z1038 u116 116)⟩⟩,⟨⟨Z152,(R Z1388 u89 89),Z2837,Z152⟩,⟨(R u79 Z539 79),Z1653,Z3331,(R u79 Z539 79)⟩,⟨(R u79 Z808 79),Z2011,Z3689,(R u79 Z808 79)⟩,⟨(R u85 Z1104 85),Z2385,(R (R Z4162 u60 60) u124 124),(R u85 Z1104 85)⟩⟩,⟨⟨(R u100 Z186 100),(R u85 Z1475 85),(R Z2884 u64 64),(R u100 Z186 100)⟩,⟨Z570,(R u100 Z1796 100),Z3472,Z570⟩,⟨Z883,Z2053,Z3759,Z883⟩,⟨(R u85 Z1167 85),(R u79 Z2421 79),(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨(R Z349 u69 69),Z1554,(R u57 Z3118 57),(R Z349 u69 69)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R u100 Z1869 100) u116 116),Z3563,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨Z956,(R (R Z2191 u44 44) u59 59),Z3825,Z956⟩,⟨Z1205,Z2485,Z1205,Z1205⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z1218,Z2594,Z35⟩,⟨Z403,Z1566,(R (R u62 (R Z3181 u58 58) 62) u64 64),Z403⟩,⟨(R u79 Z656 79),(R u101 Z1895 101),Z3570,(R u79 Z656 79)⟩,⟨Z980,(R (R Z2219 u105 105) u123 123),Z3832,Z980⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R u26 Z1310 26) u28 28) u58 58),(R u114 Z2798 114),(R u65 Z116 65)⟩,⟨(R u78 Z486 78),(R u79 Z1599 79),(R (R Z3311 u124 124) u126 126),(R u78 Z486 78)⟩,⟨(R u79 Z775 79),(R u37 Z1959 37),Z3620,(R u79 Z775 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u62 Z2332 62),Z3883,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u100 Z174 100),Z1425,Z2850,(R u100 Z174 100)⟩,⟨(R u79 Z545 79),Z1712,Z3401,(R u79 Z545 79)⟩,⟨(R u79 Z813 79),(R Z2034 u36 36),Z3713,(R u79 Z813 79)⟩,⟨(R u85 Z1112 85),Z2399,(R u85 Z1112 85),(R u85 Z1112 85)⟩⟩,⟨⟨Z289,(R u26 Z1501 26),(R u57 Z2923 57),Z289⟩,⟨Z594,(R u100 Z1801 100),Z3509,Z594⟩,⟨Z921,(R u57 (R u42 Z2067 42) 57),Z3764,Z921⟩,⟨Z1182,Z2429,Z1182,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1223,(R (R (R Z2641 u113 113) u116 116) u123 123),(R u1 Z44 1)⟩,⟨(R u1 Z408 1),(R Z1579 u15 15),(R (R Z3232 u59 59) u64 64),(R u1 Z408 1)⟩,⟨(R u78 Z705 78),(R u37 Z1907 37),Z3577,(R u78 Z705 78)⟩,⟨(R Z988 u81 81),Z2256,Z3861,(R Z988 u81 81)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R u26 Z1314 26) u28 28) u58 58),Z2812,(R u65 Z126 65)⟩,⟨Z516,(R (R Z1629 u28 28) u64 64),Z3318,Z516⟩,⟨Z797,(R u37 Z1970 37),Z3651,Z797⟩,⟨(R u21 Z1077 21),(R u62 Z2343 62),(R (R Z3937 u60 60) u124 124),(R u21 Z1077 21)⟩⟩,⟨⟨Z179,(R (R Z1442 u90 90) u124 124),(R Z2858 u117 117),Z179⟩,⟨(R u79 Z550 79),(R u114 (R u100 Z1754 100) 114),Z3434,(R u79 Z550 79)⟩,⟨(R u78 Z817 78),Z2045,Z3719,(R u78 Z817 78)⟩,⟨(R u21 Z1133 21),Z2411,(R u21 Z1133 21),(R u21 Z1133 21)⟩⟩,⟨⟨(R u79 Z331 79),(R u62 (R u26 Z1513 26) 62),(R u57 Z2927 57),(R u79 Z331 79)⟩,⟨Z613,(R u100 Z1853 100),Z3519,Z613⟩,⟨(R (R Z930 u81 81) u90 90),(R u42 Z2135 42),Z3787,(R (R Z930 u81 81) u90 90)⟩,⟨Z1193,(R (R Z2458 u44 44) u64 64),Z1193,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1227,Z2654,(R u65 Z66 65)⟩,⟨Z459,(R u79 Z1585 79),(R (R Z3259 u123 123) u125 125),Z459⟩,⟨(R u78 Z720 78),(R u37 Z1913 37),Z3608,(R u78 Z720 78)⟩,⟨(R Z1010 u28 28),Z2276,Z3874,(R Z1010 u28 28)⟩⟩,⟨⟨Z139,(R (R Z1364 u28 28) u59 59),Z2823,Z139⟩,⟨Z528,Z1643,Z3325,Z528⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z1999 101),Z3666,(R u79 (R u78 Z805 78) 79)⟩,⟨(R u21 Z1083 21),(R (R Z2376 u106 106) u126 126),(R (R Z4130 u60 60) u124 124),(R u21 Z1083 21)⟩⟩,⟨⟨(R u100 Z183 100),(R u21 Z1449 21),(R Z2880 u64 64),(R u100 Z183 100)⟩,⟨(R u79 Z556 79),Z1785,Z3443,(R u79 Z556 79)⟩,⟨Z821,(R u100 Z2050 100),Z3752,Z821⟩,⟨(R u85 Z1156 85),Z2416,(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨(R u79 Z343 79),(R u78 Z1540 78),(R u62 (R u57 Z3111 57) 62),(R u79 Z343 79)⟩,⟨Z617,(R u100 Z1866 100),Z3525,Z617⟩,⟨Z944,(R (R (R u42 Z2143 42) u44 44) u58 58),Z3816,Z944⟩,⟨Z1200,Z2475,Z1200,Z1200⟩⟩⟩,⟨⟨⟨Z87,(R u57 (R u26 Z1242 26) 57),(R u62 Z2768 62),Z87⟩,⟨(R u26 Z473 26),(R u79 Z1591 79),Z3298,(R u26 Z473 26)⟩,⟨(R u79 Z771 79),(R u101 Z1940 101),Z3615,(R u79 Z771 79)⟩,⟨(R Z1040 u116 116),(R u101 Z2311 101),Z3879,(R Z1040 u116 116)⟩⟩,⟨⟨Z155,(R (R Z1389 u89 89) u123 123),Z2838,Z155⟩,⟨Z541,Z1655,Z3333,Z541⟩,⟨(R u79 Z809 79),Z2019,Z3707,(R u79 Z809 79)⟩,⟨(R u85 Z1106 85),Z2387,(R (R Z4166 u60 60) u124 124),(R u85 Z1106 85)⟩⟩,⟨⟨(R u100 Z187 100),(R u85 Z1481 85),(R Z2885 u64 64),(R u100 Z187 100)⟩,⟨(R (R Z588 u28 28) u44 44),(R u100 Z1797 100),Z3473,(R (R Z588 u28 28) u44 44)⟩,⟨(R u26 Z894 26),(R u100 Z2054 100),Z3760,(R u26 Z894 26)⟩,⟨(R u85 Z1168 85),(R u79 Z2424 79),(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩,⟨⟨Z371,Z1557,(R u62 Z3167 62),Z371⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R u100 Z1870 100) u116 116),Z3564,(R u79 (R u78 Z645 78) 79)⟩,⟨Z967,(R (R Z2193 u44 44) u59 59),Z3826,Z967⟩,⟨Z1206,Z2486,Z1206,Z1206⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z1219,(R Z2615 u59 59),(R u1 Z38 1)⟩,⟨Z404,Z1571,(R (R u62 (R Z3184 u58 58) 62) u64 64),Z404⟩,⟨(R u79 Z657 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3572,(R u79 Z657 79)⟩,⟨Z982,(R (R Z2220 u105 105) u123 123),Z3833,Z982⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R u26 Z1311 26) u28 28) u58 58),(R (R Z2803 u117 117) u126 126),(R u65 Z117 65)⟩,⟨(R u78 Z496 78),Z1606,(R (R Z3312 u124 124) u126 126),(R u78 Z496 78)⟩,⟨Z777,(R u37 Z1960 37),Z3632,Z777⟩,⟨(R u85 Z1060 85),(R u62 (R u42 Z2335 42) 62),Z3885,(R u85 Z1060 85)⟩⟩,⟨⟨Z175,Z1426,(R Z2853 u117 117),Z175⟩,⟨Z546,(R (R (R Z1735 u33 33) u36 36) u50 50),Z3424,Z546⟩,⟨(R u78 Z814 78),(R u100 Z2042 100),Z3715,(R u78 Z814 78)⟩,⟨Z1128,(R Z2406 u15 15),Z1128,Z1128⟩⟩,⟨⟨(R u78 Z290 78),(R u62 Z1504 62),(R u57 Z2924 57),(R u78 Z290 78)⟩,⟨Z605,Z1811,Z3512,Z605⟩,⟨(R u114 Z922 114),(R u57 (R u42 Z2070 42) 57),Z3769,(R u114 Z922 114)⟩,⟨Z1189,Z2435,Z1189,Z1189⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1224,(R (R (R Z2642 u113 113) u116 116) u123 123),(R u1 Z45 1)⟩,⟨Z429,Z1580,(R (R Z3233 u59 59) u64 64),Z429⟩,⟨(R u78 Z707 78),(R u37 Z1908 37),Z3578,(R u78 Z707 78)⟩,⟨Z989,(R u100 Z2258 100),Z3866,Z989⟩⟩,⟨⟨(R u65 Z128 65),Z1341,Z2813,(R u65 Z128 65)⟩,⟨Z520,(R (R Z1631 u28 28) u64 64),Z3319,Z520⟩,⟨(R (R Z798 u14 14) u15 15),(R u37 Z1972 37),Z3661,(R (R Z798 u14 14) u15 15)⟩,⟨(R u21 Z1078 21),(R u62 (R u42 Z2346 42) 62),(R (R Z4031 u60 60) u124 124),(R u21 Z1078 21)⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z1444 u90 90) u124 124),Z2859,(R u100 Z180 100)⟩,⟨(R u79 Z551 79),Z1765,Z3436,(R u79 Z551 79)⟩,⟨(R u78 Z818 78),Z2047,Z3722,(R u78 Z818 78)⟩,⟨(R u21 Z1140 21),(R u79 Z2412 79),(R u21 Z1140 21),(R u21 Z1140 21)⟩⟩,⟨⟨Z333,(R u62 Z1515 62),(R u57 Z2928 57),Z333⟩,⟨Z614,(R u100 Z1855 100),Z3521,Z614⟩,⟨Z936,(R (R (R u42 Z2138 42) u44 44) u58 58),Z3789,Z936⟩,⟨Z1196,(R (R Z2460 u44 44) u64 64),Z1196,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1228,(R (R (R Z2668 u36 36) u50 50) u60 60),(R u65 Z67 65)⟩,⟨(R u26 Z462 26),Z1586,(R (R Z3260 u123 123) u125 125),(R u26 Z462 26)⟩,⟨(R u78 Z721 78),(R u101 Z1932 101),Z3610,(R u78 Z721 78)⟩,⟨(R Z1014 u28 28),(R u37 Z2278 37),Z3875,(R Z1014 u28 28)⟩⟩,⟨⟨Z141,(R (R Z1365 u28 28) u59 59),Z2824,Z141⟩,⟨Z532,Z1645,Z3327,Z532⟩,⟨(R u79 (R u78 Z806 78) 79),(R u101 Z2000 101),Z3668,(R u79 (R u78 Z806 78) 79)⟩,⟨(R u21 Z1085 21),Z2382,(R (R Z4138 u60 60) u124 124),(R u21 Z1085 21)⟩⟩,⟨⟨Z184,(R u21 Z1461 21),(R Z2881 u64 64),Z184⟩,⟨(R u79 Z557 79),(R (R Z1787 u33 33) u36 36),Z3446,(R u79 Z557 79)⟩,⟨Z822,Z2051,Z3756,Z822⟩,⟨(R u85 Z1158 85),(R u79 Z2417 79),(R u85 Z1158 85),(R u85 Z1158 85)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z1548 u90 90) u126 126),(R u62 (R u57 Z3112 57) 62),(R u79 Z344 79)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R (R u100 Z1867 100) u116 116),Z3545,(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨Z945,Z2170,Z3820,Z945⟩,⟨Z1201,Z2483,Z1201,Z1201⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u57 (R u26 Z1245 26) 57),(R (R Z2776 u50 50) u53 53),(R u1 Z91 1)⟩,⟨(R u42 Z474 42),(R u79 Z1595 79),Z3299,(R u42 Z474 42)⟩,⟨(R u79 Z772 79),(R u101 Z1941 101),Z3616,(R u79 Z772 79)⟩,⟨(R Z1041 u116 116),(R (R Z2325 u105 105) u125 125),Z3880,(R Z1041 u116 116)⟩⟩,⟨⟨Z158,(R (R Z1390 u89 89) u123 123),Z2840,Z158⟩,⟨Z542,Z1656,Z3337,Z542⟩,⟨(R u79 Z810 79),Z2025,Z3708,(R u79 Z810 79)⟩,⟨(R u85 Z1109 85),Z2388,(R u85 Z1109 85),(R u85 Z1109 85)⟩⟩,⟨⟨(R u78 Z284 78),(R u85 Z1487 85),(R Z2908 u116 116),(R u78 Z284 78)⟩,⟨(R (R Z589 u28 28) u44 44),(R u100 Z1798 100),Z3488,(R (R Z589 u28 28) u44 44)⟩,⟨(R u26 Z897 26),(R u100 Z2055 100),Z3761,(R u26 Z897 26)⟩,⟨(R u85 Z1169 85),(R u79 Z2426 79),(R u85 Z1169 85),(R u85 Z1169 85)⟩⟩,⟨⟨Z382,Z1558,(R u62 Z3178 62),Z382⟩,⟨(R u79 (R u78 Z647 78) 79),(R u37 Z1873 37),Z3566,(R u79 (R u78 Z647 78) 79)⟩,⟨Z970,(R (R Z2194 u44 44) u59 59),Z3827,Z970⟩,⟨Z1213,Z2487,Z1213,Z1213⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
