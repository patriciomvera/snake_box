import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2742721 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490121) (lf 57349) (lf 57349)) (node (lf 29139809902597) (lf 136353804124246) (lf 29139809902597) (lf 29139809902597)) (lf 1630403) (lf 1071984270166769830)) (node (node (lf 84122371432583) (lf 3506559) (lf 84122371432583) (lf 84122371432583)) (lf 1925295) (lf 1695939) (lf 132507192058063)) (node (node (lf 17044108140563) (lf 109961766567966) (lf 17044108140563) (lf 17044108140563)) (lf 132503030833321) (lf 132505178595473) (lf 137454792966332)) (node (node (lf 33537051025429) (lf 12080414772) (lf 33537051025429) (lf 33537051025429)) (lf 12685058221) (lf 53332690001999) (lf 3277079))) (node (node (node (lf 1409359877) (lf 3539287) (lf 1409359877) (lf 1409359877)) (node (lf 56628540153895) (lf 15772467302) (lf 56628540153895) (lf 56628540153895)) (lf 56630687899719) (lf 66527500738633)) (node (node (lf 7379382255801213173892) (lf 9664552976) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11611185293) (lf 15906513101) (lf 62129856716849)) (node (node (lf 84023517546408279781031942) (lf 12885426211) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1387141674136010772) (lf 14832787653) (lf 1148555359906676926)) (node (node (lf 10551960982613777399830) (lf 15772074038) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 69823216705567) (lf 123710025162911) (lf 3309863))) (node (node (node (lf 2617368583) (lf 3359079) (lf 2617368583) (lf 2617368583)) (lf 6715398561535624495238) (lf 127007486173319) (lf 136904835670185)) (node (node (lf 96216999387271) (lf 123155503644696) (lf 96216999387271) (lf 96216999387271)) (lf 11879702695) (lf 7449862223) (lf 9445818464106941382832)) (node (node (lf 118209782145159) (lf 876579) (lf 118209782145159) (lf 118209782145159)) (lf 104465887019158) (lf 122060220711062) (lf 141303956250849)) (node (node (lf 88521357631633) (lf 13422362691) (lf 88521357631633) (lf 88521357631633)) (lf 140200551866527) (lf 9371950412022486253726) (lf 3244337))) (node (node (node (lf 1122313) (lf 3539313) (lf 1122313) (lf 1122313)) (lf 128104984289445) (lf 114912455614661) (lf 16175177933)) (node (node (lf 7674638256168252850316) (lf 117658213859356) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62125695672361) (lf 53331750395977) (lf 2097401)) (node (node (lf 10738671766) (lf 117659019165736) (lf 10738671766) (lf 10738671766)) (lf 35738221977645) (lf 15101305051) (lf 3514795)) (node (node (lf 123708011454609) (lf 17047249022) (lf 123708011454609) (lf 123708011454609)) (lf 1441187619047702576) (lf 1053968771877191842) (lf 3326271)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244363) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274414894044026257412) (lf 15033262176) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 55530505183301) (lf 66527500755045)) (node (node (lf 110511187370119) (lf 86871082516496) (lf 110511187370119) (lf 110511187370119)) (lf 1417261) (lf 1925339) (lf 132507191861423)) (node (node (lf 30238650343447) (lf 126454441230366) (lf 30238650343447) (lf 30238650343447)) (lf 106114751733905) (lf 132506252353741) (lf 210015244632158)) (node (node (lf 51131384569877) (lf 131953475846196) (lf 51131384569877) (lf 51131384569877)) (lf 1564735) (lf 53332689936415) (lf 3473689))) (node (node (node (lf 4630683653) (lf 3211615) (lf 4630683653) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 16107044971) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 56630687883271) (lf 66528037642281)) (node (node (lf 9887797121271134789636) (lf 85772107743256) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 15906218125) (lf 13758931085) (lf 13577312605488242360368)) (node (node (lf 87421443301511) (lf 1335363) (lf 87421443301511) (lf 87421443301511)) (lf 12148162724) (lf 14765670596) (lf 17249067201)) (node (node (lf 105014166282395) (lf 12885450816) (lf 105014166282395) (lf 105014166282395)) (lf 96114251522628260181950494) (lf 140202699612375) (lf 3424553))) (node (node (node (lf 4765048839) (lf 3539303) (lf 4765048839) (lf 4765048839)) (lf 1384489) (lf 8486430125394151096454) (lf 1117020816129196200)) (node (node (lf 113811198713999) (lf 15771828248) (lf 113811198713999) (lf 113811198713999)) (lf 11745419407) (lf 16040730831) (lf 2056371)) (node (node (lf 7896026205551489900678) (lf 16107044899) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1531963) (lf 6376087579) (lf 9482770504547611443392)) (node (node (lf 106113677910169) (lf 15033172035) (lf 106113677910169) (lf 106113677910169)) (lf 140200551768223) (lf 1585320401457348688) (lf 3522869))) (node (node (node (lf 40133852209159) (lf 3449251) (lf 40133852209159) (lf 40133852209159)) (lf 1044928033423917192) (lf 128107132035269) (lf 1957999)) (node (node (lf 1543675923) (lf 10469859356) (lf 1543675923) (lf 1543675923)) (lf 62126769446953) (lf 53331750395921) (lf 2056411)) (node (node (lf 1269787) (lf 11275165736) (lf 1269787) (lf 1269787)) (lf 11658617006051033448476) (lf 15101305037) (lf 3211529)) (node (node (lf 8265006124671624773776) (lf 126457259802696) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 141300197744801) (lf 1892455) (lf 3440961)))) (node (node (node (node (lf 1597573) (lf 3490125) (lf 1597573) (lf 1597573)) (node (lf 99517413499013) (lf 139653010145376) (lf 99517413499013) (lf 99517413499013)) (lf 11953940561512599404548) (lf 62129454243913)) (node (node (lf 110510650499205) (lf 100065222246416) (lf 110510650499205) (lf 110510650499205)) (lf 4094009381) (lf 6241787981) (lf 140203773255855)) (node (node (lf 47832447000599) (lf 136350046027806) (lf 47832447000599) (lf 47832447000599)) (lf 12282405043) (lf 132505178546321) (lf 1720444884026638398)) (node (node (lf 121508719763613) (lf 12214362166) (lf 121508719763613) (lf 121508719763613)) (lf 35738356211759) (lf 69825364418639) (lf 3522845))) (node (node (node (lf 11074117765) (lf 3440993) (lf 11074117765) (lf 11074117765)) (node (lf 96218610196615) (lf 17046683755) (lf 96218610196615) (lf 96218610196615)) (lf 118211393167559) (lf 132506789404873)) (node (node (lf 112710479093893) (lf 92369177608216) (lf 112710479093893) (lf 112710479093893)) (lf 3288719375) (lf 1695823) (lf 132507192107185)) (node (node (lf 118207768879239) (lf 14362001443) (lf 118207768879239) (lf 118207768879239)) (lf 34638307581975) (lf 188022797295686) (lf 141304358904033)) (node (node (lf 122606352326807) (lf 123158187999296) (lf 122606352326807) (lf 122606352326807)) (lf 106115691372719) (lf 122609976598687) (lf 3162411))) (node (node (node (lf 13355786375) (lf 3244399) (lf 13355786375) (lf 13355786375)) (lf 10920940892388331929636) (lf 44535120453641) (lf 1941739)) (node (node (lf 44533509398543) (lf 86871887822876) (lf 44533509398543) (lf 44533509398543)) (lf 16040452239) (lf 16040845519) (lf 137454121795762)) (node (node (lf 1261021641035644936) (lf 17046683683) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1414164371881811994) (lf 14832853147) (lf 3227907)) (node (node (lf 123708011454623) (lf 15435874371) (lf 123708011454623) (lf 123708011454623)) (lf 9371810785588751483038) (lf 193520556802128) (lf 3506487))) (node (node (node (lf 22541666164741) (lf 3187075) (lf 22541666164741) (lf 22541666164741)) (lf 483373) (lf 1044945627757707400) (lf 69826572574799)) (node (node (lf 945853788618670227) (lf 10603487262) (lf 945853788618670227) (lf 945853788618670227)) (lf 91882494582086001678942224) (lf 62128917192721) (lf 17249034461)) (node (node (lf 10404369013426366930962) (lf 139649252048936) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12685107381) (lf 1810637) (lf 3326221)) (node (node (lf 319523) (lf 136352864600136) (lf 319523) (lf 319523)) (lf 1153027620231151776) (lf 1612345848116068390) (lf 3547567)))) (node (node (node (node (lf 1335443) (lf 3359063) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 16107044964) (lf 1368103) (lf 1368103)) (lf 918844288368394372) (lf 57731273269289)) (node (node (lf 92919001391241) (lf 117657408552976) (lf 92919001391241) (lf 92919001391241)) (lf 12685025453) (lf 7315628109) (lf 9372026984762365821102)) (node (node (lf 47830836371463) (lf 12080021539) (lf 47830836371463) (lf 47830836371463)) (lf 12282388627) (lf 1794259) (lf 1153061709118554334)) (node (node (lf 990895282651873420) (lf 123157516910646) (lf 990895282651873420) (lf 990895282651873420)) (lf 69823350956079) (lf 140202833862875) (lf 3178789))) (node (node (node (lf 1105927) (lf 3539297) (lf 1105927) (lf 1105927)) (node (lf 127004935774343) (lf 139654620758136) (lf 127004935774343) (lf 127004935774343)) (lf 118210990497927) (lf 128108608430249)) (node (node (lf 1171471) (lf 10201096216) (lf 1171471) (lf 1171471)) (lf 7449468967) (lf 5436465167) (lf 9445818464107210014928)) (node (node (lf 118209782145171) (lf 819235) (lf 118209782145171) (lf 118209782145171)) (lf 170427993604118) (lf 1540282755446259734) (lf 17249018049)) (node (node (lf 8191210140627843104910) (lf 15772155968) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 140200686117039) (lf 8265145767599913156766) (lf 3309867))) (node (node (node (lf 11208417415) (lf 3441009) (lf 11208417415) (lf 11208417415)) (lf 92919941079177) (lf 12101424440460528091144) (lf 1941613)) (node (node (lf 10035389090457605734408) (lf 100066027552796) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 62125695688745) (lf 1712209) (lf 2039929)) (node (node (lf 153933305774088) (lf 105564391079976) (lf 153933305774088) (lf 153933305774088)) (lf 9224227824150620029082) (lf 53332555816989) (lf 3326211)) (node (node (lf 123708011454621) (lf 16107724912) (lf 123708011454621) (lf 123708011454621)) (lf 35738356260913) (lf 1153045214564941984) (lf 3277117))) (node (node (node (lf 40133852274697) (lf 3383707) (lf 40133852274697) (lf 40133852274697)) (lf 1433773) (lf 12175328519692063703106) (lf 110620845065368920025317422)) (node (node (lf 29139004497941) (lf 100066161770526) (lf 29139004497941) (lf 29139004497941)) (lf 106114751783057) (lf 132505178595529) (lf 15906611389)) (node (node (lf 837756402579759250) (lf 13087703092) (lf 837756402579759250) (lf 837756402579759250)) (lf 12953559221) (lf 1826911) (lf 3457297)) (node (node (lf 1859747) (lf 126458199326806) (lf 1859747) (lf 1859747)) (lf 1597507) (lf 131407143526599) (lf 3342663))))) (node (node (node (node (node (lf 155653) (lf 3539273) (lf 155653) (lf 155653)) (node (lf 55528894308389) (lf 139652339056726) (lf 55528894308389) (lf 55528894308389)) (lf 1728707) (lf 1071983720075411622)) (node (node (lf 92918464454791) (lf 3539327) (lf 92918464454791) (lf 92918464454791)) (lf 1532067) (lf 1794255) (lf 132507192058031)) (node (node (lf 30238247673875) (lf 117658348077086) (lf 30238247673875) (lf 30238247673875)) (lf 106114751766673) (lf 123709085556937) (lf 140753327849660)) (node (node (lf 51129237069845) (lf 126455917625396) (lf 51129237069845) (lf 51129237069845)) (lf 12685058205) (lf 69825498701911) (lf 3375385))) (node (node (node (lf 2483101701) (lf 3359067) (lf 2483101701) (lf 2483101701)) (node (lf 56627600613383) (lf 131956831289446) (lf 56627600613383) (lf 56627600613383)) (lf 47833655336967) (lf 66527500738601)) (node (node (lf 7379454317793297612932) (lf 131951059927056) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 15906218149) (lf 14027432077) (lf 62129454063665)) (node (node (lf 87421443301523) (lf 12886237248) (lf 87421443301523) (lf 87421443301523)) (lf 103915996995749) (lf 14765670596) (lf 17249067257)) (node (node (lf 10551960982613777399822) (lf 131953610063926) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 69823216672815) (lf 140202833862863) (lf 3326247))) (node (node (node (lf 4764852231) (lf 3424615) (lf 4764852231) (lf 4764852231)) (lf 8486322024707362447522) (lf 127008023044231) (lf 1117024664621465800)) (node (node (lf 113809185431687) (lf 10201366552) (lf 113809185431687) (lf 113809185431687)) (lf 12819243183) (lf 100949364644900102929432590) (lf 9445818463007429755056)) (node (node (lf 6715326495144419672198) (lf 1925155) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 100617260679318) (lf 999917328870719638) (lf 141303956250817)) (node (node (lf 106113677910173) (lf 13423370312) (lf 106113677910173) (lf 106113677910173)) (lf 105015642808479) (lf 1843297) (lf 3326257))) (node (node (node (lf 13745036271623) (lf 3252619) (lf 13745036271623) (lf 13745036271623)) (lf 128104447385737) (lf 128106595147973) (lf 16175177901)) (node (node (lf 7674638256168252850312) (lf 123155772080156) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416605713) (lf 62127843418185) (lf 2040040)) (node (node (lf 10268885128) (lf 123156577386536) (lf 10268885128) (lf 10268885128)) (lf 35738221977629) (lf 1810651) (lf 3547567)) (node (node (lf 7084274890716363292816) (lf 117661166649416) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 175926223028272) (lf 7315693637) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3260747) (lf 1106053) (lf 1106053)) (node (lf 99517413531813) (lf 15772418144) (lf 99517413531813) (lf 99517413531813)) (lf 42336097181701) (lf 57731273498697)) (node (node (lf 110512261111943) (lf 9663963152) (lf 110512261111943) (lf 110512261111943)) (lf 3288703013) (lf 1053962173398220994) (lf 140203773452495)) (node (node (lf 47830836387863) (lf 10604077086) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607913) (lf 132505178579089) (lf 210015244632126)) (node (node (lf 10478020865789331144716) (lf 136351522422836) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 35738356244535) (lf 69825498701855) (lf 3490073))) (node (node (node (lf 9463472261) (lf 3293535) (lf 9463472261) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 16108052592) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 98530627489893313900199942) (lf 62129453998121)) (node (node (lf 86321394720901) (lf 86871619387416) (lf 86321394720901) (lf 86321394720901)) (lf 1433647) (lf 15906611405) (lf 13577312604388730732592)) (node (node (lf 100615985504407) (lf 1597603) (lf 100615985504407) (lf 100615985504407)) (lf 103366241173668) (lf 1802436) (lf 141304358969585)) (node (node (lf 122606352326811) (lf 13087801408) (lf 122606352326811) (lf 122606352326811)) (lf 106115691405495) (lf 122610245099679) (lf 3457321))) (node (node (node (lf 9597689991) (lf 3309933) (lf 9597689991) (lf 9597689991)) (lf 26940786663433) (lf 8486466157489704943750) (lf 1117024664621220008)) (node (node (lf 96217938911367) (lf 131951596797976) (lf 96217938911367) (lf 96217938911367)) (lf 16040452263) (lf 14966972615) (lf 1859795)) (node (node (lf 7896026205551422750854) (lf 16107462768) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4228358203) (lf 1558297154291458074) (lf 3162371)) (node (node (lf 123705863954585) (lf 15033983072) (lf 123705863954585) (lf 123705863954585)) (lf 7084410014100092207262) (lf 193520556818524) (lf 3359031))) (node (node (node (lf 40134925950983) (lf 3473785) (lf 40134925950983) (lf 40134925950983)) (lf 1044931881915957384) (lf 128106595131529) (lf 69826572574823)) (node (node (lf 1812111379) (lf 131951865233436) (lf 1812111379) (lf 1812111379)) (lf 62125695639569) (lf 62128917192777) (lf 2056379)) (node (node (lf 32437673631771) (lf 15771959336) (lf 32437673631771) (lf 32437673631771)) (lf 106115557187765) (lf 1843421) (lf 3326217)) (node (node (lf 8265006124671490523280) (lf 13422649416) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 141300197728417) (lf 61029808136231) (lf 3473729)))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 1204359) (lf 1204359)) (node (lf 774711505958748292) (lf 15435874404) (lf 774711505958748292) (lf 774711505958748292)) (lf 13758963909) (lf 62129454243881)) (node (node (lf 92919001325701) (lf 105562780467216) (lf 92919001325701) (lf 92919001325701)) (lf 7315234853) (lf 7315529805) (lf 9372026984762366017742)) (node (node (lf 30238650327059) (lf 139648580960286) (lf 30238650327059) (lf 30238650327059)) (lf 12550840499) (lf 132506252353681) (lf 141304358887615)) (node (node (lf 846764701413228684) (lf 13087719478) (lf 846764701413228684) (lf 846764701413228684)) (lf 35738356211743) (lf 69825364418591) (lf 3359007))) (node (node (node (lf 13221601413) (lf 3473761) (lf 13221601413) (lf 13221601413)) (node (lf 127005338443943) (lf 17047576702) (lf 127005338443943) (lf 127005338443943)) (lf 127007486189767) (lf 132506789404841)) (node (node (lf 918828891648401540) (lf 98966247473176) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449485359) (lf 5436465223) (lf 132507057856721)) (node (node (lf 118209782161559) (lf 14362632278) (lf 118209782161559) (lf 118209782161559)) (lf 1396149973036613654) (lf 188022797295638) (lf 141304358904001)) (node (node (lf 122606218076311) (lf 12885721152) (lf 122606218076311) (lf 122606218076311)) (lf 106115691372703) (lf 140202699579551) (lf 3195179))) (node (node (node (lf 10134610055) (lf 3285391) (lf 10134610055) (lf 10134610055)) (lf 10920940888539839889416) (lf 57729259986953) (lf 1958123)) (node (node (lf 44533509398537) (lf 10940022812) (lf 44533509398537) (lf 44533509398537)) (lf 8781505959783715618958) (lf 14966972559) (lf 991333)) (node (node (lf 153933305790484) (lf 17046986878) (lf 153933305790484) (lf 153933305790484)) (lf 12819341499) (lf 14967070875) (lf 3252619)) (node (node (lf 88521223381137) (lf 15436636262) (lf 88521223381137) (lf 88521223381137)) (lf 9371810785588483047582) (lf 141302345474209) (lf 3522871))) (node (node (node (lf 40133852209157) (lf 3219847) (lf 40133852209157) (lf 40133852209157)) (lf 385059) (lf 1044949476249747592) (lf 69826572574767)) (node (node (lf 15944596496403) (lf 10940039198) (lf 15944596496403) (lf 15944596496403)) (lf 106114751783081) (lf 101553310987325458780586000) (lf 17249034429)) (node (node (lf 87421711769747) (lf 100067638165556) (lf 87421711769747) (lf 87421711769747)) (lf 12685107357) (lf 14832738461) (lf 3211535)) (node (node (lf 1351843) (lf 139651399532616) (lf 1351843) (lf 1351843)) (lf 9445602264933595480224) (lf 13208364209916567142438) (lf 3178821)))) (node (node (node (node (lf 1597587) (lf 3424599) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 16643981412) (lf 30239724216359) (lf 30239724216359)) (lf 1630279) (lf 66528037642341)) (node (node (lf 110511187435657) (lf 123154966773776) (lf 110511187435657) (lf 110511187435657)) (lf 11879686285) (lf 100344827939109294114897932) (lf 1974385)) (node (node (lf 47832447049751) (lf 12080930868) (lf 47832447049751) (lf 47832447049751)) (lf 12550824083) (lf 1728659) (lf 1153061709118554302)) (node (node (lf 990895282853224588) (lf 12214632502) (lf 990895282853224588) (lf 990895282853224588)) (lf 69823350956063) (lf 123710025195679) (lf 3309861))) (node (node (node (lf 1006706695) (lf 3375461) (lf 1006706695) (lf 1006706695)) (lf 127005875364007) (lf 127007083520135) (lf 136905372803273)) (node (node (lf 9961593105863934074886) (lf 13087473688) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4228243471) (lf 6375989319) (lf 9445818464107210014896)) (node (node (lf 100615985488007) (lf 1335396) (lf 100615985488007) (lf 100615985488007)) (lf 1396149973036613654) (lf 122060220809414) (lf 17248952545)) (node (node (lf 8191210140627843072142) (lf 131954281152576) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 140200686117023) (lf 9371954918371161194654) (lf 3326251))) (node (node (node (lf 13355901063) (lf 3457393) (lf 13355901063) (lf 13355901063)) (lf 128104447402149) (lf 12101532526851584983048) (lf 62129722662989)) (node (node (lf 6493974569610265067656) (lf 105563585773596) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416622097) (lf 53331750412361) (lf 25233924200)) (node (node (lf 88520954929289) (lf 11274838056) (lf 88520954929289) (lf 88520954929289)) (lf 1548349) (lf 53332555702301) (lf 3350935)) (node (node (lf 106113677861009) (lf 16643981379) (lf 106113677861009) (lf 106113677861009)) (lf 1441187619047702576) (lf 9445746397716005126304) (lf 3326269))) (node (node (node (lf 40134926016521) (lf 3408255) (lf 40134926016521) (lf 40134926016521)) (lf 1532077) (lf 1695949) (lf 110621361578709332567638062)) (node (node (lf 29138736029701) (lf 105563719991326) (lf 29138736029701) (lf 29138736029701)) (lf 132504104607919) (lf 114912858284177) (lf 140754267504860)) (node (node (lf 981886983952629915) (lf 109963242962996) (lf 981886983952629915) (lf 981886983952629915)) (lf 12953559213) (lf 53332690034775) (lf 3522833)) (node (node (lf 1351717) (lf 14362173526) (lf 1351717) (lf 1351717)) (lf 565315) (lf 1071984270166999238) (lf 3375433))))) (node (node (node (node (node (lf 286727) (lf 3162443) (lf 286727) (lf 286727)) (node (lf 55528088969221) (lf 15033204832) (lf 55528088969221) (lf 55528088969221)) (lf 1859779) (lf 1908841)) (node (node (lf 110510650499207) (lf 83572547584016) (lf 110510650499207) (lf 110510650499207)) (lf 1925307) (lf 1925327) (lf 140203907735759)) (node (node (lf 47830433718291) (lf 123155906297886) (lf 47830433718291) (lf 47830433718291)) (lf 132504104607917) (lf 132505178579145) (lf 2089087)) (node (node (lf 51131384569883) (lf 12080472116) (lf 51131384569883) (lf 51131384569883)) (lf 12684992669) (lf 53332690001951) (lf 3408153))) (node (node (node (lf 1409392645) (lf 3178845) (lf 1409392645) (lf 1409392645)) (node (lf 56628540203047) (lf 136354877866086) (lf 56628540203047) (lf 56628540203047)) (lf 56629748359175) (lf 57731139051561)) (node (node (lf 42333143965709) (lf 136349106503696) (lf 42333143965709) (lf 42333143965709)) (lf 12684992653) (lf 14832738501) (lf 13577312605488510992464)) (node (node (lf 100615582834835) (lf 548899) (lf 100615582834835) (lf 100615582834835)) (lf 103366241173668) (lf 1802450) (lf 17249067249)) (node (node (lf 10551960982613777367054) (lf 136351656640566) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 69823216672799) (lf 123710025097375) (lf 3375401))) (node (node (node (lf 2617434119) (lf 3457383) (lf 2617434119) (lf 2617434119)) (lf 8486285992611741450374) (lf 8486466157489772093634) (lf 1117024664621465768)) (node (node (lf 96217938927759) (lf 126454038577176) (lf 96217938927759) (lf 96217938927759)) (lf 16040468655) (lf 14027448519) (lf 2056419)) (node (node (lf 7895918115861830975622) (lf 1335403) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 104465886920854) (lf 6376104027) (lf 141303956119745)) (node (node (lf 123705863954589) (lf 14362001475) (lf 123705863954589) (lf 123705863954589)) (lf 140200551833775) (lf 53332690051153) (lf 3391797))) (node (node (node (lf 22541129293831) (lf 3375481) (lf 22541129293831) (lf 22541129293831)) (lf 792726454291169416) (lf 110514274869385) (lf 15906480301)) (node (node (lf 7674638256168252833928) (lf 10469802012) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446957) (lf 44535388905489) (lf 17181909224)) (node (node (lf 87971199107208) (lf 11275108392) (lf 87971199107208) (lf 87971199107208)) (lf 35738221912093) (lf 14832853149) (lf 3383707)) (node (node (lf 8264866511433774596240) (lf 123158724870216) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 175926223011888) (lf 59930162274341) (lf 3375425)))) (node (node (node (node (lf 1204357) (lf 3293515) (lf 1204357) (lf 1204357)) (node (lf 95119098552453) (lf 131956428636256) (lf 95119098552453) (lf 95119098552453)) (lf 55530236715013) (lf 57731273498665)) (node (node (lf 84122371432581) (lf 92368640737296) (lf 84122371432581) (lf 84122371432581)) (lf 4094042157) (lf 1679437) (lf 140203773452463)) (node (node (lf 30238247673863) (lf 15771877406) (lf 30238247673863) (lf 30238247673863)) (lf 132503030800529) (lf 132506252353737) (lf 210015244501054)) (node (node (lf 10478164980977407000588) (lf 139650057355316) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 35738356244511) (lf 69825364451415) (lf 3522841))) (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 16643981419) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 98531217785703672605851654) (lf 66527500509225)) (node (node (lf 95118293082253) (lf 10200834072) (lf 95118293082253) (lf 95118293082253)) (lf 3288719399) (lf 14832738445) (lf 132507192107241)) (node (node (lf 118208171548823) (lf 13422362659) (lf 118208171548823) (lf 118208171548823)) (lf 12617949348) (lf 1761367) (lf 141304358969569)) (node (node (lf 88521357582479) (lf 109964048269376) (lf 88521357582479) (lf 88521357582479)) (lf 106115691405471) (lf 140202699612319) (lf 3506473))) (node (node (node (lf 10134560903) (lf 3342701) (lf 10134560903) (lf 10134560903)) (lf 57727649128487) (lf 1646665) (lf 893035)) (node (node (lf 113811198828687) (lf 136349643374616) (lf 113811198828687) (lf 113811198828687)) (lf 12819226767) (lf 16040714439) (lf 1859763)) (node (node (lf 1253401) (lf 16643981347) (lf 1253401) (lf 1253401)) (lf 4094124059) (lf 14967087323) (lf 3187075)) (node (node (lf 106113677910161) (lf 819267) (lf 106113677910161) (lf 106113677910161)) (lf 9371810785588751548590) (lf 1585320401457348688) (lf 3424567))) (node (node (node (lf 13745036271621) (lf 3506553) (lf 13745036271621) (lf 13745036271621)) (lf 1044931881915941000) (lf 1044949476249747652) (lf 62129856897103)) (node (node (lf 1812127763) (lf 136349911810076) (lf 1812127763) (lf 1812127763)) (lf 62126769446929) (lf 53331750363153) (lf 17114816731)) (node (node (lf 50029859676187) (lf 131952670539816) (lf 50029859676187) (lf 50029859676187)) (lf 12953559227) (lf 15101305037) (lf 3178765)) (node (node (lf 1335331) (lf 15772221512) (lf 1335331) (lf 1335331)) (lf 869299194305052832) (lf 1612349146718330950) (lf 3506497)))) (node (node (node (node (lf 1335431) (lf 3178833) (lf 1335431) (lf 1335431)) (node (lf 810740302977712260) (lf 876644) (lf 810740302977712260) (lf 810740302977712260)) (lf 13490495621) (lf 66527500755017)) (node (node (lf 110511187370117) (lf 9664225296) (lf 110511187370117) (lf 110511187370117)) (lf 7315365933) (lf 6241755205) (lf 9372026984762366017710)) (node (node (lf 47830836371475) (lf 11274616867) (lf 47830836371475) (lf 47830836371475)) (lf 12148170899) (lf 8855446076609906966728) (lf 141304358756543)) (node (node (lf 990879889489084556) (lf 109963377180726) (lf 990879889489084556) (lf 990879889489084556)) (lf 69823350956087) (lf 105784551419033653416149022) (lf 3490079))) (node (node (node (lf 13221798021) (lf 3490145) (lf 13221798021) (lf 13221798021)) (node (lf 100616656707719) (lf 136355548954736) (lf 100616656707719) (lf 100616656707719)) (lf 113812943986823) (lf 136904835915977)) (node (node (lf 918828892453732493) (lf 100065759117336) (lf 918828892453732493) (lf 918828892453732493)) (lf 4228243495) (lf 6376005711) (lf 132507057856689)) (node (node (lf 100615985488019) (lf 15033172003) (lf 100615985488019) (lf 100615985488019)) (lf 170428463505446) (lf 188022327394326) (lf 17249018097)) (node (node (lf 8191075032088930599054) (lf 126456722931776) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 140200686117047) (lf 140202699514015) (lf 3244331))) (node (node (node (lf 11208351879) (lf 3342703) (lf 11208351879) (lf 11208351879)) (lf 10920940892388331929608) (lf 57729796874249) (lf 1925347)) (node (node (lf 10035389073414974177288) (lf 92369446043676) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 1450033) (lf 16040714383) (lf 991285)) (node (node (lf 1261021641035644936) (lf 98967321215016) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12685107379) (lf 9224371956933029675162) (lf 3260675)) (node (node (lf 123705863938201) (lf 1925187) (lf 123705863938201) (lf 123705863938201)) (lf 9371806279240076607646) (lf 1153045214564942032) (lf 3391803))) (node (node (node (lf 40134925950981) (lf 3416479) (lf 40134925950981) (lf 40134925950981)) (lf 483363) (lf 1044949476249731208) (lf 69826438291535)) (node (node (lf 29138736029715) (lf 92369580261406) (lf 29138736029715) (lf 29138736029715)) (lf 97318524493969) (lf 101553901283135817486237712) (lf 17248919741)) (node (node (lf 102815008792731) (lf 105565196386356) (lf 102815008792731) (lf 102815008792731)) (lf 106115557138605) (lf 1810589) (lf 3293455)) (node (node (lf 1368227) (lf 123159664394326) (lf 1368227) (lf 1368227)) (lf 1153027620231053472) (lf 128108608643271) (lf 3227975)))) (node (node (node (node (lf 873787397950718084) (lf 3473751) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003282983) (lf 17046683748) (lf 56628003282983) (lf 56628003282983)) (lf 47834058006599) (lf 62129454227529)) (node (node (lf 110512261177481) (lf 9664495632) (lf 110512261177481) (lf 110512261177481)) (lf 15906250925) (lf 14027432133) (lf 62129856946257)) (node (node (lf 47832446984199) (lf 12214255651) (lf 47832446984199) (lf 47832446984199)) (lf 1482805) (lf 14698602707) (lf 1153061709118423230)) (node (node (lf 1302559) (lf 126456051843126) (lf 1302559) (lf 1302559)) (lf 34638576148511) (lf 123710025162959) (lf 3211559))) (node (node (node (lf 2617319431) (lf 3391845) (lf 2617319431) (lf 2617319431)) (lf 127005338427527) (lf 127008023109831) (lf 136905372803241)) (node (node (lf 9961593105864873598982) (lf 109961363914776) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 7449600047) (lf 7449731143) (lf 8892402629997261095088)) (node (node (lf 118208171532423) (lf 15435874339) (lf 118208171532423) (lf 118208171532423)) (lf 105015642742935) (lf 122060220809366) (lf 17248952513)) (node (node (lf 8191210140077751713934) (lf 136352327729216) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 105015911309471) (lf 9371954918371161129118) (lf 3178801))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (lf 128104447402121) (lf 12101532530700077023240) (lf 62129722662957)) (node (node (lf 7674566190327676371080) (lf 13087506460) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62126769446959) (lf 62127843434569) (lf 17181909224)) (node (node (lf 87971199107208) (lf 13087604776) (lf 87971199107208) (lf 87971199107208)) (lf 35738222026805) (lf 1567303803656044572) (lf 3449251)) (node (node (lf 123705863905425) (lf 16644595832) (lf 123705863905425) (lf 123705863905425)) (lf 1441187619047702576) (lf 1153045214564843680) (lf 3211583))) (node (node (node (lf 40134926082057) (lf 3441023) (lf 40134926082057) (lf 40134926082057)) (lf 1433763) (lf 1679555) (lf 110621361574202983892762670)) (node (node (lf 10182836931262867980292) (lf 10603749406) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 132503030849681) (lf 132506252353743) (lf 140754267504828)) (node (node (lf 981886983818403986) (lf 117659824472116) (lf 981886983818403986) (lf 981886983818403986)) (lf 12953559197) (lf 69825498701915) (lf 3277077)) (node (node (lf 29140078370853) (lf 15772336214) (lf 29140078370853) (lf 29140078370853)) (lf 581699) (lf 1071984270166999206) (lf 3424585))))) (node (node (node (node (node (lf 286739) (lf 3195211) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 126458870415456) (lf 55528894341157) (lf 55528894341157)) (lf 1613893) (lf 62129454243941)) (node (node (lf 92919001325703) (lf 85771570872336) (lf 92919001325703) (lf 92919001325703)) (lf 1053944579064430754) (lf 1794243) (lf 140203907735727)) (node (node (lf 17044108140551) (lf 10604019742) (lf 17044108140551) (lf 17044108140551)) (lf 132503030833297) (lf 114912724066449) (lf 69826438225983)) (node (node (lf 33537050976269) (lf 15772057652) (lf 33537050976269) (lf 33537050976269)) (lf 7084401006900703232156) (lf 69825498701903) (lf 3424537))) (node (node (node (lf 2483200005) (lf 3277149) (lf 2483200005) (lf 2483200005)) (node (lf 56628540137479) (lf 139653412798566) (lf 56628540137479) (lf 56628540137479)) (lf 56630687948871) (lf 66528037642313)) (node (node (lf 9887797121270329483268) (lf 139647641436176) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15906349229) (lf 15906480325) (lf 13577312605488510992432)) (node (node (lf 118207768879251) (lf 1597475) (lf 118207768879251) (lf 118207768879251)) (lf 12617949362) (lf 1720516) (lf 17249067233)) (node (node (lf 88521357615255) (lf 139650191573046) (lf 88521357615255) (lf 88521357615255)) (lf 96111964126363120197550110) (lf 140202833862815) (lf 3408169))) (node (node (node (lf 4764917767) (lf 3506535) (lf 4764917767) (lf 4764917767)) (lf 8486322024707295297670) (lf 7896134315035445444742) (lf 1080992019110232232)) (node (node (lf 113810124972175) (lf 10201423896) (lf 113810124972175) (lf 113810124972175)) (lf 12819226791) (lf 14966989007) (lf 2056403)) (node (node (lf 7896026205551489900690) (lf 1925283) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 855784546461073558) (lf 6241869851) (lf 141303419248833)) (node (node (lf 88521357598865) (lf 14362894422) (lf 88521357598865) (lf 88521357598865)) (lf 140200551833759) (lf 1585320401457348688) (lf 3506485))) (node (node (node (lf 22541666164743) (lf 3424633) (lf 22541666164743) (lf 22541666164743)) (lf 1044931881915957412) (lf 128106595147913) (lf 1080994218401956012)) (node (node (lf 1204243) (lf 126454307012636) (lf 1204243) (lf 1204243)) (lf 35737416572945) (lf 62128917192781) (lf 2089211)) (node (node (lf 10738671752) (lf 126455112319016) (lf 10738671752) (lf 10738671752)) (lf 11658630518499585720364) (lf 14832853149) (lf 3178761)) (node (node (lf 8265006124671624773784) (lf 13422592072) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 141300197744817) (lf 13134568226422339960868) (lf 3408193)))) (node (node (node (node (lf 1335429) (lf 3342667) (lf 1335429) (lf 1335429)) (node (lf 99517145063557) (lf 136354475212896) (lf 99517145063557) (lf 99517145063557)) (lf 11953832472922519257092) (lf 66528037642343)) (node (node (lf 92918464454789) (lf 98965710602256) (lf 92918464454789) (lf 92918464454789)) (lf 7315267629) (lf 5436448837) (lf 131407143362735)) (node (node (lf 47830433718279) (lf 131951999451166) (lf 47830433718279) (lf 47830433718279)) (lf 132504104607889) (lf 123709085524113) (lf 1720444884026638398)) (node (node (lf 10478164998020038606868) (lf 105565330604086) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 69823350956091) (lf 52232909938719) (lf 3277083))) (node (node (node (lf 13221568645) (lf 3375457) (lf 13221568645) (lf 13221568645)) (node (lf 100617059377319) (lf 16644923512) (lf 100617059377319) (lf 100617059377319)) (lf 98531217821735768159698950) (lf 136905372803303)) (node (node (lf 112710479126669) (lf 10939990040) (lf 112710479126669) (lf 112710479126669)) (lf 4228259887) (lf 15906480269) (lf 132507192107217)) (node (node (lf 100615582834823) (lf 13423108168) (lf 100615582834823) (lf 100615582834823)) (lf 1499191) (lf 52232641372183) (lf 141304358969537)) (node (node (lf 105014166282391) (lf 117660629778496) (lf 105014166282391) (lf 105014166282391)) (lf 140200686117051) (lf 140202699579599) (lf 3522857))) (node (node (node (lf 11208302727) (lf 3211631) (lf 11208302727) (lf 11208302727)) (lf 57727112241161) (lf 57729796874311) (lf 909419)) (node (node (lf 927837190414786694) (lf 139648178307096) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040583343) (lf 13893165199) (lf 1728691)) (node (node (lf 13745439023113) (lf 16644333688) (lf 13745439023113) (lf 13745439023113)) (lf 4228341787) (lf 16846135515) (lf 3195139)) (node (node (lf 123705863954577) (lf 1597540) (lf 123705863954577) (lf 123705863954577)) (lf 9371810785588751548574) (lf 193520556818512) (lf 3473719))) (node (node (node (lf 40133315338245) (lf 3539321) (lf 40133315338245) (lf 40133315338245)) (lf 385069) (lf 936859236700815496) (lf 62129856897071)) (node (node (lf 14161207443) (lf 139648446742556) (lf 14161207443) (lf 14161207443)) (lf 91880723694654925561987088) (lf 62127843385361) (lf 17114816699)) (node (node (lf 50029725442067) (lf 136350717116456) (lf 50029725442067) (lf 50029725442067)) (lf 103916399665309) (lf 15101304989) (lf 3293453)) (node (node (lf 303139) (lf 131954818023496) (lf 303139) (lf 303139)) (lf 1153027620231151792) (lf 1612349146718330918) (lf 3522881)))) (node (node (node (node (lf 1597575) (lf 3211601) (lf 1597575) (lf 1597575)) (node (lf 810742502000967812) (lf 1925220) (lf 810742502000967812) (lf 810742502000967812)) (lf 13758931077) (lf 66527500754985)) (node (node (lf 110512261111941) (lf 109960827043856) (lf 110512261111941) (lf 110512261111941)) (lf 11879686309) (lf 7315497029) (lf 8855513644349823500462)) (node (node (lf 47832446984211) (lf 11275624488) (lf 47832446984211) (lf 47832446984211)) (lf 12550856883) (lf 1761491) (lf 140203773386943)) (node (node (lf 990895282853224602) (lf 117659958689846) (lf 990895282853224602) (lf 990895282853224602)) (lf 35738356146207) (lf 105785658223678075989245982) (lf 3522847))) (node (node (node (lf 882795696314450053) (lf 3514795) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 127005875314855) (lf 139654083887216) (lf 127005875314855) (lf 127005875314855)) (lf 127008023060679) (lf 136904835915945)) (node (node (lf 918828892453707908) (lf 105563317338136) (lf 918828892453707908) (lf 918828892453707908)) (lf 3154436111) (lf 7449747535) (lf 141303419347121)) (node (node (lf 118208171532435) (lf 15033720928) (lf 118208171532435) (lf 118208171532435)) (lf 170428463505430) (lf 1540282755446259734) (lf 17249018081)) (node (node (lf 8191210140627843104918) (lf 12885778496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691307167) (lf 9371954918371161194702) (lf 3260715))) (node (node (node (lf 13355835527) (lf 3375473) (lf 13355835527) (lf 13355835527)) (lf 10920940892388331913224) (lf 12101532530700077023300) (lf 2056427)) (node (node (lf 10035389090457605750796) (lf 98966515908636) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 35737416622121) (lf 8781650092566125265038) (lf 827445)) (node (node (lf 153933305790472) (lf 100066832859176) (lf 153933305790472) (lf 153933305790472)) (lf 12685107355) (lf 1810525) (lf 3293443)) (node (node (lf 106113677893777) (lf 16107044931) (lf 106113677893777) (lf 106113677893777)) (lf 1581121) (lf 1013431976714698912) (lf 3178813))) (node (node (node (lf 22541666230281) (lf 3359103) (lf 22541666230281) (lf 22541666230281)) (lf 10994736881380318609442) (lf 647245) (lf 69826438291503)) (node (node (lf 15944596496389) (lf 98966650126366) (lf 15944596496389) (lf 15944596496389)) (lf 132503030849705) (lf 123709085573321) (lf 17248788669)) (node (node (lf 120407194837147) (lf 12080144436) (lf 120407194837147) (lf 120407194837147)) (lf 106115557138589) (lf 14832738461) (lf 3326223)) (node (node (lf 1466531) (lf 14362116182) (lf 1466531) (lf 1466531)) (lf 1153027620096835744) (lf 128108608413863) (lf 3293511)))) (node (node (node (node (lf 1089541) (lf 3490135) (lf 1089541) (lf 1089541)) (node (lf 30239321546759) (lf 15435915366) (lf 30239321546759) (lf 30239321546759)) (lf 56630151028807) (lf 62129454227497)) (node (node (lf 110512261243017) (lf 126453501706256) (lf 110512261243017) (lf 110512261243017)) (lf 12684992677) (lf 14832771277) (lf 62129856913489)) (node (node (lf 84023517438318590189256710) (lf 12215148598) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 33538661720085) (lf 14430134419) (lf 1153061708313116862)) (node (node (lf 52231030431767) (lf 12214689846) (lf 52231030431767) (lf 52231030431767)) (lf 69823216705591) (lf 140202833862871) (lf 3227943))) (node (node (node (lf 4764803079) (lf 3506533) (lf 4764803079) (lf 4764803079)) (lf 127005875298439) (lf 118211393151111) (lf 132506789159081)) (node (node (lf 87420906365063) (lf 117657945423896) (lf 87420906365063) (lf 87420906365063)) (lf 7449468943) (lf 5302181903) (lf 9445818464107209818288)) (node (node (lf 118209782210711) (lf 15436374118) (lf 118209782210711) (lf 118209782210711)) (lf 104465887019174) (lf 118211594469526) (lf 17248821441)) (node (node (lf 88521357631641) (lf 139650862661696) (lf 88521357631641) (lf 88521357631641)) (lf 140200551866551) (lf 9371954918370892693662) (lf 3211569))) (node (node (node (lf 7305658333200028598407) (lf 3506545) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318121808009) (lf 12101532530700077006856) (lf 13429720636300764741676)) (node (node (lf 7674638247921714299016) (lf 109961632350236) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416605737) (lf 62128917192783) (lf 17181909224)) (node (node (lf 87971199107208) (lf 109962437656616) (lf 87971199107208) (lf 87971199107208)) (lf 35738222026781) (lf 15101305051) (lf 3482023)) (node (node (lf 123708011454617) (lf 17046683715) (lf 123708011454617) (lf 123708011454617)) (lf 175926223028284) (lf 1153045214430625952) (lf 3277119))) (node (node (node (lf 79791760605864921497911300) (lf 3473791) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1532079) (lf 1794253) (lf 140203907735783)) (node (node (lf 1237015) (lf 13087522846) (lf 1237015) (lf 1237015)) (lf 106114751766697) (lf 123709085573265) (lf 140754267373756)) (node (node (lf 1286173) (lf 123157382692916) (lf 1286173) (lf 1286173)) (lf 103915996946589) (lf 53332690034719) (lf 3211543)) (node (node (lf 55528357437477) (lf 131955757547606) (lf 55528357437477) (lf 55528357437477)) (lf 1614019) (lf 1044962122311188646) (lf 3457353))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14c251dc39307bd 0x16042984a3d8842 0x14642dc4a3f884e 0x20c2520c5250a2e) (w 0x29163c38a4390d2 0xcb2523c3110681 0xe943864a49841e 0xebc1dc82869497)) (q (w 0x20f643a883c875f 0x1e0c3b288190a6d 0x293e2c28a4d82ae 0x14da528c4a90165) (w 0x16bc29d4a538b0a 0x295e43c881894ab 0x21142f84a598ff6 0x14dc3afc81d0ebe))) (q (q (w 0x297643c87ca94b7 0x298619b8a5f8f06 0x162c5254a6382a6 0x19c038800894cb) (w 0x29a636685fc94cf 0x199a535c66b0e15 0x1b3c253832b0416 0x2dc06180de94db)) (q (w 0x1b1c38c4a6f8916 0x29ce28c852494e3 0x29d62998a570f05 0x21f43864a7782ae) (w 0x14923aec81b0eba 0x29ee37d8a798d8e 0x1bea53ec11b066d 0x4b429e4a7f8dce)))) (q (q (q (w 0x2a0e43c88769503 0x2a1609181290039 0x149a543c75d0a65 0x2a2e3638a89882a) (w 0x29fa529c10b14a5 0x262c4c68a8d8e46 0x1ce439b89b0951f 0x2a4e0e581649523)) (q (w 0x2a561d683b7050d 0x2a5e37387290dfd 0x26fa54cc8750fcd 0x201a54dc7230e72) (w 0x11e43b98a9d90e6 0x77c0e48904953f 0x2a8e37386fe9543 0x233c552c379152d))) (q (q (w 0x21e44174aa7916e 0x173c555c8771553 0x2abe31a86e2955b 0x2ac64da89ad137a) (w 0x1c9c37383810dfd 0x2ad639186dc9567 0x16cc29e4ab78c6a 0x10e402f4ab98a2e)) (q (w 0x28e439489bc9577 0x217440e4abd9536 0x19043724abf908a 0x2b0e1e383409583) (w 0x14c4562caa91031 0x2b2611b85fe958f 0x1fb441ac8371069 0xf84566c5cf1597))))) (q (q (q (q (w 0x2a6654c87c4959f 0x2b4644088350b99 0x148a569c7611101 0x1b9c37e4ad58826) (w 0x2b6621c854095af 0xe543864adb8b66 0x2b7e43c87e495bb 0x2812570c7271545)) (q (w 0x29743f24ae38c12 0x2b9e1f1833515cb 0xa1a574c63b0dc9 0x104c2954aeb85fe) (w 0x2bbe18583f695db 0x177a0dac1bf0369 0x19643804af18a1a 0x21e442b4af38aae))) (q (q (w 0x1b8a57bc84115eb 0x20bc2e74af98c82 0x1ee4416880c95f7 0xd0a57ec27708f2) (w 0xc541934aff846a 0x2c0e25f85309603 0x72582c30b07dd 0x82c1964b078872)) (q (w 0x2c2e1bc86fe9613 0x1eee13b875b0f75 0xfba586c5170a49 0x2c3e1bc820b075e) (w 0xa1a588c3830dfd 0xe241f14b138dd6 0x2a062d98a80962b 0x2c5e2e68aab1495)))) (q (q (q (w 0xf8a58cc5750a49 0x2c762e78b1b9596 0x1f1258fc297050d 0x277400e4b2190ea) (w 0x198438149dd929e 0x10e429f4b238aee 0x104c2b9852a964b 0x232c30d88c2964f)) (q (w 0x2cae1c183269653 0x2caa596c22f0689 0xefc1434b2b8622 0x2b7e56f8876877f) (w 0x2a641f24b2f87c6 0x2c1e2008b069533 0x2cc60ea81bf1209 0x2cce0f981f504d1))) (q (q (w 0x219a59ac6590e05 0x2cde3f4886790d2 0xd0a59cc8791081 0x18fc4a54b3b8d9e) (w 0x1ee413b4b3d9666 0x2cfe2b58ae08f73 0x9aa43bcaf510ed 0x14ca57ac6390472)) (q (w 0x20bc5a0c7651032 0x725a2c5cf1687 0x49c47fc8f311fe 0x240a5a3c12d0262) (w 0x2d1c49989c7150a 0x7dc1a1891e950b 0x49400e4b4783ea 0x160c5a24b49825e)))))) (q (q (q (q (q (w 0x18fc185826a9697 0x27845a489a6969b 0x10f421989e29693 0x2d4657283de969f) (w 0x2d4e3b287cb0671 0x25ec5aac6d713cd 0xba454c832096af 0x1b5c4fb4a998406)) (q (w 0x57a5adc97d16b3 0xb541f24b5d8136 0x2d8628b853c96bf 0x1b42199cae50665) (w 0x15e456e4b638de2 0x2b9e1ca8ae696cb 0xf7a5b3c3950669 0x2d4419a4b698fca))) (q (q (w 0x21d43d34b6b872a 0x21a43f447c58f8a 0x1bc42924b6d8f52 0x230a5b7c6d10de3) (w 0x2dce4598b718dae 0x153e28b854f0a49 0x1f443b0881f0a61 0x1d861ca8583066a)) (q (w 0x21f440dc8691035 0xf8a5bbc53116eb 0x20642984b798736 0x1ff25bdc7651033) (w 0x2dfe4188b7d90d2 0x2e0e2e78b8188ba 0x1f325c2c6e70e31 0x2e1e43e87cd90d2)))) (q (q (q (w 0x1d425c4c70d066a 0x243da8b8b90c6 0x20662c18818971b 0x1ea25c7c381050d) (w 0x2e4e42c8b9190d2 0x2e3a5cac5570a51 0x2e5e1938b8f86e2 0x11e40048b8b1011)) (q (w 0x2aa655487ca9717 0x14c25ccc3110651 0x159c2aa4b9b8b06 0xe541f14b9d82ee) (w 0xc6c37586d0973f 0xdcc1c282868637 0x2e86555870c870b 0xe6c5d1c58b0b9e))) (q (q (w 0x1d663ad8758974b 0xc9c1de829f050d 0x1d6e1888a470652 0x207a5d3c3170da1) (w 0x2eae3e88ba9906e 0x9425d6c3890e19 0x1b425d7c61f0406 0x13ac2e74bb18dd2)) (q (w 0x172c56583de9767 0x2b1e56385ca976b 0x172a5dbc4eb0ba1 0xba41f14bb9958a) (w 0x1bbe37782869777 0x293a5decbab0671 0x20dc4004a4f8216 0x11745dfc7ad1003))))) (q (q (q (q (w 0xba431584eb04aa 0x1e363b1878c9783 0x173a5e1c0ff02ad 0x1d440044bc589e2) (w 0xb041f74bc78ea6 0x189422d4bc9858e 0x27bc1ca8bba9797 0x2eee4af89ad132a)) (q (w 0x2f2a5e6c07702ad 0x1eec42a4bcb80fa 0x235403e88de979f 0x2f4e188832497a3) (w 0x261a3d4ca430f51 0x1d8c3d74a438622 0x1f4e3b187d28f5f 0x11725eac233050d))) (q (q (w 0x1f45ebc4eb0c56 0x1f263b187c897b3 0x17425c6cb8d04ed 0x13ac22b4bdb96fe) (w 0x1ed63da827697bb 0x28625efc07d08b5 0x202423c4be18c4a 0x2f8e1b582869013)) (q (w 0xdbe1bf836f050d 0xdfe275807d12d9 0x20cc42dc85d10b5 0x2f9e2e886ab17cb) (w 0x28da5f4c7231439 0x15525f5c7230e6a 0x1bb42d68bed82ee 0x2fc61748bae97df)))) (q (q (q (w 0x1fbc355876310c1 0x2fce14f83268ec7 0x1e243ffc85d0ffd 0x2d9a5fbc15917eb) (w 0x225a3e5c7650f96 0xf8a5fcc4eb09e2 0x1e44464bfb8fd2 0x2fdc5eb4bfd80fa)) (q (w 0x1d445334bd780fa 0x42419d4bff8ea6 0x300e52f81569803 0x1d2e3a6874b0011) (w 0xfb23a6c3a51801 0x21743d54c058766 0x1c22603c7890f57 0x14d240fc81f15a6))) (q (q (w 0x195c3774c09977a 0x302e03b88988ddf 0x24606c10d02ad 0x1d463a9875114ce) (w 0x1e1a3a9c2031365 0x299e3f4878790d2 0x30461f18c0f82a6 0x2e6a609c3930675)) (q (w 0x1c6a5dcc5831772 0x42c47c4c158dce 0x19e41c78bce982f 0x2f3e384870d057a) (w 0x3ec60cc07302b1 0x20bc3b288189837 0x1a842e747658b9e 0x307636b899a9033))))))) (q (q (q (q (q (q (w 0x1b5c4d94c1f92e6 0x1e62611c9751843 0x17dc371479990e2 0x12942b1848a984b) (w 0x111c28b85270a4a 0xc445cb4c278802 0x55a614c1f50482 0x30b61f28c2b94ce)) (q (w 0x1c82617c07d02ad 0x3ec0ac4c31878e 0x30d60b981969867 0x2b1629b8ac50b9d) (w 0x23d25facbf502ad 0x1c3261bc90100fa 0x160c4b84c398b16 0xc643684c3b92c2))) (q (q (w 0x2b2c2e84c3d8a36 0x1fea620c3e3187f 0x21e43d24c4390f2 0x311e39a86c0988b) (w 0x2c62624c11b11f5 0xe4c4894c4b8a36 0x5de0bb8196989b 0x20a2627cb6113f9)) (q (w 0x165c414c479153a 0x314604f8166953b 0x2f8a629c2e707c9 0xccc1f14be386ea) (w 0x3156203852a8667 0x95262bc6590d4d 0x303c1f24c599726 0x316e28b8526981f)))) (q (q (q (w 0x31762c9839b0e19 0x30060848c031801 0x18ac12a8c0702b1 0x1f412a4c5f80fa) (w 0x540a24c618c56 0x164c29b4c638032 0xa5c1924c658842 0x319e14e86fd0d92)) (q (w 0x1c22634c0c501c5 0x5b457e4c6b8cd6 0x21dc3544c6d82d6 0x21a443e870898df) (w 0x21a443e4c719086 0x1e2c569870c98e7 0x9e413d83d095a7 0x34005814498eb))) (q (q (w 0xc54188814698ef 0x854109829f064e 0x66a10acc7718c6 0x1a341434c79815a) (w 0x31f62ce853a98f7 0x1ec263fc311064d 0x1e6613b82090f32 0x320609c851f0a7d)) (q (w 0x2772641c5170a7d 0x169c38e4c858272 0x16c02e8342990f 0x322e26686989913) (w 0x32363538af70bd9 0x1a9c647c86910b1 0xb1c1224c919086 0x324e3678b3b0682))))) (q (q (q (q (w 0x17ba64ac8570d51 0xb41944c919922 0x164c5254c9782ce 0x21a443e87109497) (w 0x32662f787119086 0x2a52639cc731085 0x326e1f883f7060a 0x1772422c85d1089)) (q (w 0x311442045dd89fa 0x327604a8166988b 0xd0a64fc41b0c05 0xd0a650c53f0bee) (w 0x149a651c21901fe 0x18bc3724ca5805e 0x1ff664787fc8dcb 0x13bc647c45f0d56))) (q (q (w 0xc0c54a4ca780f6 0xb4a654c3f107ee 0x1b241934cab818a 0x32be11d833e995b) (w 0x14cc658ca5710c9 0x32d61d582869967 0x1c0a1acc17506b1 0xb41964cb78ad6)) (q (w 0x27fc21089ee9973 0x2c7e1618b1e9977 0x2c7a65ec0510bfd 0xfdc193832d0626) (w 0x180c362871a963f 0x33063668324997f 0x117a661c40708bd 0x1b341944cc589de)))) (q (q (q (w 0x332625085de998f 0x22665c4af016d 0x88451247598eb2 0x18a43118a18999b) (w 0x334611f8342999f 0xefa669c35307a1 0xb2c19f43bf878a 0x1b9c1e2871b19ab)) (q (w 0x291c163834299af 0x2b7c3874cd98622 0x337633583e119b7 0x337e3758cd9050d) (w 0x19ac35487fd08b9 0x336466947fd89de 0x2fcc1944cd3948e 0x34005814a97e7))) (q (q (w 0x338e1748cdc99c3 0x33962c9839b19b9 0x1a9a673c3890689 0x19a43904ce98cd6) (w 0x228a676c38919d7 0x59a677c2e905ce 0x1fc43f745d38ba6 0x33c644183e10fdf)) (q (w 0x66a679c3bf148d 0x10842f84cf58062 0x31745ba853299ef 0x1d6c6694cf98b26) (w 0x33ee188832719b2 0x2e3a67ec0c709ad 0x1c6a66bc31119ae 0x84c1944cff8dde)))))) (q (q (q (q (q (w 0x2864175889c9a03 0x52400981469a07 0x74454a83f4828f 0x2104621845a8293) (w 0x310e02c833e9083 0x108433587110be5 0x210e43488429a0b 0x21a60f981f70651)) (q (w 0xa1a683c56b0a49 0x26ea684c37b06da 0x1e5a685c89305d6 0x4ac0b047978fe2) (w 0x1c7434386ee9a1b 0x18a44f74d0f8e3e 0x4ac5614d118c5a 0xc141fb4ac38622))) (q (q (w 0xf0438e4d1386ea 0x1bf268ac6ef050e 0xc9c58f86c90ca2 0x52a58fc37907e2) (w 0x84a68bc311062a 0x2942150c0310542 0x7cc1504a518066 0x90e0fa82428543)) (q (w 0x112a349c6530d25 0x194c34b444b8802 0x1a5632986948d2f 0x1122222c4010889) (w 0x10142f044498802 0x111e20084468bc3 0x90220cc3ff0831 0x7d4123424183ea)))) (q (q (q (w 0x9160fa8244848f 0x199a34cc6530d31 0x7cc10946678ca2 0x85e0f982168427) (w 0x197a645c6531915 0x7c4114465f8c9a 0x8b60f8822c8453 0x1042115c1f10455)) (q (w 0xff4215441187f6 0x10be1fe842e8857 0x19ea216c3fd0859 0xfec207467b8c9e) (w 0x19f6327867c881f 0x82233cc64f0cf1 0x4f456d420983de 0x2bd60458af495b7))) (q (q (w 0x33da5a4c9531691 0x42c6324cf78c16 0x304e08d8c1298cb 0x32a2633c38118cd) (w 0x19445364ca9839a 0x2c0e2c88b0294db 0x3412653c2eb194d 0x7cc5874d058c22)) (q (w 0x1d6e66c875a961f 0x29ba3fec6110ff9 0x1d5c0044a6f802e 0x1d3e3a780088eaf) (w 0x9da004c7550011 0x1ecc13b47558f62 0x9de3db82768f63 0x11e21a8c7d506a1))))) (q (q (q (q (w 0x201c23c47b3900a 0x1f5640584788f6f 0x11e2402c80d08f1 0x204424d4479901e) (w 0x130e40984c28937 0x1e4a2a5c8230a95 0x21e4261479390f2 0x152e43c854a8987)) (q (w 0x1de21a8c87506a1 0x20dc3c5477990ba 0x1e5641b87948f17 0x1e4224dc8370935) (w 0x1fc43bd47918fe2 0x1d5643887548ef7 0x1d3a3d9c8710f65 0x21cc3d8474f90e6))) (q (q (w 0x1ede43987b68f63 0x1fd23cfc8630f3d 0x214c00447f190c6 0x9de42982768013) (w 0x1dba3eac8530fa9 0x20b43ba476f905a 0x1fd641687f68eeb 0x1d5a3fbc82d1055)) (q (w 0x20b44024757905a 0x1f863f187e0900b 0x1e8a3bbc7e30eed 0x1f8c3b547a38fc6) (w 0x1f6e3f187da8ed7 0x1f0a3b8c7e30ee1 0x120400e47c38fc6 0x100e201801c8903)))) (q (q (q (w 0x721ffc3ff0039 0xfe400e47e3924e 0x1006200801c87f3 0x72202c4050039) (w 0x121c00e447d88fa 0x201e4ae801c890f 0x72405c9cf0039 0x26ac00e480d9386)) (q (w 0x20464f0801c901f 0x72409c9d90039 0x264c00e4823938e 0x20b64e9801c9057) (w 0x7241bc8bb0039 0x25e400e48539396 0x7646e801c90bb 0x122a00dc01b0915))) (q (q (w 0x4424548639256 0x5e00b848a8023 0x1782245c94710c5 0x7b43f145e183f2) (w 0xfe649483f88fc7 0x201a202c1f90809 0x24ec4054807922e 0x2036497880c9017)) (q (w 0x2042407c923101d 0x252c409481192a6 0x208e49988229027 0x20b2415c91f1055) (w 0x22bc41b482d927e 0x214e49b8852906f 0x7242ec91b10b9 0x18ac653401d91a6)))))))) (q (q (q (q (q (q (q (w 0x21c60058a6e90c7 0x21ce00b80110805 0x21d628d8a710d0a 0x198443a85a310e5) (w 0x29ec28d85190ca2 0x100a439c56b0a4a 0x1494295851b082a 0x188c4f348758ad6)) (q (w 0xb410948798c5a 0x277245dc32917e6 0x28bc00880170036 0x4bc09283fe91bb) (w 0x24ae1c98a7c924f 0x220c4aec7d3066d 0x264e1d28a4b12f3 0x168c00b49ab8236))) (q (q (w 0xa9c37f49c38b32 0x1b1c4e5c667138f 0x149429589cf894e 0x27662b589d394f6) (w 0x2bd41348297042d 0xd0210bc2390c72 0x2cdc1ef49e1877e 0x143431f84729497)) (q (w 0x25ec210898294df 0x1c7416783ca94e3 0x260a653c6e7170a 0x269a68cc9890cd6) (w 0x11c268dc39b0726 0x49409789270802 0x347e10783289a3b 0x186c4c04d218622)))) (q (q (q (w 0x186c51b4d239312 0x186c4d14d25943a 0x188450e4d279336 0x18844804d2993e6) (w 0x189c4f34d2b920e 0x18844ca4d2d8c36 0x186c5114d2f9336 0x272c37d4d318c12)) (q (w 0x168c27e85d49397 0x149428d83fe9a67 0xe4c4ca4d358a56 0x1b544c04d379202) (w 0x272a69dc6d31a73 0x260269ec523094e 0x17f269fc97b0c42 0x1aaa6a0c67f046e))) (q (q (w 0x1dc27882571726 0xc0c65a4b9385d6 0x32d61fb83f105f2 0x180c6a1c6690e15) (w 0x3fc29f4d458d8a 0x10dc5ec89f09a8f 0xd6c1f24d498836 0xcb4150819a9a97)) (q (w 0x353e275845e9a9b 0x95a5edcbdb08bd 0x2f9c41c85e50f5e 0x1f41748bb717b6) (w 0x139c5f34d5189d6 0xa8c3334d538cb6 0x150a6abc4ab1aab 0xa745894d598af2))))) (q (q (q (q (w 0x2e32589c7030dfe 0x1c725c6c21d0446 0x19a43534d5b8dce 0x32b437f4d5d8cb2) (w 0x358618983269abf 0x358e18182f9050d 0x95c6b2c06101c9 0x359e12481fb0542)) (q (w 0x17ba6b4c103178d 0x35b63358d6b8442 0xe7c12881ff0f71 0x1c326b7c3a30662) (w 0x139c23c4d718afa 0x196c23c4d7389be 0x35cc2e786ab0b0e 0x1d643ab8d6f1ae2))) (q (q (w 0x54c03880670206 0x1d646b94d6f82b2 0x1b243804d759ae2 0x2b4057832b0cce) (w 0x1a926bbc19b0542 0x92c19d4d798cb6 0x35cc2be87089af7 0x35e423c4d7d8d42)) (q (w 0x173c2c3857d0e0e 0x35fe1cf87bb1afa 0x5626c0c6a10e15 0x36165e38d8381ee) (w 0x2bce2e88af30d55 0x15646c3c57f0b95 0x1f741b483a91b13 0x1d543d88d730fae)))) (q (q (q (w 0xd623ebc34b0f76 0xcc412a4d8b8626 0x15e438c4d8d82ae 0x155c35385cb0cd2) (w 0x1b9c56b86ff0cb2 0x13646b281569b1f 0x1c1c2e74d658212 0xba41f24d918d52)) (q (w 0x193432786a69b27 0x7c40f782509b2b 0x16ac28e8b9c9b2f 0x4dc0784b9d8dd2) (w 0x36660b983150a3e 0x36363d7878d1b19 0x366e48381cd1139 0x367641c88611b21))) (q (q (w 0x48609080090f01 0x196c5c54781808a 0x212c32f4b8b840a 0x4343ac484b900a) (w 0x1c403387589b3f 0x368e55585ca9b43 0x1aa432d867108f1 0x40c19b4da58d56)) (q (w 0x81410f87591b4f 0x369c6d0825704aa 0x36ae1d983409b53 0x24446d6c311027e) (w 0x187c50d4daf934a 0x15f42e54db18c52 0x36d611682509b67 0x174435585571669)))))) (q (q (q (q (q (w 0x269c1dd88f8966b 0xecc1da89129b6f 0x12ac3334db79b6e 0x24426ddc6fd1b73) (w 0x16a446e4dbd8776 0x30546ad84d11b7f 0x370e0fd832a9b83 0x1bfa6e2c65d0d4d)) (q (w 0x9dc3ec4dc78dd6 0xaa4528436986d2 0x1c040cd85291aee 0x4dc20247d98aea) (w 0x11bc29f8415027a 0x145c36885e1086e 0x66c150832a9b93 0x15d46bb4dcb8aea))) (q (q (w 0x373644e88e51aef 0x373e4778d77114d 0x36a46b88d731b49 0x22646bb88e09b4b) (w 0x37461dd8d5a9aef 0x1f626e6c6d31b99 0x1df23eccdcb0d92 0x3f408680098012)) (q (w 0x55c12b8da7004e 0x1e343e98d8d02b2 0x145c58c477d8f5e 0x1c1c6e287ba9b97) (w 0x11e46d483a3073e 0x354c2e584df0afa 0x239429285570ba2 0x1f4c28b8dcb11de)))) (q (q (q (w 0x15646d94d538f5e 0x3cc3ac8d731b67 0x371603380711ade 0xc5429e813d07fd) (w 0x359c14b82129ba7 0x15e46e9832b052f 0x149c2ab84150b96 0x1ebc28b82490a4a)) (q (w 0x359e436883510de 0x361c6b94dd392a6 0x3cc29287590aae 0x374c489810902a6) (w 0x1e3428b88a713e6 0x1f4436883510de 0x136403b806700e2 0x374e25480b69b0f))) (q (q (w 0x375644e8d6713cd 0xe946e2893b120e 0x1ebc3c684d91b0e 0x21b441a88651506) (w 0x1dc03e886b10b6 0x2cd26ebc86f1b1a 0x145c6eb8af30de2 0x20d4435885b1aa6)) (q (w 0x27ca378c86f10da 0x375e4a988a71ace 0x35cc6d4893b1ba9 0x1ebc3e98dd71ae2) (w 0x13644328a8310de 0x172a6eac4f109d6 0x162c0a981a10306 0x35cc6d489070212))))) (q (q (q (q (w 0x4240ab4dd99ae2 0x37646c389131bb7 0x1e5c3d7878d0fa6 0x20d44328a8310de) (w 0x1d626c3cdd510da 0x94412b821f00e2 0x11e46d4884b0526 0x173c2ac855b0982)) (q (w 0x361c35586a90ba2 0x1ebc3e986f11b4e 0x20d4435885b1aa6 0x366a378c86f10da) (w 0x361e27883a51b8a 0x361c6eac6d31439 0x21bc3d7878d1b1a 0x21b441a88651506))) (q (q (w 0x361e36d886b10b6 0x35cc0ce8da91b35 0x37662788d711bb2 0x7346b98d891225) (w 0x376450e88a71b52 0x1e343e984f11b0e 0x2a0c43787970f5e 0x1b6c436883510ca)) (q (w 0x361c6568af29b0f 0x20d442d8d530de2 0x1b6c437886d10d6 0x3cc07b87808de3) (w 0x1e340ac815704aa 0x36c46b347818f5e 0x1b4c4cd4d53923e 0x354e6a988909b0f)))) (q (q (q (w 0x242461b84370a75 0x9242c5866b0f02 0x361a6c4c5790a2e 0x216c6ca8d970de2) (w 0x21bc3d78c7f10d6 0x363a378cdb10db6 0x21b441a86f10e52 0x36c436d886b10b6)) (q (w 0x373c5cf88da8de3 0x36346e289b29b1f 0x1ebc6cb878d072a 0x36a44d94dcf9b2a) (w 0x36cc6b98dcf07c6 0x1ebc6cb87d30fde 0x3cc0c64dcf9b2a 0x1d5c2ac80a702de))) (q (q (w 0x1c40338d730ede 0x36341b287bb0f72 0xf8c1f2838b0722 0x1e443f78dcf137e) (w 0x13c46ca87af1b2e 0x1f646c7418d89ce 0x37660e088da9b1f 0xe541d2889311f6)) (q (w 0x37746d38d749bbb 0x7046264d7589e2 0x26fc45388ef07c6 0x1c40338d8f1aea) (w 0x92418e818d0efa 0x2a0c3e987ef0d36 0x365c436883510ca 0x216c6ca886f0f5e))))))) (q (q (q (q (q (q (w 0x63627886db10d6 0x1eea3bec2491b99 0x62c1a583670732 0xd9e3b887db014e) (w 0x9bc1d3836507c9 0x54c076836704e2 0x1c4033875901e6 0x1e443c687ef0f02)) (q (w 0x9c63f087af1b2e 0xe6c1b3c6d31365 0x139c278886f04e2 0x21b441a8db31ae6) (w 0x1b6c435885b1b2a 0xe9e4918d6684e3 0xe9c3b8cc3911f5 0x9c41f18893135a))) (q (q (w 0x2a0c43787ef063a 0x13c427584d910ca 0x20d4435885b166a 0x244a1d3c6db10da) (w 0xd943eb83971bae 0xe9c4df83e307ca 0x1fbc34d831d0efa 0x365443787af1b2e)) (q (w 0x63427884eb09b2 0x20d4435885b166a 0xe9e28b86db10da 0x17ba3becdd91125) (w 0x10dc10c88e70cd6 0xc4409f853f068e 0x1f6e28b88d911be 0x1f6a3f0c0350831)))) (q (q (q (w 0x23bc46d83e30712 0x31362bc870c8fb7 0xf8c4c7813f0a7a 0x2a0c3f7831d04e2) (w 0x1b6c437851710ca 0x10e415582449aeb 0x14fc1a387d7086e 0xc4409f838906ca)) (q (w 0x269c4f983e307ca 0x79c3ed8d75137e 0x13ac0c683a71b96 0x170c0a68749166a) (w 0x1fbc34d8249063a 0x21b441a88651672 0x365443787af1b2e 0x36c436d886b10b6))) (q (q (w 0x37320c6c6f10a2e 0x20d43738af309e2 0x1b6c435885b10da 0x26b21d3c2490d36) (w 0x1f6e49188931ace 0x2cd608180f302a5 0x2ffe6c68bff0f69 0xd941f1838b0722)) (q (w 0x1ebc6cb87ef07ca 0xa5a6c7c78d166a 0x26b4293832d082a 0x1ebc1248d8f1126) (w 0x354a14bc51710de 0x1e040308dc90622 0x21bc3d78d97033a 0x17e42f04d539b62))))) (q (q (q (q (w 0xc4409f86d10a86 0x194c6a985f9932a 0x1f6c1f183890e42 0x145c43787ef0b66) (w 0x21ac42d8d95052e 0x155c52047db9b62 0x14ec52a85790b96 0xc4436885e1086e)) (q (w 0x170c4dc89ad131e 0x7ec5e94a418a2e 0xad41cb825111f2 0x36546cb831d0fae) (w 0xd941f187d795e6 0xa5c3ed8a4107ca 0x21bc3d787ef074e 0x136438286f11b2a))) (q (q (w 0x1b9c57984f109d6 0x216c4368835031a 0xa5e6d886db10d6 0x19a4353829506d1) (w 0xe2c1c883890e42 0x16cc3be83e307ca 0x129c3f043a79b2a 0xe9c58c81e68fb7)) (q (w 0xe9e3738517063a 0x23646a9c13f0a79 0x1a9c32c87010aea 0xf8c1c487210cd2) (w 0x1b9c28b85b30efa 0x129c14486669b9b 0xf9438085290fae 0x79c520857507c6)))) (q (q (q (w 0x170c0a683a71b9a 0x1c1428b8d970d36 0x1b9c57984f109d6 0x8842f843a79b62) (w 0x106c21b89b50faf 0x21bc6c789ad0a76 0x145c36d88651672 0x263c1888dc89b9b)) (q (w 0x426ebc9b9135a 0xc4418a882b0862 0x145c6e48adb0a76 0x15c42b185f90b66) (w 0x19a435386590e02 0xf8c1c487210ca6 0x37343c080611bae 0x5fc0f3819d0b66))) (q (q (w 0x13642758297074e 0x1bc40c686e715e6 0x20d43f785c3029a 0x21bc3d78d9710da) (w 0x1b6c435885b1b2a 0x1c3a0c6c5171b62 0x273214bc3a50b16 0x6360c683a78da6)) (q (w 0x15142fccda908f1 0x1aa46c884990982 0x365c2e885cf0d56 0x1b4c4fb46f19b2a) (w 0x14920c6c18d15b7 0x375e2e58dc98aae 0x1eec32e86a70e0e 0x28b44a683a3073e)))))) (q (q (q (q (q (w 0x1ebc6d44dd98a2e 0x4345e34ddd8fa6 0x35bc6e280f702ae 0x36a43e8878b166a) (w 0x220c27384df1012 0x35be6d98d731bba 0x10dc626cc4d0a75 0x21244418d6d144a)) (q (w 0x13ac4f8894d1bba 0x276c5168db31ae6 0x28b46d98d731bb2 0x23726e2c51713b6) (w 0x11bc2928dd9894a 0x244403085b10b56 0x14ec62683a51b1a 0x2a0c6b68a25086e))) (q (q (w 0x145c41c882f1672 0x363459a8da09bbf 0x35cc4308ddd0f1a 0x27c46ef8db31b8a) (w 0x28b44a684d909d6 0x352429d4da193b6 0x15e46ee88031b8b 0x36cc2e78d9108f2)) (q (w 0x145c4ed8a2d129a 0x19c450d86ab0cb6 0x36c4354866b144a 0x2ffe1cf8bfe9b23) (w 0x2ffc6b88ddd08f1 0x20bc3c68a83166a 0x19cc3388d911072 0x1aac354865d0cb6)))) (q (q (q (w 0x276c516894d1b62 0x15e46e24bff9436 0x20d46b685cf144a 0x216442f8b3916fa) (w 0x36c46d08bff10ae 0x23b25ffc5171436 0x2ffc6c8c5171632 0x12ac37f4bff9472)) (q (w 0x1b9c56b8dc11b8b 0x377e2188a549b83 0x1bfc255856311b9 0x2b526f0c6e715ae) (w 0x158c2924ad58ae2 0x2b546f2c8dd1bc7 0x323a6f3c5171bbe 0x1c042948659080e))) (q (q (w 0x36f46e04c8f8aea 0x55c4de8abd0212 0x276c516878d1b1e 0x21845794dbd8e0a) (w 0x323c4768dbd1072 0x379c4f8807d09d6 0x145c6d88bff0dce 0x323e2bc8dd697ff)) (q (w 0x28bc2f08d490a76 0x31fc4d24dbd8a2e 0x16ac46e4bff97fe 0x37a629e8dd78b62) (w 0x6360c68bff1401 0x37925ffc0f30ead 0x375c6f2c53b0862 0x17b26f5c51715aa))))) (q (q (q (q (w 0x10dc5128ded8cd6 0x373c3784def8836 0x203a6e7c7af0fa6 0x37c600880170036) (w 0x377c56a8df38b52 0x26a44dc844d1b9a 0x17943554dcd8a2e 0x1f4275845f04ae)) (q (w 0x37346e789be9beb 0x365441a88651506 0x26cc6fa89ad1352 0x21b4400886b10b6) (w 0x373636d886f0f5e 0xc741388d750ee1 0x1b6c4d488651506 0x3622138c9af1b9a))) (q (q (w 0x173c35485791aa6 0x37344c7851704e2 0x365c435885b1352 0x236c43688350f5e) (w 0x21bc3f783e5135e 0xe0c1ad8db10db6 0x354a138c18d06f2 0x26fc3738a410b66)) (q (w 0x37d46e6898f04e2 0x26cc4d788db0a2e 0x200441a885b07ca 0x21b443587ef0f5e) (w 0xd6c6d886db10de 0x9c60c683790706 0x1bc64ed8da10de1 0x1b440a08a8b13b9)))) (q (q (q (w 0xc446de8c810a7e 0x28e46f786f1134a 0x37d44f885171bce 0x216c41a8a1b1b62) (w 0x297459c8b9116fa 0x1f943f487eb0fda 0x28044de88ed07ca 0xd6c1bc838304e2)) (q (w 0x5c408418d831a 0x392138ca330022 0x356a378c0ab0122 0x289c4da87718e52) (w 0x10dc3eb8a270b66 0xeec1f94d538836 0x26cc6d6899a9aeb 0xe861d0870c9b13))) (q (q (w 0x3686033810702ad 0x36b60e68dad1121 0x36f6326864f0d49 0x1c226b4c10d1ad1) (w 0x23ea6e6c5cf0d42 0x15e42c58b61027e 0x2ae26e7c2e91b9a 0x101c5ca4ab9827e)) (q (w 0x1f4275845f0ba2 0x237c21b88e6972b 0x92c10f8d849bdf 0x36162ad8809066a) (w 0x35f46c0839f0f75 0x145c6e485d09afb 0x10dc1dd8a269b03 0x354e28b853b1aa6))))))))) (q (q (q (q (q (q (q (q (w 0x27cc6e8c7291ba1 0xc543684d539aa6 0x28840a186e70bc2 0x14f421b8439144e) (w 0x55a6fbc5170a76 0x356c08483891af6 0x37dc4f989010e52 0xcbc0a68d6b1aa6)) (q (w 0x1a84647c517191e 0x2ae45204d539b02 0x263c6e789bf0dce 0x2e544328a8305d2) (w 0x21b440088350a2e 0x14ea520cdb10db6 0x35ac4da84371be6 0x26fc6ef8d810d42))) (q (q (w 0x35ee6be8d809573 0x37342c589071b12 0x36264e68939142a 0x323c1f983b51335) (w 0x360450e86a10e52 0x2e5436989b31b12 0xb6417482d50a2e 0x21bc3c687d305c2)) (q (w 0x20044328a831672 0x36c436d886d106a 0x35fc6c285d0991f 0x30144cb8b351afa) (w 0x36cc2c3858b1206 0xb8416c82d51b9a 0x2a0c437878d0fa6 0x216c436883510ca)))) (q (q (q (w 0x271449886db10d6 0x301617489af13f6 0xaa44818d65132d 0x199c1dd83b50ba2) (w 0x2b5c1f985570ae2 0x30145018729152e 0x27dc4d788991aee 0xb5434d8249191e)) (q (w 0x1e340c682e905d6 0x1b6c436883510de 0x162c6cd4c059b62 0x360435086d30e12) (w 0x219454182eb1482 0x36c436d886d106a 0xbac3698d9a991f 0x162c40c82969acb))) (q (q (w 0x35dc6b283669aef 0x219454182e9191e 0x36c436d886d106a 0x359663f89a6991f) (w 0x37dc2f48ddf0d2d 0x2e141da83b9132a 0x359437387290e3a 0x2a5c6ea43b98a2e)) (q (w 0x15e42e585571aef 0x5345208dad0772 0x145c5ca82eb0d36 0x1b6c4368801106a) (w 0x354a1dccc8f1b62 0x10dc4da4d5385d2 0x1a842d98d6b0a76 0x26fc58c8d8103ce))))) (q (q (q (q (w 0x323c1dc8d53135a 0x170c0a68517172a 0x21bc3c687d305d2 0x20d440088651672) (w 0xee66d886db10da 0x2b6a647c109066d 0xee60c68c050772 0x26a417082d91af5)) (q (w 0x2ae417489b71242 0x29045ca89ad15aa 0xde44dc89af0a2e 0x2a0c40088350772) (w 0x1b6c432886d1672 0xee60c682e91b62 0x2b62520c37918fd 0x3dc6cf4ab9827a))) (q (q (w 0x2b660ac8b3502ae 0x280259ac5571619 0x92c56c4b959b02 0x1f4c3c6839f066a) (w 0x35f46b988830f76 0x36cc5ca82e105b2 0x2e564ed8a2d129a 0x14a42a185711bad)) (q (w 0x117c0ab840701fe 0x145c6f589f100fa 0x1d341258156980b 0x352460289110212) (w 0x2df46b68d7d144a 0x1f4c3c68b391506 0xb6441c882f1062 0x276c516894d05c2)))) (q (q (q (w 0xde40eb87d89a93 0x28046a48b948fb3 0x3526541870c972b 0x29044d28db11729) (w 0x280428b87d911da 0xba44de82eb114a 0xee4124869b031a 0x13465c80a28fb3)) (q (w 0x133426a854301be 0x16bc1548b850992 0x2b5c6f085710cce 0x28e455e8de7152e) (w 0x22941bc85170fb2 0xba41dc8a01137a 0x5340c682d505d6 0x10620c6c69b0492))) (q (q (w 0x66c29484a90066 0x1f6609e8b248773 0x2772592c5b10a81 0x32125cac137027a) (w 0xacc3854c858282 0xacc3874cb9855e 0x1ca456b4d53855e 0x198c1d78d5a9af7)) (q (w 0x1141294d7d9af6 0x1ebc3c6806702ae 0x36160e18d749aff 0x1afa6bac7331ae9) (w 0x1ecc40a4d439a86 0x2c6447744f589ea 0x32ae1e18caa902b 0x356a6c4c7251709)))))) (q (q (q (q (q (w 0x3fc5b04d9f878e 0x55c12583389b5b 0x356a6e6c78d0fa6 0xb2c5c74dcf8e4a) (w 0x11e26f5c1f50ca6 0xab419d47c38f86 0x7bc1294df3855e 0x7346ba4df783e2)) (q (w 0x2600480fc9aeb 0x17c207ec1fb0659 0xab42f74df9808e 0xde46be4dfb8566) (w 0x12ec26085ec9afb 0x37e60228df89bfb 0x103a6ffc78d10dd 0x136c404440f891e))) (q (q (w 0x380e1bc8ad69c03 0xfba702c37917a5 0x3cc2ae4e07876a 0x20243ea8bc7104e) (w 0x382e3318a949c13 0xde419586c90dfd 0x383e32787089c1b 0x26ea708c38f0e19)) (q (w 0x28da709c7250e52 0x385670989bf0e7a 0xac615782b10349 0x1b6a6ffcdff0db5) (w 0x14a270bc7ab10d6 0xd340d14e198a2e 0x2f1c3da838d07be 0x11720d1c1211b42)))) (q (q (q (w 0x12dc3844da180fa 0x2270dc5870b9e 0xd41ff4e1d81d2 0x388603e81589c3f) (w 0x84a711c4ed08bd 0x370c6bf4e258cc6 0x30360338c0c9aff 0x202c03e8a8913cd)) (q (w 0x3fc0a0813902ae 0x370e3c68b610a2e 0x370c4cd8dad1b99 0x172c2bc86db10de) (w 0x370e36d886d106a 0x202a6d6c5791b59 0x3736008801b002e 0x370e3698b351b85))) (q (q (w 0x95a713c4071c31 0x3872714c20500e2 0x9540ab8159008a 0x37fc0a94d979b2e) (w 0x56460382569c57 0x38be400886c9c5b 0x387a07ec0fd04ad 0x2cdc36d4e1f83e6)) (q (w 0x38a46cb4b3787ca 0x38ce3d780fc9c63 0x1c326f8c9b91be1 0x1a145c24e358b0e) (w 0x38e63318ad69c6f 0x35841434e3b8702 0x38fe3928aa29c7b 0x390607f8219068d))))) (q (q (q (q (w 0x373a721c01b0801 0x2c342ab85cb0af2 0x21b441a818d1432 0x21bc3f783e30712) (w 0x1b4c4d98dc30db6 0x94414887989b9f 0x38cc1a380710432 0x266c4838311027e)) (q (w 0x28741ca839b0732 0xf8c1c4834b1b9e 0xd6c43787ef0f5e 0xc744d98b370db6) (w 0x1b4c49c8a151b86 0x172c2bc8d7c8f33 0x24ec3998aa50aae 0x1b6c4368835142e))) (q (q (w 0x373e42a86789afb 0x279c44e8d9b1acd 0x36b40ab807d00ee 0x1364437878d1276) (w 0x17442e5858b120e 0x28741bc8b0d0aae 0x1b6c43688351afa 0x370c36987991432)) (q (w 0x13642394799831a 0x172c52281569acf 0x14ec29f857901fe 0x144444e4d7d8a2e) (w 0x35f4030807708e6 0x333c3028b0d0aae 0x188c30b8a13086e 0x1b0a3ccc79910f2)))) (q (q (q (w 0x11e26bec3f31c16 0x3a470e87591b66 0x36b63438b8e9b37 0x370e16b82df0f71) (w 0x382e341823b0bf9 0x208a722c7251c75 0x27f400d8011002e 0x39261d983ee9c8f)) (q (w 0x117a3ccc79915b5 0x1f925bfc5cf16fe 0x1f7c1d44e4b9a92 0xf8c5b682548fbf) (w 0x1ebc3c08d969c9b 0x2f6c41c840d0f1a 0x2b726cbc07d0ba2 0x1b143904e4f9b46))) (q (q (w 0x394e642853c9ca3 0x2a2418a8bf31a01 0x277421c853a9a03 0x2a244a785791a02) (w 0x50429f4e558a2e 0x10c46ec4e578872 0x320429285270aa6 0x395c4ee813901e2)) (q (w 0x145c54483111ca6 0x38ec1df871c9903 0xf7a6ecc6e70e4a 0xe3c1af8e538fde) (w 0x156c22e8afd1006 0x372c2a188ed0836 0x276c516894d0a2e 0x18944de82d705be))))))) (q (q (q (q (q (q (w 0x39664f8807d1436 0x38ce3f78d4b1c65 0x106c72dc5170a85 0x38cc401845d1cbb) (w 0x286c31285c51cb2 0x26f42bc89f100fa 0x174272cc57d0b0e 0x88c2f84b819702)) (q (w 0x10f451280f70eb2 0x38642b8856311ba 0x56422d80e9080e 0x2ce43c38b7d02ae) (w 0xd7c1ef87e50fd2 0x2bf41c78dcb11da 0x106c5c084e108f2 0x28b44a685170a86))) (q (q (w 0x1f450d862513b6 0x1ee272fc2df05ae 0xf941c7839906ca 0x1146cd4e6187c6) (w 0x2e440ab815904aa 0x23b473087e90f0e 0x201422d8dcb081a 0x106c27088031072)) (q (w 0x397c2a18d971c66 0x244409f8e590a2e 0x28e42c3857d0b16 0x253c18e85791bb2) (w 0x276c5178a2d129a 0x18944de818d146a 0x26944f8807d1436 0x37026cbc7991402)))) (q (q (q (w 0x38ec1df8c151b5a 0x366e517894f0e4a 0x36b61af8e4b07bd 0x2bf4412838f0aba) (w 0x15646c84e598f66 0x124426d8e591cbf 0x389e7138b7e9cc7 0x276c516894d1cc6)) (q (w 0xb7c2ab8a1b0c4a 0x28d46cd8a3905ae 0x398e4de89f100fa 0x38a412a80451c11) (w 0x1e1c5c8815702b2 0x20942ae8e610fd2 0x1f431287b3100a 0x28b44a68e5f104b))) (q (q (w 0x124426d8a1b13b6 0x398c71988390b9e 0x27c403e8a1b0c4a 0x26f451a8d9b1472) (w 0x1dcc25f80ba9cc3 0x1034023874f0346 0x1fbc3128bdb1702 0x55c0ac80e90f2e)) (q (w 0x1f42e588390f1a 0x398e7088afc8347 0xa840cc81690a95 0x5a61c185750656) (w 0x2e3c11d85f11449 0x48410c8d7f008e 0x253c1c4839b068e 0x18944ed8a2f129a))))) (q (q (q (q (w 0x3a407f89a50622 0x1f43c6815702b2 0xf7c0c0854a81d3 0x2ce43f780f701d2) (w 0x3a603e878d02b2 0x398c074816911d9 0xb7c0d184db09c2 0x38cc54182e705ae)) (q (w 0x39842e58839105e 0xc446cb8d9b1472 0x28b44a68249134a 0x63451a8a0113b6) (w 0x1f450d8625137a 0x38f2074c79913e2 0x127c37d4121971e 0xb0c46e86610d7e))) (q (q (w 0x2e1438d85a90b5e 0x1c9471d81210d0e 0x486517894f0dce 0xd7c3c387e907bd) (w 0x11e457e816995b2 0xb5c16f8d910ab6 0x26f44ed8a2d129a 0x125441241a380fa)) (q (w 0x68c719880308be 0x276c516894d0b8a 0xe5403e8a1b0c4a 0x68e2be8587137a) (w 0x1e344048da70ea1 0x20e420684090fa6 0x1f431285d117b6 0x2bf40b48d908ea3)))) (q (q (q (w 0x1f44a682d705be 0x5a64ed8a2d08f2 0x1fa452e8b911b51 0x11e40b483e30fca) (w 0x15f40d1875109c2 0x276c516894d0b0e 0x26f41ca8a1b0c4a 0xb7c16b8e5882d3)) (q (w 0x276c516894d1cbe 0x68e51a81211472 0x35c452e8b910bf1 0xf8c44187e50fd2) (w 0x124426d81a31c66 0x28b44a685571c4e 0x1f450d862513b6 0x28e40b489bd072a))) (q (q (w 0x2b720d1ca350242 0x209641785f99506 0x28e40b481a31c9d 0x28044f880e90242) (w 0x1e644de818d146a 0x5a6533815881d3 0xf8a0d1ca830e1d 0x32044d24cdb99b6)) (q (w 0x3a43cc8a011903 0x36461248e549aff 0x35fc6c88b351c9d 0x28d40908a3901d2) (w 0x1e644de8a01031a 0x4863888d6a81d3 0x1742388ca5d066d 0x180c6664d7f906a)))))) (q (q (q (q (q (w 0x31166228254999b 0x36463c487ff08bd 0xc1417d83af19fd 0x10f43014cff8e66) (w 0x366e36385229b2f 0xde471d83af1b81 0x28bc4a78a390e66 0x6343cc8a351402)) (q (w 0x103422d4dc181d2 0x150c5e3841b1c67 0x38f607f8103021a 0x17443a88d8d1071) (w 0xce2727c07d0c4a 0x1e2452e87ff1c7a 0x202423c8ad90f06 0x70c10c88ed0ab6))) (q (q (w 0x33434483f305a6 0x2a5414388dd05f6 0x198c36386eb0dd2 0x155c38186ff0cc2) (w 0x28bc516894d129e 0x1cf403e862513b6 0x1fc4606842e95b3 0x20243c68b391ad6)) (q (w 0x102441c882f0e0e 0x2e045ed85d10ea2 0x15f42c3807d0c4a 0x2b644ed8a2d129a) (w 0x15f42c589111b5e 0xde42bc8dc10b0e 0x63451a80e913e2 0x1d463cc8a1b1402)))) (q (q (q (w 0x1a045c0c57111b9 0x1b0c35f86e90c92 0x2a5433186fd0e06 0x229471ec1cd07e6) (w 0xb543a884d909da 0x27c4517894f0492 0x28d4074873d06f2 0x37042c58911031a)) (q (w 0x253472747518f32 0x27c450d89db145a 0x350a727c57d0b0e 0x2a546ee86631106) (w 0xc3c0e683f30712 0x13b427088a508f2 0x2b643a88e4f09b2 0x15f42c589111b5e))) (q (q (w 0x25344a785790b0e 0x28044ed8a2f145a 0x370450d89f10c4a 0x28d4074873d06f2) (w 0x23b23a8c18d0f32 0x2b641f985590386 0x23742588dd7152a 0xa1c17d86e90cc2)) (q (w 0x1bfc37587030cc6 0x253c517873d0aae 0x424569815695b3 0x280456c8911074a) (w 0x30144884ad380fa 0x55c22e81090836 0x20e4418878d16fa 0x2b6603e86250b92))))) (q (q (q (q (w 0xe940848a6102ad 0x298471e891094c3 0x136427688a5061e 0x29044d28ad315b2) (w 0x37041bc873d0ea2 0x253c12489f100fa 0x28d45008a1b145e 0x1d46074818d0f32)) (q (w 0xfca569cc030675 0x35f256cc30f039a 0x1cf41878511039a 0x3016218853a9807) (w 0x350e28b8ad51bc9 0x10aa6bec6690e11 0x350c5004ddd8ff2 0x2ea6a1c7510f32))) (q (q (w 0x172a6f2c1a50eee 0x297c3a64e3d966a 0x2da727c10902ae 0x134c35f80df0cc6) (w 0x375c2b185bd09a2 0x1cf456a8b190a4a 0x28042e185171512 0x350c288830f0e0a)) (q (w 0x229407480611b82 0x6343cc8a3500ee 0xe9438840e98ea2 0x2e540ab89110f06) (w 0x145c544853f01fe 0x145c56a418d886e 0x393c4888dd7086f 0x3a40c68a250442)))) (q (q (q (w 0x28043a88d431902 0x2992074cdc10f32 0x18bc371418d970e 0x1e6639a86e08ea3) (w 0x149429384a50831 0x1d32640c00d172b 0x1fbc3e983e30496 0x1d366d1870c8497)) (q (w 0x356c5c282cf1a29 0x1e640744d439c76 0xa0c1e8833e9b47 0x1b821e8c1f504fa) (w 0x1a0c3004dc18e56 0x2e3c33186fc9c9f 0x16c0a14e55850e 0x116a72cc53d0a76))) (q (q (w 0x1e243ff8527080e 0x14ec07f841b02ae 0x31fa72fc5170a7a 0x4420c4cd399a6) (w 0x149429384a51cc3 0x399e1ca83369ccb 0x2122734c6c50bf9 0x15f44024e6b8fa6)) (q (w 0x297c19d4e6d8b0e 0x161c2be880894bf 0x39c63e983349cdf 0x165a739ca830e15) (w 0x6c1384e758a8a 0x68c41742719466 0x34dc2d989f28347 0x16ac2d88e649cef)))))))) (q (q (q (q (q (q (q (w 0x351e20d8d469cf3 0x39ee4f985b31201 0x39f63178beb0db9 0x1b7273fc72b0db9) (w 0xe4c6004e818e6a 0x2b2e56585ca9803 0x18341108c450be1 0x1b442a78e64988b)) (q (w 0x14ec32385f5087a 0xc444f685170dc6 0x17d63918ad68a9f 0x1f42a7c54f1329) (w 0x18ac5f04e838492 0x954603815697c3 0x291c10c80ff180f 0x397a742c311067e))) (q (q (w 0x9242a78e5f97c2 0x1e1c5e183428a9f 0xf8c72687e90432 0xc4474283891d0f) (w 0x27bc4ca82e90c3e 0x3a0c2a74e8593ce 0x149a2a7c0e91b46 0x32840a08b991c3e)) (q (w 0x1b8c6408e838c8e 0x1f44ca83110a2e 0x3a144d64e898492 0x316c2038b7e9d0b) (w 0x1b8a746c4eb1d17 0x3a344d183111d06 0x2f8412485171902 0x153c2bc8e891d0a)))) (q (q (q (w 0x17c22a7cda301d2 0x27a46c782211092 0x309c6e5843d17a2 0x14ec29e841b00b6) (w 0x27044f689eb0492 0x1f44f3861f05d2 0x39e461b4bd18a2e 0x145c03e89ed0492)) (q (w 0x60c0758008986f 0x20d40d081530b96 0x1fa43f687930f0e 0xe4c08483e30fca) (w 0xc745e88579186e 0x2704496806700e2 0x1f44d689ef05d2 0x2f4621e8c268307))) (q (q (w 0x106c02d8c4513d2 0x279c28b853b0a7a 0x26b44f782e913da 0x4246154c278306) (w 0xcbc73b8e7b07c6 0x36046b78e1c986f 0x38a44e089eb125a 0x20d40ab81590c3e)) (q (w 0x87c3c38b9110b6 0x39343f487eb0fda 0x309c61b83951776 0x26b44f782e90c3e) (w 0xcbc124831d13ce 0x216c6fa4bbb8306 0x1fa43f58b9116fa 0x30de6c683e2984f))))) (q (q (q (q (w 0x153c5dd81831cbd 0x16bc7324d6f9b46 0x360628b8a2b0b52 0x28dc5308e79121d) (w 0x60c28b8a2b1b02 0x29866b78da30a9e 0x173c41c87ef186d 0x15e47454c3785d2)) (q (w 0x2f846b78a6109d6 0x368c2a781831776 0xc1417d82868307 0x7dc0f9832485f7) (w 0x153e71d83ae860b 0x150a530c7430dc1 0x173a5ddc0ff0836 0x36060ac8d6f948a))) (q (q (w 0x1b8407487390305 0x110c29f418381d2 0x363e39c86e09b1b 0x10e621884391c85) (w 0x204a6fac5bd0a75 0x38ee515801b002e 0x205628b87231029 0x19ac5418def1899)) (q (w 0xba41f18cdb0fca 0x236c46c88eb0726 0x145c40a858b1632 0x1c443f24815889a) (w 0x6840c08150989b 0xe9408487970496 0x5444418adc82a3 0x1c443c187e51476)))) (q (q (q (w 0x6065f285cc82a3 0x42451b858b02a1 0xe4c38841518726 0x145c544424b8fca) (w 0x10c42d8853a9bdf 0x154c20984389c87 0x3c42938b610a7e 0x37bc28b8315026e)) (q (w 0x154c3ec882a8aa7 0x247c4d085171bde 0xba439a88129cbf 0xe5438887e507c6) (w 0x3fc09b880f1022 0x2ec424541378a7e 0x2ec6202840103ee 0xc542a9865516dd))) (q (q (w 0x4dc56a8bb10032 0x145c6f78e430fb2 0x154e1ca8710826f 0x17fc2fd82cb0481) (w 0x2fee3c38bfa9cef 0x3a2090c66b0241 0x20544684e798e46 0x178632a85e0902b)) (q (w 0x11b6239802f08d9 0x4de72f8723026d 0x154c32ac7e507c5 0x392c1f14e5f872a) (w 0x3a0e23185269c97 0x121c20084811be9 0xc4472b83d11a02 0x336a1e8cdef0a2e)))))) (q (q (q (q (q (w 0xba43358d1b0b16 0x268c4ce88f9134e 0x170c73c83d1131e 0x1b8c31a863b0492) (w 0x10021e8c18301d2 0x4fc29f8b471a02 0x9241e881370fb2 0x60c0748def0a2e)) (q (w 0x1206110833287a3 0x54448744878726 0x244c2438a2682a3 0x5460a882e91cbe) (w 0x2ac44dd83a50241 0x3fc0a888fb137e 0x145c29d853f0af2 0x1c8c58c88151d06))) (q (q (w 0x18ec302844d0db2 0x4dc28b86e30c6a 0x60c07483d1065e 0x2e1416786968243) (w 0x37142fa41379ab6 0x3a409086e082a3 0x172c55587088243 0x4821e8c66b0307)) (q (w 0x29fa090c0e91b1e 0x3a23ecc6610ae2 0x31407048158dc6 0x1a1c1e4871a9563) (w 0x340666b8c7e968f 0xf042fa86ad0e35 0x240c5a38e55171e 0x34044cb82211802)))) (q (q (q (w 0x27f431789f90dce 0x2054391807d1266 0x3a409089af13c6 0xf941ad8aa2902b) (w 0xba46a88c270aae 0x3a4391881513fe 0x27dc4f18625135e 0xf0c65748158242)) (q (w 0x37d674080e89aa3 0x1e343d787811c61 0xf8c1ca839b1b3a 0x27fc27582e9184e) (w 0x189440a8a031b46 0x24c418e89e300fa 0x4844d789f7138a 0x20563918d008f03))) (q (q (w 0x4ec37b8e1f0a55 0x33ec193851b042a 0x20541888b6f1732 0xe6c66d42158dc2) (w 0x210c3f44b6f8b16 0x18d42f08214984f 0x27f44998781029a 0x1b8c090824901d2)) (q (w 0x8560748121132e 0x340615086cf0655 0x36926d1cab501d1 0x29745418b9110b6) (w 0xf8c3f287e90fd6 0xba46d18a03072a 0x24c46fa89ff0c3e 0x26bc4fb89fb138a))))) (q (q (q (q (w 0x17d26d1c2150242 0x212432c87ef1a96 0x8841748d6b1922 0x17c46d48ddc9b4b) (w 0x19c52e8b391722 0xf8c72687e50fd2 0x19a43368c150712 0x88417487231b4a)) (q (w 0x35b461383e29b4b 0xba46d28a03072a 0x18ec31a89ff13f2 0x113410a8da30c0a) (w 0x24c407489af0f02 0x85609089f7138a 0x8523c0c1091205 0x1a62074c0e91b1e))) (q (q (w 0x1e471142158992 0x368e6fd83e2984f 0x36960848393066d 0x173a6d4c4a70831) (w 0x1242154ddd9bfa 0x4241c981a49beb 0xe4411283349bf7 0x35a411383389bfb)) (q (w 0x388e3dc87b50eae 0x38c625b84b30bd9 0x213c33d4ddd9bba 0xfec22b89c09caf) (w 0xac0704e7987fa 0x16242e74e8381c6 0x3a16117833e8b13 0x3502744c5a90a75)))) (q (q (q (w 0x30942fe4d418c66 0x20d44364e8b8bf6 0x3a3e27685ce9d1b 0x384071802b016d) (w 0x3a4639b86e08057 0xf3e1e7827f07a5 0x112a1e9c72d0dc1 0x1cec37d4e938996)) (q (w 0x3a5e2bc85309d2b 0x149a74cc56b0a55 0x325c0178e9b8d9e 0x3a7e42d86a89d3b) (w 0x33fa750c4c5088d 0x10843fe4cff8cfe 0x32f60278cbc8ffb 0x58a397c72f0dc1))) (q (q (w 0x172a751c343009e 0x3a342e74ea59686 0x259430d896c9d4f 0xfbc3588d7a9d53) (w 0x1ac660a86871a12 0x59a755c7291829 0x13c43554ead811a 0x3ac604484029d5f)) (q (w 0x3ace17684f117cd 0x14fc29e84cb0891 0x59275bc51f1d6b 0x2040e38eb98252) (w 0x19b420f85ec9d77 0x3af6335870e883f 0x3a9275fc39b0b16 0x13ec06f4ec18aae))))))) (q (q (q (q (q (q (w 0x3b1601a82129d87 0x3b1e0b0804d02cd 0xd40b383eb0659 0x10541094ec9805e) (w 0xca45f982129d97 0x3b3e28c85289d9b 0x173a768c62712d9 0xb3c66a4ed38b0a)) (q (w 0x1b8437b8b0c99ab 0x3b5e765852a9dab 0x310e1888c43148d 0x1ac276ccc730bdd) (w 0x136435f46b18a9e 0x3b7621085369db7 0x3b7e1be8575152d 0x1d623a6c5570e99))) (q (q (w 0x11e42998105021e 0x107458184c29dc3 0x17b2261ca570ce2 0x296a581c537157e) (w 0xd0419f80ff0432 0x3b8e43b86a494b7 0x1ff2772c4070a45 0x3b5c19447fd80f2)) (q (w 0x3b9e52b85349daf 0x31aa774c7fb08b9 0x31cc3854b7596ea 0x3bb60a08c829dd7) (w 0x6ce0d881b30329 0x2252777c1110a69 0x1364289845900f2 0x387a44ac3fb07fa)))) (q (q (q (w 0x3bc61968327062a 0xe543ae4ef38a52 0x25744104ef58b06 0x3be6343871e9def) (w 0x14aa77dc50d0ba9 0x1b544bb4efd882a 0x3bbc65886da9dff 0x1cec28985da9963)) (q (w 0x3c0e28689c09e03 0x17ea782c6e70e41 0x3c263458f078866 0x3c2e172836107c9) (w 0x2a02786c67f0e31 0x441fc4a818a2e 0x18b422d4f0f8036 0x1c0a788c3fb07fa))) (q (q (w 0x27c0b14f1386fa 0x3c5e1fe87d69e2b 0x18b47888e2f0db5 0x16d438f4f1180fa) (w 0x15d43804f198d0a 0x219452b8eee9e37 0x225644a8f029e3b 0x3c0e3358eeb0bd9)) (q (w 0x2d1a78fc6d712ed 0x1b5c4e64f218dce 0x132c29f4f2392ee 0x71c5ae4f258a7a) (w 0x39fe31d8e7e96bb 0x572793c5711619 0x356a794c1c70132 0x18d436e4f2b8e46))))) (q (q (q (q (w 0x149425285269e5b 0x3cc621e8a549e5f 0xf7a78bc6191e2d 0xb9c1f14f33989a) (w 0x3cde33485ec9e6b 0x17b279cc72d0db9 0xff47814f3b98e6 0x19ac79d8c6a9e07)) (q (w 0x1d043704f3b87fa 0x14e608885389e7b 0x29aa79fc3a5191d 0x145c29d4f41872a) (w 0x14ec02d853c9e87 0x3d1e21f85409e8b 0xe4c1f14f49827a 0x3d3628b8f449e97))) (q (q (w 0x1f42781c6131e05 0xe4c0d08f4f8f2a 0x150a7a8c1091b4a 0x15e42ea4f53827a) (w 0x3d5e03c81569eab 0x3c0a7acc6050dc5 0x8845c44f03872a 0x160c56e4f5b872a)) (q (w 0x1d0c4ef89a91ebb 0x1bdc19347438e56 0x3d7e293852b0d9e 0x150a7b0c3a713b5) (w 0x1b1c37f4f63887e 0x3d9e43286da9ecb 0x3d127b4c7d31b49 0x33243814f6b8d8e)))) (q (q (q (w 0x28ec572892a9993 0xc5428f80f09edb 0x146c29240f1824e 0x275400b8f0e9edf) (w 0x3dc616186be9e1f 0x2c2a7a3c1311e8d 0x1bb42aa4f738e7e 0x132438f45558b32)) (q (w 0x1b1c37d4f75898e 0x3dde24e84a10a46 0x27427bcc1cb0b81 0x18ec31789c11e2e) (w 0xbb427786a89e2f 0xe9c37089da9ef7 0xe9c4ed8f7d8e6e 0x3dfe28e8f44874f))) (q (q (w 0x39e27c0c6370dc5 0x18442f688471002 0x3dde24f8f769f07 0x39e27c2c2e90d51) (w 0x18744e64f8794b2 0x3c0c57c895a9f13 0x1ce44d48aaf13a2 0x2644370872313be)) (q (w 0xff43358f829e07 0xe543854f839382 0xba47c0895a9f17 0x3e343f78b9e9f1b) (w 0x3e0c4e88e791006 0xe9c4e489c109d6 0x1c8c4ef89911e06 0x39e637087391352)))))) (q (q (q (q (q (w 0x39e27c1caad0e1d 0x39e678189c11f12 0x275c781c63b0dc5 0x27c45d4f899cf2) (w 0x39e453089d69f1b 0x27140968b6094c3 0x29943a1857911fa 0x1b8439589df15ba)) (q (w 0x256c78b884510fe 0xe9c4e489910c7a 0x29844d48e7913ae 0x8843b043a78dc6) (w 0x142c05780e48e57 0x18144208f168e87 0xfec1fe807d0dc6 0x22e473c89d71322))) (q (q (w 0xe9e7c489c1074e 0x256c3b0c63d0dc5 0xe9e73c89d7074e 0x3c82420c4f90d81) (w 0x1c946a149918e4a 0xe9e1d38f6094c3 0x1922532c6d313b5 0x10cc2394d438492)) (q (w 0x132c26687189cf3 0x3c862c285ca9e2f 0x14f27b0c4490a75 0x4cc5b04f898a3a) (w 0x3e4618c83429f1f 0x5927c9c23704d1 0x4bc7514f958112 0x3e5e58a83469d47)))) (q (q (q (w 0x3cea7ccc7230dc1 0x3e644ef85830c0a 0x3e1c2984f3b8dc6 0x274431a89c109d6) (w 0x3e644ef85831e76 0x29941fe86e30c0a 0x1e644ed4f3b939a 0x273479d89d70da6)) (q (w 0x3cec62d89c49e77 0x3cec7be89c89e77 0x3df62b585229e77 0x3e1e2b5872714fd) (w 0x29927cdc2370685 0x58a532c9cd1e76 0x146c7974f3b805e 0x18d411f841907f2))) (q (q (w 0xff410c85f113a2 0xfe63028a65074e 0xc445f98cf319f5 0x275449486d512ee) (w 0x3c3a494c3d7074e 0x149479784cb0ac6 0x275628b853d0a7e 0x24a44d48a411dfd)) (q (w 0xc447914929874e 0x21141fc4eff874e 0x1b8c1fe8b9b103a 0xfe44ea89c487f3) (w 0x3a444e48a651e76 0x24a44ed8f9913be 0xfe477f834287f3 0x2e6478f43f9874e))))) (q (q (q (q (w 0x4bc0928e1f139a 0xfe653283a707f2 0xf6a494c7150b79 0x3e340b149d585ce) (w 0x3bfe3348c1494cb 0x8b271bc5a31c6d 0xf1c1a34f0f8f3e 0xfe478888b89e3f)) (q (w 0x3c8e048846e9e23 0x1a626c5c3c11b15 0xbcc5754699858a 0x8cc17b826a95d7) (w 0x12642a284789f1b 0x3e7e33f86009f3b 0x8a27d0c38311b5 0x3e8e2f685f10572))) (q (q (w 0x107a67ec4fb19f9 0x189c36d441f8c22 0x5c00d88369f4b 0x321a41bc8c90022) (w 0x140c00b4c878e4e 0x189c5114fa789ee 0xefc60a4fa98c2a 0x3eb608883369f57)) (q (w 0xd4c1434faf94ba 0x1bfc37d82a71f63 0x28ac0088e3a9f67 0x147628e8e889c77) (w 0x1a5e16884d50d2d 0x1f8a744c4b30859 0x327445d8089062a 0x160c2994fb582ce)))) (q (q (q (w 0x3ee60e3815c9f6f 0x3eee4a181ed19f5 0x31727deca8318b9 0x14da7dfcba91102) (w 0x2afe2108cf7157e 0x24c40908af91229 0x19ac63885ee8243 0x18ec31a8949127a)) (q (w 0x4842c186e30c0a 0xe2452d412183e2 0x24f44a484211a0a 0x18140f886370c7a) (w 0x55c07f8fba94b7 0x94c3d6878b18e3 0x181452d891500fa 0x1c1418881ef03e2))) (q (w 0x173c227853083df 0x295c3d588391bee 0x31c43c187890f1a 0xf5c2c1870500fa) (w 0x14b7 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,163423802475829895813851561988),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(21,515044718053547161499015979150),(116,815204864639705113),(120,968373436022988947),(126,89467447442462984099930120),(144,75263048677349655417479193),(155,9445881515601102094542),(163,963870386419859607),(164,633896030576466281221019943071),(168,9445881521099935162556),(180,176473294143496),(187,8117553784115428581533),(192,1661881595122647120),(193,572017632325910620),(198,1400689309610598431),(209,1589840494832894014),(217,8228238736214193266828),(218,67101249760377172994998414),(247,338959955113307729948397836904048139460633),(260,10773348927599370608644),(265,94569275629700),(266,1144046262788169902),(267,69822882484603316866179204),(276,10846928735012546469894),(277,10847144907794660253702),(278,10847144912193109417990),(288,819750800968704134),(289,1035927981531660455),(290,1035923583082487942),(291,1035927981531652230),(293,1445691218205073430),(312,1144034165945630846),(315,14794766160564486242338),(331,14093884489946423025695),(336,11275640973),(344,10551960975468025602070),(381,8892384591956164354210),(386,12617949347),(397,124258908332179),(409,2398355982998929981462),(424,1878035133500973082),(428,75564874335441879278280861),(435,12885893184),(436,262461726587306266396180365340),(439,8633927506343123763357),(447,72541747719780215866728457),(450,1053946228331790493),(464,1720444882952609823),(467,1491011),(471,9408893426020367302818),(476,8117513258317731070109),(479,9408893424920318804130),(487,1144019871287656606),(488,4685981958111478136924),(489,17114800353),(508,1253443),(511,887298196832829572),(512,896305396087570564),(513,950348591616016516),(514,124804368744580),(519,1459210814321369092),(520,1459221259950268420),(524,112163609419908),(527,1612350795918467145),(533,12027664488512367419398),(534,12027736546106405347334),(535,12027736550504854511622),(539,14430085321),(540,579421832775745762476176982148),(546,1035945575865450695),(547,963883583378350214),(548,1035941177416278150),(549,1035945575865442438),(566,1044949476249747589),(572,15053020595190753755202),(574,923326993851793540),(576,31132238211059700178690070),(579,31132238179530654026555414),(581,119860593524899),(589,129661279064764051601522700),(609,1022576860013884418400430186569),(634,2271892346101135253292025345753104),(654,140202431144134),(668,12617996332615760011289),(677,1860038329325281306),(679,633902378027499725314739052706),(681,1860056469454905366),(682,9408852908469007302810),(708,1585320400517718047),(745,1157548814124654728),(750,9445818456959444705440),(752,1884387),(762,140204444582076),(764,1860056471401144375),(810,226503757905968),(815,1639370194458083372),(819,131957301805228),(828,13503521126143398363182),(829,13503584177088541343790),(830,13503584176538181550126),(841,1144046262788341966),(842,1144046262788341934),(843,131957436235919),(844,1144046262788145329),(856,77380661380310025062752418),(882,140754200436967),(887,1148555905367113890),(888,62871559003799854209179781),(904,227053312335894),(917,314467903397401868480129982505),(919,17114800321),(929,72845344589573134576918664),(933,14351864145614343290884),(934,995365343147573310),(935,14499438098204019703812),(936,16712081639),(937,864726316384329765),(938,14352044302795457003554),(939,14942159955973048942596),(940,15089733908562725355524),(941,8633900484744554209430),(942,188574767759422),(943,1544791853705510950),(944,16712081577),(945,11843318661460032880688),(946,4685909895568966680646),(949,3350793),(951,3318029),(952,140202632290494),(954,3318031),(955,3350799),(956,3481873),(957,3547409),(958,7084274891259944075280),(960,7895918079571503816727),(963,3449113),(965,3514649),(966,3547417),(968,3547421),(969,3383583),(970,3514655),(971,3547423),(972,2040049),(975,3252519),(977,3350823),(980,2892073),(981,3481897),(983,3547433),(984,14499618255385133416482),(985,14352044320389790793794),(986,14610298719827390726178),(987,14499618272979467206722),(988,14905446625006743552034),(989,15089914065743839068194),(993,11252991316006586122306),(994,2531625),(996,3547445),(997,1860056469454905382),(998,3449143),(1001,3547447),(1002,14794766178158820032578),(1003,13208337187766832390185),(1004,140754603090125),(1005,130305551278245),(1007,120897230824728158263427102),(1008,112163609419941),(1009,80273342496803),(1015,3547457),(1016,3252551),(1018,3318087),(1019,3318111),(1022,314470925933311835585707712529),(1023,3481929),(1024,3514697),(1026,14942340130748496445506),(1027,756685010740740136),(1028,14610298737421724516418),(1029,80273342496868),(1030,900800198816596040),(1031,864771401797632064),(1032,1143994578694602878),(1033,1080944183911415920),(1034,9408961002554229432482),(1036,12987016795678822875185),(1037,3449175),(1039,188574767890526),(1041,963850593599782998),(1042,1589840493758914615),(1044,12950091770787864870978),(1045,819735405523927094),(1046,1035908187637710950),(1050,3514721),(1051,981897982155882520),(1054,3416421),(1056,77380144857964063741255856),(1057,3449191),(1058,3481959),(1061,269902968788186869195566759980),(1065,1008886589873487968),(1069,3481969),(1070,810728206269186100),(1073,4169450589554852831249),(1075,3449209),(1076,1482915),(1080,38884340957047103400135936313234882695),(1081,1153061708514468002),(1082,123708548333702),(1083,3137905),(1084,109959283810345),(1098,12102149603572746575897),(1117,99517749067913),(1134,1117012568181407864),(1151,711649014467035166),(1171,7268841412844082880644),(1172,77681749056007523851034782),(1173,1396163717603188767),(1198,238048428613654),(1212,210560637919254),(1224,140203907211423),(1225,572004985123102742),(1237,69824827285535),(1249,9408893443614701092999),(1251,1153058959466922157),(1253,1153058959668248780),(1255,9445813959956752916677),(1257,17181835484),(1258,11806208975238779445265),(1260,17181835489),(1262,1116972980930379896),(1264,77077654900915705845399702),(1309,1441187618913443871),(1310,1540287703718486089),(1311,1540287703919812687),(1312,12953510069),(1313,129204898652212),(1314,2892057),(1315,104465887043734),(1316,103366241099909),(1317,207262304419900),(1318,3468379737509561810952),(1319,3579060201952221798408),(1320,108313439240333),(1321,12618009843414641926169),(1322,1148536116574019782),(1323,3383639),(1324,2810185),(1325,30409761834184301184695832873399509017),(1326,3383607),(1327,1265545583842869270),(1328,77077913385040508634808479),(1329,279253415144636436),(1330,905323042850414742),(1331,2629913),(1332,1071984270166614182),(1333,1720444884228038718),(1334,72544293883936524698296489),(1335,8892344063958369771656),(1336,8486403092793753395252),(1337,1802459),(1338,154487692648470),(1339,423386195406536712),(1340,2056412),(1341,17181802716),(1342,1396163717401862175),(1343,140754603049180),(1344,140202162249881),(1345,3383679),(1346,689133764974657566),(1347,572008835561537558),(1348,14094508165),(1349,16845971589),(1350,140204444582108),(1351,8707854093673433071668),(1352,141303955062848),(1353,1013397337601654920),(1354,8633945526239057166495),(1355,140202498072764),(1356,34155880939183128199897108),(1357,141303955308608),(1358,2555846082063747991168796903096350),(1359,9998612718994336612418),(1360,869283249036984350),(1361,140754602918076),(1362,140202498072757),(1363,8117382627536096722968),(1364,2892087),(1365,3137889),(1366,210562987049040),(1367,16711999689),(1368,62870636662092569238446220),(1369,1148541614803034285),(1370,17114800360),(1371,140204444541129),(1372,999917328266420359),(1373,64987179143083960426365063),(1374,141295700869184),(1375,31133566520765789206003734),(1376,140754200109225),(1377,1148518522441425049),(1378,3579091736498750930966),(1379,436900847076171846),(1380,8560329705973257527465),(1381,176478126587996),(1382,176478126587984),(1383,29319919473864323361112112),(1384,1724931989905834064),(1385,2287643984011888607240),(1386,14094541001),(1387,140754603049148),(1388,77380144655278989489987729),(1389,14362288214),(1390,1720444882952658999),(1391,3137857),(1392,140202833838268),(1393,1008872844031746144),(1394,2629943),(1395,571992890495336486),(1396,140754200436937),(1397,8633945523490613698722),(1398,14765629641),(1399,9445818439364976648352),(1400,9445818456959310438560),(1401,7464798319496271834376094674976816),(1402,1040442026653720711),(1403,3023207),(1404,16711753897),(1405,226505905651792),(1406,2150158270771006118241827568320546),(1407,824256599686299783),(1408,12617949331),(1409,33249297426092078395867158),(1410,9445818439365111021737),(1411,7933005284632488460420),(1412,103366241132713),(1413,1153058958325850293),(1414,1802455),(1415,633902377769060654100006641829),(1416,1153058958325751965),(1417,77379886522458047245566114),(1418,175934678769712),(1419,38386973864503723826798623),(1420,1720477),(1421,194068164886576),(1422,3579091732649453535280),(1423,1153027619626959008),(1424,3416373),(1425,1153054009516851357),(1426,968387732626989206),(1427,13758963869),(1428,1080947481573662744),(1429,12282405021),(1430,855784546259771542),(1431,210560839303216),(1432,725165861937872926),(1433,127554691555464),(1434,1761373),(1435,544992733879042096),(1436,3383655),(1437,116010759012502),(1438,905316444773875824),(1439,17114603708),(1440,227055460081686),(1441,194070111248406),(1442,436900846740570134),(1443,9445881521099398045855),(1444,9371635123209427206198),(1445,572010484829126678),(1446,8892235973167320187016),(1447,1040445326731427912),(1448,170978420703292),(1449,227052842434582),(1450,13422362677),(1451,13423247432),(1452,14362001461),(1453,14362771542),(1454,905310946544763025),(1455,175933739245628),(1456,14899929238),(1457,1157549363880935602),(1458,1720497661725384759),(1459,1396185707835744294),(1460,226503757905980),(1461,571992890830938150),(1462,2629929),(1463,4685968444011913281567),(1464,10200981528),(1465,12080840728),(1466,1544804498760589406),(1467,210562785665094),(1468,1441221704109391903),(1469,227055460081734),(1470,3449161),(1471,31435650401713008532815880),(1472,1117014218254172280),(1473,31435650401713008532832264),(1474,140754603065566),(1475,3137847),(1476,572008833883758630),(1477,1260140484443277427039725808427555305501638662),(1478,17614360195764927671581866039235985412),(1479,1053946228801650850),(1480,3449129),(1481,279807093712985176152765308945),(1482,14094499972),(1483,1053941830553813154),(1484,12282405028),(1485,1540300898059345990),(1486,120410952949917),(1487,1441221704109449264),(1488,194072325898302),(1489,572010484359217183),(1490,572010484359241759),(1491,1126024165750956215),(1492,3514711),(1493,2810167),(1494,210019539738718),(1495,89464680070535919931039782),(1496,63476206507170135196876932),(1497,1585329197751713865),(1498,3579091739246523301948),(1499,1585329197751697481),(1500,572010485164728390),(1501,999917328869679127),(1502,188569935462422),(1503,2695465),(1504,279803768023161519357078847496),(1505,153941761531912),(1506,1585329197751713809),(1507,14647012050793696116740),(1508,1153027620096827559),(1509,99135643779503741924089881),(1510,1261030437330010129),(1511,63473212942080005791004769966870593570),(1512,8634116676220916129926),(1513,103366375415972),(1514,70730683680981960566825122),(1515,34155733401264832295149588),(1516,99136086609449551411879961),(1517,31435650392705809278074888),(1518,99136086640987943144570948),(1519,99135754459968184181399577),(1520,131948442361897),(1521,8633945525140149616802),(1522,3023201),(1523,34156139369260889183748144),(1524,141303955308644),(1525,141303955308656),(1526,75566055071195379098968221),(1527,9408830389920510238877),(1528,89464680070542517336350758),(1529,12148162733),(1530,180871340670984),(1531,180871340654600),(1532,900799097895395409),(1533,154485746286640),(1534,756683907134595081),(1535,1002751380351690879196421210116),(1536,2398324448454548594696),(1537,4888640140543552128204156771229841),(1538,999917328870793417),(1539,31433842382079911780335624),(1540,391851654179504150),(1541,7895855029175781105673),(1542,1261038134985170951),(1543,2398346971949840908308),(1544,2398355979149095649300),(1545,11437373174605322436639),(1546,140754603065534),(1547,6715326459403781218327),(1548,1261048029516038149),(1549,1261048031395127301),(1550,12214255669),(1551,12215287862),(1552,12885426229),(1553,12886376512),(1554,136904701436071),(1555,99135754568056224505602065),(1556,8633891473697411489926),(1557,176473294159880),(1558,2398346971949840908296),(1559,1261048030589820950),(1560,9408965508355497320607),(1561,1261037034399662085),(1562,8117414157133750182035),(1563,18777455051249496808386898365258080264),(1564,1720444883153960991),(1565,9371909852130196578344),(1566,137454121574547),(1567,176478126571600),(1568,3579082725450198794288),(1569,104465887043719),(1570,31133566412661804285370376),(1571,9187564047075007660208),(1572,7084261340878643585047),(1573,1286291),(1574,176475777458198),(1575,129207515660374),(1576,110512261300377),(1577,1441187618913329169),(1578,1802309),(1579,13577871053491706593328),(1580,13614165527149926465544),(1581,1761476),(1582,1720444882482896927),(1583,34154847844943360432480276),(1584,89464679944432381115809817),(1585,963859941059395735),(1586,103367843513964111937658905),(1587,140749636509869),(1588,62870636662092569238446216),(1589,1720444884228038750),(1590,17613853160286055090968586459025743899),(1591,14130714927699528908848),(1593,3137895),(1594,1144019871287582878),(1595,963857191877664901),(1596,8117414164280642871441),(1597,77077839598069161934553250),(1598,1013428127752904902),(1599,12617965749),(1600,14094499987),(1601,14430027926),(1602,9150553435095270719608),(1603,1148555359033999519),(1604,109413689344135),(1605,1144046262788087982),(1606,34156213174255431560249392),(1607,1396149973036556313),(1608,34156213174255431560069158),(1609,69521019978091384634785926),(1610,15200626083974682902576),(1611,815249399827603589),(1612,38387453524891684802379814),(1613,633898146528692006745246269599),(1614,110511657263237),(1615,1071983720075149383),(1616,70428452356703584127434902),(1617,100617259638807),(1618,14093983877),(1619,77380661294718541928775838),(1620,77379886400860856299806865),(1621,71937838568131166416920721),(1622,16845865141),(1623,1040435979809603759),(1624,4464580488032411901977),(1625,207264250781718),(1626,633896029395852146353091379345),(1627,140753327890620),(1628,210015244132399),(1629,8855401035659521876039),(1630,1044962122310688903),(1631,77380661366797577248817318),(1632,124807187701924),(1633,12101951378660031799304),(1634,99136086640974748669059080),(1635,15235195044),(1636,9445746396615486701728),(1637,1067447680156934276),(1638,5030626909475928572693020187893799),(1639,131949516365865),(1640,1040432131183132807),(1641,9371810781190369296534),(1642,131403921899695),(1643,77380661348760087988445346),(1644,100617462079638),(1645,4685968442362645954608),(1646,314470925933343356385992605744),(1647,75868729081302725938135190),(1648,963870386419851397),(1649,314470925933343356385992605737),(1650,314470925933311831188466696223),(1651,100616455241791),(1652,111225861386506744800010288),(1653,1148555358832672879),(1654,1148555358832025663),(1655,1080943079768596521),(1656,1724914395572043824),(1657,77077654900917355112841366),(1658,8117414159882596360325),(1659,13208332683068834390054),(1660,572004985794191382),(1661,76775423486547194581106838),(1662,71939277553794800009076881),(1663,77077913385045457242562722),(1664,950362887616266381),(1665,1080943082117406761),(1667,1843410),(1668,1053948428361777314),(1669,8855301925678172479529),(1670,100616052662425),(1671,77380661380303427791585442),(1672,1080973869852729385),(1673,9445818439364506919072),(1674,633902377769191254640641196191),(1675,7896021713497137275014),(1676,8855473082259450224692),(1677,1144014365272825887),(1678,574464933503090080909326614660),(1679,99517749076101),(1680,100617462030469),(1681,1080962874736451636),(1682,1144046255204147305),(1683,1080963974248079414),(1684,1144024264971591785),(1685,900806795013726238),(1686,109959283875945),(1687,900819989153259574),(1688,1080990362527146085),(1689,9445881516150522347727),(1690,120957151789188),(1691,7379517371482253041727),(1692,12080586852),(1693,1474681),(1694,9445858997603434987730),(1695,900818889641631796),(1696,9408924972110828724393),(1697,1117020816129196073),(1698,115461677079162465094197310),(1699,118211593429015),(1700,227057674731582),(1701,175934544551984),(1702,8117414168679226278045),(1703,99136086640987943144554504),(1704,1040432131183337631),(1705,1720444882952527919),(1706,131957301805221),(1707,131957301944485),(1708,968389381894357087),(1709,140754602934462),(1710,13577880128860883583024),(1711,140752253845685),(1712,12617998517),(1713,8633945523490613641361),(1714,1144017671592853558),(1715,1044945627757215825),(1716,119988322814686348131360772),(1717,13208364209916567019561),(1718,108203546837467972772487209),(1719,154487894032464),(1720,1720444883154198590),(1721,123314603042287727034376258),(1722,77077913200374231879377041),(1723,990898033511088249),(1724,111225344864159682825683021),(1725,140203571814588),(1726,210022760964190),(1727,235851754471504),(1728,3579091732646768836616),(1729,1261023840260128773),(1730,77380661164111953040498845),(1731,12214804534),(1732,140203907727582),(1733,77078245219249011094184093),(1734,1040449725516660871),(1735,2040001),(1736,10367538587771379154952),(1737,1441214007528095785),(1738,1657386792460812336),(1739,8781690634858913194150),(1740,968373436358566035),(1741,16846127300),(1742,1069618581506773910340428619824),(1743,1153061707239055519),(1744,99135754491495030974652441),(1745,108210667240147475707183151),(1746,1396151622303997977),(1747,1396149973036507155),(1748,130305551278212),(1749,869295345343127702),(1750,4685896368825488072733),(1751,74961333785352945877303326),(1752,136347026006057),(1753,1585336894333083677),(1754,49187399129987718660769329979488239622),(1755,869299739899117598),(1756,131957301944492),(1757,9445858997602360983724),(1758,1657386792460812368),(1759,77078171589914098054824056),(1760,17114800369),(1761,122105418783587037975224354),(1762,1153058959466799292),(1763,140752253845691),(1764,1720413),(1765,1761437),(1766,1053962173398220900),(1767,15053047628335000698926),(1768,140202632290463),(1769,887303695062114436),(1770,17046683769),(1771,9150589481488032718968),(1772,77077913385040508769181858),(1773,1261038134314082312),(1774,13209454081026391023695),(1775,1148536116574019785),(1776,9445881519997537714296),(1777,1794258),(1778,67962582286406772106685809587392741382),(1779,1148554258851373176),(1780,74961333861926786544353400),(1781,131404324577447),(1782,13208440776058102145094),(1783,14430052485),(1784,981897982156210240),(1785,1396146124343336982),(1786,12027664488512367419431),(1788,1612345848115683335),(1789,86441664383096057816621070),(1790,1396172513696210991),(1791,18858582120),(1792,980480551227314684194674253890),(1793,1153061708178661557),(1794,106115154485412),(1795,9445881489759759950000),(1796,144295177675538914102297893818098975293444),(1797,8892375605650314944687),(1798,1153042463839396004),(1799,210015244607582),(1800,1720444882952659003),(1801,141304357847104),(1802,141295700803648),(1803,19932323944),(1804,14765711556),(1805,1720568580225638479),(1806,163423802475829896913564516356),(1807,108312969494662),(1808,1261048030589820948),(1809,3456759802610970293228846661400988420552146948),(1810,1085497813599821956),(1811,544758600885731275451612602376),(1812,89464348029139843910148101),(1813,544992731194376212),(1814,31433842382078812268691464),(1815,3088713),(1816,1612345848116158543),(1817,99135754586070623149162501),(1818,1720444883154100286),(1819,1153061708514468047),(1820,1153061708514164909),(1821,1080983771162443888),(1822,193528475689054),(1823,140203907580092),(1824,855784546460033047),(1825,968389382498754719),(1826,140203907260589),(1827,981902380337037398),(1828,9445602263833748308127),(1829,572008834085142576),(1830,31434469665959508711882760),(1831,8892375605648435830950),(1832,1148548762098712766),(1833,238048629997628),(1834,633900866870225203179308826786),(1835,14462814868921438027822),(1836,67103316034419602213765266),(1837,122060220711062),(1838,122060220317767),(1839,571992890495336470),(1840,8634058124478226432197),(1841,4259615213975922570278424086425014243451830306),(1842,1053962173666672840),(1843,1396185707835744278),(1844,1130534363924848806),(1845,2941239),(1846,122408425186410819356295234),(1847,119688342092277903713206338),(1848,238048428613670),(1849,227057674862654),(1850,105785658223679725256687646),(1851,70126220951332925597876358),(1852,8560329696078257004680),(1853,8228216240753963761694),(1854,1121528813869580400),(1855,140204444623049),(1856,16712081640),(1857,7674638256168252850309),(1858,855784546461147305),(1859,3712121695556710948919719785340936),(1860,12027736547755672788998),(1861,1121527164670107874),(1862,3088737),(1863,1585320401457192977),(1864,2040033),(1865,1035950524204638342),(1866,1126032413833306332),(1867,188031454339142),(1868,1843396),(1869,1605811),(1870,815239503753060485),(1871,15680241429891131244592),(1872,963885232645791878),(1873,100617260572807),(1874,436900847076171798),(1875,207264452165712),(1876,1080956277666684968),(1877,140203706032318),(1878,87971199066245),(1879,111225344855152483302244369),(1880,63778253305456582278062212),(1881,34156139369260889183625233),(1882,8486470663288422318214),(1883,8486470657787508711558),(1884,720663361822457991),(1885,87421443252359),(1886,14093884491596093440062),(1887,115457101755155197662339103),(1888,995348850271772694),(1889,62569327548887949571621000),(1890,108313439436965),(1891,10738671751),(1892,9482513769128321556613),(1893,905331838540906661),(1894,99517749067908),(1895,14765744324),(1896,8855193826645483528232),(1897,1585320400987488287),(1898,16711868605),(1899,8117472715475053281448),(1900,1724939137402593318),(1901,9445818464107209556049),(1902,12618036868861838041110),(1903,17114341533),(1904,465523892125557326400555437714272176775172),(1905,14130714927699797540944),(1906,14765670469),(1907,227054990180374),(1908,15200585535083281694728),(1909,197370860912702),(1910,118210789040263),(1911,1540278906014588953),(1912,108314513285254),(1913,990907379360374918),(1914,12655038445049581412407),(1915,188570405363734),(1916,9445881516150320775343),(1917,9445818456959444811977),(1918,14765596805),(1919,140754602672239),(1920,8892344075504718184593),(1921,16712081609),(1922,140203706269886),(1923,8781695141208057831625),(1924,9408884439714182586569),(1925,1441214007528038445),(1926,9445881521099398504670),(1927,14647174191377277050886),(1928,66525352976425),(1929,1153051261744455837),(1930,110512261243030),(1931,1153061709118300359),(1932,9445881516149314142367),(1933,137454792704157),(1934,1697904892972556313),(1935,9408663734191356371094),(1936,1585320401323089951),(1937,7674750867053080617093),(1938,118211594543254),(1939,1761485),(1940,761195758468907153),(1941,140204444467390),(1942,140754200355017),(1943,1720525),(1944,1148544913002610895),(1945,292768064666525718),(1946,1441187619047546897),(1947,1612420065218322502),(1948,140204444549345),(1949,108312164221061),(1950,16712081633),(1951,1396185707164459033),(1952,14093884491596093202487),(1953,14899929286),(1954,122060220809351),(1955,999917328669024391),(1956,999917328669073543),(1957,1441187618577842207),(1958,14899929223),(1959,2547999),(1960,3468280650071825137689),(1961,8191322758108935348359),(1962,1153045214430625887),(1963,1261048029516054545),(1964,2039913),(1965,4685936917165254303785),(1966,14093884482798926438455),(1967,17248583861),(1968,69521425950599287018160262),(1969,8191322758109539254407),(1970,140752254034108),(1971,27649843304),(1972,1950094376470568985),(1973,138003609215111),(1974,391848905736118303),(1975,1802387),(1976,77380144857966262831538351),(1977,1126023616666280117),(1978,1153061706366836926),(1979,17181581517),(1980,628941550262556261794629034137),(1981,111225344864159680946511889),(1982,15101214916),(1983,122060489285767),(1984,16711999657),(1985,4685968444013859700798),(1986,111225344864159681416273961),(1987,17114693857),(1988,122060489285782),(1989,1720444884026400823),(1990,8892375605646892277896),(1991,122060220588185),(1992,100616455241875),(1993,8560329682331811217544),(1994,905311496300576903),(1995,96720817879233314876301360),(1996,2089209),(1997,1040432131183288470),(1998,123314455468334038047637570),(1999,9408924972660920205478),(2000,864795044451188764),(2001,886453928013460628651850924038),(2002,206716307120201),(2003,8634089656273023344775),(2004,1080990362527146057),(2005,77380661366799225509478562),(2006,1396163717401862169),(2007,1860034479021023257),(2008,8633936517940425097378),(2009,77380476881336393859973282),(2010,7416406361533509214243),(2011,1540300898059345942),(2012,716156463458951304),(2014,1860056470931382303),(2015,1544804497015447583)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742721,get4 s2742721 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742721 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe2449e8237067d 0x20bc541870d18d6 0x24544a484eb0b9e 0xc440f78a5b1d02) (w 0x24b20f7c3d70b06 0x2e5a090c1ef0242 0x250c0f6833f045e 0x3441f041ef8622)) (q (w 0x34605d8171030a 0x5c62c18bad03dd 0x11e43c7877701a1 0x124425c85470faa) (w 0x1c00285cf0b96 0x2504492827504e6 0x1e5c41a81a50342 0x162c44188810fde))) (q (q (w 0x24b455f893c800b 0x18dc2c98939000f 0x50413589310c82 0x34607f81f1009a) (w 0x7c43208637000d 0x24d40028170800f 0x164c00386df0e6e 0x1f8c09c89311272)) (q (w 0x1607f8d2101a2 0x24b2003c12101d1 0x222c0f484ed1f6a 0x2e6445d803101be) (w 0x4943f18ba509b2 0x24d400388ad025e 0x1448a8b2b1d22 0xf1449088f112a2)))) (q (q (q (w 0xf0c16382cd0586 0xe2418883b119b2 0xc440f68943172e 0xc426c80de800b) (w 0x2e940f482c90582 0x325c5c78b991176 0x23c43f18c7f1656 0x1c456812b024a)) (q (w 0x1cdc39c89351242 0x291c188833f1886 0x7b440a8951122a 0x1b8400281ef1286) (w 0x1f42108a4e800b 0x3461d88e84800f 0x24e2090c14115fd 0x7b64a681718da6))) (q (q (w 0x42c67c4005800a 0x9ce2bc853283df 0x56213ac7f110a1 0x15ac58643e180ee) (w 0x1f3c42285ee8973 0x1f8e36783288f1f 0x222e2b686670df9 0x3d9a456c61b1271)) (q (w 0x7c4478cb6714ba 0x25244908951115a 0x1cec39f8727129a 0x1b84002891d0e6e) (w 0x2532456c171129a 0x30520b8c1710dc2 0xd6c38049158cfe 0x1aac59b85570cb2))))) (q (q (q (q (w 0x249617684f10ba2 0x24b60b8873903d9 0x2506535866b1db1 0x1c8c0f64a5b83e2) (w 0x145c5e8853a95ff 0x160c4988aaf1e9a 0x250c0f88b890af2 0x22b449a8005123a)) (q (w 0x1d241ca8a5b127a 0x22b4002891d12a2 0x2bfc490869b02e2 0x2542456c92d02e2) (w 0x1c944a6892111e2 0x22b44a487350e7a 0x5c4002891d03e2 0x181437181ec800b))) (q (q (w 0x2e1c3854005800a 0x35620f6c39502e3 0x8cc72741f18836 0x17f42668446915b) (w 0x210248ecac911e3 0x10ec2ff48418d0a 0xc5c19f49218472 0x12bc1548666925b)) (q (w 0x1fc3b58d729263 0x24d639b86dc8ed7 0x1600286d71231 0x44448ccef51f6d) (w 0x160028938927b 0x26449cc2f518d1 0x15ac7b28d069287 0x253626385de9293)))) (q (q (q (w 0x199a4a8c0ff0a65 0x36741f14a5b853a 0x198428486c295ff 0x2f462b68cc8972f) (w 0x22e2638cc7318d5 0x1c9448a43f987f2 0x24563988d329173 0x35d22f8c6090be1)) (q (w 0x22541fc4c97861e 0x33263198f8c912b 0x22b267cc64d1f39 0x158c53948ad8c66) (w 0x34ce3098d6c9a0b 0x3ada6acc6071bd9 0x1b9c0a84d6d8026 0x2c3e3948b0e82a3))) (q (q (w 0x85a439c73110e5 0x193442542178016 0x153e399854e9097 0x1ac2261c5910985) (w 0x2fcc76b46b18e66 0x16ec24185be9aeb 0x16fe3068d6a8b77 0x542640c51b1901)) (q (w 0x22c10b41518e46 0x130e26e84c2842f 0x35ae30b86231425 0x37b64b7809d1149) (w 0x2ffa6fbc20b1c09 0x2c425ffc00501ee 0x66a727c57514f2 0x3ade3818e819262)))))) (q (q (q (q (q (w 0x1b0a76bc7271709 0x2c42361c663060e 0x1c0a2b3c6e90ace 0x3b6620c8b11894e) (w 0x14d2287c50f0bbd 0xcd27b2c421020a 0xacc2f74f678696 0x149c79787e09f1b)) (q (w 0x3ed621085ec9f3b 0x8527ddc11102a9 0x285c6e64fc1858a 0x3f0e37386d09b9b) (w 0x3f1633183810e05 0x3f1e2b0856d1b99 0x1a1c1538fb31a1d 0x19846e68599170a))) (q (q (w 0x38dc7e38ae10df6 0x343e373893b142e 0x20427e3c1050a65 0x28e27e4c131024e) (w 0x108429a4fcb8da6 0x6f40df817c9f9b 0x45c19c41bd8376 0x82614582089f9f)) (q (w 0x2afa7e8c12702c1 0xde41964fd381fe 0x14a27ebc20f1fab 0x16145014fd98832) (w 0x160c4894fdb8b16 0x27ba7edcfdb1206 0x34b66968a190c42 0x1c82222c44500bd)))) (q (q (q (w 0x46c7524fdd8d1a 0x1b4c4cd89f7120e 0x285c3698a2e9fbf 0x3f8e7ed8fde9fc3) (w 0x14ca7f2c6d31409 0x3fa608d8fe78b26 0x214a7f5cfe5141d 0x214a7f6c1290246)) (q (w 0x3fbe7638c511902 0x3e727f8c3eb0dc1 0xc9c19686cf15f2 0x3fbc7f28a0f1fe2) (w 0xa5c55e4fef9fae 0xb4c41786691506 0x1bf41eb83e90b9a 0x16143338a3509e2))) (q (q (w 0x22944888a01169a 0x14c02c8aeb050e 0x26940ed81c90262 0x2be46288163145e) (w 0x10641ff8557013e 0x82c79785270a4a 0x1b2436783150626 0xc9c1828c7f065a)) (q (w 0x28be7f78fd706f2 0xc9c7788c5b1a2d 0x58c0e4805906f2 0x3fc67ea825902ce) (w 0x199c0988d7b1fc5 0x21c5a681c902c6 0xffc20c85571d8e 0xc5479785270a4a))))) (q (q (q (q (w 0x3f5c1938c7f0d9e 0x82c0f98a2f1fde 0xb4a517cff11faa 0xde45174fd58cd2) (w 0x180c3298c7a945f 0x13c427689ee98f7 0x25364a685d89faf 0x31aa7f1c7231709)) (q (w 0xa947d84aad955a 0x6d40ca8197059a 0x11408f4195836e 0x1c3a08fc337066a) (w 0x46c19d41b598de 0x105479141b7874a 0x1c262c68708854b 0x14ca637c10b1fcd))) (q (q (w 0x1d722c7c10b0b1e 0x1fe42164f239a36 0x16342c88afc9f63 0x1c9c6cf4fe7800a) (w 0x3fc636585289fdf 0x172a7f9c10b02ad 0x2f3a7fac5cf0922 0x146364bcf800a)) (q (w 0x2e360028b8c98db 0x1d2a5c5c0051715 0x143a7474b800a 0x1d6600287588e9f) (w 0x1d5a5e3c005178d 0x143dc4757800a 0x1eee00287ba8f73 0x1d523dac0050f69)))) (q (q (q (w 0x143d84755800a 0x9de00282768f63 0x2bf2731c0051cc5 0x146e14afd800a) (w 0xda600283689b87 0x22704c0051c11 0x1470e4009800a 0x35a60028d689c3b)) (q (w 0x3b82711c0051c45 0xe6c1ef4005800a 0x30e61cd8c389dc3 0x3fde3ab87a10455) (w 0x3fe64cd86091339 0x16f23eac7d5104d 0x209e29f84cb0a9a 0x108c33c8bc710a1))) (q (q (w 0x214651e8b9b097a 0x3fee27a82e315f9 0x30e4729ce531105 0x181c64c4c398736) (w 0x1d2c3b34c998cd6 0x1d5c3cd476780fe 0x3ff627586a88f37 0x6c008801710a5)) (q (w 0x1d6423c4fff9416 0xf941c58dc2a003 0x107422b500387be 0x15ac460500589b6) (w 0x15342688836a00f 0x12ac3948eab1ab6 0x40261bc8d7b154a 0x3f7a805c563106d))))))) (q (q (q (q (q (q (w 0x2a9429685570b0a 0x40241dd88ab076a 0x401e5528fdfa00e 0x2e142a685af106d) (w 0x401c37088cca01b 0x12ac394900d117e 0x401e1bc8d7b154a 0x1ca43708fdf1199)) (q (w 0xc5472c4fdf954a 0x3f7c45f83250d9e 0x35ec15190070e2e 0xebc1da83bb06f2) (w 0x1c5e46488af2012 0x6ae0cc81ab0335 0x99a588c4a51621 0x66a7efc26b005a))) (q (q (w 0x2f52803c2a9054e 0x110c2ff4bd583ea 0x15ec40450098472 0xacc33c500d8b02) (w 0x40461df8720a01f 0xe4c19b8ae51475 0x404e028844695cb 0x3b1c1938ef11d35)) (q (w 0x20243f8842ca02b 0x3d4e2218f52a02f 0x3d8280cc2210669 0x17ca7a6cf4d0a2e) (w 0x91419f501b9cba 0x407e1108254a03b 0x4072810c6d7130d 0x115a80ecc430622)))) (q (q (q (w 0x290c19f50238842 0x95412b82190406 0x40960888b529487 0x261a661c07d1985) (w 0x1d647d8502781d2 0x40a63698dcc9f63 0x313e486812d189d 0x6f2815c1170a65)) (q (w 0x156009805900aa 0x397a816c0590481 0x44472f502f8236 0x160c77a8536a063) (w 0x40d61888ecca067 0x1f9281bc3890e35 0x39c443747cb8f96 0x40e659d853c9ce3))) (q (q (w 0x2bf281dc12b0689 0xc4419f503d8722 0x410609f8344a07f 0x410e1ae83610f75) (w 0x9a2822ca571479 0x2d9a823c093041e 0x412643787d30442 0x412e1c480ff068d)) (q (w 0x4136214811d0a69 0x2682827c10b1499 0xe6c1ca890d2082 0x4b42a050418712) (w 0x414e3dd8854a0a3 0xf9202ec05d0891 0x2d447d65055863e 0x160c2758aac96a3))))) (q (q (q (q (w 0xe544bc870ea0af 0x3f3282cc5830222 0x1d5c3d0505b94ae 0x17ac5c4505d9f46) (w 0xe5482c85832066 0x15e47a650338222 0x417e2c58aac9e9b 0x418627585830b8d)) (q (w 0x17bc38782192081 0x20bc820cb391506 0x18142428f4d0b9e 0x415c4fe84eb0cd6) (w 0x1cdc5058d8f1372 0x28ac3708f991466 0x288432089ed0c7a 0x25ae371896b0c6e))) (q (q (w 0xf92515c7991455 0x40748104acb9596 0x416466d89a10712 0x25ac17482490502) (w 0x19ac50b8d8f1372 0x1b8c31a8a211456 0x160c1e84f4d8b06 0xd1402a8244a043)) (q (w 0xe5448689a10256 0xd6c6718ce50712 0x232481085570e02 0x28cc2db85831e9a) (w 0xa0432b89fd1f32 0x19442448485050a 0x170c4b582e90492 0x28845158d8f1372)))) (q (q (q (w 0x409a02ac6e30c6a 0x16de2968a170dae 0x172c2ab8d4b0e01 0x195c82087e5105e) (w 0x3e64519866b0ca2 0x28ac17486351442 0x154371860512d6 0x6f2328cd8f1372)) (q (w 0x5841e681c7019e 0x2ae429e851f1926 0x15e42c5890d025a 0x28cc2db88c90ca2) (w 0xa044a380551f32 0x9242448485050a 0x1b8c31a8d8f12d6 0xe242bc8b1c80ab))) (q (q (w 0x194c3918c151fc6 0x25ac51584eb05d2 0x1544f68d8f1372 0x36743d78a42819f) (w 0x160c4d08b1d0712 0x1f427582e92062 0x1ebc3f58afe837b 0x6f407442818f56)) (q (w 0xa0412b8203130e 0x27b403e860509d6 0x33c5198a1705d2 0x363c4dc896b0dc6) (w 0x261a0deca2b00aa 0xd14523821917e2 0xe6c4d0890d0256 0x363c4dc8389072a)))))) (q (q (q (q (q (w 0x6f44648a2b12d6 0x27f2142c0cf1466 0x15e42c1858b189e 0x232450b8285163a) (w 0x33c5198281037a 0xba402a89ed09d6 0x363c4dc8a2b12d6 0x2bf202ac6e30c0a)) (q (w 0x282a067c65d0cb6 0x2b7202ac0551d22 0x5a41f241bd965e 0x10845bb8c6a82d3) (w 0xa166788a6a8503 0x2202bc0570891 0x160c29c43cd8052 0x12260148e1c890b))) (q (q (w 0x14e6210858d0a61 0x16de0ff82df04ad 0x194611184290be1 0x174202ac0551fc1) (w 0x194e270845f092a 0x1cc034874f0f7d 0xe3c385465785e2 0x232625985308f7f)) (q (w 0x1d5a279c07709e5 0x117a486c15900e2 0x43c3ac494780fa 0x106c298496b820a) (w 0x1aa414786a4930f 0x268665986da851f 0xce24dcc4990d49 0x1e724f6c111007a)))) (q (q (q (w 0xe241ef49fd8f62 0x27f64fe822a9417 0x285e1cc838f0f71 0x572510c3b307e9) (w 0x2a0c63548bb9176 0x28ce08e8bc69457 0x290e15a82bd0bdd 0x171a525ca4b0db5)) (q (w 0x43c0aa4ab989d6 0x12d43544aff80ce 0x169c7f74b1d8982 0x2fc608e875896ef) (w 0x25ac3ac84290a69 0x28146878a1c989f 0x11e42c68e109927 0x338e74485309967))) (q (q (w 0x3532687c3c71171 0x3e827a6c3830ade 0xab41164fa186f2 0x357a7f0c25304ae) (w 0x28a27f7c3790e7e 0x76448250218d4a 0x82412a41d98386 0x29044cd420984a6)) (q (w 0x1c2c2f5833a84a7 0xd841038320a04f 0x26545618900840f 0xde439f83f6a083) (w 0x41961748d94a0c7 0x1c5e4598717119d 0x17fa66fc05519bd 0x2eb41f85067847e))))) (q (q (q (q (w 0x2eb65d68340a0d3 0xeac1d881f5050d 0x41ae02a83410686 0x9e010802704ad) (w 0xc82836c3110685 0x180a837c1fd06c2 0xecc1f850718d06 0x41d605f805ea0e7)) (q (w 0x248a83bc34b0e19 0x15460a8fab076a 0xed449183bea0f3 0xb643da507b80aa) (w 0xe5c3da42e185c2 0xaec05e507d871a 0x41fe0e588d08577 0x420639d873d1361))) (q (q (w 0x2842841c3b50ee1 0x7d419f50858e7e 0x1c9c4d8508783ee 0x42144df50898e52) (w 0x29c0c55085a112 0x62e1ad8af2814f 0xcda844c68d1dad 0x6241ef508b822e)) (q (w 0xebe02a83aea11b 0x21c2143c055050d 0x15454a487180aa 0x2c3e02a8b0e952b) (w 0xe123adc0550eb5 0x1541b7438580aa 0x2f8e02a8be286df 0x326a614c0551851)))) (q (q (q (w 0x1541df4c9b80aa 0x32a602a8ca8877f 0x34220a4c0550291 0x1545c74d0980aa) (w 0x345602a8d14971f 0x335a67dc05519f5 0x1546794cd780aa 0x278602a89e099e7)) (q (w 0x32d2008c0550021 0x1545894cb580aa 0x358e02a8d629627 0x6a00bc055002d) (w 0x1544e1401b80aa 0x300e02a8c029387 0x29826ecc0551bb1 0x15472a4a6180aa))) (q (q (w 0x399602a8e649cab 0x1ac2730c0551cc1 0x15417d46b180aa 0x205602a881485f7) (w 0x33fa2a7c0550a9d 0x15421c4cff80aa 0x3ece02a8fb28873 0x2baa7d5c0551f55)) (q (w 0x1547d34aeb80aa 0x65602a81949f4f 0x2f52808c0552021 0x37444c6405580aa) (w 0x36d25eac8f712ea 0x74445542918522 0x2172550caa11182 0x4ec1a24db58022)))))))) (q (q (q (q (q (q (q (w 0x423e17486aa9ba3 0x4042848c3910f71 0x401c3334cd599aa 0x66c71f8701095e) (w 0x3d360e28f4ca023 0x40461c186e72021 0x4400d80171059 0x42560df9010a127)) (q (w 0x425e4dd81c311d5 0x1df40e681c3110d 0x238c0e888d08efb 0x5c6da41d983b2) (w 0x3fc0b04db58036 0x2a5457583eca133 0x2c3c1898aeaa137 0xde4182832d064e))) (q (q (w 0x42761b68aea961f 0x201a84fc54f1609 0x427a403c0110036 0x427e1bc83050e52) (w 0x222a24bc4970d49 0x319c5758b130dd6 0xde48318aef05e6 0xfc41d58aea9117)) (q (w 0xf2477c4aef87ee 0xa1a831cb8f1df3 0x335c63f50a18792 0x42961898ca6a147) (w 0x12ac33389911a29 0x2b5c37f90a50416 0x428c3738327065a 0x37e66fc8fa29323)))) (q (q (q (w 0x429e1ae83610f71 0x4ec854c1351015 0x29be04f8a6ea157 0x3352856c687171d) (w 0xf247ee4cd58dce 0x2cc483f88e29fbb 0x6fc0e388869663 0x23440e98888a0ff)) (q (w 0x418c71f4889a0fe 0x18fc13550638e4a 0xefc742507f861a 0x42be06280da9d0b) (w 0x42c617b8301050d 0x2b4859c175050d 0x42d61c2819b032e 0xef61e183bd050d))) (q (q (w 0x22da510d09d1441 0x3c5c225509d8e2e 0x305426885b89e2f 0x1a1c35f50b79ab6) (w 0x127c1b88b8f2162 0x1b9c33086fb0dfa 0x6c00b801ca173 0x16b42da801d8022)) (q (w 0x234c39290b920c6 0x66c17a8384a173 0x42ee28380af01ca 0x65285ec68d1829) (w 0x26444e419582e6 0x16b42da8ffea17f 0x143431f86c0a183 0x431668483eea187))))) (q (q (q (q (w 0x1aea863c3191f35 0x4326319867f0602 0xa1a403c017100d 0x19bc35450cb8756) (w 0x433e1888f9aa19b 0x43467cd86cd1591 0x426a869c2b50455 0x65e0cb909b82ea)) (q (w 0xfb425683090165 0x426c54a81970326 0x65e39f888a8167 0x203a256c1f31c09) (w 0xf0c1a2813b026a 0x348463f8b8f045e 0x8d46e8488b9246 0x28865108aee9ba3))) (q (q (w 0x2bbe1bc8cad1615 0x288639f81d11441 0x432a0cac1230329 0xc140cb43b18762) (w 0x4d409d8852832f 0x65600c8194995b 0xef2702c3bd2075 0x40ee5c78bd30416)) (q (w 0x426e39d84fd0bb5 0x4342839c37d20e5 0x124422b50cb8c66 0x8dc2f78a1e8923) (w 0xd0c868c64f0432 0x4ec09a89dca1ab 0x18dc47885fea1af 0x322e64585fc91e3)))) (q (q (q (w 0x1aa286cc3c51f65 0x161448850db97ca 0x43c3ab50dd9586 0x2fcc8358cfaa1bf) (w 0x3445f150e18622 0x438e2bc8cea81a3 0x2a8a068c31101a1 0x404c1354aa38e46)) (q (w 0x439631b86dea027 0x277283fc09d20fd 0x2ca873c1230252 0x2ce1bb8a491612) (w 0x1bbe14386ef1b15 0x18e47ee868d1cd1 0xbdc1364a498466 0x1d7c7774b098c7e))) (q (q (w 0xbdc118826a8ebf 0x39a608881529b17 0x2372874c5130bbd 0x3a8436050eb8b4a) (w 0x426e2d2909a9d43 0x272c37d84a10bb5 0x43b637387270b4e 0x2292877c5ad11b9)) (q (w 0x107477450f181c6 0x48c4154ee98986 0x21c0948a929057 0x202c09189069527) (w 0x43d63f78860a1e7 0xcb4189820b050d 0xe43ab50f7864e 0x109c56250f990a6)))))) (q (q (q (q (q (w 0x17ba87dc58109be 0xf8a87ec66f044a 0xdf44ba50ffa1ea 0x2fec0ab510191ae) (w 0x440e03c82ed17f7 0x1c82882c2dd07c5 0x36440ab51078d22 0x44263ff845c9b23)) (q (w 0x248a82dd05b0f05 0x1a2c76b44ad895a 0x16642d188dca217 0x43be2da90eea21b) (w 0x1a1c13582c70e3d 0x26441b88b8f2162 0x443e1e090b09323 0x5a77bcef71f99))) (q (q (w 0x42c48095111886a 0x432c18b8a69099a 0x204a7cdc2371f36 0x1a40aa48138246) (w 0x11d4262844a82ab 0x19a4300444b88e2 0x13162108d5888e3 0x6ee0dd86970e41)) (q (w 0x20aa34bc4232001 0x48c408482b8252 0x3bac2f750138252 0x32266448400a197) (w 0x91a81ec38b2079 0xb5435451138582 0x13c42e8511589b2 0x44665e3907ca22f)))) (q (q (q (w 0x446e03c82ed02d1 0x400288ec3c3068d 0x3af2800c429084e 0x106c238511f98e6) (w 0x448627886a888e3 0xf72891c2ed07c5 0x2b3489143dd8ec6 0x160c507512589e2)) (q (w 0x449e4de8abd0e7e 0x44a62b0856d11b9 0x3e4a895c4470c05 0xbb47574f938c72) (w 0x15de2bb90ba9d5f 0x3052848c38b2121 0x3af285dc68d0792 0xbb466e512d8736))) (q (q (w 0x160c6cf8a3899bb 0x44be2c289110af2 0x13c417690db1789 0x48c094880ea263) (w 0x44d60858152a267 0x173a89bc3850dfd 0x3a2a5f2c6a517ca 0x2ef42994d7d9afa)) (q (w 0x44e61618b12977b 0x17fa3d4c7a904ad 0x106c604513b8866 0x44f62fe85fb0432) (w 0x356a89fc07b1989 0x4506373871b09a2 0xc0c3758dbb1625 0xc0e1f98d6305f2))))) (q (q (q (q (w 0x36ee5e28a4507c1 0x243c475909720e5 0x425e1ad8320a0e7 0x32d41fa836d1ac5) (w 0x36d28a1c3b3039a 0x1a0430051458a9a 0x452633183aea28f 0x2a528a5c359050d)) (q (w 0x453637e83ef0cc6 0x453e45c914915ad 0x23728a8c6810d81 0x452435d51538a9a) (w 0x452667f867f1172 0x455650d861d1469 0x257a667cccf1d51 0x2bac1354ea99a22))) (q (q (w 0x1a3475551579666 0x24bc04f8b32a2b3 0x456e34685fc9667 0xcfa645cc8b0bfd) (w 0x8dc6fb915d8762 0xebc8ac515f8622 0x452a8accd0906f6 0xce28a5c3470476)) (q (w 0x37dc1d8478f8f1e 0x4400b880c9bef 0x2884483480d8036 0x183c5094a21940a) (w 0x10cc8a351619432 0x432633190c8a28f 0x456e143805522b5 0x452a8a8c4f922a1)))) (q (q (q (w 0x198c143514b877a 0x1bac705870322c7 0xa1a8b2c6ff0d8a 0x18c44f851678782) (w 0xa6435d51698c5e 0xbf463446bb8cc6 0x3c1e3408f06a2d7 0xd1c16582c10d81)) (q (w 0x1ae2165c287077a 0x454c38e516d8d12 0x19847d583bf0d0a 0x253c56b86ff0cc6) (w 0x42828a9c7250dce 0x382c14350a18782 0x35f28b7c6c50dd6 0x1a347d54d7d8d8a))) (q (q (w 0x45ce6cf88f4a2e3 0x45d627b85a50ba9 0x38b28bbc12b02c9 0x1d5c853517980ee) (w 0x43068608d9ea2f7 0x45f62d685b51019 0x2e1e80c8b871d79 0x45040a891450dfd)) (q (w 0xf941c4835b1e56 0x14ca80cc6e707c6 0x19c0ab51459756 0x460603e8d80a2ff) (w 0x272a8c1c5ad2125 0x4602250c6fb0942 0x8ec88e518589d6 0x5a603e8168a23b))))))) (q (q (q (q (q (q (w 0x36528c3c7070d51 0x32528c4ce0f10ee 0x325626e84c30ce2 0x1e0a8c5c2dd214d) (w 0x2efc6a7518d9f5e 0x30c2013c021004e 0x3c3c83e4bbf8d16 0xf92618c393072e)) (q (w 0x14bc6074f0f959a 0x13ac1748bd72302 0x32c168912aa0fb 0xcc6e940cd819a) (w 0x20ae095882a85a3 0x38da6e9c631228d 0x1cec5cb4e378e4e 0x41963149064972f))) (q (q (w 0x33a2783c6311e0d 0x185c80f512b8c1e 0x3ec61fe8fb0a03f 0x44fa377c36f0ddd) (w 0x1ccc8a4513f8c56 0xc1618290f6a28f 0x1d6a860cb772181 0xff480b475b90d2)) (q (w 0x222e520888aa02f 0x3352852c3112149 0x19340674cd584f2 0x40061fe9000819f) (w 0x332510c93b1441 0x21a467d40cd8592 0x33ee1128f8c8593 0x3ba25d6c6c91759)))) (q (q (q (w 0x2742bb4ee989ba 0x3e363198f9a8aef 0x3c8a5c5c64d1715 0x12d44644f23865e) (w 0x23267078bce896b 0xc9c5e7c6cf0a49 0x43de1c185751f37 0x65a8a4c60b1f69)) (q (w 0x70c059419786f2 0x9f613e8cd48167 0x27ba66ac7051e45 0x3c8e3a88a37156e) (w 0x3eea8c7c7371e59 0x16b441b4fbb80fa 0x464e1e08e54a323 0x1b9c49d89070792))) (q (q (w 0x3e1457b85eea32b 0x15842ea4af78432 0x7d45c751978b36 0x466e5c78700a333) (w 0x467631586191445 0x1bfc38186eb22c5 0x1b028cfc38522c7 0x241a8d0c4f90d12)) (q (w 0x26228d1c12b174a 0x469e4c191a58ea2 0xfda8d4c5932259 0x43aa52dc6fd14b6) (w 0x443c38f50eb8b36 0x11ca887c6851082 0x38844b751ab8112 0x19c43358fb09c43))))) (q (q (q (q (w 0x46be50b83e2a35b 0x3e5a8d8c2950d4d 0x9d433c4f978432 0x46d610f8fb0a367) (w 0x253c8a990ad1f55 0x418a856ce450e4a 0x464c45c45a78b4e 0x454e39286e72176)) (q (w 0x33f26e2cdc515ad 0x9428dbc5b50d16 0x2d4c3c151b98c26 0x46f6829867ca377) (w 0x45f28dfc07717f5 0xdc46b051c182a2 0x16d41e49106a387 0x46c8a281b6a20f))) (q (q (w 0x1a3c74541b78b26 0x19cc66d427184e2 0xc4409588baa28b 0x44a487585dc9177) (w 0x1424875456d8ada 0x72c2b685df0bb2 0x17760e588ba8adb 0x47161f18faf0fc9)) (q (w 0x1e1c8e3c9ed02ad 0x47263f287e914ba 0x2e3c858822f04d5 0x1eea858cc7f06e2) (w 0xc128e5c2e505ba 0x21e44af4305971e 0x25943048966a39b 0x185c4b64d6b9ad6)))) (q (q (q (w 0x18844b251cf8c1e 0x3aa28e6c879239a 0x1bf2754cd111da2 0x19fc1df86630d76) (w 0x1aee37387251172 0x3b46310862d12c9 0x17628cbd1971b99 0xefa2b0c5610b36)) (q (w 0x166e39288b92192 0x166e2cd81f91a81 0x350650e8609144d 0x1c3a571cae3140d) (w 0x1b3433483470712 0x106c07f85ff0c02 0x295c5418b9b0a66 0xae47fb50c98b06))) (q (q (w 0x474e09d8810a3a3 0x2d261978d211691 0x475646186091189 0x475e04f8cc90609) (w 0x371e5c78dc7050d 0x476649d8609127d 0x476e310860913d1 0x476c4f386151425)) (q (w 0x254c33f85fca3b7 0x2cca8eec1f503f2 0x477e302893b0c42 0x1bfa698cd3122c1) (w 0xc5c8ad51618d8a 0x8dc1df833f0d9a 0x252c30d893aa2b7 0x232c04f89eea3c3)))))) (q (q (q (q (q (w 0x27bc30789e8a3c7 0x47962ba91648c1f 0x54a744ce890b9d 0x1f943c183df2096) (w 0x382c11d86cd2192 0x412e8f2835b070a 0x262c8f2c6d71435 0x13d28f4c73523cf)) (q (w 0x3fd42e78db30966 0x47b636e91e6a3d7 0x26328f7d1e90c62 0x47ce50e91f18dae) (w 0x47d64aa86251301 0x160c22984550ec9 0x2e6c22785ce88a7 0x1e0c3c68a571072))) (q (q (w 0x113e2c1845302b2 0xb7c229ca831191 0x56426d81690f06 0x239403e918106c6) (w 0x232222ac6d712ca 0x1e2454187ab0b6e 0x46040ac84db0f06 0x11544aa898100fa)) (q (w 0x160c34d85e92096 0x1aec8f98b57089e 0x1b744f8444fa3d2 0x80c590909688ab) (w 0x25bc50d878522ca 0x1d9636e8e210ad6 0x1d94825c6d71409 0x1d9436e898a8ecb)))) (q (q (q (w 0x1cec507445588aa 0x113e22784550e6a 0x47bc227862f23cd 0x24ec36b891a889f) (w 0x2692227cb73089e 0x262a227c44f0ea2 0x29d40a944558dae 0x425e36b8a1c8ecb)) (q (w 0x451650b91450f71 0x3a028f4c1050ec9 0x155c38088e50382 0x172c1ad8363120e) (w 0x20e46be83e516f2 0x1e2c3c68a830fda 0x286417485830f06 0xd741b09144a3df))) (q (q (w 0x20d47448b9a86bb 0xf943f287ed14ae 0x1d5c3ac87f906ba 0x47bc0ac8aff00e2) (w 0xba46dd889d23d2 0x1b5c4e68a151432 0x11342f490970b06 0x2bfe3fa8ce28ff3)) (q (w 0x14ca1aed18b06b9 0x2592671caff021e 0x1c8c3fc8dbb8dae 0x46b45bd47f9a3ca) (w 0x160c1f18cdb0fca 0x367420785e69d13 0x9443d387af107a 0x285c116865d03fe))))) (q (q (q (q (w 0x1e843f98e890732 0x19c03887570e96 0x187c4bb89850bd2 0x8b64c6898905d2) (w 0x41dc5798ce32289 0x2a0c42d88391afa 0x1e243c681ff14ae 0x8b40ac8e2d0f06)) (q (w 0x187c4c285e906b6 0x26342c191e905d2 0x3ec4298422d9312 0x20d471485cf09be) (w 0x1fb40878a571722 0xf9460787e50fd2 0x26342c191e9045a 0x2604391861f05d2))) (q (q (w 0x1fe44c5898912aa 0x113c8f6844d0bd2 0x1f41018e2c845b 0x287430f82e9081f) (w 0x279a3d3ca3713e6 0x160c36b8a19230a 0x20f636b8a188ff3 0x1f437f857511bd)) (q (w 0x2a64716835b06c6 0x338e17482030c3e 0x15e42c28d9f120d 0x338c4f384eb2302) (w 0x103a6bec6e719c7 0x1c8c50d89f11b62 0x1e9c41e82e91afa 0x285c1ef440f8ff2)))) (q (q (q (w 0x1cc3ab835d1afb 0x54c0ac8207021e 0x20e43f7878d0f92 0x25c461d91e90b9e) (w 0x13ac4b4895b0a5a 0x15c432c8a7e840f 0x16b433488070d4a 0xf1c6cf871b2282)) (q (w 0x1e3442d913511ea 0x367637388391066 0x173c769857922e5 0x81e10387231b3a) (w 0x257c4b684eb0c3a 0x103e207896f12ca 0x18043c486691d3d 0x317c20d81590432))) (q (q (w 0xba45eb807d09d6 0x26244aa897b23ea 0x8b6227822d081e 0x1b5c50d89351409) (w 0x262c49a897e881f 0x338a116c22d081e 0x20f43d386e70e46 0x103e8f286350ff2)) (q (w 0x18d44af84eb040d 0x103c4b7896512da 0x1b9c57942078c0a 0x160c42d8839131a) (w 0x46041ad87890f1a 0x1f4275907d02b2 0x255431a82e912f6 0x1814103898b1312))))))))) (q (q (q (q (q (q (q (q (w 0x43041c28150840f 0x24dc48288e32176 0x2f446e6440f8e46 0x23940e28561129a) (w 0xe6c1ad8363120e 0x1e2c3f683e307ca 0x352c57047f982b2 0x1fe43c587a70fda)) (q (w 0x1cdc2b5807d02b2 0xba436b8a0513ce 0x81c8f28635107a 0x29e437f47f99b76) (w 0x1e2c3f683e506b6 0x25ec03e82e902b2 0x25fc31a87370ad6 0x1fe44c5898912aa))) (q (q (w 0x81e227822d040e 0x2dca116c6e91395 0x175a103cc1f040e 0x15c4403444f89fe) (w 0x436c2e745d78ac6 0x141c5398df08ff3 0x18d436e87390992 0x1b7439c8c2297a3)) (q (w 0x307e103863517af 0x287262fc557176d 0x173c2bc85832106 0x13ac0ac878d1072) (w 0x307436b89e700fa 0x2f5260ec83d1842 0x36042bc85830b0a 0x25ec4c4807d09d6)))) (q (q (q (w 0x307c5eb862f183a 0x3a445064bd5840e 0x3076748904a97af 0x307460fce9112fd) (w 0x54a5eacbd519c7 0x42c2e78d9d948a 0x420c61d4e298b0a 0x450c4464e9f8af2)) (q (w 0x38a46c088f500f2 0x13ac2968e9f122e 0x25b431a896312be 0x1ce43a886df1d22) (w 0x81c5ea895712b2 0x2f562ba8f12840f 0x2dca714d159152d 0x1a0c3604207840e))) (q (q (w 0x81e10391e69d3f 0xbe61f982f91625 0x5621f9c5831759 0x271c53f4bad9bfe) (w 0x34ec10349c78dce 0x37fe2288b9a840f 0x2622405c6d71015 0x1b544c64f13907a)) (q (w 0x43061fe8b9aa0ef 0x20da86dc6d51311 0x1c9450848378ae2 0x462c1f151738e76) (w 0x66a8c0ca1707be 0x80c50240ab8156 0x462e36a897ea30b 0xfc61f8913907ed))))) (q (q (q (q (w 0x1f7a2a3c5471ae5 0x160c752427784ee 0x2e062b18b808fbf 0x81c36b8f811435) (w 0x46b61618286a273 0x81c89c8f811315 0x1ba456a88dc840f 0x8dc48e51398d8e)) (q (w 0x47b627186a4923b 0x4392884d1090f11 0x15c400e51ef8e72 0x47d62ba91f38ac6) (w 0x81a8fbc2e5142d 0x100456442079a76 0xd943dc4405880a 0x47dc1f251f986be))) (q (q (w 0x138c24d51f787be 0x47b224dc65b0812 0x47b638484790cb6 0x3a528fdca571f6d) (w 0x47f63308ad50d8e 0x46048fb826f214d 0x9ba8c0c75704df 0x41d28ffc58315fe)) (q (w 0x327c29852018106 0x2d0264fc70f0cd2 0x9cc79552038222 0x1162902ca1104e7) (w 0x8ac2e88423092a 0x1ed457e879f09c2 0xf92903c57b0b02 0xa2e1b083210516)))) (q (q (q (w 0x8ac4f692070a65 0xcbc1d387b50f3e 0x15e45d952078222 0x28c445c8f2b1452) (w 0xce42f4828b240e 0xe441c583890222 0xe2408892051f5a 0x39a410352099f5a)) (q (w 0x48362468666a417 0x1e7c11580491ddd 0x28b4145920f8f6a 0x1e1459082490bd2) (w 0xe2c3c587ed14ae 0x297419c8fad0722 0x34ec088920b0f06 0x28c49075211840e))) (q (q (w 0xe2c0888e670672 0xa2c1398fad0722 0x1fb47d683892422 0x1e2c5908a5d14ae) (w 0x17a490587850f06 0x482e10382490222 0x3082907c5832405 0x43948f2520ba416)) (q (w 0x42cc0dc52118e7e 0x42ce26484c705a6 0x484e734920f0f05 0x54a908d211141e) (w 0x2e048a08389231a 0x484455e8a391c52 0x482c1eb91ef129e 0x482e1038d3b0222)))))) (q (q (q (q (q (w 0x2632908c39316a1 0x54c3c1920f156a 0x262c31b893512fe 0x34ec10381112416) (w 0x399c1c49204a417 0x1e0c52e8a571f5a 0x2abc4f252058222 0x258c9028fbb242b)) (q (w 0x13ac373818aa40b 0x20f43d382e920fa 0x1e9a83ec44d0c0a 0x1134904907d156a) (w 0x295c3c28b210ea2 0x1fb43c4885b0ffe 0x399c3c688390f16 0x4440a9878314ba))) (q (q (w 0x257c55b8970a0fb 0x24048e08f2a956f 0xd6c37186350f4e 0x1d4455b82e907ca) (w 0x24ac1c4907d1e46 0x29743f68fad1cce 0x48140a987830f16 0x81c8f28e910222)) (q (w 0x1e9e6108d3b2416 0x373255bcd3b23c9 0x15842ef894d1eee 0x15ac36b890703a2) (w 0x2adc3d38fe90e72 0x1586103878314ae 0x15ac50e893b1c51 0x39a43d385610dae)))) (q (q (q (w 0x29145db4561840e 0x155c8a7896d02a6 0x484c4b88e2922b2 0x1ce4088891712c6) (w 0x3edc1398a1c9e47 0x1b5c7d68389140a 0x3eec3c18a5d14ae 0x81c90581111e46)) (q (w 0x9ce2b08ab70f4e 0x2792791cf2d12bd 0x47ec3c14fbb9e5a 0x158c2b8880ca0fb) (w 0x24bc4f98e292282 0xe248e0c7391e5a 0x54c3c18a5d1f5a 0x4441398fbb2426))) (q (q (w 0x1e9c55b8739040e 0x1fb480c42738ac2 0x54c4c6878b0e46 0x25d48d382e92062) (w 0x34ec4c581110bd2 0x81c905827312aa 0x34ec139898b1b1e 0x9ce7ae88ce840f)) (q (w 0x47419c80490a6d 0x81e1038b728ac3 0x29ea3d3c575226d 0x15d458c852b139e) (w 0x2ade36a8a0e939f 0x3d7636b86d51435 0x170280cc6d511d9 0x374c58c81c50a32))))) (q (q (q (q (w 0x44de2b58efb15e2 0x3c0280cc0f92031 0x100c2944f01839e 0x5c0088e610036) (w 0x19c8c051a78916 0x95a902c0f501f6 0x8dc8645185a30a 0x9bc86f8156a193)) (q (w 0x3ec3f28783240a 0x317448850df81ea 0x482e36b88e4a413 0x4602909c6332191) (w 0x460607a80fb021e 0x117c22e84090d2d 0x1a5e09a840488bf 0x2932298c3fd0a61))) (q (q (w 0x3f8290bc0690846 0xfc7d852198406 0x35c41cc8850a437 0x160c26d80050e12) (w 0x487662a8b7e90a3 0x1f43158c551a9d 0x487e69d898a98ab 0x13ac7534f5d9eba)) (q (w 0x43c8bf4ea79f4a 0x48860879216a2ff 0x15d4374851917d9 0x488e20d8eee97db) (w 0x2192912c1111f6d 0xe247d752278aa6 0x48ae7c08f5ca453 0x95a916c73713b1)))) (q (q (q (w 0x1eac3f69055a0aa 0x48be0ab87890f16 0x4612918d22d2095 0x3d728c2c9630c56) (w 0x48c67ae87512462 0x279a919c2e9245d 0x48d65f089ef0c3e 0x257c8c084eb1599)) (q (w 0x160c4ad895912da 0x20e43f79180a46f 0x13ac5bf85cf07f6 0x16da91cc14f0b06) (w 0x18ac91c523b9722 0x48d491d89e6a473 0x46043ab8a170fd2 0xba491c89c11d12))) (q (q (w 0x2a0c70780f501f6 0x3a260a7810f0b06 0x20d432988510b9d 0x194e2c18e0f1002) (w 0x3f8418f81fd1af9 0x383c32987ed0f5a 0x1d3c3ce87570b06 0x27bc5f080fb01ea)) (q (w 0x295c2f48e8913ae 0x7f60a7810f1506 0x20e43d787531fc1 0x13ac315879d0b9e) (w 0x26a44dd89ad0e9e 0x3ec2f4923703fa 0x160c5418e0f01ea 0x2abc8fd814f021e))))))) (q (q (q (q (q (q (w 0x27ac4e0920483fb 0x122c200431f92be 0x1054209851b0a32 0x11d429284330876) (w 0x27ba3a9c63508e6 0x155c26c8753063e 0x172c2e7806106fe 0x20bc3c187e502ae)) (q (w 0x1e7490c8410863f 0x12543a5874f0fe6 0x2f646a790610846 0x1fec3d2807d0c56) (w 0x32f43a94411905e 0x1054745840317a2 0x14942958c4b0d96 0x224c20889ad0c6a))) (q (q (w 0x26ec4ac8575179a 0xc7c4d4892311b6 0x3d407d80f90bd2 0xc7e0fe87830b06) (w 0x10464f589c12301 0x17fc65e81f50805 0xbc23286cb0a36 0x18d43a985250a56)) (q (w 0x104627584108bff 0x44743a5c6cf1631 0x243c45181c1216a 0x26b23a9c94b11d6) (w 0x3f5c3a984eb0822 0x173c2ab84d90bfe 0xc7c07f810b0b96 0x3e40fe87e5105e)))) (q (q (q (w 0x2abc4ca41fd8b06 0x255c86f91fb2472 0xe9c4cf898f1346 0x48ac7ae820703fa) (w 0x18947f041fda462 0x1d440fe431f8406 0x101c43141fd9eba 0x1b1c0eb85291136)) (q (w 0x2f5437f83f10cb2 0x24dc4b1837d0aea 0x1ce45eb8fbb11c6 0x1d4e8fd8411a45a) (w 0x1bfc367837b20d5 0xc7c47247ad8a52 0x101c3d6857511aa 0x1b7c1f9860516fe))) (q (q (w 0x20e43d787390bd2 0x266a1f9c5830b9e 0x1ebc1f98957063e 0x17a427585cf1072) (w 0x70c834431f8b06 0x1ce446f890106fa 0xc7c83989a287e7 0x53c3a7879d07e6)) (q (w 0x1d4c07f810b021e 0x3ec52b8a832182 0x1ce479683d701ea 0xc7e07c84110b06) (w 0xfce41785831765 0x228c1be81d71969 0xfcc4d1894b11d6 0x20bc2c187391d1e))))) (q (q (q (q (w 0x75c5e2889687e7 0x237c1be857507e2 0x20bc1f9892f13de 0x3e42088583063e) (w 0x7f43a887391e5a 0x7f691582071eba 0x429c0558c3521f1 0x2d440e08a0906b6)) (q (w 0x226c0e090b50556 0xe9c07a80fb2206 0x238c2ba8937065e 0x2ea47f4890501f2) (w 0x26c41ca8e670fa2 0x3ffa055c11123de 0x1b2c209913d0992 0x27942ff8b190a56))) (q (q (w 0x14cc2bc8bed0156 0x1f445d48fe9120a 0x18dc8f789b11cce 0x3e447185750222) (w 0x1f3c3d591848157 0x258c03e8e6705d2 0x2a5417c8a50863f 0x24140ec819b200e)) (q (w 0x264c471837d126e 0x2f5437f86c70a52 0xc7c4d88a9106fa 0x3e447185750222) (w 0x81c7ae81fd0156 0x3d749168a0d242a 0x483c4178bb28157 0x24644dd41d98b06)))) (q (q (q (w 0xbe68f7811103b2 0x160c82c88192061 0x37c43478214863f 0x1b2c28c84130bf6) (w 0x17fc58c852b08c2 0xfce46d89ad0aea 0x1c1431b91ef05f2 0xbe6088891901f2)) (q (w 0x55a208d20f15f5 0x1f453b47538f06 0x160c08881d912da 0x18d44d641d985f2) (w 0x46d424243f387e6 0x1eb60888a5716a6 0x2f3444b81d71d6d 0x203425887ad0f06))) (q (q (w 0x1b1c37485291622 0x237c2ba837d0dfe 0xfcc39c8f2d1e46 0x2ac48c82f903b2) (w 0x3e47ae87050bd2 0x44410380f501f6 0x2ae7ae875103fa 0x2d120ebc7512459)) (q (w 0x7f62c181d989d6 0x2554014862b128d 0x7f40878f811c3a 0x13ac2e7883116fa) (w 0x36d217cc58312ee 0x14642098e8b0992 0x14ac31a85ff0d96 0xbe42ba897b1632)))))) (q (q (q (q (q (w 0xbe60eb897f11ae 0xba41b2835f2289 0xbac63043f3a3ee 0x450c1a2888f0432) (w 0xfcc4ba87390766 0x3e0447b8bff12aa 0x47ec07f810b021e 0x20e441787ef0f5e)) (q (w 0x25dc4c284eb0b9e 0x25fc17c85831236 0x419c20143b383ae 0x1054365851b08c2) (w 0x18d429585250bfe 0x14cc0878bfe88c3 0xd941af8a57228a 0x155c2e58acb105e))) (q (q (w 0x25544ba82e908c2 0x18d436e8af90e72 0x261417c83b312f6 0x25fc2c1891b12ee) (w 0x20bc18f42f983ae 0x1b7439c8975241e 0x4440fe897b0c6a 0x75c4bf82f912e6)) (q (w 0xbe61c78dc283fb 0x469218fc3e507be 0x2ac1038f5d03fa 0x7f636a8a388157) (w 0x238c1d9c72713b1 0x2ac0fe463591de 0x1b9c85d87a68f5b 0x203615e8c568fe7)))) (q (q (q (w 0x15d44e391710f4d 0x1c9c4e748518dce 0x3e431a8ab703fa 0x720fec2070156) (w 0x3c3471b86610b32 0x23bc47186e71f0e 0x16648d34635a2e6 0x3e1c7868e370cc2)) (q (w 0x15d48b987ad0dce 0x81c07c81fd0c6a 0x44da431c44d0156 0x27cc43a919f047a) (w 0x21d24c9c57512a6 0x166400b91a70916 0x3e1c7868e370cc2 0x2adc43189930dce))) (q (q (w 0x3e429686350aea 0x2ac0fe9173040e 0x6cc5df91a683fb 0x14ac86b8033082e) (w 0x3b4a0d9c3c70682 0x244408585851686 0x1b5451a84eb0366 0x2c6428c86cf0dce)) (q (w 0x1eb480c8575089a 0xb4a0d9c20703fa 0x8cc17a80c50792 0x18d60e090b50d1a) (w 0x1e46c8861d1435 0x18ac9194863880e 0x2aa4769499380fa 0x25bc31a89111b4a))))) (q (q (q (q (w 0x44443188a51326 0x28d44d289bd09d6 0x14ac0d986d5129e 0x7f480c8edf0aea) (w 0x3c220d9c7ad040e 0x160490d48638d9a 0xd024d4c5330a6a 0x305a3a5c3c70e96)) (q (w 0x69c63b49cf8222 0xd1c1c2819b0332 0x2374389868d0162 0x3c242fe843b0802) (w 0x1b2c28d85191592 0x8dc31c8b190d9e 0x2c64a788510aea 0x80c0e08b931149))) (q (q (w 0x286c6d886591d02 0x1b3c6a883851e36 0x1d2c86b84150a52 0x28d44a785750dce) (w 0x1d5a0d3c0b112de 0x55c1cb90a700ce 0x1fbc3c683e307ca 0x1d2e6d8922e8bfb)) (q (w 0x3b4c26f8fb100ce 0x17f4410883914a6 0xba40d389110216 0x17a429680b112de) (w 0x276c51680f501f6 0x26f40d989f1146a 0x81c80c8edf0daa 0xa1a058c1fd0f5a)))) (q (q (q (w 0xe1478d83590cca 0x3c24389868d11ba 0x1b3c3658519227a 0x1fcc37386391632) (w 0xe448bd41a7929e 0x1e341f183e5181a 0x17a44d445fd8fde 0xba42fe88210e96)) (q (w 0x3d407d81a712de 0x27c451a89db145a 0x69e0888edf137a 0x55c3b3803f14a5) (w 0x1f443c182e91752 0x36948928faf238a 0x69c48885850726 0x26f405889a50222))) (q (q (w 0x6cc36a89db146a 0x3ec3d690191dbe 0x2c60fe820701ea 0x3fd401f84b31c11) (w 0x163c79081570b9e 0x3f6c489810b14a6 0xfe2968a3113be 0x3ebc1ad87e51475)) (q (w 0x1bfc4de89a51222 0x3b7c42887f30712 0x1b9c39288b90aea 0x1b544a78a3911da) (w 0x2c410380f90156 0x1fbc3d790548163 0x2f6429785ce834f 0x264c0d388031072)))))))) (q (q (q (q (q (q (q (w 0x18ac03e84eb05d2 0xdf40e183f08367 0x25c40d98a9b137e 0x27cc0eb8a111f02) (w 0x3e4477857508c2 0x3e044b841fd92a6 0x28da2fec07d07e3 0x81c05881fd0ea2)) (q (w 0x17f40ab41fd8156 0x3f6c2e788390f1a 0x17f6489810b0a5a 0x467c17e8683188d) (w 0x2fac51b88a70c5e 0x17f426c84eb09da 0x284423089f303fa 0x15d44a980b103ae))) (q (q (w 0x81c07c80ab11de 0xe24859851483fb 0x429c06d8b51015e 0xaac17a89390466) (w 0x70485a80c504f2 0x1a403c8757114e 0x277c518895300c2 0x3c2c9034461889a)) (q (w 0x3eb419c838b0722 0x295c3ff87ed1072 0x1e243c5878d14ba 0x17a423081570f06) (w 0x92451b81111462 0x9c410a44619422 0x1b2c28c8413227a 0x27cc2ff8b190a56)))) (q (q (q (w 0x18dc8f789bf08c2 0x856088857503ae 0x26fc1be81c31d6d 0x27ca0e1c5751536) (w 0x25c40e181b3155e 0x3d407d8a37042a 0x23bc05881d71422 0x7f44d3820701f2)) (q (w 0x20d401f41c38156 0x1aaa01fc78b1752 0x19645e382e10c56 0x2f54275921712e2) (w 0x2a6c4df91c121ca 0x3eb44958389073a 0x244c01f87d110be 0x1d4451b81c31fb6))) (q (q (w 0x23bc0fe89a70222 0x14b45088a3113be 0x3d407d80f90156 0xfe10380b103ae) (w 0x6cc0a8915911b5 0x23ac46a88df003a 0x24ba00ec0f911a6 0x245c491894b0366)) (q (w 0x740e1cedf10a2 0x367c20791410b5a 0x3e40ce8d0f078e 0x1c8c8728f2d03ae) (w 0x238c49b8850803b 0x8566b7815683fb 0x1614138c07d09d6 0x234446a88df0216))))) (q (q (q (q (w 0x3e40e182e191d6 0x18bc8ee86ba8387 0x439400e81fd0386 0x1c8c79681d701f2) (w 0x238c49b87f2803b 0x20bc7fb8b528387 0x2d4490b85cf0722 0x1bfc68a835b0af2)) (q (w 0x7f608886e7138e 0xdf634585b51fc5 0x38a446d81b303f9 0x236446f84eb23e6) (w 0x3e42f488d311d6 0x42ec1d380f501f6 0x23c40d9891683fb 0x7e4491894b125e))) (q (q (w 0x3b7c3f9801503ea 0x70c796852d03fa 0xdf407c81d70e46 0x3ecc3f991f28367) (w 0x6cc31788b923ba 0x1b9c07c90bb06fa 0x20e20d9c01d0e46 0x47bc2e788db1ed2)) (q (w 0x237c47582e109d6 0xac20e1c8d10b0a 0x2d443e890a70f2a 0xe2446d8a7d238a) (w 0x70c31788b9228e 0x237c2c292170eae 0x23a447188d111b2 0x70e4e783a711a6)))) (q (q (q (w 0x7f623d847f0b71 0x329c0fe87511395 0x15d476f86ff06e6 0x3cb400e81b30386) (w 0x75c01f86e70e46 0x3ec07c80ab0a5a 0x76058820701ea 0x15c46da403fa43e)) (q (w 0x3ecc2d685b50163 0x1c9445c8f0d168e 0x1a920d9c6e71236 0x20cc42d89810c3a) (w 0x30542bc86690b9e 0x271c7d986591a2a 0x2634373891b151e 0x158c05841c389d6))) (q (q (w 0x42ec4c481c30163 0x25ec36c837d0366 0x70e4c687231e5a 0x1c8c8728c2f12a9) (w 0x13ac2e788390f1a 0x26343918f2d12f6 0x70c47b85850216 0xfc0eb897f0156)) (q (w 0x7401f91a5003a 0x2ae2c68532807f 0x4665e381190a65 0x42d20e1c6392191) (w 0x36cc70041d78382 0x2f02103cff50b9e 0x108c0358537008a 0x18ac01480268563)))))) (q (q (q (q (q (w 0xa601f8b72804f 0x1c3c10c84711735 0x297452b8a8316ce 0x18d2170c3950b06) (w 0x156c57e43738aea 0x13ac1748f0e86fb 0xba4176888c873b 0x103c677896c881f)) (q (w 0x118609290c68847 0x110430184d500bd 0x145620d920088e3 0x2a1a05fc0bf01b9) (w 0x14ca2fec3a50236 0x17fe2c9811b19aa 0x122c20183ff1ef9 0x142400b80110036))) (q (q (w 0x15ac2ef894d1a0a 0x1eec6e745df8e76 0x95c3e283208c5f 0x1aae7408f1a8c6b) (w 0x84a35dcce31eb9 0x1b3c72a8a8904f2 0xcb419391c30d92 0x3b3a389ca2f06f2)) (q (w 0x8845a9474b8ac6 0x1f168dd81528f5b 0x37323f9d159229d 0x21463ec8a970ac6) (w 0x155c37c8edb0b91 0x18c4265844691e3 0x7d40fc91dd0c06 0x27c5a6494d802a)))) (q (q (q (w 0x1d9607c87649327 0x20ba4d4d0450ff5 0x41143c14a51a08a 0x17f253ec15914a7) (w 0x46c3d64a878b06 0x19fc4a68f0c8f5b 0x253637387050fe6 0x17841c383551f85)) (q (w 0xd562b18519138e 0x42da1c3c3791a75 0x198c54b8563075e 0x14b42e183871af6) (w 0x2a3e369893a870f 0x1b4c5094387870e 0x2ade36989069553 0x41c46e34ac98b0a))) (q (q (w 0x2d161bc8fc522c2 0x36d414385ad1df1 0xde41bd836d1236 0x21425a3c3bb1e32) (w 0x1f6478c8b470da6 0x450471d48518776 0x262455285630ae2 0x2f32428c3bb10a2)) (q (w 0x82c1924b478222 0x453454a86c916a3 0x2dce1bc830b160a 0x3c625c9c1c9163d) (w 0x1dd46e143c18782 0x5ac25f80430176 0xb9c0d081a50a6e 0x1f441ed87951752))))) (q (q (q (q (w 0x8843d68c130fca 0x24aa021c3930236 0x1b2c29243db94ba 0x23723d6c4cb18f6) (w 0x1f644a787ad14e6 0xb1c3738f0d1c8a 0x22e416188f11172 0xaac3438043144a)) (q (w 0x28b41ad8371171e 0x393c4768585129e 0x26f44b783db105e 0x1eb648890ad134a) (w 0x10c33d836520a5 0x6840d2816b057e 0x1f4442287950b7e 0x46c1108c130f9e))) (q (q (w 0xb1c1e540438726 0xc9c36683130c06 0x289445c8f0d0996 0x12c43428a1b0086) (w 0x28b44b787ad1bc2 0x393c47689110b0a 0x269434d86e70e0a 0x10e4de898b215a)) (q (w 0x5ae452807913e1 0x684815816d08bd 0x7c3cb8a5716fa 0x84c41c882f1062) (w 0x286c33185c90c4a 0x1bf425884ed00f6 0x27c41d2811b114a 0x76c36485571702)))) (q (q (q (w 0x2bbc389832d134a 0x170c5208b1f064e 0x16144a78a2d13b6 0x25bc1bc8e4f11da) (w 0x6de11081b6857f 0x6dc1e5ca411349 0x371a0dbc96f1222 0x1b043618b810d06)) (q (w 0x27c48b4851122a2 0x55c452807d061e 0xe947d78783179a 0x28941e5810b129e) (w 0x25bc15f88cd036e 0x9ec1ea41b79222 0xf0414342bf84f2 0x43bc8318ef91702))) (q (q (w 0xf2e4a787d91c8a 0x7e424585190da1 0x36a4294445f83ee 0x22e41aa90b68b93) (w 0x198c14c86be86ab 0x1bfc3d383548e27 0x42dc60a85630d0e 0x131c38943558dce)) (q (w 0x3ae0758f508e27 0x1eb637383c91f65 0x3f4a478ca87120d 0x2a1e19f83410432) (w 0x284a58fcf0313cd 0x41f40a94ba98dae 0x2efe88481589767 0x30225e8cbf508b9))))))) (q (q (q (q (q (q (w 0x16fa5eac4210442 0xe24334833b1cd6 0x2f5e1108f2b1fc6 0xcb43648d550df9) (w 0x2fd60ef85de97b3 0x2e121aac3bf06a9 0x1c4e3428fab0e26 0x2752604c5991e19)) (q (w 0x77448888a50736 0x3fca4eac5df0ada 0x311e4f88c1780fa 0x3be262bc22119ed) (w 0x1b4c4b24c7b8b6a 0x38347628528994f 0x117a65acb0b0d8e 0x33562b58873122a))) (q (q (w 0x29ec36384a71baa 0x338e2b585251d32 0x40d4687c0350651 0x40d46878e989a2b) (w 0x21a44394d0f8622 0x1b4c6494d519baa 0xcec10c8ccc9927 0x34544d24ccd8236)) (q (w 0x29742ea84cb199a 0x23743f284fd0d12 0x198451c839b13aa 0x1b3c365851906b6) (w 0x29ec4398e991222 0x25bc2b685251292 0x15ac7e2894f1b8e 0x35d43f083288adb)))) (q (q (q (w 0x29ec74c86cf0cc2 0x37a3f0c56b1a0e 0x237617e80850182 0x164c0858a75188d) (w 0x29d6684916293ab 0x2ce429b8ca319ed 0xc92651c42114ae 0x33360f981f706f2)) (q (w 0x341453d8661234d 0x5e40068fd89a13 0x169c81485190aaa 0x371c13f8e4f0fb2) (w 0x34220bcc56b1f8a 0x5e46ea45558ad6 0x430c3438dd482f3 0x3f146e382f702f2))) (q (q (w 0x29cc2e041798ad6 0x347c20c4a738396 0x15ac2928e990d9e 0x345623d8d3b1a13) (w 0xc34589838503c5 0x254c8618a6f05ee 0x24548ba84d10996 0x15ac68a8af11df6)) (q (w 0x15ac5528d3a922b 0x35d6110875e9a2b 0x35f611084210ebd 0x180a6e7c6d31431) (w 0x8f6347823d0882 0x27c2307cfa90c1d 0x199c65b4e019afa 0x272c364837916a2))))) (q (q (q (q (w 0x8845034b518ad6 0x38a63638d06996f 0x44d2735c48b0805 0x27a2740c393231a) (w 0x3a268ce89ef0c26 0x25b44af861112cd 0x168c8854e899d12 0x180452b92229d17)) (q (w 0x2b4c0ab82190f06 0x3f146e34ad38222 0x3b3e2c9904e9d6f 0xe1a6bec6191af9) (w 0x1b547f5838790a2 0x459a428c69b0db2 0x373276dcf1918f6 0x21441b34f0b8b5a))) (q (q (w 0x3c8e1ad8e3e90a3 0xe242e58a4b0aae 0x34ac78688b90af2 0x460a7a8c6e71212) (w 0xf048494f5d8b6a 0x418c77c85631caa 0x1b9c49f89831eba 0x16b483143c18fb2)) (q (w 0x465478c8dcd0ac6 0x1b6c43283db120e 0x24ec4f389811da2 0x373249fc7d90da6) (w 0x39141df8d052282 0x1b4c49d899b1302 0x1f6436a8851127e 0x1f4088815690a3)))) (q (q (q (w 0x9e417e802a927f 0x400c15591f88057 0x15644028fc51b8e 0x172c7fa84db0aae) (w 0x47e48014e558b9e 0x3da62ad85d09ebb 0xb5c1f14f7d89c2 0x3d767ae83911f53)) (q (w 0x25aa45dc1c71175 0x24fc4614fad81ee 0x295c7f489071726 0x1b6c43788650f1a) (w 0x94c76889651276 0x47e459b493f9302 0x3adc6e182ab1f63 0x36cc26d8557100a))) (q (q (w 0x38447fa85cf0b96 0x21944368a83106a 0x239449f89b30db6 0x28747688e4f0b06) (w 0x27344f389651302 0x1b4c5028a151276 0x3ac2428c8510daa 0x24fe292815f0a36)) (q (w 0xd9c1c3c69b070d 0x3bf449f4dc3863a 0x4a409183fe927f 0x3eee77e893f0a56) (w 0x40d21f0cfad07c1 0x1b541c34fad9dfa 0x12121c3c9b3143a 0x295c41a8bcd23d6)))))) (q (q (q (q (w 0x21bc432886d0f1a 0x1d4a242c1110b06 0x1b6c5de920f049e 0x2e4c4618111090a) (w 0x24ec50a85fd120e 0x94c2c18965139a 0x260472788e50d36 0x1b4c4d983870daa)) (q (w 0x93e7f28851089a 0x464a129c1bf1f75 0xe1e3738f1918f6 0xd5648d835512e5) (w 0x10b2242c0ff2239 0x17ac15c84bd2366 0x47438783351736 0x12f62c18fb7072a))) (q (q (w 0x418a3a9c5751f75 0x2ef649d83871e16 0x266c5de8f6d120d 0x3adc1ad86871f56) (w 0x31ee722893b1c7e 0xf6c785c82f1e41 0x3eac483899b1edb 0x158c6e68685070e)) (q (w 0x26047228c7b0aae 0x1b4c49d87d90daa 0x2a0c25e4fd3849e 0x2e2225eca5d14ae) (w 0x12f443286db049a 0x9362c183951c96 0x25941268fad1335 0x1b544c0869b089a)))) (q (q (w 0x11c13a842c9fb3 0x2ee475282bd0cf2 0x1b6c30b81830e1a 0x20c42588a8310ce) (w 0x15c42e58dcd105e 0x160c7ec85570ac6 0x1b4c4b28fd3143a 0x93c428844d0d36)) (w 0x49f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,56826646987983072070380302455355416580),(3,31133418915280303409061913),(4,19949194611137382822494212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,8523206493555462152217),(19,34155733401252737667211269),(20,127005673848919),(21,596749970605233053198149886094),(31,1040430480170344473),(33,348491517900040957619132384437281909039156),(42,1040433780048076967),(43,1035941177416278159),(46,1035941177416278183),(83,47193029724323313617874886896212115460),(85,1540300897656692758),(88,121509860769844),(89,7121258456904046469277),(95,62870046294216368882516103),(102,69823804974946434722029711),(103,279807395833728110513388732462),(104,7121294493398921978018),(116,815204864639705113),(117,28412155085388391460806675),(120,968373436022988947),(126,89467447442462984099930120),(140,983027757818548724375283187716),(143,767606847874518221258622173202),(144,968374537145360519),(155,9445881515601102094542),(163,963870386419859607),(164,77379554359460933129224351),(168,140204444328124),(170,10330505457795518857223),(180,22065294554938933353062420),(181,9150485859658302169097),(184,170982581846078),(187,8117553784115428581533),(188,5192893613643441408948709278859385),(192,1661881595122647120),(193,572017632325910620),(197,7464798319493504782228792164196400),(198,1400689309610598431),(202,67103500276667713489936531),(203,1013416031178530976),(209,1589840494832894014),(211,1072087508490764745174706987016),(213,8228238752157246136460),(217,9408924972107741519924),(218,314470926191642825358326612016),(219,348490354683448933023864500195702692651095),(221,5172633491494854327299237135769750),(222,4685896368825488039984),(225,1022608295332222221181820608599),(235,8117351107838478622865),(236,4169401061505099178006),(246,1400689310483095607),(247,572004985794191385),(248,968389378672681031),(254,1008928926440464542),(259,8032705751221024315005589015511069),(260,6004316231099598000573751083728900),(265,94569275629700),(266,3579091732646768853000),(267,1040442026922156167),(276,10846928735012546469894),(277,10847144907794660253702),(278,1153053460767924428),(286,1040455772629491847),(288,819750800968704134),(289,1035927981531660455),(290,1035923583082487942),(291,1035927981531652230),(293,1445691218205073430),(294,2576165635006771215280497408532521),(295,77380144794878478813765719),(297,8117472705028417626265),(311,122113314269304002955452469),(312,34155733495842073737371670),(313,945862962411823154380201713688),(315,311992928758686608703401328670),(318,1148539963052540079),(320,4685981958111276752969),(322,38387564200831634563891248),(323,102266259734690),(325,11807303351597028188180),(327,13577312605488242360365),(328,402943173672859393384863905456401867415558),(331,14093884489946423025695),(336,11275640973),(338,936859236700397701),(344,6936863888217669286326006142279687),(349,9961593115210722435078),(351,1144019320927789214),(356,1144019870750777494),(357,348489191426448074502500003894478792548502),(360,108313439338637),(368,1022608598670229528097451417655),(380,122106193731489567728869417),(381,1085473625552068770),(385,633897842784590578244887249041),(386,99517480640674),(397,124258908332179),(399,122113314269300151913250857),(409,2398355982998929981462),(424,1878035133500973082),(426,348491517758022007082212539244086297018420),(428,75564874335441879278280861),(430,1000293939306801620495058313269),(435,12885893184),(436,32038784983802034472189980),(439,851279847053607069),(441,77077544157392071839424657),(446,17614238568165740544017971682778382365),(447,72541747719780215866728457),(450,103915527094429),(451,77380661380295180850315423),(462,34155733495842075348271145),(464,1720444882952609823),(467,1491011),(471,1148524020670759074),(472,869299743725289634),(473,17114726625),(476,8117513258317731070109),(478,860288145685758111),(479,1148522920622260386),(480,77380661380307823757148212),(485,77380661411839069939556472),(486,20856405592772658119983110),(487,1144019871287656606),(488,4685981958111478136924),(489,17114800353),(493,1860034479222349855),(494,279807093712908628154984661040),(496,8296198800612104747847812814921745),(504,1144051210052943912),(505,8194885799887981709009001524830237),(508,548888),(511,887298196832829572),(512,896305396087570564),(513,950348591616016516),(514,574474000446768720772995268740),(519,756683909819277361),(520,38386973864500975047729177),(524,112163609419908),(527,1612350795918467145),(529,1080956279209861169),(533,12027664488512367419398),(534,12027736546106405347334),(535,12027736550504854511622),(539,14430085321),(540,65894390187793823386845316),(546,4665484109443757495728421985124487),(547,963883583378350214),(548,1035941177416278150),(549,70126184003803232857030790),(551,8302034753246746378385),(553,1022576859977026962898186412076),(554,136351522422885),(559,137452779569315),(560,1040432130579177619),(566,1044949476249747589),(568,69823804943402543954854023),(572,15053020595190753755202),(574,923326993851793540),(576,31132238211059700178690070),(578,8523220018653901873175),(579,31132238179530654026555414),(580,20856405592772658254225414),(581,119860593524899),(584,99135754550044025355288644),(587,111225344864159681416372293),(589,129661463572743782413180940),(592,1153058959668248785),(598,100617461981248),(602,188022327484495),(604,1843415),(606,1022576859977004441051356209207),(609,15237582624165011775561),(610,108203546837467422882717769),(633,6815127335798129937043953392230409),(634,2271892346101135253292025345753104),(647,9445746396615218036881),(650,51083240913905368058355783),(654,140202431144134),(664,188022797295683),(668,12618144960200965808201),(675,1010193228122421061514877747227),(677,1860038329325281306),(679,9408924951217758970018),(681,1860056469454905366),(682,1153054010859176136),(688,12618969113984703586311),(691,140752186679453),(694,42540326499454121238571623780694286401),(699,61964864607564784649609361),(708,1585320400517718047),(711,1540281106178498585),(717,1148550411634270377),(723,77077913344507012476846239),(731,89464348029149190027550728),(733,1144037465621446814),(735,13208364209366676987945),(740,1067474072060362884),(745,1157548814124654728),(747,121509860671528),(750,8301859091418184933529),(751,16175079584),(752,1884387),(760,13208413748962578186278),(762,140204444582076),(764,1860056471401144375),(766,572008835561480223),(767,572004985794387999),(775,1080990367828877417),(791,277332120402588641210264829996),(794,257509664014224383754369138696),(808,108203325431501441642864647),(809,2630048225703114755991216331392294082327467280043341840388),(810,226503757905968),(811,152458630924802334858062705820768063848457),(815,1639370194458083372),(819,131957301805228),(829,13503584177088541343790),(830,13503584176538181550126),(841,1144046262788341966),(842,1144046262788341934),(843,4706091011659929360579525207965828),(844,1144046262788145329),(853,9224453021724241559709),(856,1148550409084117154),(861,1474656),(865,9445818460806795600017),(882,140754200436967),(887,77075699505508196780597405),(888,62871559003799854209179781),(900,1720444884026613847),(904,227053312335894),(905,77380661380295181387358370),(907,869278299422359576),(917,314467903397401868480129982505),(919,17114800321),(929,72845344589573134576918664),(933,1794244),(934,995365343147573310),(935,1769950938648330244),(936,16712081639),(937,7416320788742475587737),(938,1751958533056086060),(939,1823994134176776196),(940,1842008532686258180),(941,100617461948566),(942,188574767759422),(943,31435871731111196889497625),(944,16712081577),(945,11843318661460032880688),(946,3468379728163981434902),(947,178283314408939000453610389508),(949,1260136399559269751729759626670037723579990020),(951,3318029),(952,140202632290494),(954,3318031),(955,3350799),(956,3481873),(957,3547409),(958,725166955476254736),(960,7895918079571503816727),(963,3449113),(965,3514649),(966,3547417),(967,4058752127205888016406),(968,3547421),(969,3383583),(970,3514655),(971,3547423),(972,2040049),(973,1319590975911280644),(975,3252519),(977,3350823),(979,1153058955238588573),(980,13023869716791220797448),(981,3481897),(982,9445881504603368079519),(983,3547433),(984,1769972931565568044),(985,14352044320389790793794),(986,1783483730447679532),(987,14499618272979467206722),(988,1819512527466643500),(989,1842030525603495980),(991,1720444884026400827),(993,11252991316006586122306),(994,247718871904206868),(996,3547445),(997,1445725303736819750),(998,3449143),(1001,3547447),(1002,12876304794493026664514),(1003,13208337187766832390185),(1004,140754603090125),(1005,130305551278245),(1007,572010485164728342),(1008,1153054010858971304),(1009,14161453220),(1015,3547457),(1016,3252551),(1017,9445881516150924779682),(1018,3318087),(1019,3318111),(1020,34156213156237184156172336),(1022,314470925933311835585707712529),(1023,3481929),(1024,3514697),(1026,14942340130748496445506),(1027,981897982156013608),(1028,14610298737421724516418),(1029,80273342496821),(1030,111229919670200759126196271),(1031,864771401797632064),(1032,1143994578694602878),(1033,72541415930626955229036656),(1034,1148554806459539618),(1036,12987016795678822875185),(1037,3449175),(1039,188574767890526),(1041,963850593599782998),(1042,1589840493758914615),(1043,628941248031114869486241693846),(1044,12950091770787864870978),(1045,716156463525953590),(1046,1035908187637710950),(1050,3514721),(1051,995415378241978392),(1054,16107044917),(1056,77380661380308926490812592),(1057,3449191),(1058,3481959),(1061,32946918338680239438708780),(1065,1008886589873487968),(1069,3481969),(1070,810728206269186100),(1073,9408884439712907468979),(1075,3449209),(1076,1482915),(1080,4422080338314117699579800034803847),(1081,140203907621026),(1082,123708548333702),(1083,3137905),(1084,109959283810345),(1092,725163654659670032),(1093,824258248953815104),(1098,1477313184029876291),(1110,1085494517078286505),(1116,140203907670206),(1117,6752323574879898247313),(1124,945824577541333385854440710188),(1134,72845455382635813050351751),(1144,5829743139426986025015),(1151,711649014467035166),(1158,1002816059063685925770140729350),(1162,633898146196713666012750266489),(1164,4685909891719199383574),(1166,574474002033391393988452622470),(1168,8560329705973458739335),(1170,7464798319493799970670217594937361),(1171,7268841412844082880644),(1172,77681749056007523851034782),(1173,1396163717603188767),(1174,104466155495590),(1176,16108069005),(1178,16712007905),(1180,62870599741582824055120008),(1182,4685909891719199383577),(1183,8117472705028484702358),(1184,4685981958661636341798),(1185,62870599741582824055185553),(1187,99135754491495030840434713),(1188,17181712572),(1190,9445881516150924951745),(1192,188026622558295),(1198,238048428613654),(1205,15089828501747556081668),(1212,210560637919254),(1219,188029843783767),(1224,42540468476323463933190032844200886408),(1225,8892235973167320187033),(1232,544992735825420310),(1236,1481740908562669641),(1237,69824827285535),(1244,111225344864159682288812109),(1249,1148541615004549255),(1251,140754602918061),(1253,1153058959668248780),(1255,819741999438700567),(1257,17181835484),(1258,614078710462542822317719019545),(1260,17181835489),(1262,1116972980930379896),(1264,9408663734191759048854),(1270,11437373169105750794247),(1278,262474118076930293647676858374),(1285,175934678769724),(1291,14905541226988472623148),(1296,7121267464099139944478),(1301,1860056472676524126),(1303,1008912431551160473),(1305,119989097627488584571437060),(1309,1441187618913443871),(1310,1540287703718486089),(1311,1540287703919812687),(1312,12953510069),(1313,1612345848116011055),(1314,2892057),(1315,104465887043734),(1316,77077544396104293640642719),(1317,544992733879058492),(1318,3468379737509561810952),(1319,3579060201952221798408),(1320,1589827299619561545),(1321,1265568126448885833),(1322,1148536116574019782),(1323,3383639),(1324,2810185),(1325,77380476908349195665506464),(1326,3383607),(1327,1265545583842869270),(1328,9408924967160006328479),(1329,279253415144636436),(1330,905323042850414742),(1331,2629913),(1332,1071984270166614182),(1333,1720444884228038718),(1334,72544293883936524698296489),(1335,8892344063958369771673),(1336,8486403092793753395252),(1337,628941550262565268993883775129),(1338,9445818454208719208610),(1339,423386195406536712),(1340,2056412),(1341,17181802716),(1342,31133308234815860077920264),(1343,140754603049180),(1344,140202162249881),(1345,3383679),(1346,689133764974657566),(1347,470472529852196690280275697737),(1348,14094508165),(1349,16845971589),(1350,140204444582108),(1351,1335417),(1352,141303955062848),(1353,1013402835562471559),(1354,869299742987010207),(1355,140202498072764),(1356,34155880939183128199897108),(1357,141303955308608),(1358,2555846082063747991168796903096350),(1359,9998612718994336612418),(1360,869283245211238424),(1361,140204444451004),(1362,140202498072757),(1363,8117382627536096722968),(1364,15436030054),(1365,3137889),(1366,4685981958111478136912),(1367,16711999689),(1368,62870636662092569238446220),(1369,1148541614803034285),(1370,17114800360),(1371,10604191774),(1372,12987016787982040137801),(1373,64987179143083960426365063),(1374,141295700869184),(1375,31133566520765789206003734),(1376,140754200109225),(1377,1148518522441425049),(1378,3579091736498750930966),(1379,436900847076171846),(1380,711635268088356951),(1381,3579091739246523285552),(1382,176478126587984),(1383,29319919473864323361112112),(1384,1724931989905834064),(1385,589329584920166268654061821960),(1386,14094541001),(1387,140754603049148),(1388,77380144655278989489987729),(1389,14362288214),(1390,1720444882952658999),(1391,3137857),(1392,140202833838268),(1393,1035951067718557792),(1394,292766964819157014),(1395,571992890495336486),(1396,140754200436937),(1397,869296994543542434),(1398,14765629641),(1399,140752253886645),(1400,9445818456959310438560),(1401,7464798319496271834376094674976816),(1402,1040442026653720711),(1403,413506129334473252298058899497),(1404,16711753897),(1405,226505905651792),(1406,262470492037476332793191841836),(1407,1002834798742294250698641571846),(1408,12617949331),(1409,33249297426092078395867158),(1410,9445818439365111021737),(1411,7933005284632488460420),(1412,8892235963271715520648),(1413,1153058958325850293),(1414,1802455),(1415,140200686035113),(1416,140751247286460),(1417,9445723861023284641954),(1418,175934678769712),(1419,38386973864503723826798623),(1420,1720477),(1421,194068164886576),(1422,13577312602189103489072),(1423,136905371713608),(1424,3416373),(1425,1153054009516851357),(1426,968387732626989206),(1427,13758963869),(1428,1080947481573662744),(1429,12282405021),(1430,855784546259771542),(1431,210560839303216),(1432,725163659088871452),(1433,1044928033222500424),(1434,1761373),(1435,544992733879042096),(1436,3383655),(1437,116010759012502),(1438,905316444773875824),(1439,17114603708),(1440,227055460081686),(1441,194070111248406),(1442,5192893615457346723779105988591778),(1443,10330568524684251570193),(1444,76773541869104381845233790),(1445,572010484829126678),(1446,8892235973167320187016),(1447,1040445326731427912),(1448,77380107905913727063859369),(1449,227052842434582),(1450,13422362677),(1451,13423247432),(1452,14362001461),(1453,14362771542),(1454,905310946544763025),(1455,175933739245628),(1456,14899929238),(1457,1157549363880935602),(1458,1720497661725384759),(1459,1396185707835744294),(1460,226503757905980),(1461,571992890830938150),(1462,2629929),(1463,4685968444011913281567),(1464,10200981528),(1465,77380144655274040412618911),(1466,1544804498760589406),(1467,140202833535135),(1468,1441221704109391903),(1469,227055460081734),(1470,3449161),(1471,31435650401713008532815880),(1472,136354274590840),(1473,31435650401713008532832264),(1474,140754603065566),(1475,38387564200847577482453033),(1476,572008833883758630),(1477,18777556473199826381419965279472074758),(1478,2150190453584585897409895756611588),(1479,103915996954786),(1480,3449129),(1481,9445602259984048185497),(1482,14094499972),(1483,1085495068646285488),(1484,12282405028),(1485,1540300898059345990),(1486,120410952949917),(1487,1441221704109449264),(1488,194072325898302),(1489,572010484359217183),(1490,572010484359241759),(1491,1126024165750956215),(1492,15435874357),(1493,2810167),(1494,544992731194359816),(1495,89464680070535919931039782),(1496,63476206507170135196876932),(1497,4685909891716514758676),(1498,3579091739246523301948),(1499,1585329197751697481),(1501,999917328869679127),(1502,633902378027436680966598549604),(1503,31435023117833409453522952),(1504,279803768023161519357078847496),(1505,153941761531912),(1506,1585329197751713809),(1507,1787965337157812228),(1508,1153027620096827559),(1509,99135643779503741924089881),(1510,1261030437330010129),(1511,1802419),(1512,31435023117833409453539336),(1513,103366375415972),(1514,3800421132487614603286),(1515,631424683858633245882367418390),(1516,9445813941812663328947),(1517,31435650392705809278074888),(1518,99136086640987943144570948),(1519,99135754459968184181399577),(1520,131948442361897),(1521,869298644079460514),(1522,34156213174255431157792848),(1523,34156139369260889183748144),(1524,141303955308644),(1525,141303955308656),(1526,122060488827037),(1527,9408830389920510238877),(1528,123615875086332472095555588),(1529,12148162733),(1530,132506252222617),(1531,180871340654600),(1532,900799097895395409),(1533,2398355979149095649288),(1534,756683907134595081),(1535,14942159953224739758086),(1536,2398324448454548594696),(1537,596757224049551356717799039121),(1538,999917328870793417),(1539,31433842382079911780335624),(1540,77380661420846272550281435),(1541,7895855029175781105673),(1542,1261038134985170951),(1543,2398346971949840908308),(1544,2398355979149095649300),(1545,11437373174605322436639),(1546,140754603065534),(1547,10330568534579856269337),(1548,1261048029516038149),(1549,1261048031395127301),(1550,16710893621),(1551,136901278040116),(1552,12885426229),(1553,12886376512),(1554,136904701436071),(1555,99135754568056224505602065),(1556,815247201341333638),(1557,176473294159880),(1558,2398346971949840908296),(1559,1261048030589820950),(1560,262474118335261271873208705030),(1561,1261037034399662085),(1562,8117414157133750182035),(1563,18777455051249496808386898365258080264),(1564,572010483352567839),(1565,9371909852130196578344),(1566,137454121574547),(1567,176478126571600),(1568,3579082725450198794288),(1569,104465887043719),(1570,31133566412661804285370376),(1571,693321382779867170222953979929),(1572,7084261340878643585047),(1573,1286291),(1574,176475777458198),(1575,1012738319093439244299231444996),(1576,110512261300377),(1577,1441187618913329169),(1578,99140034284752113634713625),(1579,108202661339699891323461673),(1580,13614165527149926465544),(1581,1761476),(1582,1720444882482896927),(1583,1585388572453380169),(1584,89464679944432381115809817),(1585,963859941059395735),(1586,103367843513964111937658905),(1587,140749636509869),(1588,62870636662092569238446216),(1589,1720444884228038750),(1590,2150128559605231334346751075393563),(1591,1540300897387798553),(1592,1616862092798517342),(1593,3137895),(1594,1144019871287582878),(1595,963857191877664901),(1596,8117414164280642871441),(1597,5192928280800761290478371358826561),(1598,1013428127752904902),(1599,12617965749),(1600,1638547),(1601,14430027926),(1602,9150553435095270719608),(1603,1148555359033999519),(1604,7342628397935618048132),(1605,76775645027646455489609894),(1606,34156213174255431560249392),(1607,1396149973036556313),(1608,34156213174255431560069158),(1609,1153054004214702176),(1610,38387564205347329960124464),(1611,9408924951217557463185),(1612,38387564200851427920691238),(1613,77380144655277888233537695),(1614,110511657263237),(1615,7748727289405614060789395989651518),(1616,70428452356703584127434902),(1617,1022593787373476292885285101641),(1618,14093983877),(1619,11275280424),(1620,9445602263832338882705),(1621,71937838568131166416920721),(1622,8264965591174996852832),(1623,1040435979809603759),(1624,4464580488032411901977),(1625,67798375979968114178987276804064550971),(1626,9445723863772332130472),(1627,8486511133003174191143),(1628,210015244132399),(1629,8855401035659521876039),(1630,1044962122310688903),(1631,77380661366797577248817318),(1632,124807187701924),(1633,99139185693982980500168729),(1634,99136086640974748669059080),(1635,15235195044),(1636,1085494515534733448),(1637,1067447680156934276),(1638,12953493667),(1639,131952670613609),(1640,1040432131183132807),(1641,9371810781190369296534),(1642,1148555360108028108),(1643,9445881487560401133730),(1644,100617462079638),(1645,4685968442362645954608),(1646,314470925933343356385992605713),(1647,9261089783251350077590),(1648,963870386419851397),(1649,1153054010858520697),(1650,314470925933311831188466696223),(1651,100616455241791),(1652,111225861386506744800010288),(1653,1148555358832672879),(1654,1148555358832025663),(1655,1080943079768596521),(1656,1724914395572043824),(1657,9408663735841026490518),(1658,8117414159882596360325),(1659,13208332683068834390054),(1660,15053034108739421585474),(1661,13208337187765825708079),(1662,71939277553794800009076881),(1663,9408924972108614082722),(1664,950362887616266381),(1665,1080943082117406761),(1666,219),(1667,1843410),(1668,1013422079767650473),(1669,8855301925678172479529),(1670,100616052662425),(1671,123707340529832),(1672,1080973869852729385),(1673,9445818439364506919072),(1674,140202833617017),(1675,7896021713497137275014),(1676,8855473082259450224692),(1677,1144014365272825887),(1678,574464933503090080909326614660),(1679,99517749076101),(1680,100617462030469),(1681,1080962874736451636),(1682,1144046255204147305),(1683,1080963974248079414),(1684,1144024264971591785),(1685,900806795013726238),(1686,131954818097257),(1687,900819989153259574),(1688,131956831363177),(1689,13208440776058034642985),(1690,120957151789188),(1691,7379517371482253041727),(1692,12080586852),(1693,1474681),(1694,9445858997603434987730),(1695,900818889641631796),(1696,1144040757646008425),(1697,1117020816129196073),(1698,115461677079162465094197310),(1699,118211593429015),(1700,227057674731582),(1701,175934544551984),(1702,8117414168679226278045),(1703,99136086640987943144554504),(1704,1085491217402151033),(1705,1720444882952527919),(1706,131957301805221),(1707,131957301944485),(1708,13208440776058035019846),(1709,140754602934462),(1710,13577880128860883583024),(1711,140752253845685),(1712,12617998517),(1713,869296994543485073),(1714,1144017671592853558),(1715,1044945627757215825),(1716,14647012062339038109700),(1717,126455112474729),(1718,1035946125218201747),(1719,154487894032464),(1720,1720444883154198590),(1721,123314603042287727034376258),(1722,31435871731111196889522201),(1723,990898033511088249),(1724,111225344864159682825683021),(1725,140203571814588),(1726,3800421132487614603289),(1727,235851754471504),(1728,3579091732646768836616),(1729,1261023840260128773),(1730,77380661164111953040498845),(1731,12214804534),(1732,140203907727582),(1733,8892375574860163776647),(1734,1040449725516660871),(1735,2040001),(1736,31435023117832309941911560),(1737,1441214007528095785),(1738,1657386792460812336),(1739,8781690634858913194150),(1740,968373436358566035),(1741,16846127300),(1742,194065480204308),(1743,1153061707239055519),(1744,99135754491495030974652441),(1745,108210667240147475707183151),(1746,1396151622303997977),(1747,1396149973036507155),(1748,130305551278212),(1749,869295345343127702),(1750,4685896368825488072733),(1751,74961333785352945877303326),(1752,136347026006057),(1753,1585336894333083677),(1754,981897982156111924),(1755,869299739899117598),(1756,131957301944492),(1757,11274723368),(1758,1657386792460812368),(1759,77078171589914098054824056),(1760,17114800369),(1761,633902378027260994945760813120),(1762,1153061709118283964),(1763,9445723857174792601762),(1764,1720413),(1765,1761437),(1766,119860593524836),(1767,16107118704),(1768,855784545857036423),(1769,1085494517682479270),(1770,17046683769),(1771,9150589481488032718968),(1772,9408924967160140701858),(1773,1261038134314082312),(1774,13209454081026391023695),(1775,1148536116574019785),(1776,9445881519997537714296),(1777,1794258),(1778,67962582286406772106685809587392741382),(1779,1148554258851373176),(1780,74961333861926786544353400),(1781,131404324577447),(1782,9150490359409638965264),(1783,14430052485),(1784,981897982156210240),(1785,1396146124343336982),(1786,12027664488512367419431),(1787,7121303500598176719010),(1788,886453928013460628651850924055),(1789,86441664383096057816621070),(1790,1396172513696210991),(1791,103367843486942514710650889),(1792,5030532793992940392373678862835737),(1793,1153061708178661557),(1794,6752283041383941660825),(1795,9445881489759759950000),(1796,17614157431096058850378155918396276740),(1797,8892375605650314944687),(1798,1153042463839396004),(1799,210015244607582),(1800,1720444882952659003),(1801,141304357847104),(1802,141295700803648),(1803,19932323944),(1804,14765711556),(1805,1720568580225638479),(1806,19949194611138482535448580),(1807,108312969494662),(1808,84633957714755315162095636),(1809,421967749342159459622661945971799740268548),(1810,1085497813599821956),(1811,544758600885731275451612602376),(1812,2056417),(1813,544992731194376212),(1814,31433842382078812268691464),(1815,3088713),(1816,1612345848116158543),(1817,99135754586070623149162501),(1818,1720444883154100286),(1819,140203907621071),(1820,1153061708514164909),(1821,1080983771162443888),(1822,193528475689054),(1823,140203907580092),(1824,855784546460033047),(1825,968389382498754719),(1826,140203907260589),(1827,981902380337037398),(1828,9445602263833748308127),(1829,572008834085142576),(1830,31434469665959508711882760),(1831,17181352093),(1832,1148548762098712766),(1833,210560839303228),(1834,2157993197354145491184893405147838804915736991249098678301),(1835,14462814868921438027822),(1836,67103316034419602213765266),(1837,122060220711062),(1838,122060220317767),(1839,571992890495336470),(1840,981897982156275909),(1841,519972560299795235629690440237428496515116),(1842,119860861976776),(1843,1396185707835744278),(1844,1261055728110739476),(1845,65894242622850078675615876),(1846,122408425186410819356295234),(1847,119688342092277903713206338),(1848,207262103035942),(1849,227057674862654),(1850,105785658223679725256687646),(1851,70126220951332925597876358),(1852,8560329696078257004680),(1853,8228216240753963761694),(1854,1121528813869580400),(1855,140204444623049),(1856,3210026233039891406868),(1857,7674638256168252850309),(1858,77075773310500540066898082),(1859,3712121695556710948919719785340936),(1860,1080990367829262441),(1861,140203236532431),(1862,3088737),(1863,1585320401457192977),(1864,2040033),(1865,1035950524204638342),(1866,1126032413833306332),(1867,188031454339142),(1868,1843396),(1869,1605811),(1870,815239503753060485),(1871,77380144830941916288123055),(1872,5192893617573409702023919610232966),(1873,100617260572807),(1874,436900847076171798),(1875,544997683829129289),(1876,1080973873006977129),(1877,140203706032318),(1878,87971199066245),(1879,111225344855152483302383633),(1880,63778253305456582278062212),(1881,34156139369260889183625233),(1882,8486470663288422318214),(1883,9445818454207913902242),(1884,720663361822457991),(1885,87421443252359),(1886,14093884491596093440062),(1887,115457101755155197662339103),(1888,995348850271772694),(1889,62569327548887949571621000),(1890,108313439436965),(1891,10738671751),(1892,9482513769128321556613),(1893,905331838540906661),(1894,99517749067908),(1895,4685864846374794895368),(1896,92367097765961),(1897,1585320400987488287),(1898,16711868605),(1899,140203706294494),(1900,9445723867621696700548),(1901,77380661380295180246335647),(1902,12618036868861838041110),(1903,17114341533),(1904,1441221704109490207),(1905,14130714927699797540944),(1906,14765670469),(1907,227054990180374),(1908,38387564205347329960124424),(1909,197370860912702),(1910,118210789040263),(1911,1540278906014588953),(1912,108314513285254),(1913,990907379360374918),(1914,12655038445049581412407),(1915,3800421132488084480022),(1916,9445881516150320652447),(1917,9445818456959444811977),(1918,14765596805),(1919,140754602672239),(1920,8892344075504718176401),(1921,16712081609),(1922,140203706269886),(1923,1085494518957596873),(1924,9408884439714182586569),(1925,1855536378965319711),(1926,9445881521099398504670),(1927,3579091732649453518896),(1928,66525352976425),(1929,16107602032),(1930,110512261243030),(1931,77380661420840224095264902),(1932,9445881516149314142367),(1933,137454792704157),(1934,1697904892972556313),(1935,9408663734191356371094),(1936,1585320401323089951),(1937,140203907579965),(1938,118211594543254),(1939,1761485),(1940,761195758468907153),(1941,140204444467390),(1942,140754200355017),(1943,1720525),(1944,1148544913002610895),(1945,292768064666525718),(1946,1441187619047546897),(1947,1612420065218322502),(1948,140204444549345),(1949,108312164221061),(1950,16712081633),(1951,1396185707164459033),(1952,14093884491596093202487),(1953,14899929286),(1954,122060220809351),(1955,999917328669024391),(1956,999917328669073543),(1957,1441187618577842207),(1958,1013409433236267165),(1959,2547999),(1960,479160113093157670346596577339296537124894),(1961,8523395679382683246727),(1962,1153045214430625887),(1963,1261048029516054545),(1964,2039913),(1965,4685936917165254303785),(1966,122113314174702019078856733),(1967,17248583861),(1968,69521425950599287018160262),(1969,8191322758109539254407),(1970,12618036865012607426579),(1971,1396149423549374502),(1972,1585320400517701661),(1973,138003609215111),(1974,3579082729298489434143),(1975,1802387),(1976,77380144857966262831538351),(1977,1126023616666280117),(1978,1153061706366836926),(1979,17181581517),(1980,628941550262556261794629034137),(1981,111225344864159680946511889),(1982,1585320400316342301),(1983,122060489285767),(1984,16711999657),(1985,4685968444013859700798),(1986,111225344864159681416273961),(1987,17114693857),(1988,122060489285782),(1989,1720444884026400823),(1990,596756922297743321426036015254),(1991,122060220588185),(1992,100616455241875),(1993,8523301086195570999432),(1994,905311496300576903),(1995,96720817879224513078886439),(1996,2089209),(1997,14765490357),(1998,14094500005),(1999,9408924972660920205478),(2000,103915996053532),(2001,886453928013460628651850924038),(2002,206716307120201),(2003,1013429776953188487),(2004,1441187619047596073),(2005,9445881514498435940514),(2006,990902431222505640),(2007,1860034479021023257),(2008,1000292125659808758376048214045),(2009,9445858986605231325346),(2010,13208364209916567281737),(2011,1540300898059345942),(2012,716156463458951304),(2013,8117472705028484751513),(2014,1860056470931382303),(2015,1544804497015447583),(2016,1144046262788169905),(2017,140202900865202),(2018,1153054010523426989),(2019,1540282755445891091),(2020,9371914347487110922366),(2021,139654620758117),(2022,1540287703248609302),(2023,1396163716931960851),(2024,118208238657683),(2026,7010555477762455486575),(2027,1080973868241920017),(2029,1144031963700273247),(2030,9408965504507206557855),(2031,1044931881915957381),(2033,140204444598494),(2034,15033376864),(2035,2576128491667288936085707345477676),(2036,1540300897387995167),(2037,16644833376),(2038,8264857501485405077600),(2039,123709823656117),(2040,15235514564),(2042,193520556818509),(2043,252559716987521837668862312452),(2044,1035927977974374454),(2045,1248986025796747394734326425294449235749904430),(2046,111225344864159682557190192),(2048,262474421489161483201370275844),(2050,99135754568063921825587268),(2052,8560329705974398263431),(2053,995408781037994008),(2054,119687567288493311217205314),(2055,13503521126143398363185),(2056,1148538863406547101),(2057,9371662145907978174590),(2058,103366241026201),(2059,262474119257666047147497807878),(2061,886432171444096440866301599782),(2062,8486358058453056209064),(2063,89464975227449398050234376),(2064,111230030337156604477898832),(2065,99135754595085519656919108),(2066,1860034478551121945),(2067,945879886450987568304639893526),(2069,1540282755446136851),(2070,819750800968704151),(2071,4685864843627626627103),(2072,4685864843627626627097),(2073,38387195238940657437827097),(2074,100617462022276),(2075,1153061709118554175),(2076,999917327058518166),(2077,57732960210176722196512927),(2078,2150158270771006118245676999958572),(2079,104465887043750),(2080,77076400513297743734030366),(2081,15089914069593136472110),(2082,1860043277261791305),(2083,8560104494653659881605),(2084,13909417045358889328681),(2085,15033172021),(2086,1540287703248461831),(2088,999917328065093785),(2091,4685981958111478079561),(2092,38387453493357689371549721),(2093,1265568125979009046),(2094,59485062437010571816014483202435497988),(2095,4685981958111478022175),(2096,106390158108042179981795401),(2097,77077913330996213594734751),(2098,13577348635934729969705),(2102,100617462005910),(2103,11363487112520941248532),(2106,59847953106111429574983815),(2107,139650057355385),(2108,9445881514498435940416),(2109,1148522920622260288),(2110,1265581320789745686),(2111,1085478022457639057),(2112,141303418191936),(2113,140202632290487),(2114,141295700672576),(2115,12752183459),(2116,1148544913673797807),(2117,1396163717401862163),(2118,11806335077677747380245),(2119,111225344855152482161532969),(2120,14905446628856175190060),(2121,1035947774888738918),(2122,9408830369026366742681),(2123,17046683701),(2124,10738671639),(2125,8892344074404334141599),(2126,684616416888258584),(2127,1148550409084117161),(2128,1148522919883980959),(2129,1153061704621793442),(2130,77380661294718541593206942),(2131,14905446628856040955950),(2132,6752224486340569366628),(2133,824246153117728868),(2134,9408956502802892759160),(2135,53199193144132843315757192),(2136,72846340745289857961836680),(2138,66497340275413366768640145),(2140,631422265933558358490490306588),(2141,1153061707842969759),(2142,1153061707843092655),(2143,761192458859872272),(2144,1540300898059345987),(2146,9445602264932790157474),(2148,1022608598670481769261687382103),(2149,4685968447862754230310),(2150,111225344837137533896097839),(2151,1040432131384615062),(2152,13208693008427788361832),(2153,10847144917140509089798),(2154,108205613165573941303795816),(2155,9150409306713055330424),(2156,77380661420834724993491106),(2157,131953475919984),(2158,5172628522505696164563586839732311),(2160,1144014922814079126),(2161,1148555356684542047),(2163,9150301217023463555192),(2164,9445818456959310102673),(2165,9150598493085333971064),(2166,9408920465212263628959),(2167,9408956492908697215096),(2168,614081130122143145027645145104),(2169,5645383803774993989662),(2170,3023169),(2171,1482909),(2173,4169428084752130891798),(2174,13208377720715449131055),(2175,202864257908784),(2176,851279289914916892),(2178,1441214007528112175),(2179,1148555357825917087),(2182,9408956494009484279928),(2183,42540468476323463933257597833727721631),(2184,981896882443313287),(2185,1035927981732978822),(2186,13577744987886713684072),(2187,1585329197751697425),(2188,2150098845719631791801134055735300),(2189,34154847921514998585786385),(2190,8523220018653901873302),(2191,13245334264205454065726),(2192,111225344864159682556985361),(2193,1441214007528112145),(2194,4169401061503622692881),(2195,9482743412571371135040),(2196,1117016417478754424),(2197,111225861422538290866479152),(2198,115457101755155197461012511),(2199,77380402864621536135602263),(2200,34156213156237184156049425),(2201,7084265880767993774144),(2204,1130539859737911416),(2205,8560329705973861654694),(2207,12101573059248096878609),(2208,140754602811582),(2210,8194407950801318875095517500932140),(2212,13208364209366677250121),(2213,41543060570417834259477853543242899606),(2217,9408924972107808653471),(2218,1117024657037140041),(2219,8560158547195238596744),(2221,77077581330114941900103842),(2222,7121267469051774681250),(2223,8523265057399357382818),(2226,633898146455076184830179205282),(2228,1085495618804056136),(2229,72845455265533977341075592),(2230,77380144848956864553672879),(2231,75868987556423628141985954),(2234,9445746396615621025951),(2235,824246703410585736),(2236,31433842382078812268691473),(2238,9408843892472384053320),(2239,1261055727171215367),(2243,911162256478245234053829091376),(2244,4685981960310971154480),(2245,123157382897760),(2247,136904701649097),(2248,77077249176143168443449368),(2251,77379554427031422361657444),(2252,103915996954791),(2253,9224435007325262430370),(2254,1080990361453142057),(2256,77380144830928721678827695),(2257,453132301362538162574064222273),(2260,115457101755155196991250463),(2261,8560226109437932413063),(2262,860289795288826018),(2263,122113314269300151913152556),(2264,111225344864159680141066285),(2267,77077544328550300773507217),(2268,89464680079540369936924708),(2269,154485075001366),(2270,311994441502579288907440308268),(2271,19647332181198187853430801),(2273,1532085),(2274,3210026236889792905241),(2275,93702081588658444217532423),(2276,11843201538727361036295),(2277,15089945617330784911409),(2278,109962438058089),(2279,1080956277666685031),(2280,274853518764904977228000968708),(2281,76773541770015293968515198),(2282,1035911485299957784),(2283,72846303932866503835402393),(2284,126454776930409),(2285,126457259958377),(2286,1085495069048594558),(2287,761197957491925097),(2288,131952335069289),(2289,8855198339041673674776),(2290,16643981365),(2291,16644472952),(2292,423386195406520339),(2294,37272551695187691657453164375678201947836954255426),(2296,139650057355365),(2297,121509860573212),(2298,14832746524),(2299,122113314269304002955452476),(2300,14905446628856040898589),(2301,1860056471602651158),(2302,1085491220020043977),(2303,31243165790062034667771597465085746602278830645254),(2304,59848063818106017361830023),(2305,1860038328989442073),(2308,115461566069896214288719937),(2309,10469416988),(2310,131957301542989),(2311,15237582615368918556697),(2312,3210026235790281138201),(2313,1022611318753575902177330470999),(2318,66494757438472782466326536),(2320,423386198627786759),(2322,12618144956902162227225),(2323,1697926882869567510),(2324,1860091655303389209),(2326,16712073441),(2330,131954817966121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742721 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9d65ff91e91219 0x3f9233cc3991f51 0xf6c417424f849e 0x243617e828690a3) (w 0x54c5dcc0f71c11 0xd9a7d4c111181a 0x1c7a7e9cd3b06f2 0x155c2e54fd98d22)) (q (w 0x1dc41dd8ab69fc3 0x20d47f085790b0a 0x333c6bb86db10da 0x39a407b8bc68ee3) (w 0x36dc806908b181a 0x73418184e70712 0x427488b88a70ba2 0x28dc4778fdb1726))) (q (q (w 0x1dc4518895313be 0xc742ba85570a5a 0x1614437878d0fa6 0x1b6c43688351fc2) (w 0x333c6538d771a76 0x3fa4487430386ce 0x2f1444247719346 0x357c69d4d779196)) (q (w 0x20d42e54fe19fa6 0x3f842ab86db10da 0x3f4c1818583199e 0xba486d4303849e) (w 0x3840d88f1e9fa7 0x3eac6cf80c51bd6 0xe344ab88f50622 0x201457e84af2122)))) (q (q (q (w 0x1b9c53f85591396 0x2e3c172840f09be 0x25a44b6897111aa 0xabc16a895b122e) (w 0xe3626c83811c9e 0xe34257c2e91b9d 0x20d42e585cf1fea 0x1fbc1f283df10da)) (q (w 0x34ec66786db10de 0xe36127830306b6 0x272c4ab848d2079 0x23d417286e71b3e) (w 0x256c4b4896d12e2 0x16042bd8585095e 0xf941ef838d0af2 0xc0c36d886f0fde))) (q (q (w 0xe361ad824f199e 0x367c57e838b12ad 0x25c447a82e509ce 0xabc4ad896912da) (w 0x38ec7ec8b8e895f 0xba47e9894b146e 0x15e42c0857b095e 0xf7c2e585d10712)) (q (w 0xd6c43787ef07ca 0x1b6c43688351e42 0x155c2b18571199e 0xe361278303071a) (w 0x1a84257c7091009 0x386c6e783e523ee 0x21bc3f785cf1fea 0x295c860886d106a))))) (q (q (q (q (w 0x219454185831c1e 0xe344e5cccf0db6 0xe36127830306b6 0x37ae37f86e71ba9) (w 0x21b441a85cb0aae 0xaf43534f1f8db6 0x27347d5c84b15fa 0x216c83283650da6)) (q (w 0xd2c17486db10d6 0x3f4e273857b0b02 0x23bc56b8d5d0e3d 0x155c2ba85d11fa6) (w 0xe2478f85791bd6 0x373c1748b3707c6 0x21b441a886f0fde 0x333c36d886b10b6))) (q (q (w 0x36cc4024ad7994e 0xa426aecff507e6 0x47fc57f83690f42 0x35745cd8533008e) (w 0xf646e78ea718d6 0x173c70d870d15ba 0x1ebc3f789cb0cf2 0x329c436883510de)) (q (w 0x38447078a572182 0x21945418ad70b06 0xc0c1c68ccf0db6 0x3e848804047849e) (w 0xa466cd86fe849f 0xc9a181c09b08e9 0x8f400b438d9d36 0xf66110878e847b)))) (q (q (q (w 0x3fd46d98e1b1009 0x21944368a83106a 0x292c36d82df142e 0x2cda4e5c583166e) (w 0x3f9256bc2e90c52 0x2f641934047808e 0x2f6609590e095ff 0xf941ef82e52121)) (q (w 0x47e416e8af29abb 0x366e4028d5d06b6 0x37ae6ff8d830009 0xd6c8fc880d0e01) (w 0x2bca406cb3707c6 0x20341ad880509ce 0x139c7b4480d966e 0x3a6e2ba90109bff))) (q (q (w 0x45629981150231 0x4661dc8d010335 0x13d20cdc7d50ab9 0x37ac23c8fb707c2) (w 0x36cc7fa85cf1c36 0x1cf41b343e18b06 0x1f6a2aec5c3008e 0x72438085291f76)) (q (w 0xcb43b886c90d9e 0x26241bc8a41064e 0x286470a86d71296 0x155c36d886514ae) (w 0x254c7638d348ee3 0x27cc4538efd03b6 0x32f407247d58aae 0x358c15089e91de6)))))) (q (q (q (q (q (w 0xcb469986cd0d9e 0xde44ca83272386 0x225c4bd8a4103b6 0x24fa150c64b125e) (w 0x24fe48d87db92a2 0x24fe49f83792029 0x76c1f58f9b111d 0x295c36c82a1127e)) (q (w 0x333c36d88651672 0x13642ab87d50dae 0x1b5449f42a18e52 0xa844f3889d03b6) (w 0x11c3b88ea709e2 0x219452b8ca70b86 0x20d42e785cb0aae 0x157466786db10da))) (q (q (w 0x71c62485328543 0x25d47d687db131e 0x13c44d688930dae 0x26cc49189bb1d4e) (w 0x172c2e785570542 0x21b441a886514ae 0xa862ae8ccf0db6 0x1b4c4d987291439)) (q (w 0x11c15083eb8b06 0x10346a742a18b86 0x15d4355477180ea 0x38541f088ca8d57) (w 0x40ac5f843e19452 0x15843ac47d58a62 0x40ac298886f0fa6 0x171a2b0c86514ae)))) (q (q (q (w 0x360a2e3c4e70ab6 0x1c461947db80e2 0x2fc65208d3a927f 0x36cc70d8fa91336) (w 0x230c3948a1d0b96 0x171c3698a151366 0x21bc3c6853107c2 0x20d44328a8314ae)) (q (w 0xfac66786db10da 0x19b421385ec87c3 0x30ce5418e1a8b8f 0x3126436883510ca) (w 0x28740148a2b1425 0x26cc472872921ee 0x1b6c43286d31432 0x157415083e1199e))) (q (q (w 0xfac2e18047194e 0x25ea150c5c3008e 0x23dc46b891b04a6 0xf867078a3084a7) (w 0xaa1f5d0651451 0x25ac29a402b818a 0x15d41c18d4c8abb 0x19e46d98e629a03)) (q (w 0xd943f78a83106a 0x21bc432886d1892 0x272e2c186db1396 0x260481a84151ebd) (w 0x21e4126899b0daa 0xa8465389cb1da2 0x287434d89cd142a 0x1b4c2e180470e4a))))) (q (q (q (q (w 0x266c5958d3890f3 0x160c1508add1397 0x170c0238725143a 0x2a0c369887911ca) (w 0x272a595c6db10ca 0x23945958ed1049a 0x1a6c1508ca710f2 0x170c0238725143a)) (q (w 0xb7c1f248798da6 0x185c46489cb86ca 0x1fbc54188670db6 0x3fd441c882f1062) (w 0x452a595c4770b06 0xa2407f831122de 0x2324299899b120e 0x185c1c1824d18ba))) (q (q (w 0x26043028d6b1da2 0x2a0c43386d50db6 0x3fd4417883114ae 0x21e423b8b2b11ca) (w 0x1a6c3928a1d0b06 0xa8465385c3008e 0x2032126c6d31276 0x21bc3f785570ab2)) (q (w 0x21ac42d886d106a 0x15ec7d544778db6 0x2bcc26f84770b96 0xf8c1ad836506be) (w 0x1b9c4e68a1515ae 0x11c36c83d70e92 0x1b4c50c82e90b86 0x21bc3f78ca70542)))) (q (q (q (w 0x21ac42d886d106a 0x11de1268ccf0db6 0x1ec2406c1d30d55 0x3a6c3ee898106c2) (w 0x241c08881c10752 0x172c0cd858f0a66 0x239438289cd142a 0x3a6c4c043a98696)) (q (w 0x201448390a70382 0x230c1d4857b0b0a 0x196435382bd101a 0xd6c5798f1b09be) (w 0x273450a8ad707c6 0x295c43787ef05d2 0x216c492889d10ca 0x21b441a8a1910d6))) (q (q (w 0x11dc47286e70db6 0x1b641eb8749194e 0x333c15085c3008e 0x1742023c6d3049a) (w 0x11c273908f0932 0x21b4435883510b6 0x9346678a190db6 0x11e65382a10da6)) (q (w 0x75c07182c519f9 0x55c29a80610836 0x219452b886f0f1a 0x201a126c4fb018e) (w 0x28aa150c50709f6 0x37e429b43a98b06 0x15ec2ac85ca88ef 0x1d4e0df87528b1f))))))) (q (q (q (q (q (q (w 0x29d23d8c3111f85 0x13642ab86c10d06 0x1f7639e85cf0b96 0x173c2e585591ae5) (w 0x21e63358708901b 0x11c2e18a2f1a75 0x266c9098a129193 0x31761ed83669657)) (q (w 0x353647d8f511225 0x42ec0d991dd1d6d 0x24e20d9c3c10c66 0x229c75b8099038e) (w 0x35340d9898d12a6 0x13b482286d518ba 0x23244328047089a 0x172c2ab85cf09b2))) (q (q (w 0x24e636d886d106a 0x18fc77e8d8b1a69 0x24046a6ceb7013e 0x418a6b5c8f711e6) (w 0x360e4bd892f22fa 0x27c31f898708e5 0x295c3ec8d83130f 0x35344f94d8390ca)) (q (w 0x35ac6c1898d12a6 0x11c49c86d518ba 0x173c26c88c910ca 0x21b441a85cb0aae) (w 0x1c946ea49398db6 0x250c85a49399272 0x248c47d88db1126 0x250e2ab888915ba)))) (q (q (q (w 0x23ec44991331e51 0x1c3c15c91f898bb 0x31741ca8a4b1ce2 0x11e44028561003e) (w 0x11c27689431b66 0x383c464814d07f2 0x31242fe88651506 0x173c26c8ff50b96)) (q (w 0x158636d886d106a 0x158425e89871359 0x295c02385cf09b2 0x1a6c464886d106a) (w 0x12f636d88651272 0x289a2b0c8c906cd 0x28f44ce4939947a 0x335c1ef83891172))) (q (q (w 0x1bfc1aa835b10d2 0x250e29686e7138e 0x26345a490cf1271 0x155c2e18943134e) (w 0xd6c5058b2c9273 0x263463f8b49060a 0x24e439289a712a6 0x3ca24a1c19d1e42)) (q (w 0x269c453898d1692 0x261c82281b2930f 0x155c2768a571272 0x1c944c389128367) (w 0x173c2e584ed0366 0x158436a8a571286 0x219443787ef008e 0x232436d886d106a))))) (q (q (q (q (w 0x1b4c59541b3897a 0x6cc36d8865208a 0xd520d9c4bd008e 0xd564c68725138e) (w 0x428c360863f1329 0x24e617b87250d0e 0x27cc1888b4914c9 0x21a41828939134e)) (q (w 0xd543928d829273 0x13642ab8939131a 0x170c29685cf0b96 0x25ea1aac86d106a) (w 0x1b541aa4939a082 0x12f446486db008e 0x18fc85843558366 0x26b44c78975013e))) (q (q (w 0x354c7fd49439246 0xe841cd8b791ae2 0x106c23b43a19c1e 0x18fc0e184731306) (w 0x9244bd8973013e 0x3ec20e1cb3914ae 0x21a418282ab1ff6 0x2024402879f0386)) (q (w 0x1a6c0a683f91b66 0x13647fa8c491c1e 0x384443688350b9e 0x12f40d986d51286) (w 0x219454180471192 0x2cb20e1c3550db6 0x14cc1c488d901fe 0x35c443490f7060a)))) (q (q (q (w 0xe840e1819b04a6 0x3fd42ab86d51286 0x11c62485cf0b96 0x21bc3f7814d07f2) (w 0x2324436883514ae 0x383c0d984bd0d36 0x1b6c4328a8306aa 0x252c18289888367)) (q (w 0x47e41c891048387 0xd5640282539aba 0x3bf469a812902c5 0x5344a591e313de) (w 0x6cc7538dce8743 0x11de36989e68367 0x11dc04f895102c5 0x11c0d9886514ae))) (q (q (w 0xe246a441b38db6 0x28bc4d944bd87da 0x250e87b88e49193 0x25464bd8a2f1359) (w 0x287a4c3c1171465 0x4082505c64f2292 0xc12519c64d0c9e 0x2602595c8f711e6)) (q (w 0x2cac1e09149177a 0xe2438f86690d0e 0x3c3471f835b07be 0x2d2639287d90dce) (w 0x33dc3db82b91cad 0x26025deca0b2292 0xf045de893b060a 0x155c2e884e11df2)))))) (q (q (q (q (q (w 0x1b9c3928f0d1692 0x2d2634d814d07f2 0xb8c6648099114d 0xf7c8a49091144e) (w 0x213c8fc867b166e 0xaac7be87b7100a 0x254c87b830511de 0x2d24518898d143a)) (q (w 0xfe4023869b1592 0x16042c18579029a 0x1fbc0d985850af6 0x20d44328b3910de) (w 0x1b542b086db10da 0x213e8fc8d5c8cf7 0x2d267be8ac9900a 0x250c2758f7d1b35))) (q (q (w 0x1b4c50a89811432 0x16040a683f90dce 0x21bc3f781b30af6 0x21ac42d886d106a) (w 0x19ec36a85610db6 0x23bc1558b489287 0x28dc4a990f7060a 0x19ec4a18a31131a)) (q (w 0x21b43f788350daa 0x11c2b086db10de 0x16042c1814d07f2 0x1b6a33dc1b30af6) (w 0x420c47d49439d1a 0xc4413e4b4991f2 0x9f647c88f71656 0x9f469d8ac31b0d)))) (q (q (q (w 0x15e42c2867b0daa 0x160c6ea80470366 0x15c46f8467b8366 0x317627d8e789893) (w 0x23dc04f863f1321 0x3326392890111e6 0x35264978a6112f5 0x1abc239841b0bd9)) (q (w 0xf7c1c4871f0cd2 0x1c9471f8a7f06b6 0x26448878db48d5f 0x2cf431f809f0e4a) (w 0x27c31f86af0ac6 0x1f6466483c11a92 0x1b9c34d87251e1a 0x37fc56443c187ae))) (q (q (w 0x43dc15588d10d5f 0x242c47b8b2b121e 0x1aba53fc14d07f2 0x43dc18288df0556) (w 0x27ac49789ef12f6 0x38ea357c14d07f2 0x70c2b18571220e 0x31420e1c6e70742)) (q (w 0xd521d0c8a1038e 0x222462848a19bfe 0x70c49283a11142 0x11c1e08a7f0d5e) (w 0x16042bc814d07f2 0x19ec0d985850af6 0x2ce443787ef0dce 0x216c436883510ca))))) (q (q (q (q (w 0x1b542b086db10d6 0xe860e48c508387 0x204451b820f1611 0x20d409181291142) (w 0x21b418281630fde 0x1b544c686db10de 0xe844df875311de 0x28c44f98953013e)) (q (w 0x11c29681c31fb6 0x16042c1814d07f2 0x70e33d81b30af6 0x25cc29386cf1a3d) (w 0x58c415812b082a 0x1b5413e8939013e 0x6cc2c28579008e 0x58a13ec1c30cf6))) (q (q (w 0x27cc4d3809f0256 0x19ec0e1827d1fb6 0x11c29681b30b06 0x70e0888fcc8367) (w 0x9f635284990335 0x3d607d80f50eb1 0xe862e784510a6d 0xf064db8b0f1309)) (q (w 0x15867be900d0741 0x14dc25985591c11 0x12ce2e785cb1fea 0x12cc80684e91ed1) (w 0x1d3c3b4856100fe 0x1fe01080f3178e 0x12644dd8ceb0d49 0x155c7048e3f152e)))) (q (q (q (w 0x235a259c6e70ba2 0x1df2274cb0f1dbe 0x38fc70986ab222e 0x236c4ba85751c9e) (w 0x12cc2e284e911f6 0x16042bd85850712 0x248158da70af2 0x27b41e0807f049e)) (q (w 0x9240a981570042 0x444373832f074e 0x2c64536852a849f 0x216c12743c18aea) (w 0x1f4c3c68a57106a 0x21bc432886d10d6 0x11c36a909d0db6 0x4642127c7050366))) (q (q (w 0x1c943ec9063070e 0x163c45044b3915e 0x4042274c32f074e 0x221427488a90382) (w 0x12cc46584f109be 0x1fbc2e785cb0aae 0x231c436883510de 0x1b6c43283db1156)) (q (w 0x1b540d988b3049e 0x418c1c3900a8967 0x158645787250fb2 0xf061c183c11e35) (w 0x158446584e91152 0x22cc25985790b02 0x1b9c02388c71156 0x21941ed886f0fde)))))))) (q (q (q (q (q (q (q (w 0x93c36d886d106a 0x2cda259c6d50366 0x243b3818901a6 0x40ac2e785cb0742) (w 0x219452b832f074e 0x8436d886d106a 0x15863698a148743 0x295c023824900fe)) (q (w 0x55c436883510ca 0x163e36d886f0f1a 0x243c46887251c9d 0x1e9c46b467b91ee) (w 0x47cc85c46af9236 0x3be478c86af1c9e 0x23aa357c6e70e4a 0x19ec35789890782))) (q (q (w 0x163c0048da70712 0x841ed86e7074e 0x1f4c4f683a10af2 0x1e340a9815710ca) (w 0x12cc08886db10de 0x924127832f0daa 0x13ac6de458f808e 0x295c079807f0ece)) (q (w 0x216c436883510ca 0x234233dc02110d6 0x1abe34d88f70782 0x70412685771b69) (w 0x29c4447857517da 0x14d4014891b11ae 0x1742126c86514ae 0x216c436883504fa)))) (q (q (q (w 0x13ac3b5427d90d6 0xf044748ceb04fa 0x369c1c486af049a 0x1a6c492867b0012) (w 0x15e42c0857b0b1e 0x55c4f680210742 0x924259811102a6 0x1f4c37383a7008e)) (q (w 0x21941ed886f0f1a 0x21ac42d886d106a 0x6cc197824f0db6 0x1cf45b9424d8daa) (w 0x73418484bc849f 0x22cc1bc824f1aee 0x21b445588350daa 0x11c36d85fd10ca))) (q (q (w 0x233c2c188af116e 0x41da13ec1b3049a 0x26fc03f88ef0166 0x160c7ed8a3112a6) (w 0x54c0ab89ed0a66 0x1f4c3c68a57106a 0x1b6c437886510da 0x924296827d0222)) (q (w 0x93419783a7008e 0x10b43fa87a080ff 0x93413940b38456 0x1fc36d88651506) (w 0x48946ea407f8366 0x1b6c4328a5700fe 0x1b4c461407f849a 0xe047428b8e8367))))) (q (q (q (q (w 0x1cf4582424d8622 0x20ba139c3791bee 0x1fc6c3427d9456 0xe845f883668743) (w 0x2cb48cc83448783 0x31fc1ad8a4b0712 0x268407f83a1085b 0xf0669d80470782)) (q (w 0x12ce3948db71ab5 0x2d24259888b131d 0x3f6c44589a68967 0x421a259c5790966) (w 0xd6c1268a4b0712 0x161425983a118fe 0x1fc69d83c10b06 0x474a1d0c52d008e))) (q (q (w 0x269c690842d026a 0x161425983a11fb6 0x11c29683c10b06 0x26ca03fcd3b00fe) (w 0x1b5469143a18c36 0x10b63928dc28783 0x16e2259c8c91185 0x158c17b91a10362)) (q (w 0xc140b381631322 0x24ec8ed809f18f6 0x17a4302852d1186 0x1fc30484b307ae) (w 0x1c943ec85c3008e 0x160c2fe90f2897b 0x2c246c58a1d041e 0x27c18284bd02c6)))) (q (q (q (w 0x230c49d899b23b6 0x18242f48605008e 0x93c47844bd80fe 0x11c4d9893b143a) (w 0x17a42168ff90aef 0x47122c7c07f0c12 0x210448382d50726 0x31ec2b18dcd070e)) (q (w 0x1fc302893b23b6 0x17a44cd87250fb2 0x163c25e807f0c12 0x182448c8a1c870f) (w 0x12f42c7807f0222 0x17a47fc8d3b070e 0x28bc4da438780fe 0x254445e44bd918a))) (q (q (w 0x16e659991d68b1f 0x20bc52b8fe91169 0xc2c2c188ab0fba 0x22bc45b909d049e) (w 0x188425e858f0b72 0x181402385c30966 0xe1c69d831d00fe 0x12f636985768967)) (q (w 0x160c4e78b430fb9 0x269c4ce824f0616 0x12cc25e891f131e 0x1fc3028047085a) (w 0x1bfa216c3871a76 0xf7c2e5835b0aae 0x16e2259c7e5105e 0x22ac69584bd889a)))))) (q (q (q (q (q (w 0x454c2bc84b307b6 0x22e48ee8f0d0712 0x1c1437387251552 0x15de03f8605008e) (w 0x173c13584ed217d 0xb845c4882f0432 0xb5436988c313ce 0x34a42c183951c96)) (q (w 0x12f40d942e18c0a 0x1fc302804705c2 0xe1c69d85771552 0x12f469742e1885a) (w 0x11c17088b5133a 0xe1c69d807f0c0a 0x15e47d784b285c3 0x1c9445c8f0d0712))) (q (q (w 0x24f46ea44b38dce 0xb846c38aa90966 0x26ea170c387085a 0x2ca451783878742) (w 0x1b4c58789b28743 0x14cc34f881e885b 0x20bc2e786d31432 0x10b46928583241e)) (q (w 0x11c03f83a10222 0x34ec03f8d270b86 0x48c20043a185c2 0xbd430081e90876) (w 0x8cc823826b058a 0x314487b830502c6 0xdcc4834401813e 0x2274274839311ca)))) (q (q (q (w 0x1a8c27884df238a 0x480c3f2882f0b9e 0x1fc30d8a15008e 0xe4402480b286e7) (w 0x297419b83390a6a 0x444023824914ae 0xcac4318dcc8167 0x1bbc78d820b0cca)) (q (w 0x20bc45088e517da 0x29245c780b30fca 0x16042bd8585120e 0x186c50a83730af2) (w 0x24f469286e71b9e 0x17a422684011652 0x170c6988d2d23c2 0xf5c03f8605008e))) (q (q (w 0x34ec17083a11a4e 0x26ca059c3a700fe 0x26b2170c9b50c12 0x93a1b9c9b30c42) (w 0x93e48389b31276 0x1fa1d0c62111c9 0x9cc69d442d9a62 0x1fc02391d905c2)) (q (w 0xc2c1b942e18166 0x3e3409784051fbe 0x477c23082370c0a 0x3bf43a58c4886e7) (w 0x3e4c10b880f1c3e 0x27c25e8dd31326 0x8dc302846106e6 0x3adc17b8e9e86e7))))) (q (q (q (q (w 0x2bd47b781448967 0x1adc8cd44bda19e 0x31d48b784bd05ee 0xc4419f82730b36) (w 0x4ec34b44bd846e 0x172c2ab84b3097a 0x2d2c41789ad09b2 0x3fc2c190c90c42)) (q (w 0x9cc86789bf1366 0xdcc0148d21095a 0x166c03f86050a5a 0xb8602380b305c2) (w 0x11c04f90b11a75 0x47648ed80b30c0a 0x1c94851437380fe 0x12f66e890a8895b))) (q (q (w 0x3f1475b83bd165a 0x15de117830489d3 0x241c2bb90ab0685 0x7bc36983111a42) (w 0x475469d84ad1a82 0x1fc02391d906e6 0x34fa1b9c2e10166 0x38140f444ad8daa)) (q (w 0x3bf41068c510aea 0x27c83f84051f26 0x11848ef84ad042e 0x1fc30285c30052) (w 0xdcc11b82e107ae 0x42c2106c0470166 0x85e8678405009a 0x85c00a81f91239)))) (q (q (q (w 0x149a0fccd211902 0x42c418288ad08ca 0x2a3c69082170a36 0x1814296820d03f2) (w 0x11c059837300fe 0x24b2106c42d03f3 0xe1c04f91570756 0x34b411b86051652)) (q (w 0xfc8af8386842f 0x2cc0238217029a 0x7e403f91e1041a 0x170c20083c0807f) (w 0x34b41068605008e 0xf5c0fc807f23c2 0xb0c5c74217807e 0x243a170cbd304ce))) (q (q (w 0x2d2c0f78e4b0d46 0x456c1de8d251fb6 0x3fc1c482e10416 0x2ca418890cf067e) (w 0x478401f82170052 0x7e403f86050a5a 0x11c059820d046e 0x15ac7148b0a807f)) (q (w 0x1fe01f8fe4808f 0x1fc059c73b0fc1 0x2dac67141f99a76 0xb4c10c8d870e76) (w 0x1ab435a85c109a6 0x21cc28c83cf06b6 0x14940e5894914f6 0x1cec75b83d70a5a))))))) (q (q (q (q (q (q (w 0x10845ef420d8ad6 0xb8601f918a842f 0x292c1f28bff05f1 0x21bc3c687ef02b2) (w 0x1d5c8fc42f98db6 0xe1e520836686e7 0x38c45c687591965 0x33dc50585b7081a)) (q (w 0x47f21d5c48f0ca2 0x2ce47da43c18ad6 0x3f3407f906c8803 0x315c2f889990432) (w 0xb845038421140a 0x1b6c4328a571672 0x3aa401f896313ca 0x19ac7da42e183f2))) (q (q (w 0x10063358400880b 0x26ec4d686db10ca 0x10b639f9085136a 0x11e69d804705c1) (w 0x263c3348ab320f1 0x131462b9149137e 0x1b6c4328b391366 0x25644da89bb135a)) (q (w 0x15ac0fc8ea9008e 0xfc2168d3b05c2 0x11e17081f91d52 0x10b617081f913b1) (w 0x25b44b28d5912e1 0x85c1d58da088c3 0x17744658f6500fa 0x315c7de89a3121e)))) (q (q (q (w 0x21bc3d78a19146e 0x21b44008a8314ae 0x219459c84611e22 0x269a1d5c4210db6) (w 0x34ec50e8c571a1e 0x1b6c4328b3908c2 0x10b439384211d52 0x266a232c1f905c2)) (q (w 0x119482484c51a1e 0x219459c84610756 0x7e475484210db6 0xb842168727008e) (w 0xf92023c4771a76 0x124c25a884b052a 0x216c384912b1f0a 0x21ac3f78a571506))) (q (q (w 0xba436d886f10ca 0x11c55442e18cd6 0xeae5ff91f8808f 0xa4c40b84f304ad) (w 0x124c25a884b0f6e 0x21bc3d7912b0d52 0x1c24435885b14ae 0x1b6c4328a830cd6)) (q (w 0x10b628c8bee8527 0x3732230c73f06cd 0x3e9c20991ab086a 0x149469a8e990a32) (w 0x1b4c49d88c31dfa 0x1914023807f0ad6 0x143a232c6d903f2 0xa4c4838d0303a2))))) (q (q (q (q (w 0x26cc68a8a1d18de 0x373c36989cd142a 0x329c023844d007e 0x1b6c4328a570ad6) (w 0x7e48e7807f08ca 0x373a023c07f08c2 0xb8450e429383f2 0x1c9c14986d3139a)) (q (w 0x7e48e7804713b2 0xd1a023c07f194e 0x11c55442938276 0x342423d8554808f) (w 0xb8601f90811a76 0x29bc265887314e5 0x177c49182e11df6 0x42042b5852d17ea))) (q (q (w 0x11c0d982e1807e 0x1cfc4ec446180fe 0x1184232c07f06ce 0xde4209829088c3) (w 0x333448d448f96a2 0x266c4d58a1c8927 0x26041398aa5049e 0x11c36a84930da6)) (q (w 0x93e1b3807f0ad6 0x164c5108cb11335 0x279c50e82810842 0x1fc68a86d31432) (w 0x15ac2474273807e 0x1fc69d848f8e7e 0x34c4230804704e6 0xf7a127c367049e)))) (q (q (q (w 0x5e44c0427386c6 0x17fc1c98273122a 0x7540e588e5120e 0x24ec1eb873b0bbe) (w 0x28647a08a1c84e7 0x11c36982730766 0x2a0c43787ef00fe 0x9ce12786db10ca)) (q (w 0x5e639d891502f1 0x34ea139c2730365 0x46c2a9417982f2 0x3bec7498a6e88c3) (w 0x34847518d34895b 0x34ec49d899b0622 0x12d62b580470da6 0x29bc256843514e5))) (q (q (w 0x177c39d856b1df6 0x1fc25a81b289e7 0x270c256427384e6 0x1cec1e08efb09e6) (w 0x9cc69891db23aa 0x11c296807f0ad6 0xe548138f1c84e7 0x2a0c43787d30222)) (q (w 0x141400844ad90ca 0xf0c81d44b589f2 0xd1c5bb8c6289e7 0x7dc0fa891f12a6) (w 0x1b4c49d817883ef 0x11c127807f07ae 0x22547aa85308a1f 0x163e0398e328a63)))))) (q (q (q (q (q (w 0xf042869175232d 0x13a22cdc73b0ad6 0x266c69c893b1a42 0x7bc25686d3120e) (w 0x1fc2b5873b0a1e 0x93c13980470db6 0x7bc4398d4089d3 0x476c8ec859b120e)) (q (w 0xfc2748ae30c12 0x14da274c273049e 0x213a287c10f0852 0x41342cdc15317fe) (w 0x3d9482e45b98222 0x16e44cd45c18842 0x371c66b88e50556 0xa9c36a89811c9e))) (q (q (w 0x15ac7c3872715c2 0x24ec50a8a19143a 0xfc3698a05139a 0x295c437878d0fde) (w 0x13a469886db10ca 0xd12153c24f04e6 0x34842bb84f3097a 0x241c4cd86d51302)) (q (w 0x7bc25686d31276 0x13a469886db054e 0x11e023824f04e6 0x70a127cc731f69) (w 0x11c55441c394ae 0x6240c3849a808f 0x2f1c2c691f71012 0x3cc03485330eae)))) (q (q (q (w 0x61e0a981570042 0x6e2139d1c70b35 0x39dc54a84cb099e 0x3eba108c00b0422) (w 0x341424542a7872a 0x1c9c74587d902f2 0x1fc02387050766 0x1b2c31c892082f3)) (q (w 0x1b1c7b983668917 0x1fc69d856b0a4a 0x132c1068e768937 0x36a42ea800f0016) (w 0x177c2aa8e9509fa 0x3a6468780470e76 0x15ac29286cb0d8e 0x83624d807f1a76))) (q (q (w 0x8344ec87271ba9 0xd6c525420d80fe 0x1b3c01a832b095b 0x292a25ec3950a4a) (w 0x1c041ad84cb872a 0x3a6410684bd1b52 0x34ec2b585250d8e 0x343c6c3849b00fe)) (q (w 0x3de2106c07f1a76 0x177c77d8f0719aa 0x3a64209856b0e76 0x13a66aa832a897b) (w 0x8f45c744f38e02 0x13cc547823d90ea 0x14641068413097a 0x3a6436386cf0d96))))) (q (q (q (q (w 0x15ac023852d0a4a 0x26b2106c07f1a76 0x44465a8959185e 0x3f1436d886f0f1a) (w 0x8340d9856b0e76 0x361a25ecd3b00fe 0xe1e69d84bd070e 0x6ca25ecd5100fd)) (q (w 0x219425e83951f5e 0xe1c69d820d0db6 0x1cec01f8c92897b 0x43c0ab455580fe) (w 0x1f41ad82f985f2 0x265446c8d5f0aef 0x1e3445a8957133e 0x6ca2dcc6db10de))) (q (q (w 0x2d7c36045dd841a 0x36a4005844709fa 0x180474a8ff106b6 0x14b48b78e0b22ca) (w 0x8ec341873b0ad6 0x3fc7ab888c8be3 0x257c47a911d1956 0x1f448045ff8476)) (q (w 0xb4c07f81ad02ae 0x1e345258389068e 0xbe20d6c6db10de 0xf844f388e500fa) (w 0x6b42ed85790da6 0x1acc35a835b0bfe 0x21bc3c68e950dfe 0x1cec36d88651506)))) (q (q (q (w 0x7bc11d86830e0a 0xf9416a82d2835b 0x8ec48083c3019a 0xcb41ad8ca717be) (w 0x14a420d84071d8a 0x6b436286c70c06 0x8ec2ee81ef0be2 0x1fbc2968eb70d06)) (q (w 0x1b6c436880110de 0x16e418880471f8a 0x393c1c384bd0aaa 0x1fc2b5820d0e76) (w 0x15dc19640cd9a76 0x245c457892f11a6 0x155406681f3128a 0x1b6c437878d070e))) (q (q (w 0x1fc39d8e4f041a 0x2c4429440cd9a76 0x1c0c15186c70cce 0x1cfc1bc8e0d1ee6) (w 0x352c07e41ad8ad6 0x1d5a106c2e900fa 0x44121a3cbff1832 0xd1c8fb91f90732)) (q (w 0x23540c3810f020a 0x25b447a84c31e9a 0x295c4b4896512be 0x1e3417c438783de) (w 0x239217cc6db10de 0x1f417c83e18da6 0x1b6c435885b07d6 0x27ba17cc38306b6))))))))) (q (q (q (q (q (q (q (q (w 0x1fbc1ad82f91b26 0x33217cc6db10de 0x295c2b5873b0a62 0x1b6c436880110ca) (w 0x129c38040cd80fe 0x25c225ec4f307d7 0x1c9c51b89f3041a 0x1ebc3f78d3b13b2)) (q (w 0x126c03f86db10de 0xbe425e420d819a 0x3a641c386c70d9e 0x21b469d856b1a0e) (w 0x834437878d0fde 0x219424d80cd0bba 0x2702066c07f0db6 0xfec4ad89cd1796))) (q (q (w 0x200406683f907fa 0x13ca066c6db10da 0x15ac7f7420d847a 0x1464209820c847b) (w 0x3a6436386cf0d96 0xa4a106c56b1a0e 0xba46a54293847e 0x252c48b84f305f3)) (q (w 0x83436386cf0826 0x1fbc2b58d071d32 0x11c0fc86db10de 0x126c03f80cd1a76) (w 0xb840d68366819b 0x6b60668d3b00fe 0x65c55089ab1169 0x2a9c45788b722be)))) (q (q (q (w 0x15ac023803f035a 0xfe0668d3b00fe 0x6b6141827f1d6d 0x7847ef80510141) (w 0x65c1859157168a 0x6b402a83670926 0x11c319873b1f8a 0x34ec18e807f0ad6)) (q (w 0x119401f814d019a 0x2866668922807f 0x18e439d850d0965 0x65c2478366832f) (w 0x15ac023803f0142 0xfe0668d3b00fe 0x15ac74a86611a11 0x34ec03f856b14f2))) (q (q (w 0x37520cbc0cd0143 0xfc1eb80cd02f2 0x1b3c256832682f3 0x5e41ca856b0a4a) (w 0x78603f8d3b007e 0x13bc0fcc6690369 0x180c1cd859305da 0x268c02d88f91122)) (q (w 0x58c0e581dd132a 0x8cc0438ec71d46 0x1b3c365841708fa 0x320474c8869060a) (w 0x6cc2b585251a12 0x33469d807f008e 0x7840bc8197007e 0x5e60cb8dce80b7))))) (q (q (q (q (w 0x2e3c34690371495 0x244c47986e70e4e 0x9cc47741e186b6 0xcbc1d381111462) (w 0x8343738c86841b 0x78452583890722 0x1fbc1ad83831476 0x1b6c437878d0fa6)) (q (w 0x7845708dd483c3 0x1fc2b5804702f2 0xa9c02d803f1a76 0x16c01f86db10ca) (w 0x269c39390bc82f3 0x1540fb8b8f207e 0x292a0f0c38106e2 0xd6c0f081f78712))) (q (q (w 0x35920f0c14d0a5a 0xd1a0f0c1e115c2 0x61c8fb810f020a 0x266c4d188d90986) (w 0x295c1d38995133e 0x61c0fb903e830f 0xe041b8838300aa 0x1fbc436886506b6)) (q (w 0x15636d886f0f1a 0x78402a8c7f1b0d 0x1fc2b5804702f2 0xfc0cb80cd1a76) (w 0x21a443a403f80b6 0x117a02acd070916 0x104c43a81f52276 0x3a6436386cb0916)))) (q (q (q (w 0xfa02dc6391a0e 0x11c69d80cd00aa 0x284696403f80fe 0x333a02ac03f239a) (w 0x15469d805b0166 0xfe023807f007e 0x11e39a873d1379 0x479a02ac2811375)) (q (w 0x449c140405b807e 0x2af44f88a25146a 0x1544d6407f808e 0x1ce402ac583136a) (w 0x11c55e807f1522 0x2861ca8b8680ff 0x16a059c03f23c9 0x1e6432340cd8dc6))) (q (q (w 0x1b7a066c0cd0c92 0x2ce42e041798c8e 0x1a4039882f14ae 0x61e2108b830b9e) (w 0x2b1a0cbc6e112dd 0x3dc4b584790ab2 0x3a444de41e194fa 0x47920fbc03f03eb)) (q (w 0x6dc51c420d9d22 0xfc4a78b930d62 0xfc1e58042836f 0xe245b44043863a) (w 0xc9c1ad8a871946 0x1cac4d2831104ff 0x26f40218a390b06 0x283c50d88cd036e)))))) (q (q (q (q (q (w 0xfc06681970842 0x78452642838f32 0x44bc5c184db09c2 0x183403e8d75134a) (w 0x28b450d896f11da 0x108401f8a0f13b6 0x1e6414180cd1c9e 0x2bfc2b88d5e83c3)) (q (w 0x3f3c3ab428386f2 0x1ac3f787d31eba 0x315c622884900ea 0x28e485189a50442) (w 0xa0c4de82e920ae 0x253c51689db0842 0x23b451a896f1436 0xfc5078e4f007e))) (q (q (w 0x78606681e10dc2 0xc4401f827f1435 0x160c39589a504ff 0x1c94507896f1472) (w 0x1fc21080cd0e6a 0x423a153c03f03c2 0x215c12884570bca 0x211c59c87af1002)) (q (w 0x10841108c571092 0x437413f42e185d2 0xb844d2427f807e 0x2f441e38e4085c3) (w 0x1c03e89111782 0xb84188827f119a 0x25bc51a874909d6 0x10840668a0f1436)))) (q (q (q (w 0xfc0f0807f07ae 0x191c37182a71d12 0x1e64512407f854e 0x136c73141e1807e) (w 0xa9e3f6835484ff 0xfc51281e102f1 0x191c37141e180fe 0x7841c3c73505c3)) (q (w 0x1fe01f807f144a 0x20e43c68bc321c1 0xe3c57e41e18b9e 0x117e3cc89f08797) (w 0xfc4f88179007e 0x1fc4f8838700fe 0x2fd40fb407f807e 0x1fc06688cd0ada))) (q (q (w 0x13641654179807e 0x293407f89a91b42 0x253c7e281ad0c1a 0x28e476789110622) (w 0xfc210807d215a 0xf8c3839148835b 0x200c3fd87ef1672 0x47e44b58c2c83ef)) (q (w 0x1024206880508f2 0x229417381f7042e 0x15e42c8858d1e02 0x26f47678911035a) (w 0x26948568a411472 0xaac0bc807d1c02 0x276c03f856b1d6e 0x23b4324894f145a))))) (q (q (q (q (w 0x286c30680cd1c9e 0x27c4512842112de 0x3a4403f89d9007e 0x285c38540cd80fe) (w 0x138c26e865d100a 0x21fc7c286a70e12 0x131459c884510ae 0x28d451c82e90cd6)) (q (w 0x25bc51289bd1d12 0x276c51689f11436 0x1cdc39f873b0e4e 0x1fe01f807f019a) (w 0x33603d87a90b9d 0x269403e811114ed 0x160c0db8a41119a 0x25bc296894d1472))) (q (q (w 0x11442db4179807e 0x2a0c5c88b9b1cc6 0x1f943f484db14ae 0x39546d985cf1fea) (w 0x189475b82ab104a 0x276c1ca874d0b06 0x393c476894f145a 0x2da20d6c583007e)) (q (w 0xd6c07f839b1682 0x2f6419390e11222 0x6de1888a39129e 0x55a0fbc10b14ed) (w 0x285c5da42cba0fa 0x19e413a85b723f2 0x20e43f7878d0f5e 0x447475b85570b96)))) (q (q (q (w 0x244416580ff021e 0x6dc466807d03ee 0x160c0d689a50622 0x5e44de80431472) (w 0x18944a78a2d13b6 0x393c476896f1436 0x27c403f805b007e 0x15642a54043807e)) (q (w 0x423c5e380cf02de 0x216c3da82b10ee2 0xd941af8a5716fa 0x20bc41888330ce6) (w 0x13ac2e787f9073a 0x18941748c950b06 0x23b4727845480b7 0x286c51689db00b6))) (q (q (w 0x1c6a0b7c03f146a 0x20e433487ef162a 0x5e62c28ed30ff2 0x356c33485790ff1) (w 0x30fa0d6c6e70e36 0xe243d683e30aae 0x1b9c0bc8911035a 0x28e20bcc03f129e)) (q (w 0x1894174817902de 0xfc51a84eb1436 0x1b5c141898a82df 0x283c021816f137a) (w 0xfc4b78a1b13e2 0x2e04258867c8087 0xaf43dd870110aa 0xd6c1b2835f0cb2))))))) (q (q (q (q (q (q (w 0xf8c1f2908f1f0a 0x20e441987ef10b6 0x28e437382e9145a 0x2b0c63088cc82df) (w 0x22848fc89a5056a 0x1fbc3d783e307ca 0x3f745c78af310c2 0x16042bd8911100a)) (q (w 0x173c6ff8ed30af2 0x28b44ed85e902de 0x1b9c17484eb129e 0x23320b7c03f1472) (w 0x3b4c48881bf18aa 0x216442f8b7d106a 0xe0c78d8659211e 0x286c31285751d36))) (q (q (w 0x1b9c01f8a0f09d6 0x5e40b788ec82f3 0x18945078abd1472 0x5be01f896f1436) (w 0x40ac3b8875923d9 0x2a0c5be885b0cd2 0x20c441985fb14ae 0x41842588441105e)) (q (w 0xa8c38085571702 0x276c4ee82130072 0x25bc50d8625145a 0x8420bcc583007e) (w 0x2e04488817d0392 0x2c77985fd0ac6 0x1b34367831502f2 0x26948e1832d0d92)))) (q (q (q (w 0xfc4a78a41064e 0x291a0bcc3790b06 0x4446b889a50712 0x2a0c8fd800501fe) (w 0x1024206882f14ae 0x1f45bf8ee90b9e 0x1d2487b8179119a 0x276c0b787050b06)) (q (w 0x25bc50d8625145a 0xfc5078a3509d6 0x5be4288ed2800b 0x192c00280b31315) (w 0x10c01f89f100fe 0xb9c27680cc800b 0x1f408582ca819b 0x74c0e088cd1222))) (q (q (w 0x13b403d921c82f3 0xe0c08c8179114a 0x25bc50d86250aea 0x4662c1803f13e2) (w 0x5e6417841d08a5 0x3342e78b8303fe 0x160c31284ed00f6 0x173c0bc8b8282fb)) (q (w 0x20ba0bcc5830c4a 0x47e41ef41ad88a6 0x2692108c67903ef 0x4543ea89111176) (w 0x8443f28a571682 0x36cc4028479142e 0x136c27081ad040e 0x160c10281ff02f2))))) (q (q (q (q (w 0x286c4b7817d114a 0x9fa08ac9db145a 0x3df42e78db305ae 0x2e4441a82570b6e) (w 0x1f943f487ed1506 0x285c108417d8c4a 0x13840d68db3100a 0x5e62c1817909b6)) (q (w 0x4540be81ad9396 0x25bc50d8a2d13b6 0x2f6448841158b06 0x253c1ca839b134a) (w 0x3bd481541ff9472 0x8462c182110eae 0x2d0441a8987040d 0x269410887e50fda))) (q (q (w 0x1d403581ff036e 0x28b44ed85e9022a 0x1ae51c858312de 0x295c54182050ca5) (w 0x18943f287ed02fa 0x6b408ac07d0b06 0x1f4165810502fb 0x464476806b119a)) (q (w 0x28b44ed807f0bd2 0x28e44b78a1b13e2 0x11c059898b007e 0x10c002869b0e4a) (w 0x2362002c03f141e 0x4444cd899f02fa 0x10e1d3807d020a 0x1439a86e500fd)))) (q (q (q (w 0x423c2f28256808f 0x1ae27582e91a9e 0x1eac5f08a1d146e 0x1aa059c85b0ffe) (w 0x1ae42d87ff0f56 0x95a08cc6e10009 0x16c46b407580ea 0x23941b1839c82fb)) (q (w 0x6de41285ce835b 0x84645e90311329 0x10e03e80430595 0x230c463805b1151) (w 0x236213ac8bd1196 0x40c44cd899f00b6 0x16e1d382e90422 0x9d402d804313dd))) (q (q (w 0x4445fd4043874e 0x1bdc295405b872a 0xc9c3678f9c8423 0x3b14194427f865a) (w 0x1bdc292852b0d9e 0x1aec141c27f0702 0x11843f242b18232 0xcfc11d8c28856b)) (q (w 0x8ee01483111886 0x2cc088878902ad 0x255a059c043134e 0x13ca16bc971072a) (w 0x1b1c3678f1b094e 0x15d41c18b190a56 0x233c03e80b2870f 0x8ec16b804313e6)))))) (q (q (q (q (q (w 0x8ee03f85e90712 0x25c44ab81110595 0x9d446740b38166 0x255a220c3a71162) (w 0xdfc4b88c3b0822 0x14b422080b300fa 0x257c02189f28167 0x1d6440640438166)) (q (w 0x295c41a8fc70167 0x1c403387e50fda 0x160c1748e8707c6 0x22f44f989ef246a) (w 0x27ac4e0895f11be 0x9d61fc827480cf 0x2864475811502f1 0xb7c08289d71452))) (q (q (w 0x1f474382cb05d2 0x3a1a08ad23504ea 0x2fac46782e900fa 0xdca08ad235022a) (w 0xf8c1ef8fc705ba 0x20e441787ef14ae 0x7842e7806900e6 0x23544588c3b09d6)) (q (w 0x25a44ad891712da 0xc442968067022a 0xa41c3823b0086 0x10e391807f0bd2) (w 0x44fc030888902cd 0x2e9440e87ff00d6 0x19e27585830a66 0x3fc0b1806116fd)))) (q (q (q (w 0x19e275858300ce 0x3a8c20191a31e75 0x58208ac93b0d9e 0x246489280ff1112) (w 0x4544cd8395205e 0x160c20384eb00ce 0x312c1c3817f1e26 0x19e2ba852b1632)) (q (w 0xe1c03382e91e25 0x4568f88be880cf 0x19e391838700ce 0x5e62c186d70359) (w 0x59c0b0808d1025 0x243c0d6c1c71d76 0xd8c0668c391146 0x5e450c88eb0406))) (q (q (w 0x2622066c583246a 0x3344c0898502fa 0x1c8c91a8067022a 0x2552033c14d07f2) (w 0x10c14180671b76 0x1408c80470562 0x10e08c828316ae 0x1439c82831845)) (q (w 0x3fc5a140438086 0x1402186e0808f 0x12021ce91000b 0x15b48f3406793b2) (w 0x33601f8bf5137a 0x1fc06687e10051 0x19e03380050086 0x23344de805b1349))))) (q (q (q (q (w 0x1214488405b807e 0x1fa43c389d502ae 0x253c1ad8b8f07ca 0x33618889f100fa) (w 0x55c3c487ab01f9 0x3f6466896f01fe 0x1eac3f68f9718c1 0x45617487890f16)) (q (w 0x47b41f1870707e5 0x1ebc54187eb10c2 0x7ec12b87a50f56 0x43c4b5832d17fe) (w 0x45471087db02ae 0x28b44ed80cd01fa 0x16c18886251dd2 0xba44f888cd00fa))) (q (q (w 0xa401f896f137a 0x244408a8c46819b 0x34041c181c501fa 0x286c31280cd11da) (w 0x233403e805b0622 0x28d44de82e913e2 0x1c9c51c896f0e76 0x10c033873f007e)) (q (w 0xa603f8029000a 0x1b2c0178cbd1a69 0x3fc2a9405b8a4a 0x24440e5805b02be) (w 0x26941f187e508c2 0x1fc68781ff1d32 0x28e4325894f0ad6 0x1cfc4de82e90e4e)))) (q (q (q (w 0x25bc033873b146a 0x14014803f0086 0xa600285c30d76 0x28ca021c39f0e19) (w 0x285202dca2909d6 0x1b544c240678dae 0x3362b08a2c80ff 0x58a07ec05d0689)) (q (w 0x3e645184115812a 0x57e07489688233 0x4662b081191459 0x1fa033c0671309) (w 0x27aa0bcc133148e 0x185c30a89691e2a 0x5f6099864f0bde 0x1fe1a1831100fd))) (q (q (w 0x5f6099817d0432 0x25a436d86231429 0x5f450f807f046e 0x1c2c43e88671086) (w 0x4cc32781790712 0x19044b4407f933e 0x365402d82e913d6 0x339a0bcc6051452)) (q (w 0x18dc50f8a6b21a2 0x15e4387417d8c0a 0x7861a290390712 0x15e450f85f70a81) (w 0x80e327870f14d6 0x291c4c28baf1429 0x78410c82030712 0x2a0c0be896905d2)))))))) (q (q (q (q (q (w 0x218442b87af1672 0x1b8c4db8a2902f2 0x3a446c787991412 0x1c2a0bcc1330c9e) (w 0x1fc516417d95be 0x54a03fc99f02f2 0x3a445164179833e 0x4fc86a419f8ac2)) (q (w 0x417c42b890b1672 0x28a430884eb00b6 0x3e043b089eb143e 0x27ec0af831115f2) (w 0x3364638a09019a 0x57e17486131919 0x1fc0cf80cd00cd 0x19e4cf89fb0232))) (q (q (w 0x112203fc5a5089d 0x33629e853f0b62 0x4661d182252195 0x326c0a4836b05f5) (w 0xfc4d741499a26 0x55c5dd845c833f 0x21bc436878d1002 0x8ee7488a008407)) (q (w 0x262a12bce911199 0x286c36b8c1f007e 0x3fbc748803f0b86 0x12e45ad42758ad6) (w 0x280211ec23d04ea 0x27dc74882758da6 0xb2e2ce8c048563 0x2584500862313ed)))) (q (q (q (w 0xdce005814286d7 0xdfe2c386710e1d 0x408a1f9c5650859 0x840a944118c22) (w 0x10a43af402182ae 0xe547994429844e 0x369c0108758885b 0x1f943f48a5d0f0e)) (q (w 0x37ec7a78c128883 0x1d2201dc03b007a 0xf638187010dce 0xcd2227c6cf1e5d) (w 0x213432f42ad855a 0x139c6bc44538f76 0x11761b18c3888ab 0x2e0a0fcc1f90c05))) (q (q (w 0x416c0ab446189da 0x55c07f875a88cb 0x211c400858e88fb 0x1084305896b1bf2) (w 0x416c0a944858f46 0x3a44b0448b81f2 0x21a436b885c891f 0x24ec00c8015001e)) (q (w 0x10842758ac4801f 0x124624a8490802b 0x17ca24ac8290b29 0x246a212c227084a) (w 0x21fc535449b90d2 0x43fc7fe44ad872a 0x12f67368a168967 0x2dba1cfc39f0e15))))) (q (q (w 0x37d42f644f38cd6 0xba471645318bde 0x155617683e48a97 0x220c2b0c7d31ccd) (w 0x100c1ff85268adb 0x1f3419b43ff801e 0x16564bc8ebc8aef 0x31aa298c7f10a61)) (w 0x64a2cec7d31106 0x2d8c3704193815a 0x5a58622 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,123158725460055),(3,31133418915280303409061913),(4,19949194611137382822494212),(7,163),(8,119860593524869),(10,34155954870293305093595158),(11,119860593524871),(13,119860593524883),(14,8523206493555462152217),(16,153933305790469),(19,34155733401252737667211269),(20,13423149143),(21,596749970605233053198351302801),(29,232759023920552554471440326663),(30,74962256316235061543829692),(31,991319),(33,1720444882952609847),(35,194073936511063),(42,594280739471172763566899650624),(43,1035941177416278159),(45,13577884560991651110985),(46,1035941177416278183),(51,7181353014),(53,8620303887436636415292257262182408),(58,89464347903039054343864325),(63,8302025738897511932049),(80,38387564200847577683779625),(83,47193029724323313617874886896212115460),(85,1540300897656692758),(88,121509860769844),(89,58488323989294119294436829104760209412),(95,62870046294216368882516103),(102,69521167673658756234920070),(103,279807395833728110513388732462),(104,7121294493398921978018),(116,815204864639705113),(117,28412155085388391460806675),(120,968373436022988947),(122,15089733919008555704326),(126,69520835587228885514117270),(138,110511187476613),(140,4685968447862754172975),(143,767606847874518221258622173202),(144,968374537145360519),(155,9445881515601102094542),(163,963870386419859607),(164,633898146196650609570183643295),(168,140204444328124),(170,10330505457795518857223),(175,34156213174254879589802025),(180,22065294554938933353062420),(181,9150485859658302169097),(183,3579060207452061884447),(184,170982581846078),(187,8117553784115428581533),(188,10330604557878645956628),(190,176480139984958),(192,1661881595122647120),(193,572017632325910620),(195,141574580417182622171313540291119479586841),(197,7464798319493504782228792164196400),(198,1400689309610598431),(201,6936754982421794078865),(202,67103500276667713489936531),(203,140748763627560),(205,32039965719552235623956508),(207,117660630065216),(209,1589840494832894014),(211,1072087508490764745174706987016),(213,8228238752157246136460),(214,1080951332012171376),(217,10201538584),(218,314470926191642825358326612016),(219,4685909895568496795703),(221,5172633491494854327299237135769750),(222,4685896368825488039984),(225,15237474523479364001817),(235,8117351107838478622865),(236,4169401061505099178006),(240,115460348697398782632910958),(246,1400689310483095607),(247,572004985794191385),(248,968389378672681031),(250,123707944009792),(251,122113314174702019548659741),(252,314458461742156200117205365360407328833584),(254,1008928926440464542),(255,76775939945825165778624575),(257,7647018130941633363885791708913672),(259,8032705751221024315005589015511069),(260,6004316231099598000573751083728900),(262,15100477493),(264,17248583869),(265,94569275629700),(266,3579091732646768853000),(267,812120101642940573180854870041),(276,10846928735012546469894),(277,10847144907794660253702),(278,1153053460767924428),(285,123709420404822),(286,1843393),(288,819750800968704134),(289,1035927981531660455),(290,1035923583082487942),(291,1035927981531652230),(293,1445691218205073430),(294,9408690758538906378402),(295,14130701413602044862537),(297,122113314206249757130022941),(299,123705259655192),(311,122113314269304002955452469),(312,34155733495842073737371670),(313,29233489743258859057703015209929316687933861994518),(314,136353803968598),(315,311992928758686608703401328670),(318,1589840495034294366),(319,13423313077),(320,4685981958111276752969),(321,141300667424936),(322,38387564200831634563891248),(323,102266259734690),(325,11807303351597028188180),(327,13577312605488242360365),(328,140752253911228),(329,8523251546600273862791),(331,14093884489946423025695),(336,8043721778971679006760),(338,936859236700397701),(339,71115989949248703876587916558055432221),(342,1396149973036703791),(344,15101247574),(346,11843381700307326525471),(349,9961593115210722435078),(351,1144019320927789214),(356,1144019870750777494),(357,1013428127752904905),(360,108313439338637),(363,9371765736939972976680),(368,1121528264047263912),(380,1441255792191217705),(381,1085473625552068770),(385,8560226109437798195345),(386,99517480640674),(397,124258908332179),(399,122113314269300151913250857),(409,2398355982998929981462),(419,1002816059322052934992117514246),(424,1878035133500973082),(426,53171412006152339592386521244270780445),(428,75564874335441879278280861),(430,1000293939306801620495058313269),(435,12885893184),(436,32038784983802034472189980),(437,1117010366607204438),(439,851279847053607069),(441,6715326495144419672197),(446,17614238568165740544017971682778382365),(447,14093884491595690663998),(450,103915527094429),(451,16107610269),(454,13154877621),(462,34155733495842075348271145),(463,1720444884026351671),(464,702628069370306588),(467,1491011),(468,15237582624166085664855),(469,2150098845719558013830939430526982),(471,1148524020670759074),(472,869299743725289634),(473,17114726625),(476,8117513258317731070109),(478,860288145685758111),(479,1148522920622260386),(480,132506252320969),(485,21103644591356310488466182758950354988),(486,20856405592772658119983110),(487,1144019871287656606),(488,4685981958111478136924),(489,17114800353),(492,4058752127205888040982),(493,1860034479222349855),(494,279807093712908628154984661040),(496,10469974044),(501,1126020866880610492),(504,1144051210052943912),(505,140202430685341),(508,548888),(511,9798992004),(512,124826276857169123924959305),(513,950348591616016516),(514,108203546837467972772749385),(519,756683909819277361),(520,99136086636478846428848196),(524,112163609419908),(527,1612350795918467145),(529,1080956279209861169),(530,108202919607636518232317959),(532,3837386685925652897799),(533,12027664488512367419398),(534,571992890830938134),(535,12027736550504854511622),(539,14430085321),(540,65894390187793823386845316),(544,1012731970867714610003559235590),(546,4665484109443757495728421985124487),(547,963883583378350214),(548,1035941177416278150),(549,70126184003803232857030790),(551,1679539),(553,32947139744644019507281964),(554,111225344864159682825822285),(558,4685909879623765975069),(559,132504573902920),(560,31435650401709160040374280),(562,3800421132485601181704),(566,1044949476249747589),(568,69823804943402543954854023),(571,13422764104),(572,15053020595190753755202),(574,10331000939525630533640),(576,31132238211059700178690070),(578,67958870622783184890006138264387526679),(579,31132238179530654026555414),(580,20856405592772658254225414),(581,31133049917337438513209366),(583,7896021707445729148953),(584,12101532537847171063878),(585,12953346100),(586,2150173131189928875084353894891550),(587,111225344864159681416372293),(589,1335348),(592,1153058959668248785),(598,15643410993787695538231),(599,8215321714056394086118746592215106),(601,279807698175895001061485166640),(602,1085487370991116421),(604,1843415),(606,2576128492272046993798201755557932),(609,15237582624165011775561),(610,108203546837467422882717769),(613,4686017987456105152567),(628,8855504620655075565746),(633,38387564200849226951163935),(634,2271892346101135253292025345753104),(647,12618036868861837647879),(650,51083240913905368058355783),(654,140202431144134),(664,983032594112199574789009555528),(668,12618144960200965808201),(675,1010193228122421061514877747227),(677,279805883348067319445595521032),(679,9408924951217758970018),(681,1860056469454905366),(682,1441214007528095761),(686,123625283020393905364606980),(688,1950128462002315286),(691,140752186679453),(694,1724948480633790486),(699,231451358846998),(708,1585320400517718047),(711,99135754586070623149301765),(714,38387564200847577482453014),(717,3568500366793346693032449944603238202729480198),(718,1400689310684733534),(722,9187496483733271666869),(723,77077913344507012476846239),(731,89464348029149190027550728),(733,1144037465621446814),(735,13208364209366676987945),(736,3992298914096982634969626104147750635345854468),(739,13208377720715449393231),(740,1067474072060362884),(745,1157548814124654728),(747,121509860671528),(751,16175079584),(752,1884387),(762,140204444582076),(764,1860056471401144375),(775,1080990367828877417),(791,277332120402588641210264829996),(794,257509664014224383754369138696),(810,226503757905968),(811,152458630924802334858062705820768063848457),(819,131957301805228),(828,1441221704109383721),(841,1144046262788341966),(842,1144046262788341934),(844,1144046262788145329),(853,1126031860855734429),(856,1148550409084117154),(865,9445818460806795600017),(887,77075699505508196780597405),(888,62871559003799854209179781),(904,227053312335894),(905,77380661380295181387358370),(907,869278299422359576),(919,17114800321),(929,72845344589573134576918664),(934,995365343147573310),(936,16712081639),(937,905312596214915225),(938,1751958533056086060),(939,1823994134176776196),(940,1842008532686258180),(942,188574767759422),(943,31435871731111196889497625),(944,16712081577),(945,11843318661460032880688),(946,3468379728163981434902),(951,3318029),(952,812122821762991257833175326725),(954,3318031),(955,3350799),(956,3481873),(957,3547409),(958,725166955476254736),(960,7895918079571503816727),(963,3449113),(965,3514649),(966,3547417),(967,4058752127205888016406),(968,3547421),(969,3383583),(970,3514655),(971,3547423),(972,2040049),(973,1319590975911280644),(975,3252519),(977,3350823),(979,1153058955238588573),(981,3481897),(983,3547433),(984,1148542163887775925),(985,14352044320389790793794),(986,1783483730447679532),(987,14499618272979467206722),(988,1819512527466643500),(989,1842030525603495980),(991,1720444884026400827),(993,11252991316006586122306),(994,247718871904206868),(996,3547445),(997,1445725303736819750),(1001,3547447),(1003,13208337187766832390185),(1004,140754603090125),(1005,1261030437598470149),(1007,572010485164728342),(1009,14161453220),(1015,3547457),(1016,3252551),(1017,9445881516150924779682),(1018,3318087),(1019,3318111),(1020,34156213156237184156172336),(1022,314470925933311835585707712529),(1023,3481929),(1024,3514697),(1026,14942340130748496445506),(1027,981897982156013608),(1028,14610298737421724516418),(1029,80273342496821),(1030,1010265461698437987236542169117),(1032,1143994578694602878),(1034,1148554806459539618),(1036,12987016795678822875185),(1037,3449175),(1041,963850593599782998),(1043,628941248031114869486241693846),(1046,1035908187637710950),(1050,3514721),(1051,995415378241978392),(1054,16107044917),(1056,77380661380308926490812592),(1057,3449191),(1058,3481959),(1063,1000352269977598010409148071965),(1065,1008886589873487968),(1069,3481969),(1076,1482915),(1080,4422080338314117699579800034803847),(1081,140203907621026),(1082,123708548333702),(1083,3137905),(1084,14093884491596093415511),(1092,725163654659670032),(1104,479170744036687511012086748975743252226077),(1116,140203907670206),(1134,72845455382635813050351751),(1151,711649014467035166),(1158,8892168410377017901201),(1164,4685909891719199383574),(1171,7268841412844082880644),(1172,77681749056007523851034782),(1173,1396163717603188767),(1176,16108069005),(1178,16712007905),(1182,4685909891719199383577),(1183,1261037035473543173),(1184,4685981958661636341798),(1185,23690420328),(1187,99135754491495030840434713),(1198,238048428613654),(1205,15089828501747556081668),(1212,210560637919254),(1225,8892235973167320187033),(1237,69824827285535),(1244,111225344864159682288812109),(1251,140754602918061),(1253,1441187617906696221),(1255,819741999438700567),(1257,17181835484),(1262,1116972980930379896),(1264,9408663734191759048854),(1278,262474118076930293647676858374),(1291,14905541226988472623148),(1301,1860056472676524126),(1303,1008912431551160473),(1309,1441187618913443871),(1310,1540287703718486089),(1311,1540287703919812687),(1312,12953510069),(1313,1612345848116011055),(1314,2892057),(1315,104465887043734),(1317,544992733879058492),(1318,3468379737509561810952),(1319,3579060201952221798408),(1320,1589827299619561545),(1321,1265568126448885833),(1322,1148536116574019782),(1323,3383639),(1324,2810185),(1325,77380476908349195665506464),(1326,3383607),(1327,1265545583842869270),(1328,9408924967160006328479),(1329,279253415144636436),(1330,905323042850414742),(1331,2629913),(1332,1071984270166614182),(1333,1720444884228038718),(1338,9445818454208719208610),(1340,2056412),(1341,17181802716),(1344,140202162249881),(1345,3383679),(1346,689133764974657566),(1348,14094508165),(1349,16845971589),(1350,140204444582108),(1351,1335417),(1352,141303955062848),(1353,1013402835562471559),(1354,869299742987010207),(1356,34155880939183128199897108),(1357,141303955308608),(1358,2555846082063747991168796903096350),(1359,9998612718994336612418),(1361,140204444451004),(1362,140202498072757),(1365,3137889),(1366,4685981958111478136912),(1367,16711999689),(1368,62870636662092569238446220),(1370,17114800360),(1371,10604191774),(1372,12987016787982040137801),(1373,64987179143083960426365063),(1374,141295700869184),(1375,31133566520765789206003734),(1376,140754200109225),(1377,1148518522441425049),(1378,3579091736498750930966),(1381,3579091739246523285552),(1382,176478126587984),(1383,29319919473864323361112112),(1384,1724931989905834064),(1385,589329584920166268654061821960),(1386,14094541001),(1387,544997681681367081),(1388,77380144655278989489987729),(1389,14362288214),(1390,1720444882952658999),(1394,292766964819157014),(1395,571992890495336486),(1396,140754200436937),(1397,869296994543542434),(1398,14765629641),(1399,140752253886645),(1400,9445818456959310438560),(1401,7464798319496271834376094674976816),(1403,413506129334473252298058899497),(1404,16711753897),(1405,226505905651792),(1406,262470492037476332793191841836),(1408,12617949331),(1409,33249297426092078395867158),(1411,7933005284632488460420),(1413,1153058958325850293),(1414,1802455),(1417,9445723861023284641954),(1419,38386973864503723826798623),(1420,1720477),(1421,194068164886576),(1422,13577312602189103489072),(1423,136905371713608),(1424,3416373),(1425,1153054009516851357),(1426,968387732626989206),(1427,13758963869),(1431,210560839303216),(1432,725163659088871452),(1434,1761373),(1436,3383655),(1437,116010759012502),(1439,17114603708),(1440,227055460081686),(1443,10330568524684251570193),(1446,8892235973167320187016),(1447,1040445326731427912),(1449,227052842434582),(1450,13422362677),(1452,14362001461),(1454,905310946544763025),(1456,14899929238),(1458,1720497661725384759),(1459,1396185707835744294),(1462,2629929),(1463,4685968444011913281567),(1464,10200981528),(1466,1544804498760589406),(1468,1441221704109391903),(1469,227055460081734),(1470,3449161),(1472,136354274590840),(1473,31435650401713008532832264),(1474,140754603065566),(1477,18777556473199826381419965279472074758),(1479,103915996954786),(1480,3449129),(1482,14094499972),(1483,1085495068646285488),(1484,12282405028),(1486,120410952949917),(1487,1441221704109449264),(1488,194072325898302),(1489,572010484359217183),(1490,572010484359241759),(1491,1126024165750956215),(1492,15435874357),(1493,2810167),(1494,544992731194359816),(1496,63476206507170135196876932),(1497,4685909891716514758676),(1498,3579091739246523301948),(1499,1585329197751697481),(1500,17614157431096058850378158117688090630),(1502,3992146471252161624255490651304732565120294978),(1503,31435023117833409453522952),(1505,153941761531912),(1506,1585329197751713809),(1507,1787965337157812228),(1508,1153027620096827559),(1510,1261030437330010129),(1511,1802419),(1512,31435023117833409453539336),(1513,103366375415972),(1514,3800421132487614603286),(1515,631424683858633245882367418390),(1517,31435650392705809278074888),(1518,99136086640987943144570948),(1521,869298644079460514),(1522,34156213174255431157792848),(1523,34156139369260889183748144),(1524,141303955308644),(1525,141303955308656),(1529,12148162733),(1531,180871340654600),(1532,900799097895395409),(1534,756683907134595081),(1535,14942159953224739758086),(1536,2398324448454548594696),(1537,596757224049551356717799039121),(1539,31433842382079911780335624),(1540,77380661420846272550281435),(1541,7895855029175781105673),(1542,1261038134985170951),(1543,2398346971949840908308),(1544,2398355979149095649300),(1545,11437373174605322436639),(1546,140754603065534),(1547,10330568534579856269337),(1549,1261048031395127301),(1550,16710893621),(1551,136901278040116),(1552,12885426229),(1554,136904701436071),(1555,99135754568056224505602065),(1557,176473294159880),(1559,1261048030589820950),(1560,262474118335261271873208705030),(1561,1860180168674123855),(1562,8117414157133750182035),(1563,18777455051249496808386898365258080264),(1564,572010483352567839),(1565,9371909852130196578344),(1566,137454121574547),(1568,3579082725450198794288),(1573,1286291),(1574,176475777458198),(1575,1012738319093439244299231444996),(1577,1441187618913329169),(1579,108202661339699891323461673),(1580,13614165527149926465544),(1581,1761476),(1582,8560329695528098078856),(1583,1585388572453380169),(1586,103367843513964111937658905),(1587,140749636509869),(1588,62870636662092569238446216),(1589,1720444884228038750),(1590,2150128559605231334346751075393563),(1592,1616862092798517342),(1593,3137895),(1595,963857191877664901),(1596,8117414164280642871441),(1598,1013428127752904902),(1599,12617965749),(1600,1638547),(1601,14430027926),(1602,9150553435095270719608),(1604,7342628397935618048132),(1605,76775645027646455489609894),(1607,1396149973036556313),(1608,34156213174255431560069158),(1610,38387564205347329960124464),(1611,9408924951217557463185),(1612,38387564200851427920691238),(1614,110511657263237),(1615,7748727289405614060789395989651518),(1616,70428452356703584127434902),(1618,14093983877),(1619,11275280424),(1620,9445602263832338882705),(1622,8264965591174996852832),(1623,1040435979809603759),(1627,8486511133003174191143),(1628,210015244132399),(1629,8855401035659521876039),(1630,1044962122310688903),(1631,77380661366797577248817318),(1632,124807187701924),(1633,99139185693982980500168729),(1634,99136086640974748669059080),(1635,15235195044),(1637,1067447680156934276),(1640,1040432131183132807),(1641,9371810781190369296534),(1643,9445881487560401133730),(1644,100617462079638),(1645,4685968442362645954608),(1646,314470925933343356385992605713),(1647,9261089783251350077590),(1648,963870386419851397),(1650,314470925933311831188466696223),(1652,111225861386506744800010288),(1654,1148555358832025663),(1655,1080943079768596521),(1656,1724914395572043824),(1657,9408663735841026490518),(1658,8117414159882596360325),(1659,13208332683068834390054),(1660,15053034108739421585474),(1661,13208337187765825708079),(1662,71939277553794800009076881),(1663,9408924972108614082722),(1666,219),(1667,1843410),(1669,8855301925678172479529),(1670,100616052662425),(1672,1080973869852729385),(1675,7896021713497137275014),(1676,8855473082259450224692),(1677,1144014365272825887),(1678,574464933503090080909326614660),(1680,100617462030469),(1686,131954818097257),(1689,13208440776058034642985),(1691,7379517371482253041727),(1693,1474681),(1694,9445858997603434987730),(1697,1117020816129196073),(1698,115461677079162465094197310),(1699,118211593429015),(1703,99136086640987943144554504),(1707,131957301944485),(1708,13208440776058035019846),(1712,12617998517),(1713,869296994543485073),(1714,1144017671592853558),(1715,1044945627757215825),(1716,14647012062339038109700),(1718,1035946125218201747),(1719,154487894032464),(1720,1720444883154198590),(1721,123314603042287727034376258),(1722,31435871731111196889522201),(1725,140203571814588),(1726,3800421132487614603289),(1727,235851754471504),(1728,3579091732646768836616),(1730,77380661164111953040498845),(1731,12214804534),(1732,140203907727582),(1734,1040449725516660871),(1735,2040001),(1736,31435023117832309941911560),(1737,1441214007528095785),(1739,8781690634858913194150),(1740,968373436358566035),(1742,194065480204308),(1743,1153061707239055519),(1745,108210667240147475707183151),(1746,1396151622303997977),(1747,1396149973036507155),(1748,130305551278212),(1749,869295345343127702),(1750,4685896368825488072733),(1751,74961333785352945877303326),(1752,136347026006057),(1753,1585336894333083677),(1756,131957301944492),(1757,11274723368),(1759,77078171589914098054824056),(1760,17114800369),(1762,1153061709118283964),(1763,9445723857174792601762),(1764,1720413),(1765,1761437),(1766,119860593524836),(1767,16107118704),(1768,855784545857036423),(1769,1085494517682479270),(1770,17046683769),(1771,9150589481488032718968),(1772,9408924967160140701858),(1773,1261038134314082312),(1774,13209454081026391023695),(1775,1148536116574019785),(1776,9445881519997537714296),(1777,1794258),(1778,67962582286406772106685809587392741382),(1779,1148554258851373176),(1780,74961333861926786544353400),(1782,9150490359409638965264),(1783,14430052485),(1784,981897982156210240),(1785,1396146124343336982),(1790,1396172513696210991),(1791,1585329197751574557),(1793,1153061708178661557),(1795,9445881489759759950000),(1796,17614157431096058850378155918396276740),(1799,210015244607582),(1803,19932323944),(1804,14765711556),(1806,19949194611138482535448580),(1807,108312969494662),(1809,421967749342159459622661945971799740268548),(1810,1085497813599821956),(1811,544758600885731275451612602376),(1813,544992731194376212),(1815,3088713),(1818,1720444883154100286),(1819,140203907621071),(1820,1153061708514164909),(1822,193528475689054),(1823,140203907580092),(1824,855784546460033047),(1825,968389382498754719),(1826,140203907260589),(1827,981902380337037398),(1828,9445602263833748308127),(1830,31434469665959508711882760),(1831,17181352093),(1832,1148548762098712766),(1833,210560839303228),(1836,67103316034419602213765266),(1837,122060220711062),(1838,122060220317767),(1839,571992890495336470),(1840,981897982156275909),(1841,519972560299795235629690440237428496515116),(1842,119860861976776),(1844,1261055728110739476),(1845,65894242622850078675615876),(1846,122408425186410819356295234),(1847,119688342092277903713206338),(1849,227057674862654),(1850,105785658223679725256687646),(1853,8228216240753963761694),(1854,1121528813869580400),(1855,140204444623049),(1856,3210026233039891406868),(1857,7674638256168252850309),(1860,1080990367829262441),(1863,1585320401457192977),(1864,2040033),(1867,188031454339142),(1868,1843396),(1869,140199880556701),(1870,815239503753060485),(1872,5192893617573409702023919610232966),(1873,100617260572807),(1874,436900847076171798),(1875,544997683829129289),(1877,140203706032318),(1878,87971199066245),(1879,111225344855152483302383633),(1880,63778253305456582278062212),(1881,34156139369260889183625233),(1882,8486470663288422318214),(1883,9445818454207913902242),(1884,720663361822457991),(1885,87421443252359),(1886,14093884491596093440062),(1887,115457101755155197662339103),(1888,995348850271772694),(1889,62569327548887949571621000),(1890,108313439436965),(1891,10738671751),(1892,9482513769128321556613),(1893,905331838540906661),(1894,99517749067908),(1895,4685864846374794895368),(1898,16711868605),(1899,140203706294494),(1900,9445723867621696700548),(1901,77380661380295180246335647),(1902,12618036868861838041110),(1904,1441221704109490207),(1905,14130714927699797540944),(1906,14765670469),(1907,227054990180374),(1909,197370860912702),(1910,118210789040263),(1911,1540278906014588953),(1912,108314513285254),(1915,3800421132488084480022),(1917,9445818456959444811977),(1918,14765596805),(1919,140754602672239),(1921,16712081609),(1922,140203706269886),(1923,1085494518957596873),(1924,9408884439714182586569),(1925,1855536378965319711),(1927,3579091732649453518896),(1931,77380661420840224095264902),(1933,137454792704157),(1936,1585320401323089951),(1937,140203907579965),(1938,118211594543254),(1939,1761485),(1941,140204444467390),(1942,140754200355017),(1944,1148544913002610895),(1945,292768064666525718),(1946,1441187619047546897),(1947,1612420065218322502),(1948,140204444549345),(1949,108312164221061),(1950,16712081633),(1951,1396185707164459033),(1953,14899929286),(1954,122060220809351),(1955,999917328669024391),(1956,999917328669073543),(1957,1441187618577842207),(1961,8523395679382683246727),(1963,1261048029516054545),(1964,2039913),(1965,4685936917165254303785),(1966,122113314174702019078856733),(1967,17248583861),(1968,69521425950599287018160262),(1969,8191322758109539254407),(1970,12618036865012607426579),(1971,1396149423549374502),(1973,138003609215111),(1974,3579082729298489434143),(1975,1802387),(1976,77380144857966262831538351),(1978,1153061706366836926),(1979,17181581517),(1981,111225344864159680946511889),(1982,1585320400316342301),(1983,122060489285767),(1984,16711999657),(1985,4685968444013859700798),(1988,122060489285782),(1989,1720444884026400823),(1991,122060220588185),(1992,100616455241875),(1994,905311496300576903),(1996,2089209),(1998,14094500005),(1999,9408924972660920205478),(2001,886453928013460628651850924038),(2002,206716307120201),(2003,1013429776953188487),(2007,1860034479021023257),(2009,9445858986605231325346),(2011,1540300898059345942),(2012,716156463458951304),(2013,8117472705028484751513),(2015,1544804497015447583),(2016,1144046262788169905),(2018,1153054010523426989),(2019,1540282755445891091),(2020,9371914347487110922366),(2021,139654620758117),(2023,1396163716931960851),(2024,118208238657683),(2026,7010555477762455486575),(2027,1080973868241920017),(2029,1144031963700273247),(2030,9408965504507206557855),(2033,140204444598494),(2034,15033376864),(2035,2576128491667288936085707345477676),(2037,16644833376),(2038,8264857501485405077600),(2042,193520556818509),(2043,252559716987521837668862312452),(2046,111225344864159682557190192),(2048,262474421489161483201370275844),(2050,99135754568063921825587268),(2052,8560329705974398263431),(2054,119687567288493311217205314),(2055,13503521126143398363185),(2056,1148538863406547101),(2057,9371662145907978174590),(2058,103366241026201),(2059,262474119257666047147497807878),(2061,886432171444096440866301599782),(2062,8486358058453056209064),(2063,89464975227449398050234376),(2066,1860034478551121945),(2070,819750800968704151),(2071,4685864843627626627103),(2072,4685864843627626627097),(2073,38387195238940657437827097),(2081,15089914069593136472110),(2082,1860043277261791305),(2085,15033172021),(2088,999917328065093785),(2091,4685981958111478079561),(2092,38387453493357689371549721),(2097,77077913330996213594734751),(2098,13577348635934729969705),(2102,100617462005910),(2103,11363487112520941248532),(2106,59847953106111429574983815),(2108,9445881514498435940416),(2109,1148522920622260288),(2116,1148544913673797807),(2117,1396163717401862163),(2118,11806335077677747380245),(2119,111225344855152482161532969),(2120,14905446628856175190060),(2121,1035947774888738918),(2122,9408830369026366742681),(2123,17046683701),(2124,10738671639),(2125,8892344074404334141599),(2126,684616416888258584),(2127,1148550409084117161),(2128,1148522919883980959),(2130,77380661294718541593206942),(2131,14905446628856040955950),(2135,53199193144132843315757192),(2144,1540300898059345987),(2146,9445602264932790157474),(2149,4685968447862754230310),(2150,111225344837137533896097839),(2151,1040432131384615062),(2153,10847144917140509089798),(2155,9150409306713055330424),(2156,77380661420834724993491106),(2160,1144014922814079126),(2161,1148555356684542047),(2163,9150301217023463555192),(2164,9445818456959310102673),(2165,9150598493085333971064),(2166,9408920465212263628959),(2167,9408956492908697215096),(2168,614081130122143145027645145104),(2170,3023169),(2171,1482909),(2173,4169428084752130891798),(2174,13208377720715449131055),(2179,1148555357825917087),(2182,9408956494009484279928),(2184,981896882443313287),(2185,1035927981732978822),(2186,13577744987886713684072),(2187,1585329197751697425),(2188,2150098845719631791801134055735300),(2189,34154847921514998585786385),(2190,8523220018653901873302),(2191,13245334264205454065726),(2192,111225344864159682556985361),(2193,1441214007528112145),(2194,4169401061503622692881),(2196,1117016417478754424),(2198,115457101755155197461012511),(2200,34156213156237184156049425),(2204,1130539859737911416),(2208,140754602811582),(2210,8194407950801318875095517500932140),(2212,13208364209366677250121),(2218,1117024657037140041),(2222,7121267469051774681250),(2228,1085495618804056136),(2229,72845455265533977341075592),(2230,77380144848956864553672879),(2235,824246703410585736),(2236,31433842382078812268691473),(2239,1261055727171215367),(2243,911162256478245234053829091376),(2244,4685981960310971154480),(2247,136904701649097),(2254,1080990361453142057),(2260,115457101755155196991250463),(2261,8560226109437932413063),(2262,860289795288826018),(2263,122113314269300151913152556),(2264,111225344864159680141066285),(2267,77077544328550300773507217),(2268,89464680079540369936924708),(2269,154485075001366),(2270,311994441502579288907440308268),(2271,19647332181198187853430801),(2276,11843201538727361036295),(2277,15089945617330784911409),(2280,274853518764904977228000968708),(2285,126457259958377),(2290,16643981365),(2292,423386195406520339),(2294,37272551695187691657453164375678201947836954255426),(2298,14832746524),(2299,122113314269304002955452476),(2300,14905446628856040898589),(2301,1860056471602651158),(2304,59848063818106017361830023),(2308,115461566069896214288719937),(2309,10469416988),(2310,131957301542989),(2311,15237582615368918556697),(2312,3210026235790281138201),(2320,423386198627786759),(2322,12618144956902162227225),(2323,1697926882869567510),(2324,1860091655303389209),(2326,16712073441),(2330,131954817966121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2742721 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16e63f7878d0b35 0xfaa2edc1091799 0x3af21f5c6c5094a 0x4bc41145dd9506) (w 0x20441145e5824a 0x24c4114081811a 0x290c6d1408d810e 0x17f604280be8be3)) (q (w 0x37722ffcf9d0659 0x1bcc19346038c1a 0x3f6c00a46098d92 0x27cc0b180ff2026) (w 0x3e043208263144e 0x3a445f586e31422 0x2c34501803f1472 0x9fc370820f0dee))) (q (q (w 0x16ec26b462195f2 0x58c7e4901300a6 0x11ac2b180170d2a 0x113c557846908c6) (w 0x2fcc14187011de2 0xd413c83810546 0x1cd43718f5f1d8a 0x3a4431086e10c12)) (q (w 0x163c2e04283931a 0x295c59c88011dde 0x118e210883b107e 0x11a62f384070421) (w 0x28fc5db848519f1 0x20cc7778535147a 0x10443fd87ff14ae 0x284429584eb080e)))) (q (q (q (w 0x118c2348e910dee 0x145c1938a030842 0x2e5437089df0d9e 0x27cc64088110072) (w 0x181431e8641146e 0x3e045138a1d0492 0xd1c42744638dc6 0x7ec23144698206)) (q (w 0xa0c467898d041e 0x3b1410844639472 0x84651c86e1053e 0x1e9210ac07d0429) (w 0x184c1748251204a 0x18ec2ff42518442 0x28dc19386e30d9e 0x1b841288abc853f))) (q (q (w 0x94651c898d053e 0x9445138aaf0009 0x35942e189711472 0x25c446781fb01d2) (w 0x263414184630422 0x3a4450840059472 0x14aa002ca39000a 0xba48dc41fb806a)) (q (w 0x9462d58f888423 0x2b12141c5850029 0x55a14fc58109b6 0x118e03482272376) (w 0x11ae28b80350a4d 0x31f2002d0970009 0x37540024485887a 0x6560df8194800b))))) (q (q (q (q (w 0x135e27e87410ba9 0x1b8227ec5650a49 0x49c29f45279522 0x170630d86da8a6b) (w 0x10e621c84310021 0x16fa2f3c2e90ff1 0x77487446099dd6 0x188e63681a08c43)) (q (w 0x182231bc3951931 0x19463358649872a 0x23da329cfaf1e15 0x39bc635465f825a) (w 0x14c43da46738fe2 0xe6c0be83e28a63 0xa94447417d85d2 0x179c898841b09b2))) (q (q (w 0x25f41ff85831606 0x3fc09f813b026a 0x14fa2f3c61312f6 0x10dc5b085ab0872) (w 0x1f9233dc13f0a2e 0x167419c45f98bf2 0x137c257459d8442 0x1974354887f142e)) (q (w 0x324442b88450cb6 0x160c5158c990bde 0x179c47b44af8cd6 0x19ac1c4839b068a) (w 0x179c5978ebc8bcf 0x25cc4c084af0432 0x25dc17486130142 0x2abc4c18955130a)))) (q (q (q (w 0x160c6c7897512f6 0x3a444bf8f99131a 0x19ec5b788f6895f 0x179e4aa82e91236) (w 0x26042f3864912e5 0x262468c84af12fa 0x260c6c789751e06 0x25547488aaf12fe)) (q (w 0x2be44bd8f99131a 0x1d844c444af92f6 0x12bc7c0898320ae 0x11340148f99131a) (w 0x113401445e7895e 0x1a42dc88388c93 0x2f445db88d705ba 0x25cc2ab85751cbe))) (q (q (w 0x3fc20d813f0a4a 0x162c5b0853b11ee 0x26144bb8f830af2 0x25f428b8f99131a) (w 0x16e625784eb0bce 0x15e42c5865f16c1 0x20d46e485cc8cbf 0x22cc32f8ebd1102)) (q (w 0x263468c85170b72 0x13ac30885e91f32 0x25d425787611312 0x16e62f3897d1b1e) (w 0x23dc09f8dd10199 0xe241ca839b12e6 0x145c6c789750b72 0x12bc2268f99131a)))))) (q (q (q (q (q (w 0x3362f485e712fa 0x3360668f811305 0x2f422dccff71ecd 0x2d8429d80ff0836) (w 0x351c5c1467d8a2e 0x19f633e8579042a 0x1f44c4862b09d6 0x3344aa8517095e)) (q (w 0x3363cc85e712fa 0x23dc2928d1b0e99 0x363c4ba812d0266 0x334459865f0a2e) (w 0x3e644c685e712fa 0x3c940588b0c819b 0x179c4be8517019a 0x13c46b740b1983e))) (q (q (w 0x2c44c540cd979a 0x12be678870c8163 0x11222f3cd9d0ba1 0x2f1a315c51d1efe) (w 0x174232fc07300d2 0x34ec05846959286 0x35401281588163 0x4b47c4402580da)) (q (w 0x1a5e5418a6a81ab 0x3ac234fc58b0b9d 0x105423746a3812a 0x1a142d78d888d5b) (w 0x1ace39287d88d5f 0x1ad618c81390685 0x3e2a35dc73d14e9 0xf8a372c39512f2)))) (q (q (q (w 0x489c36d4707851a 0x1cae73782068e13 0x21ba39fc07917a1 0x2e123a5c6db12ba) (w 0x1b9c38e8fb3059e 0x1d3e26d85888e9b 0x3cd23adc7250e99 0xe544a04767872a)) (q (w 0x38c0e980b68ed3 0x31cc6ac476b81be 0xa648d647a5a25a 0x141c2fe429986a6) (w 0x17f631686da86a7 0x2ef23d4c03f1199 0x41c88c47ad8bd2 0x4bc66841018202))) (q (q (w 0x2fcc4f082c8820f 0x30ac5bc42c98622 0x1f566778d0a8f9b 0x1f66209850508e9) (w 0x1f763ed917f178d 0xce619b90d30671 0x17923f0c40d08ad 0x16ac06a45e58266)) (q (w 0x1fee3928e3881ab 0x1fca29ac51f0a69 0x1c9438947f38e52 0x114e32684528e27) (w 0x101210bc619042d 0x193c31744058c22 0x203e43490e08c5f 0x1dc2200c6110801))))) (q (q (q (q (w 0x1d1c0a447718c4a 0xa7e20e829e8293 0x45e2164c8690591 0xb9c8df441d85ce) (w 0x1f1608887c48e8f 0x118a156c3a30559 0x189403543a3821a 0x118e30e91ec80d7)) (q (w 0x204639886ed1811 0xffa409ca8f077d 0xd2c19b48178022 0xd4e0578352903f) (w 0x3e2a412c59f1e89 0x1ed2414c3951ca6 0x6bc1e7482b8cbe 0xf3e1ca8ef6835f))) (q (q (w 0x20ee422887f1f15 0x1da241fc2ed173d 0x18223b4c6130442 0x1dc603484b8cd6) (w 0x21463098ce8909b 0x1e0c3c688391865 0x4442c1859c90b3 0x21761738e4c8b3b)) (q (w 0x1bb637685ad0e39 0x2f1c3ac900d1019 0x1b3c766471d8012 0x14642af852490c7) (w 0x329401687e290cf 0x222e0988f9490d3 0x1d5c5ff81031c55 0x1e343ed87ef1eba)))) (q (q (q (w 0x2282447c6db10de 0x2eb403682f106fe 0x1d543ab8bff0f7a 0x2e7c6b882ad23f2) (w 0x1fbc3e98a83106a 0xd7c1b2810d0206 0x1c24437886510da 0x223c1ca86db0996)) (q (w 0xcbc1d38709021a 0x6c00b8bb080db 0x1b1c3748d45169e 0x1a542ab84910dfe) (w 0x403c34d8d730e92 0x1fd442a848d085e 0x1e743d087a30f6e 0x8647fb822b003e))) (q (q (w 0xda47b387bf1c6a 0x1c141eb86d90b86 0x4894436880106b6 0x21945418d7114ae) (w 0x1c2408686d5051a 0x2e7c156832f074e 0xe543e98da70fde 0x1b426586db10de)) (q (w 0x480444f47558bd2 0x403c84982ed087e 0x20b43db8855091a 0x8ac00f879d0f46) (w 0x1efc71a82191fee 0x36641b48b9d1ece 0x24244c188e712ce 0x35c452b922513f2))))))) (q (q (q (q (q (q (w 0x3fc14688651506 0x1c2408686d50212 0x2e7c156832f074e 0xe543e98da70fde) (w 0x1b426586db10de 0x15d470c422b8eaa 0x1b3c2748f1a887f 0xe0c2928b270d8e)) (q (w 0x10d423944cb8aea 0x1c263988efa89d3 0x19be337821d0bdd 0x47223aac2212195) (w 0x105c295479d8222 0xc1e183890c882f 0x1f943f688351865 0x1fd628d8b948f7b))) (q (q (w 0x822416c39507bd 0x105401b42098f36 0x1b1c74b8720806f 0x215626d85ce8f37) (w 0x91a154c2a91995 0x4340aa4247809e 0x15e267805682ab 0xbea251c4a3016d)) (q (w 0x240a17dc3791ac2 0x133e1c483bb191e 0xb541878c0b203d 0x223e5f180b0861f) (w 0x391a44ac3790161 0x1d522ccc5990b46 0x445423945a3872a 0x356410c841b04d6)))) (q (q (q (w 0x12b4422885b0bde 0x18244b0809f0c82 0x12b6303866b072a 0x35c44c808102b9) (w 0xd7c47080a9037e 0x39c00180ed06a2 0x162c7ed811f017a 0x33c3df80430d3a)) (q (w 0xcdc10f821b01fe 0x1f9c32e870516ce 0x22fc3f5877914ba 0x1edc3bf877301d2) (w 0x27146b887b30eda 0x1f94541837f13f6 0x196c1ca82e907c6 0x10bc2f184568007))) (q (q (w 0x1c3438584c10d3a 0x1fa45be87e51506 0x27ec3da87f10c3e 0x28048c789e30cba) (w 0x2f1a040c9f90da6 0x12540898b8b00ea 0x187c4e289fb1012 0x15bc47040758cb6)) (q (w 0xd441ad835f0e06 0x10c33880750a92 0x463c4f180810f7e 0xcdc10f821b0e6e) (w 0x212c4fc85c316ce 0x2a0c52e87e70cb2 0x1b4c5008b910fca 0xe5417483e30fd2))))) (q (q (q (q (w 0x20636b80b080eb 0xe03a89f50006 0x85203ac4eb0d29 0x15940bb40a98b0a) (w 0x39e01f89e2817b 0x36fa089c77b1005 0x36341ff411f8b5e 0x8562b4841682ef)) (q (w 0x3a7210fc1311b19 0x22475c415b82b6 0x48e09183fe86a3 0xbec1fb435186a2) (w 0x35a4737437f86f2 0x6360c68f3e87ef 0x2bb220bc03f1469 0x222c1ff442f8ad2))) (q (q (w 0x316a24acc9d1fa2 0x373c51a44c19de2 0xcb22f1cd8f0a93 0xde46bd8aa51aae) (w 0x17be69080b086f3 0xffa304c13302c1 0x2bba338c1410272 0x7ec201469d8e7a)) (q (w 0x2c2386c5251ede 0x3fd40cd47559482 0x1dce01f89f88edb 0x27da3bcc03f13e9) (w 0x429c18f477f807e 0x2c6446c431f8cf2 0x3f1c3ee47b381f2 0x1efe22e80b08f6f)))) (q (q (q (w 0x363c76a898f0bfe 0x372c46c8f99134e 0x2abc4cc812d11f2 0x145c5ca47f18a2e) (w 0x212c79d8c5a9097 0x1fc63f8884b955e 0x3e043f88029132d 0x1ecc0ac47f1955e)) (q (w 0x3a403580b10f12 0x265c28b8739131e 0x268c4cd86e10052 0x22d47c0895700fa) (w 0x266455789950fe2 0xba40b447b39d22 0x1fc6679880e82d3 0x27fc456caaf0051))) (q (q (w 0xc445f987f10266 0x32ba3f8c8cb001e 0x3a450643c5878a 0x1fc645687f112da) (w 0x212a0bbc67102ed 0x3282425c7b30266 0x22be33881770632 0x3e0450c87f10101)) (q (w 0x150a3f8ce910f66 0x19f2459c43d0b62 0x117447a467d80fa 0x3c945e9813f0162) (w 0x11ac29285d70dee 0x3e6446a88af12e2 0x372c37086e312b2 0x1ecc7c08d8f0a2e)))))) (q (q (q (q (q (w 0xffc11f8b3a9177 0x2b345bc417782ee 0x153449448c78b16 0x3c946128525068a) (w 0x145c3708b610a7e 0x67474887b31193 0x22a43df88ce91a7 0x372c7cc8b99116e)) (q (w 0x4cc338846b1b1e 0x20da3dfc7b311a6 0x94428b85251e4a 0x212c45587b3027e) (w 0x147c45747bf8f7e 0x15c4008417782ee 0x5dc28b85251e4a 0x3a405841778dc6))) (q (q (w 0x23241288176906f 0x19f20bbce910f66 0x11ac5cc484b8a2e 0x234e22e88de9193) (w 0x24047cc8dcb13e6 0x13ac42548d7935a 0x232405888d71097 0x4fc33887bf0fe2)) (q (w 0x2abc91a87b302ee 0x12461841779176 0x5de6c781768093 0x27da054c10b0151) (w 0x5dc7c086d70052 0x22b44b047bf955e 0x1b8437b870c8fe3 0x22fc0838b99064e)))) (q (q (q (w 0x3c456831101d2 0x5dc3df80b10fe2 0x27d2083c7b31f02 0x23244574177915a) (w 0x2040bb85170dc6 0x3a447c087b3140a 0x3e454c4107820e 0x1d44083417786c6)) (q (w 0xcae18a832a820f 0x2abc58680291405 0x14ca3d9c3f10492 0x92401447bf8af6) (w 0x3a607480808fe3 0x3a44678ec90101 0x3e043a289711422 0x28743d98521172a))) (q (q (w 0xe4c58d4081955e 0x4b42bc89130b9a 0x399421e8f251e86 0x2abc4f984eb0ac6) (w 0x41c3d985210aae 0x1d1651b89bf05d2 0x12162af84851cc9 0x18743a2867d119d)) (q (w 0x28dc50884eb143a 0x2abc290848513e6 0x14b404083f10f66 0x280c7c080288103) (w 0x1b84557808107e3 0x20434d8e7c8103 0x20655783f118b6 0x3c3a1f8c12302c1))))) (q (q (q (q (w 0x2d945b0448585da 0x1c3a290c0ff1506 0x14fc2bc80ff0ada 0x17fa29fc3950a76) (w 0x1b8458685170dee 0x2c4557802913ea 0x3a447c08a050dae 0x15e458b88fa8adb)) (q (w 0x2c3445689ae8cfb 0x1304058470f9f02 0x14ec096867c8983 0x26bc28b843d1e4a) (w 0x158c2b880291be2 0x13ac2ab8f81020e 0x26ec2b68aaf135a 0x1b643708abd0e1e))) (q (q (w 0x1534586467d8ea2 0x1d160968b248e1f 0x22da33ecd8f0cf9 0x13f233ec67d1b1e) (w 0x10cc8db44fd8a32 0xc9e19380b08f67 0x71c75d8ead07e1 0x5be275816e87e3)) (q (w 0x154c07f85171e49 0x1d144838b790fca 0xba401489f7087a 0x3e044b287511432) (w 0x19f47cc8081020e 0x3c9c4fb48af9186 0x22bc7c08dcd0052 0x1c3c7c448af955e)))) (q (q (q (w 0x2de43f2855301fe 0x20408380d5120e 0x286417488af1f32 0x259433e88c30ea2) (w 0x22b44fb470f9f02 0x1d32387cf810e1e 0x37c211474d8e46 0x154c3f283e305aa)) (q (w 0x3fc26384d3072a 0x3cc47928f430102 0x158c730802f087a 0x2c347938b950066) (w 0x3e0433e851718b6 0x6f2017c751020e 0x9fa019c39505d2 0xc1ee80b106b6))) (q (q (w 0x1c8c04083950dae 0x48d427582e90dc2 0xa44b089e313fe 0x19f42b68751005e) (w 0x2abc38781071f02 0xbe5d088188007 0x6e606283c90371 0x6e4377836f0325)) (q (w 0x4443c0417382e6 0x460088e6a8327 0x6e629281fb0fc5 0x3b320decf6f07fe) (w 0x6f4367800b1f02 0x2da0dec0b10a4a 0x37607180dd0536 0x27d213fc017102d)))))))) (q (q (q (q (q (q (q (w 0x2c5ca429b891e 0x3c947a185b10286 0xa6c13f8517087a 0x320401485630ae2) (w 0x3e04001856b029a 0x2abc0de8107065e 0x15e47a141438162 0x6e00d827e837b)) (q (w 0x4213fcfd71145 0x15647524011802e 0x42340a940178af6 0xd521eec7e50f06) (w 0x37fc2e78db30b0e 0xcbc1d387e5105e 0x15e41c48f2a8847 0x68e0d185ca891f))) (q (q (w 0x54437f854d0035 0x50a0a8c6e70e46 0x1024404456d8dae 0x15c400d467d978e) (w 0x2e8434f470f8ac6 0x1b8439b8a048d3f 0x2594302884a8f03 0x1b744fb89e71432)) (q (w 0x747c087391e5a 0xc0a68143063a 0x298a40bc7810ea2 0x50c07c84230a42) (w 0x13ac0018107072a 0x41c6e588e4820f 0x27dc3a88a19142a 0x5340a1831d003a)))) (q (q (q (w 0x2044d980030f02 0xe40b86e10e46 0x15b40018aaf13cd 0x76281801a8007) (w 0x445a040cd8f1359 0x3e9c2744107948a 0x88410841438036 0x258c79c89708423)) (q (w 0x259c7df8c64863b 0x112a211c95f0006 0x15d477e444b882a 0x3e0c2a381a289d3) (w 0x3b840d0834d0f76 0xb7417287ef0f2e 0x162c75f8b6f1106 0x255a1a6c66b0736))) (q (q (w 0xd3447a813f0dca 0x256407f896912b6 0x19ac39b89630e72 0xc4b3873512da) (w 0xd36370872312e2 0x201a281c3770161 0x11fc11645218b52 0xc4c1d68358845b)) (q (w 0x4054058435986ee 0x8b62b1822c86ef 0x2e121d6c5830305 0x11fe2d78a55099a) (w 0x25ba2a3c4310e89 0x14822b6cd8f194e 0x245c357875b0d66 0xa942a682a08a43))))) (q (q (q (q (w 0x3c9c40342a18a4a 0x147628e85171bbe 0xa841cd840f19b5 0x256409f867111ea) (w 0x3d0c2bc8c830a2e 0x14744b8866b0ada 0x329c4b7800312ce 0x255c16b85948543)) (q (w 0x3fc28e89710542 0x3d0c4b38c830af2 0x106c653896f0006 0x1c6a150c56d12b2) (w 0x215216bc6871ee2 0x291c058454d8b02 0x120c2d4862a8adb 0x16562d888068907))) (q (q (w 0x149218ac3150161 0x18ae05881b910c6 0xf8a372cc7f0161 0x216c43787ef230e) (w 0x3e4145474590d6 0x82e10580b08ea3 0x2c2192c3250161 0xdd405843298652)) (q (w 0xcb619680b086eb 0x2c2107c20f0161 0xc8c05843118622 0xc4e18980b08647) (w 0x2c21b8c3710161 0xe0405843838706 0x1e065e980b08703 0x2c21b7c36f0161)))) (q (q (q (w 0x2b0c05848179732 0x212e63380b09033 0x2c2431cbf30161 0x335c05848ad971e) (w 0x22ee67980b0915f 0x2c2464ccd90161 0x331c05848d79982 0x23c66d780b091d3)) (q (w 0x2c247bcd990161 0x3764058490d9a2e 0x246e72280b0922b 0x2c248ecaa50161) (w 0x334c05846b18d62 0x205640a80b0923f 0x2c22a7c54f0161 0x3bc405849219ebe))) (q (q (w 0x249658580b09247 0x2c2078c0f10161 0x3f14058492994ca 0x159e2b380b0925b) (w 0x2c2497ca2f0161 0x407405849399c9e 0x250666f80b09277 0x2c24a1d06d0161)) (q (w 0x4294058480f901e 0x252683180b0928b 0x2c24a5ca610161 0x433c05840d181a2) (w 0x1bbe37780b0929b 0x2c24a8cb010161 0x42540584953a022 0x257684f80b092ab)))))) (q (q (q (q (q (w 0x2c24b9d0f70161 0x371c05845a78b4e 0xc1618280b092eb 0x2c2126c24d0161) (w 0x3a6c058438d871a 0x25e675b80b092ef 0x2c223ec47d0161 0x52405841ff83fe)) (q (w 0xe1e1c380b08293 0x2c22ffc5ff0161 0x1ec405845a58b4a 0xb2616480b08f63) (w 0x2c23f1c7e30161 0x21a405844cb8996 0xdfe1bf80b090d3 0x2c2195c32b0161))) (q (q (w 0xbec058415b82b6 0x1a7634e80b085f7 0x2c24bdce030161 0x5cc058437986f2) (w 0x6e60dc80b082e7 0x2c214dc29b0161 0x4d441140b186b2 0x15cc00d41358276)) (q (w 0x2fdc6a743598aca 0x89416e8ae68acb 0x1cc20585648ae7 0xe7c7118afd01f6) (w 0x184452e8a831b4e 0x13ac7c1857d0b0e 0x410c67c40fb8cd6 0x215c1ef8bb70d4a)))) (q (q (q (w 0x161c07d87e5105e 0x15cc2598f8305ca 0x13ac1ca866b0c22 0x7627b801c81f7) (w 0xdbe1b78c790ddd 0x12ba0bdc55102f5 0x1f5a205c39b05da 0x13c487844f79672)) (q (w 0x1e1c3db455189b2 0x15963f287e914ae 0x15941ef89cb142d 0x15642c188051012) (w 0x2ffc8f445738ab6 0x285c3da917f178e 0x272c33c87db071e 0x15cc3de885907be))) (q (q (w 0x3fd473145738b06 0x216454188391b66 0x19e44e587830f1a 0x1f5e07991e88f6f) (w 0xe2430188b91449 0x113462983df09ea 0x38fc50d802906b6 0x9244ed8a2d146a)) (q (w 0xaf46d886a689eb 0xd7c38087bb0cb2 0x364c40683e306b6 0x155c2ac84f505d2) (w 0x272c2e585cf1fea 0x216c41c8a390dce 0x1e243c687b71672 0x28b42b287dd0f06))))) (q (q (q (q (w 0x482215ec7d713b6 0x233227aca8321ae 0x178c4dd45658366 0x145c165801a8c07) (w 0xb2e58685690abe 0xd4664e835102c1 0x157e38c83e90e41 0x15a608d8585157d)) (q (w 0x326230ac6150db5 0x381a3dbc58b074a 0x59a411c30b0e66 0x12ca42cc099038e) (w 0x74c84c497d85da 0x117444188e10ac2 0x226442c89031d7e 0xe5411d89f512fa))) (q (q (w 0x18447cc8a030cd6 0xc4fc876113fe 0x11ec438497d9402 0x2e5434984c90a32) (w 0x338411880c105a6 0x9e442c82f50296 0x306640808d02c6 0x83c0dc86f70659)) (q (w 0x3040f4819d150a 0x2340b38163035e 0x25cc3708c81060a 0xc499844d12fa) (w 0x1d8419789af0476 0x27da046ca011f32 0x280c04689e3095a 0x27e43b08f9913fe)))) (q (q (q (w 0x2364d78a010006 0x2d642f785e50591 0x2802060c08d132e 0x2802060c0c11b1e) (w 0xba466d414b8f32 0x25842c589af0736 0xc4fc866b0182 0x363c11d89f51402)) (q (w 0x12b6500814b13fe 0x28042568f991405 0x13c43358af6895b 0x1b8c4ff83430c0a) (w 0x27d43cc812b0622 0x26bc06089610476 0x240c0e388990392 0x27e47cc8a03095a))) (q (q (w 0x1d9a349ca010006 0x1a4c4cb82210f96 0x71c44c800313f2 0x7244d780c112c2) (w 0x3e6450184ad1206 0xf2a256cb591402 0xf2e1ef86791396 0x27fa349c8ad0f01)) (q (w 0x121c4cb414b8296 0x327407f85e5150a 0xc4fc89e302c2 0x52c1748a01095a) (w 0xb82243c0c112c2 0x121c226814b0d36 0x3060608a010006 0x28040608d8f135d))))))) (q (q (q (q (q (q (w 0x52e36c836a8183 0x27fa170cadb0181 0x13642e7436b92ba 0x1b541b544878af2) (w 0x170c14d436b935e 0x166214dc8bf0daa 0x1ccc35f871f0cc2 0x1f4c267829b13ea)) (q (w 0x22fc4cb86db10de 0xa6e39986c10c0a 0x240c41c878d0bb5 0x226472385ad0b9e) (w 0x15e426c85110a0a 0x21b441a8486895b 0x3dd425689e30bfa 0x27d42848598890f))) (q (q (w 0x1d2a243c71f090e 0xe241dd81930296 0x22fc4cb8733090e 0x385c187448792c2) (w 0x24cc67f814b13f2 0xa6a187c961132e 0xa6e45f830f090e 0x22643ed80770411)) (q (w 0x223c6c28c9711c2 0x1ebc59c85bf0daa 0x64c08681030f1a 0x1b6c3c7886f10ca) (w 0x1a1c4fc814b0442 0xc3c14d86690cfe 0x24cc4cb836b12c2 0x27fc4d78733138a)))) (q (q (q (w 0x24ea081c2e1117e 0x3aac1da867f0daa 0x1a1c83c414b876a 0x27fc399814b04f2) (w 0x3420a5c103135e 0x40c0a588230daa 0x3464ff89af1266 0x344081c6e11401)) (q (w 0x3464ff89af0e66 0x28020a4c1d10291 0xb64866414b95b6 0x8262ac837c83a3) (w 0x19ac2c181810d51 0x289445282eb0303 0x3044b78a0f146a 0x88408d83328537))) (q (q (w 0x273c0c98996861f 0x146c28c80108327 0xdae2da8e508023 0x22b21bec1ef1221) (w 0x2dea1dac6f722da 0x4362243c581084e 0x1652256c6e70e2a 0x38bc61344cf8b56)) (q (w 0x1abc2eb45058db6 0x378c00d45218a42 0x165628b8ad51c86 0x3d0c2d885d70a49) (w 0xb5406f45998a2e 0x215c7bd8ffd111a 0x25643358d591672 0xc4b3860b1b1e))))) (q (q (q (q (w 0x16ac3cc896c8b57 0x144254849d12ca 0x25c42eb84490a46 0x16cc2d884cf12c6) (w 0x106c4af85170b42 0x25bc001859900ae 0x14f202bc595194e 0x25bc28b8057069a)) (q (w 0x1e644b74057994e 0x2b44896434d994e 0x155c4b684eb093b 0x259c2c58b0d069a) (w 0x25bc6c789590006 0x257c02b88f5194e 0x14843238ab4869b 0x12e44b1834d12e2))) (q (q (w 0xd36653896f0006 0x1474391822d0871 0x25bc56a8f03122e 0x2592254c517194e) (w 0x12a44b8858b0f4a 0xb2c4b689630542 0xc4b3834d1e06 0x329c4b78d8f12b2)) (q (w 0x29aa02bc05711ea 0x4429242a19ca6 0x1d0426b85d50a12 0x25c21a6cca712de) (w 0x257c3fe84c91fc6 0x103c458888d100e 0x72c0e78f77003a 0xd342ec85d512da)))) (q (q (q (w 0x259c39b856b1a0a 0x25846c789590006 0xd36653896f00ae 0x13fc2108bfd17a1) (w 0x74403895f1d12 0x34142ea84d91eee 0x25bc00189670e6e 0x15c4b0810b194e)) (q (w 0xc7200ec34d11ea 0x2ff42118bd10c0a 0x257c26c85130842 0x743a08efb0baa) (w 0x256400189670216 0x170c02b89611b1e 0xd3447a8ca712de 0x25b42c9840a803b))) (q (q (w 0x1b84396874112e2 0x75444688d506c6 0x7445881dd0c56 0x15c4b08d8f12b2) (w 0xd3447a8ca712de 0x7439b85d8803b 0x762b58ca712de 0x7566538f9912dd)) (q (w 0x451218ecf030051 0xd941af91f905ba 0x173c26f880523ee 0x156451587e5105e) (w 0xc744b683d10ab6 0xc4b3895b12d2 0x363c4ac805712c2 0x30ec1a6cca712de)))))) (q (q (q (q (q (w 0x25c400e896300ae 0x329c0cb41d583aa 0xc7618e896c832f 0x257c4b286d70995) (w 0x65c39a896d20ae 0x15c4b0800312ce 0x23542ba874d12e2 0x245c00e896303aa)) (q (w 0x25ba00ecca712de 0x22320cbcca71d22 0x220c3f7912307e2 0x40cc2dd8ebd1162) (w 0xc4b38705072a 0x15c4b08d8f12b2 0x329c4b7801d0af2 0x65e0cb896312ae))) (q (q (w 0x25bc0cb8f9912e1 0xd3446a4197994e 0x36ec40a897312e2 0x65c00e8579122e) (w 0x258a00ecca712de 0x329c4b7801d1d22 0x25bc02b8961063a 0x19cc215401d994e)) (q (w 0x65e26e86a480af 0x2c20eac7071495 0x341b940b18dd6 0xc7601f8ada801b) (w 0xd364f88edd1401 0xc9a1b9ce250df9 0x848e8440b979e 0x216c19d908b08c6)))) (q (q (q (w 0x2a0c26184010f0e 0x1fac3ce844114ba 0xcbc1d387e50fd2 0x102a200c3950222) (w 0x10041ef440b8ad6 0x286c51c8a35072a 0x10064668a2d137a 0x253c48885a71471)) (q (w 0x28ec1ca856b1d22 0x3a4451a440f87be 0x169c49589108847 0x10ae4a7856b14ba) (w 0x3a4421585531471 0x103c3f284230222 0x4222207c42306b6 0x70c51285330af2))) (q (q (w 0x70e08887e514ae 0x244445281cf21d9 0x10040e18a3b0aaa 0x92411e856b1d22) (w 0x103c00788ad0d36 0x102c1ad803f04ae 0xac411e803f03ea 0x27dc369808c8387)) (q (w 0x100a046c23d0386 0x6e44888f6f1526 0x7d62b58e910a4a 0x3a4451c88730765) (w 0x70c00781f51356 0x236046803f011a 0x2320e1c1cb0bbd 0x23604686d5041a))))) (q (q (q (q (w 0x8ea0fac5930f49 0xc74046844d0052 0x83608883ce811b 0x7ec29589270591) (w 0x31c46ac41fb902e 0x26404d80288477 0x1894804801c84af 0x36e437f42b18c0a)) (q (w 0x1d5c18f431d8dfa 0x20c4ee431f927e 0xc9a047c01d011e 0x2172126c311049a) (w 0x3a44fb407b80f6 0x22fc74889f501d3 0x1caa1e7c6d90182 0x54c7be80731ad2))) (q (q (w 0x10063c5883502b2 0xf3c201c7610039 0x358c0e683f4879f 0x22fc074801c87eb) (w 0x27d2205c6d90182 0x22fa205c40b1d22 0x3a636c80c101d2 0x278c5db8e73105d)) (q (w 0x19ac7488ac113ea 0xf3c4ff8f991406 0x155c205800313f2 0x22541ef89ae881f) (w 0x1a9432c870306b6 0x220c43f87ef10b6 0x103c4fa84eb0e16 0x3e64501866b1d22)))) (q (q (q (w 0xc4fc83cf13fe 0x19044f186050712 0x1a4a215c40b0dbe 0xc4419f822f04b6) (w 0x20a44d7425b8dbe 0x265c335835b112a 0x280c499842b04b6 0x27fc00189f91f32)) (q (w 0x1c2a220c40b079e 0x1c0c32c84639dc6 0x3e64501866b081e 0x184474889f509d6) (w 0x27e42058ac113c6 0x11041e789ff0006 0x2bac375831c881f 0xe544d783ef05fe))) (q (q (w 0x96c4cb8441081e 0x280c1e789330856 0x265a12dc40b1f32 0x10ae1ca840f8dca) (w 0x27fc3358171066d 0x280c215800313f2 0x26bc1e78f99081e 0x22620b8c25b0e72)) (q (w 0x210c41f8d590a2a 0x220c43e82310fde 0x83c18a8a6b07fe 0x27dc182832d064e) (w 0xcbc0b880ff0326 0x27e4499842b081e 0x1b6406088bf0006 0x3e6450183cf13fe))))))))) (q (q (q (q (q (q (q (q (w 0x96c39c89af0816 0xa861ca82a082e3 0x13407184a301b5 0xb3466e81451132) (w 0x79c07783890532 0x4d4368833f1fb6 0xa844cb822f1192 0x27e449983230bc2)) (q (w 0x3044d78a030006 0x36e1ad89f50db2 0x19ac40b8829132d 0x36a077c00313f2) (w 0x22b41c180ef041e 0x5c41ad86f30702 0x96c39c8737135e 0x102c1e789ff1266))) (q (q (w 0x36e5ac8f991406 0x4c40b180511905 0x4d6358837881df 0x720b8c4b508dd) (w 0x140c196425b84da 0xc1644a832684db 0x225448e84ab1af5 0xf3e36683268647)) (q (w 0x9fa205c3150651 0x1cf41bf427f97f2 0x103e18a830486ff 0x2254077c0ef0981) (w 0xe8446f442b85c2 0x49c09889dc8743 0x7260e483768883 0x4d2251c6c9064d)))) (q (q (q (w 0x10aa09ac32d03e6 0x7e414d44a9807e 0x58c27882eb205a 0x22413c88a5086a) (w 0x36c40ed85571702 0xddc2928e1f1d96 0xe9432489f1071a 0x283c48889a50b06)) (q (w 0x14b44978d8f003a 0xc14367840f079e 0xcb409a80050952 0x28d20edc42b0eaa) (w 0x76e25481db1b1e 0x7e619386cf0bfd 0x3b1c0b0890d064d 0x76c0ef842b0a5a))) (q (q (w 0xb41ff41db8392 0xdca0efcec702ce 0xf545e489931512 0xc141f786cf0626) (w 0x72439e82fb0eaa 0xcb40f984a303f2 0x52209ac1db026a 0x225409a41498936)) (q (w 0x21e043801c826b 0x72600181271ad9 0x4d20edcd3d0df5 0x5b440441f98daa) (w 0x9a6134801c8537 0x4792175cb4d0039 0x7e66c7813503f2 0x2d4a1b9c779141d))))) (q (q (q (q (w 0x4cc45d43778236 0x10dc6f18438871b 0x44e437f43cf8a2e 0x1a5c43243d59702) (w 0x10ae30d8906881f 0x742f786711299 0x1a5a21cc52d106e 0x244c338856d0712)) (q (w 0x936479824d0bde 0x7456b835b064d 0x219421c8909049a 0x936188842b0db6) (w 0x35b2215c52d106d 0x17bc1ff8af90ce2 0xc215801d0242 0x2414188824d1222))) (q (q (w 0x6242b9424d8972 0x3fc1e8878302a6 0x2be400e891f1456 0x234482b8fdb1202) (w 0x24244b98913120a 0x244400188151d22 0xf5c1268903007e 0x93647988fd1216)) (q (w 0xa441b8e911209 0xa67818761003a 0x244401f84b91205 0xf46126890f0052) (w 0xfc1e888371209 0x93448780291222 0xc6c14343d1803a 0x22b43c0820b0bc2)))) (q (q (q (w 0x4e428f88c9129a 0xf4409085ef11fe 0xa4488803f1206 0xc44479824d121e) (w 0x4863738dc48053 0x1c8457e86692361 0x216c2e585790afe 0x21ac26f84e7106a)) (q (w 0x93636d869510da 0x6a18dc03f132d 0x721e8c5a90b5e 0x18fc00e442b95f2) (w 0x12a609a87168937 0x3d22255c72912f5 0x181c2e344c38b62 0xd4e0e083528993))) (q (q (w 0x1fa17dc49305f5 0xc448ae407f839e 0x133e309866e8927 0x46f20f9c1f30e19) (w 0x184c0e844d78c9e 0x7fe00181fe83a3 0x5ca08cc6770231 0x4d40fd40198032)) (q (w 0x7ee278848482e7 0xed21b7c1c106dd 0x19ac0be43b58df2 0x121631e801c82fb) (w 0x7217fc2ff0039 0x82c00e43018602 0xbce179801c8417 0x72184c3090039)))))) (q (q (q (q (q (w 0x190400e430b8616 0x13fe319801c89bb 0x72284c6390039 0xbdc00e430d861a) (w 0xbd617a801c85ef 0x72130c2610039 0x26400e425f84be 0x27604e801c8133)) (q (w 0x7204fc09f0039 0x20c00e40938126 0x22e045801c8107 0x72107c20f0039) (w 0x8bc00e425d84ba 0x8c6118801c845f 0x72119c2330039 0x8dc00e42398472))) (q (q (w 0x25e04b801c846f 0x72131c2630039 0x8d400e425984b2 0x99e133801c846b) (w 0x72132c2650039 0x924121401d84d6 0x90612482408487 0x84a122c2490489)) (q (w 0x92432542138492 0x1456124864684d7 0x28a28ec2490c89 0xc2c00e40a38492) (w 0x147e7fa90008493 0x14861e4868d1e09 0x14ce5168003143d 0x26d22bfc6750bd9)))) (q (q (q (w 0xa1a2ccc0031b1e 0x112a2d0c30105ee 0x126c239444b8016 0x3e441ff45a7813e) (w 0x976049808704ba 0x65a020c0410175 0xbd455841978cda 0x39402580e08b57)) (q (w 0xe243668c9e8097 0x2d0407f83450686 0x16ee5418a57046e 0x145c6418f2501f9) (w 0x4bc09283fe81fb 0x48e09481228b8f 0xffa2eac72f1361 0x146e367851b1d46))) (q (q (w 0x175e21d82390c01 0x7a22ecc20f102d 0x176e0b181610132 0x6f22efc5150dc5) (w 0x86480d41bd8836 0x2a0c63581e10af2 0x226a0f0c66b1672 0x722f2c39b1e6a)) (q (w 0x10840fa45ef85aa 0x18ae107832c83eb 0x18ce40b851b1f39 0x18e66448eed07fd) (w 0x3562235c46b102d 0x2d8420d8579223e 0xe2432a463d9906 0x181409f856d03c2))))) (q (q (q (q (w 0xba4240463f8dc6 0x191628b8eb48c83 0x9161a082c70489 0x191e18c81390d6a) (w 0x49418c82450685 0xc044809510a6 0x49412e86e2848b 0x58c043809310a6)) (q (w 0x19267cc8a108633 0xc64095890503ea 0x28143718485141a 0x363c4d88003140e) (w 0x1014335883a83eb 0x363c4d88f991422 0x281c4f281f51332 0x100c50641f58006))) (q (q (w 0x24c0b341f583ea 0x96c88982688633 0x12161178286880b 0x27841df8317068a) (w 0xc06180825a8c97 0x19220fac42b03e9 0x26c431d8a0d0ca2 0x281c50281f51b1e)) (q (w 0x106c35646498006 0xe6c0da87a509b2 0x3e64508866b0b26 0x4940958853120a) (w 0x281c3248999025e 0xba450286050006 0x26c4371863b141a 0x4960b181f51b1e)))) (q (q (q (w 0x281436b83151251 0x28444d589051fda 0x2544cc83ff1f32 0x7d40928089048a) (w 0x1b8c39a8514812b 0x7d404a81258dc2 0x14b43bc40958006 0xffa04ac095141e)) (q (w 0x21c04982630816 0x32b41de856c836b 0x205c49b820f0416 0x28441408593120a) (w 0xc5038937102a 0x10ac4f28403141a 0x80431a41f5a096 0x285c142424580e2))) (q (q (w 0x1f9c18f426385d2 0x41bc3e38b210f16 0x184c122875704c6 0x8bc249424585d2) (w 0xb5a131c375111e 0x48437d88ad093e 0x96a090c6e70cc2 0x8c402782870416)) (q (w 0xa1644a832c809f 0x1ae435f8d430b41 0x167c4128f6085af 0x13e0278266862b) (w 0xc7e04380931015 0x1e020b2c25d02c9 0x16c4f5425d8416 0x8d40a0894280b7))))))) (q (q (q (q (q (q (w 0x9761c0825c8283 0x11e21bac09513e9 0x190c00e4493a396 0x2bf425d85ec893f) (w 0x19a4352828f0932 0xe241c583910e42 0x15142bc832f074e 0x486090801a8977)) (q (w 0x38c05780c30035 0x31c00d40af8096 0x1be0378cc48187 0x4482063c4df0b11) (w 0x8bc456456d85da 0x974409833f064e 0x82c18045898622 0xcf414c82648603))) (q (q (w 0xcf61ba88c08533 0xffa1bac3130649 0x7204bc08b012e 0x167e27f82f70466) (w 0x8e4041813d20e9 0x38dc09045a18886 0xbd416941218e62 0x1a3411983c9018a)) (q (w 0x1ed46b4859a8c6b 0x6ee2bc81ba8c77 0x3fc2a0841b09ed 0xcec67683d889ef) (w 0x88436d886f0fa6 0xa542f883688677 0xd2c39086690d4e 0x18a46c983e30712)))) (q (q (q (w 0xe5c126429585d2 0x1fbc1f183890696 0xc92126c6db10de 0x13dc19d439799ea) (w 0x624715433b8c2e 0x1fbc1f18101049a 0x1572080c6db10de 0x137c2738d73202e)) (q (w 0x26cc09a88c2849b 0x2c3437b80ee826b 0x6a1ecc6d501df 0x316c58684a508fe) (w 0xf661ec84830a2e 0x10dc1e883cf1e85 0xf661ec83d1801e 0x26e2241c13d1ec5))) (q (q (w 0x5e43908e090cd2 0x15e42a286e70712 0x126420f8a9c82f3 0x183c1d386690d4a) (w 0x3d9a24cc54509d6 0x66c1b484910bd6 0x19640cb86a51142 0xf8c1ad82dd007a)) (q (w 0x151425d8a4b03aa 0x1b6475386950aae 0x21bc3e987ef0dce 0x20d440088651672) (w 0x1b6c435885b10da 0x232c462803d89d6 0x1e7c6b48338832f 0x1c84334828f0f6a))))) (q (q (q (q (w 0x12461c4838b0722 0x1d5c16e85b90f71 0x369c52583e303aa 0x80c03480730922) (w 0x1b9c28b84eb007a 0x216c43787d30fde 0x6a01ec6db10d6 0xfcc78d84a70d22)) (q (w 0x3c21f838306de 0x377454e44918dce 0x228c24888eb1efa 0x80c2ab854500f2) (w 0x14b438285cf0d2a 0x219459c83a70a2e 0x216c02d886d106a 0x288c30786db10d6))) (q (q (w 0x15d424844a5921e 0x11445e18e5a8923 0x12942f684518836 0x1b9c1c487210cd2) (w 0x288c4328b390f1a 0x1b6c43787d31b4a 0x1e432b44a58c1e 0x116c1d583cc894f)) (q (w 0x150c20d84a7175a 0x33ec19b80ff021a 0x369c52583e303aa 0x65c01e8a23094a) (w 0x361c36a83a70a2e 0x2ce443787d30fde 0x16c436880110ca 0xf6436d886b10b6)))) (q (q (q (w 0x1a842f6403d8c1e 0xf601e8476832f 0x7564658da5121d 0x13ac73d8da51179) (w 0x15e42d985cf03aa 0x1f4c6c38705007a 0x1b6c436883510de 0x238a01ec60f07b2)) (q (w 0x19a4248828f0c76 0xe241c583910e42 0x16cc5068a090dce 0x15d40e0895283ab) (w 0x1d5c16e884f11c6 0x226c0ea8da707c6 0x80c03c806900e6 0x1e343e987ef0a2e))) (q (q (w 0x2824435885b10de 0x166a0eac5b3141a 0x10942f988e30662 0xe4439086690922) (w 0x283450486e70712 0x65c1f1428f8b66 0x13bc228889b051e 0x219459c878d03aa)) (q (w 0x369448285b3141a 0x1b6c43787ef0fa6 0xf450389e51182 0x1b5430783d9074e) (w 0x3df4004403d9b0e 0x54c0bc8e091b4e 0x151427581090e9e 0x33ec1774179976e)))))) (q (q (q (q (q (w 0xa2432f8af30f82 0xf248508da7115a 0x23ec24c87210712 0x1e4034807302f2) (w 0x3a9c5db85790406 0x3c28b852d0e0a 0x361c36a86e7074e 0x26b427589b5136e)) (q (w 0x1e343e989b11376 0x20d44328b3910de 0x1b6c435885b10da 0x183c1ec803d116e) (w 0x1b542c4403d87a2 0x6a01ec03d001e 0x1acc357875b0ac6 0x3d0c2668ed682f3))) (q (q (w 0xf628b803d062a 0x127a09bc729026d 0x146224805d00a2 0x145c394847f026d) (w 0x149201ec3d1007a 0x17628b8f310e1e 0x11a42cd403d807a 0x3c0bc803c826f)) (q (w 0x268c19d8a22807b 0x316c20d840717ba 0x2004432862d1e86 0x1b9c01e85fd10da) (w 0x65e007817900ba 0x14f44f480ff0901 0x145c540805d1a6e 0x5e44f782e9132a)))) (q (q (q (w 0x20dc45e405d801e 0x14b40cb89ad00ba 0x62a02ec6d5007a 0x21ac56b883510b6) (w 0x17f427582e910da 0x1c14465909d0dce 0x3e3c29688370c5a 0x5e60078179007a)) (q (w 0x1f6c4e5810104ed 0xf8c26782950696 0x1fbc3c68b3910b6 0xba4437886510d6) (w 0x27bc4f486db15ae 0x1b9c48a84391a22 0x5e44e089ad117a 0x1741978f8f00ce))) (q (q (w 0x1b5401e87050a5a 0x20dc254405d801e 0xf4382852d00ba 0xf3c29d403d8daa) (w 0x3f940078517007a 0x3c9c00d403d8972 0xf601e85af0b52 0x17624d809f0fb1)) (q (w 0x7043a180c301c5 0x30c280801a8187 0x19a061c30d0e86 0x22aa080c64f1f16) (w 0xc5c2424179827e 0x62e1a083450512 0x15b20bcc13302f1 0xa2a0cbd12321ea))))) (q (q (q (q (w 0x30a0eac7ef0f92 0x19d47c140c38382 0x3772101c58709b6 0x54a145c8391092) (w 0x1acc08f428f94be 0x389a14ac00f0eb6 0x27c4452816b09da 0xc56159862e85df)) (q (w 0xbba18bc68b1e09 0x3b405343318b42 0x9bc0a983470ede 0x1fbc3c6879103aa) (w 0x360441c806900e6 0xd8c07c911b0b9e 0x181c50d406989d6 0x17e441640a7944a))) (q (q (w 0x42457241d586c6 0xe240c58a168677 0x13ac463418b801e 0xc5d4434185d2) (w 0xf3e00185de879b 0x1b72160c2c10485 0x21ec63543d98a2a 0x74c3f285e4884b)) (q (w 0x4cc30481e11662 0x184c0bf87691332 0xbe63f782f88873 0x4e00180130c8d) (w 0x118a224c2f5215d 0x35a40ab44518cd6 0x5ac230445b8cbe 0x3082230c9f1114a)))) (q (q (q (w 0x43f429844639b1e 0x9f613e85cc88d3 0x1b0c11783b12189 0x126c288809d0492) (w 0x20aa124c00f0616 0x564157834f01da 0x1d440c783e50bce 0x3b61b180f907be)) (q (w 0x63e3578b810529 0xf7c2e58f7d0979 0x2c843f688390ea2 0xd8c3c2878b0f1a) (w 0x946128801a852b 0xa1a157c00f075d 0x3c54a4287801e 0xe160078384869f))) (q (q (w 0x32a21d7c00f077d 0x3c45643b1801e 0x121600788ae877f 0x21ca248c00f1a39) (w 0x3c5894499801e 0x12960078d62893f 0x300a25dc00f10e9 0x3c2a744bd801e)) (q (w 0x133e0078940899b 0x252a26dc00f1291 0x3c1de44f7801e 0x14c600786ee877b) (w 0x25d229dc00f0fe5 0x3c35d453d801e 0x153e00787a68a83 0x1c4a0ebc00f03ad)))))))) (q (q (q (q (q (q (q (w 0x3c3a9455d801e 0x166e0078fba8b13 0x20522d4c00f12f1 0x3c85045af801e) (w 0x16e600786a28b67 0xc1a2efc00f0eb5 0x3c1bf4307801e 0x1796007867a86ff)) (q (w 0x12b21b7c00f06dd 0x3c3a644ad801e 0xed600783b48bd7 0xfd22f6c00f160d) (w 0x3c76d43f5801e 0x5ce00781728be3 0x18e21c6c00f0719 0x3c14c45f3801e))) (q (q (w 0x13e007804e8533 0x98a16bc00f05ad 0x3c3254263801e 0x3e00781208bf3) (w 0x145c0ed847f0e1d 0xd8c15041218dce 0x78442b856c83b7 0x162c24e42a18cd6)) (q (w 0x114e36b8452893b 0x10c627c84310b4d 0x27f2238c23908e1 0x1e44076460f808a) (w 0x87462c46178f92 0x9520e8c1d105b2 0x479216cc21d1972 0x372c47346399b1e)))) (q (q (q (w 0x1e344e887ef01da 0x20e43e4879109d6 0xc50f8a23176e 0x2f72076c003136a) (w 0x3c9420d870f1dca 0x20c407f8b7d1906 0x145c2758bb70bce 0x236407d88ee8c8f)) (q (w 0x3ee6e583a711b6 0x28c44db839508a1 0x191a033c64d00ce 0x2342228cb350c22) (w 0x23bc792849d027e 0x2c346e591f511b6 0x114407c80fb0a2e 0x3b4275861100ce))) (q (q (w 0x14b431c8b3523ca 0x3b61ca8a6280cf 0x3c92033c0671079 0x76c38788b502f2) (w 0x145c6e588a9161a 0x479400188cb118a 0x13ac31c88b7093a 0x19c46288cb119e)) (q (w 0x19e59a91e50006 0x479407dc7230241 0x1874509406780ce 0x372c46f41218c22) (w 0x27bc00189e903b6 0x5e68f28d8f135a 0xc31e838901f9 0x372c469890081fb))))) (q (q (q (q (w 0x27a44f380fd027e 0x3f66c789ad0006 0x27bc07e81791329 0x19c4f9806723ca) (w 0x3562033d1e501f6 0x145c29f841b1076 0x30748f240fb8cd6 0x21fc14b406780ce)) (q (w 0x4b46ac88fb108a 0x363c7a18b610836 0x15e413e40fd8cd6 0x26cc4c780fd02f3) (w 0x3ec47240fd9b1e 0x5e45b040fb83b6 0x127407d88f882f3 0x5e4096813301fa))) (q (q (w 0xf3484b883d09d6 0x19c59a85171632 0x47947cc904b23ca 0x1b842e98b0c81f7) (w 0x479407d81c9063e 0x425a033cb5500ce 0xf3c03340fb8ed2 0xd8c4164067a3ca)) (q (w 0x23ac22e890e81fb 0x4794215806682f3 0x76e21591e48393 0x479213ec2cb1421) (w 0x1da45d4429788c6 0xc228d097107a 0x13cc2ca88f8893b 0xc4d1899d05d2)))) (q (q (q (w 0x174e2ca89068a7f 0x5dc2ca8dcb11a1 0x174e17484f30ba6 0x13cc2e985951155) (w 0x5e22e9c2e9079a 0x174c03385e51b96 0x19c0e4849d0a7e 0x23ba0bcc29723ca)) (q (w 0x28dc50e81771b96 0x72414b8179119e 0x281c0be890482ef 0x5dc00182cb0b2a) (w 0x479403381c9052e 0x5e41658a0c82f3 0x5dc13e817700ce 0x5de03383d100ce))) (q (q (w 0x5e644987d52241 0x6a0e4c58b0065 0x3562a380d5086e 0x9f64d384f311f1) (w 0xf943f281e1212d 0x22220f0c61305d2 0x425c09984f30542 0x4cc30481e106c6)) (q (w 0x184c17480d504fa 0x118c21583cd01f6 0x3ec165899881ab 0x3542158463079a) (w 0x3ee8f2806702ee 0x3a44508843911c5 0x3ec09981e106c6 0xf34231842b01aa)))))) (q (q (q (q (q (w 0x20f48f2806702ee 0x23ea033d1e51f32 0x91c12d40d5831a 0x1e6403340fb84ce) (w 0x11744734067a3ca 0x109c11d41779212 0x125c20841e18b06 0x211c59c880110ae)) (q (w 0x2944406424789c6 0x1cc32f896b201a 0x122c2ad8105177e 0x1ce21084eb01f2) (w 0x2bea133ca510b9d 0xf9213ec48709be 0x291474742a18ec6 0x294410344399eae))) (q (q (w 0x160c52981590cbe 0x81e245810501f2 0x30e03080c302d5 0x118e2b5873b1df5) (w 0x121e6298a671799 0x1eb224bd1411bc1 0x2074562884509c2 0xd3414f8421002e)) (q (w 0x127650089db13e2 0x572271c2ff050d 0x2b3407e40998132 0x5762c181d481fb) (w 0x2e0229fc57503ad 0x1b9c2ef87190d0a 0x2e9c14345d38e4a 0x4434389c70bc2)))) (q (q (q (w 0x22e48a08c151702 0x177e35987250dce 0x12b43fd855d1701 0x12b62e985df075e) (w 0x15762398fc10039 0x237a2e9c23d1379 0x23ac47388ef20ae 0x226c82b88968bcb)) (q (w 0x2264451889f114e 0x232c82b88bc8c13 0x2654103899c8c3b 0x160c1d381d5133e) (w 0x7540ae88b483ab 0x44424541d580aa 0x233c51389f3134e 0x26620eac5e503aa))) (q (q (w 0x26c4503820d841a 0x75419e89e51422 0x4794001806701b6 0x122e30e88c483ab) (w 0xa545da83470315 0x288c1ce80690ab6 0xd8c00189d1143e 0x275c514820680d3)) (q (w 0x41407f806920ae 0x1a62c18765021e 0x5644068023189d 0x2c843c1882f0642) (w 0xd8c2128b751456 0x160c3b2810501f2 0x27044f589e913de 0x154245800300d2))))) (q (q (q (q (w 0x1e3430b40698006 0x1cc2e888390fde 0x27cc4df84eb0c22 0x289c4ef8a31146e) (w 0x7d2034c069119e 0x1ce4d8836302d2 0x179431c806903a9 0x479403380db0006)) (q (w 0x363c03981d480d3 0x28344f288e301f2 0x19c06d8069067a 0x7ec3044069a3ca) (w 0x160c82b8177038e 0x17946c7805506c6 0x19c06080950006 0x3a3a039d1e500d2))) (q (q (w 0x243c0e3860914a2 0x11742c180731446 0x2542f28d8f00aa 0xc03380690182) (w 0x3d648984073a3ca 0x240433581c70c12 0x117403989e913de 0x17946c7858300aa)) (q (w 0x3048f28003012a 0x1ce84b806700d2 0x1b8c095839d02c9 0x13ac0bb80fd133a) (w 0x160c8f2800320ae 0x3e61b180670182 0x1814030827f1705 0x268c3719177035a)))) (q (q (q (w 0x288c65d890f02ba 0x160c02a845d01f2 0x3048f28d8f0006 0xc2f2909700ce) (w 0x3e603380c123ca 0x30207ec055137d 0x2652095c06702ba 0x1174480812b1a1a)) (q (w 0x363c07e80f913e6 0xc03380c10bca 0x1a4060809523ca 0x17aa034c06700e6) (w 0x3b9c2bc882f18be 0x2402039c421002a 0x3e62bc85851b3e 0x1a60348f9923c9))) (q (q (w 0x4ae8f2806701b5 0x28742c18c6b1425 0x1b5c6c987e51506 0x20f421583630006) (w 0x47947cc91e5052e 0x152a034c12b00d2 0xd743ab80710402 0x2ecc8f4810f048a)) (q (w 0x482a038c5830c26 0x4794748904b00d2 0x30606088be80d3 0x9bc7e38c1b0ead) (w 0x20bc3f7878d14ae 0x160c91085cf1072 0x4845f2412b89d6 0xf7c1c48c150cd2))))))) (q (q (q (q (w 0x19642e788390fde 0x17ac546835b0af2 0x4ac51387231546 0xc50f89d109d6) (w 0x4ae21589e88243 0x2422090c0030242 0x27a40df84eb174a 0xc7c513842b02ce)) (q (w 0x4844628c4b1f32 0x4860018a070aea 0x8320aed05716a9 0x4840ae89e503ea) (w 0xbd41c2849e82bb 0x15d417a81d682cb 0x18403c860904ca 0x2f444898219000a))) (q (q (w 0x4440b7875f00e6 0x1844210815d0006 0x19c06d82970242 0x5a627591e500d2) (w 0x64c1e48eff17c9 0x1cc2a785790cb2 0x1b9c39185eb151a 0x18442758169134e)) (q (w 0x1a40ae85750242 0xa5c03391e501b6 0x24c425080e082d3 0x225c0e08165018a) (w 0x15e419d81fb1202 0x17ac546854f06b6 0x265437387231546 0x5742ba816913e6)))) (q (q (q (w 0x19c8f280db00d2 0x57484b40e1852e 0x1a403380db052e 0x3fc2fc4165a3ca) (w 0x59439189c700e6 0x36c03485750242 0x4794070829700ce 0x6c42d5889680e7)) (q (w 0x17e425081fb03fa 0x3e41ad89310cce 0x17ac54689c70a9e 0x27cc37387231546) (w 0x5742ba80e100e6 0x1a403380db052e 0x3cdc60a4073a3ca 0x241440e85b3108a))) (q (q (w 0x15e408892110a6e 0x17ac4e3899906b6 0x108430887231546 0x1cc4f28a1103ea) (w 0xa5c090857502ba 0x19c8f280db00d2 0x38627d801a80e7 0x59a039c1db00e5)) (w 0x244c0ca81bf063e 0x3e62ba85eb119e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,2040039),(2,17047003262),(3,31133418915280303409061913),(4,19949194611137382822494212),(6,819742003801809029),(7,1148550411231903796),(8,14161658060),(9,1121514516997365801),(10,34155954870293305093595158),(11,436899197472710678),(12,631416521322206814367086944308),(13,14631420108),(14,1044931881714384936),(16,153933305790469),(18,84634842762101855451463685),(19,34155733401252737667211269),(20,6752219935456438239257),(21,596749970605233053198351302801),(23,38387564236878025916399665),(25,4685981953161528008745),(27,905313694451302533),(29,232759023920552554471440326663),(30,17114521721),(31,991319),(32,9961593105865477586959),(33,1720444882952609847),(35,194073936511063),(36,262474118556631218402674139167),(37,7674638256168252833927),(39,70124560519167615516966952),(40,614090803521155619494598934568),(42,594280739471172763566899650624),(43,34894767842420658075219174058499441811031088185350),(45,13577884612119143186529),(46,1085480223628271656),(51,14429388853),(52,131951865298997),(53,1052283189273656539128162230280),(54,2576165633193640785307732891901977),(55,99136086640974748669059077),(56,1416251145350903106198979186868212590688018452),(57,72543813858716853610020889),(58,4464621029776719315017),(61,31434764827383183528214545),(63,1013430876330254481),(64,136902620020800),(65,79723788034088),(67,84121834545192),(69,110510113611816),(70,123709420019767),(71,9150242665829321605160),(73,84121834528808),(74,123155570753623),(75,110510717607976),(76,720660063086321704),(78,110510650499112),(79,110511187370024),(80,38387564200847577683779625),(81,7379382251952721133609),(83,1117019159479066729),(84,29319661219451688064376857),(85,1540300897656692758),(87,539804727765020336780639010951),(88,869297543091298356),(89,58488323989294119294436829104760209412),(94,986391683225870493),(95,62870046294216368882516103),(96,117655797940248),(97,41210956469849181398768468025520889865),(99,1585329197751590943),(102,34155733495824480477560849),(103,279807395833728110513388732462),(104,1148535560240545856),(106,58034269084639975889625113),(109,16711860310),(110,515044717463179285298995593348),(112,981899631423725713),(115,117661166936136),(116,1121513961469689897),(117,28412155085388391460806675),(118,4685765758936252858388),(119,141301673828404),(120,968358592548855860),(122,15089733919008555704326),(124,616561240739953110656550682648),(125,70126183859674299409661992),(126,628946083992553156790731857984),(128,1720444883825246273),(129,140751850635350),(131,1265573624208392209),(137,2695441),(138,110511187476613),(140,572014334193360943),(143,9408956492909435781240),(144,5050874635901373629375868953862184),(145,87421443301508),(146,136904634335273),(149,1121522757898141736),(154,54979876782104),(155,3568500366793346710363913095028888925565558790),(160,968374534258720808),(161,70125999554378543873982599),(163,963870386419859607),(164,1085491218207727668),(165,16644751446),(168,1148554809144099004),(170,10330505474288394600455),(173,689133765310586932),(175,34156213174254879589802025),(181,9150485859658302169097),(183,34155733464316877956636703),(184,72845824317529935047622789),(185,120958561230900),(188,61149356059823507139028638123241766953),(189,995397782834741403),(190,4685981958109330219039),(192,2576145825548512415942718054334512),(193,572017632325910620),(195,141574580417182622171313540291119479586841),(198,572010482681241625),(199,1148554260596318328),(201,963870386418819095),(203,34156213156237182209867793),(205,32039965719552235623956508),(207,117660630065216),(209,4685968444013859799102),(211,1072087508490764745174706987016),(213,8228238752157246136460),(215,9371810785588482941079),(217,10201538584),(218,1049422835011190824),(219,4685909895568496795703),(220,14765039668),(221,5172633491494854183167556318314591),(222,14429184071),(225,132506251944089),(228,38387564173810036329750559),(232,34155991790795351010910216),(236,4169401061505099178006),(239,90720447963282),(240,38387564200851428122222671),(246,1400689310483095607),(247,572004985794191385),(248,968389378672681031),(249,14765301894),(250,9187487455635644801064),(251,122113314174702019548659741),(252,1581209),(253,4169401061503622676497),(255,76775312630407724454633524),(257,4685936918815461417022),(260,2150175606465101724096830399414301),(261,95118829191208),(263,90718635196456),(264,89464680079549716725309476),(265,94569074032681),(266,15101173893),(267,99135717629532080812924953),(271,1040449725516685447),(276,10846928735012546469894),(277,21103948867122305497852509274935459865),(278,17181835483),(279,100617059360808),(280,96218475716648),(281,127005338427432),(282,100616522227752),(283,127005875298344),(284,127004801294376),(285,4685981958111746572358),(286,1843393),(288,819750800901324841),(289,1035927981531652137),(291,888875104420059277859792461897),(292,77380144691309435440734248),(293,1445691218205073430),(294,31240857634348440055852013311651984294608388538372),(295,14130701413602044862537),(296,968387183273828502),(297,122113314206249757130022941),(299,84122371432535),(300,91820295004200),(301,1044931881580167208),(302,100616924201000),(303,97317853143080),(304,128104984256552),(305,869298644212678696),(306,792724804889280552),(307,3800466180030908203081),(308,1044926384022028328),(309,1117024664621219881),(310,106113879220276),(312,34155733495842073737371670),(313,29233489743258859057703015209929316687933861994518),(314,136353803968598),(315,311992928758686608703401328670),(318,4169428084752600719439),(319,1080973871396167761),(320,4685981958111276752969),(321,34155954870289455863029782),(322,12953354292),(323,12483674284),(325,1945612220541706319),(327,2287643984011888607252),(328,140752253911228),(329,8523251546600273862791),(331,8053588021),(332,57733181580107307199561768),(333,980480550526275350749570637851),(335,436896997912944662),(336,34156139369251541522808880),(338,936859236700397701),(339,71115989949248703876587916558055432221),(340,130302598029444),(342,1396185707164606511),(343,140200686117036),(344,69823804979414295523401801),(346,11843381700307326525471),(349,9961593115210722435078),(350,65967969625543085155113219779864010777),(351,1144019320927789214),(352,1035927981732978729),(356,105565398417460),(357,15101255881),(360,108313439338637),(363,5192910949640875522083309674365114),(364,945875655210623438293335089160),(368,14362550358),(373,8892235973167118614568),(375,41210530531819863924408319294082629657),(377,106114751782952),(378,97318524297256),(379,132503030849576),(380,1950162550084083753),(381,132504104607796),(383,106114751766568),(384,8892375573758436868136),(385,8560226109437798195345),(386,12953468980),(387,132503634845841),(388,106114751537192),(389,132504104607784),(390,132503030603816),(391,255041944627720937812699455519),(392,12282388532),(393,12550823988),(394,33854018585804027250221100),(395,1148544913472348350),(396,87971198967848),(397,117659958976566),(398,1153058959667986604),(399,689131016530862120),(401,140201491439668),(402,103366039732276),(403,12617924660),(404,11946721332),(405,103365100068916),(406,12617809972),(408,22655851414183635468818156212917756761108941963289),(409,2398355982998929981462),(412,93702598165046503502168070),(414,123159664394264),(416,38387564173814435047350303),(419,1002816059322052934992117514246),(422,846825948168123464490605592598),(423,106115691282591),(424,110511657312409),(425,7564070381167729320071),(426,53171412006152339592386521244270780445),(428,14832746653),(435,12885893184),(436,32038784983802034472189980),(437,9408911459111648346271),(439,77077138351538798964383796),(440,12685107252),(441,136354475982944),(442,103366643712052),(443,1860034478551121951),(444,140203840249908),(446,74959230559257430262816793),(447,132504104468532),(448,12684992564),(449,12684861492),(451,16107413556),(454,9408807852128613900340),(459,66497856856305024539598900),(462,34155733495842075348271145),(463,1720444884026351671),(464,900805695502098460),(465,463910897484767239),(467,1491011),(468,15237582624166085664855),(469,2150098845719558013830939430526982),(470,572017632325894231),(471,140200551833772),(472,1153027620096696465),(473,17114726625),(474,72846340916441489759248436),(476,8117513258317731070109),(478,105015642783903),(479,12685000756),(480,132506252320969),(482,1148544910854865071),(485,435582533303392589543607963695422059651101),(486,16710942773),(487,136905305423913),(488,17114521801),(489,17114800353),(490,9445849971710066393208),(492,9445854494003337691177),(493,1860034479222349855),(494,124522790807472577557241878),(496,10469974044),(501,124808328683708),(504,10671562897),(505,140202430685341),(506,9445602264933461123217),(507,21103644608692608973194863281422131204),(508,548888),(511,9798992004),(512,71282427402458384919758670520064876564),(513,16712081448),(514,70126183859667699789512744),(517,11007057972),(519,1697926886091186238),(520,99136086636478846428848196),(523,136355548889175),(524,112163609419908),(526,31434469571377318393446417),(527,1612350795918467145),(529,131956495810672),(532,3837386685925652897799),(533,16711753768),(534,571992890830938134),(535,15101173961),(536,8892299031260832145448),(539,14430085321),(540,3579091728798478155793),(543,14430011549),(544,9150553418602596302968),(546,4665484109443757495728421985124487),(547,963883583378350214),(548,52896408282395678191190056),(549,8560325195776761331845),(551,1679539),(552,76775645018547985293156393),(553,4021732513529756762156),(554,111225344864159682825822285),(557,983009018693486864887382687748),(559,132504573902920),(560,5030532801247085610380912419717145),(561,132506252460233),(562,3800421132485601181704),(564,3991987216445864941503620530024376271848792108),(565,118209781997620),(566,1044949476249747589),(568,69823804943393746922299432),(571,13422764104),(572,15053020595190753755202),(574,10331000927423821979656),(575,1153061706769514703),(576,31132238211059700178690070),(577,8191322758109539328135),(578,1153061705024462900),(579,2398346968101550211089),(580,20856405592772658254225414),(583,140204443426879),(584,70125113953008977955586180),(585,2292174755704676234238833057022001),(586,118210990178457),(587,9445881519996463972472),(588,17114734817),(589,132506789158952),(590,2765583719557137368247573799465623952837287958),(593,16845865012),(594,106115355779217),(595,18610672720312785016853357644136726537),(596,106111328223256),(597,140203571814452),(598,1148554260596056184),(599,4685896368825488080944),(601,279807698175895001061485166640),(602,1085487370991116421),(604,1843415),(605,15101141126),(606,72846340826361249599316113),(608,118210117550132),(609,118211392823431),(610,108203546837467422882717769),(612,13208377720165559361615),(613,131954885500980),(614,1148550409084198964),(615,1130504123327889460),(619,38085258954455229361668140),(621,9408924967162623549492),(622,136904835670056),(625,869296994543583272),(628,13490167941),(633,38387564200849226951163935),(634,8377249239881553192331087629180993),(635,1148550411030093876),(638,1794205),(639,132506789404712),(641,106115556941876),(642,36573843402999164714557457),(644,128108608430120),(647,12618036868861837647879),(650,1080992019110232105),(653,116010758905988),(654,1117024664621465641),(655,58488182004999253497139698105057427460),(656,1148544913472086175),(659,16710893632),(664,9408623198495705374772),(665,8053940326),(666,118210788794515),(668,12618144960200965808201),(669,140203907670209),(670,1153042462564253748),(671,95668183212177),(672,132505916678318),(675,968387732828315801),(676,16644964464),(678,1585320400987480137),(680,5030473384961714991453310915715153),(681,1860056469454905366),(682,1441214007528095761),(686,5152326322788259186771235720724520),(687,9408965508355497402529),(688,1950128462002315286),(690,16644243480),(691,140752186482740),(692,255046177048793809618980880415),(694,111225344864159682557124625),(697,172881056634404904272801227475779668123673),(699,231451358846998),(703,13208440771110232514630),(708,110511590187161),(711,99135754586070623149301765),(714,14430052511),(716,16710942784),(717,990902429678821529),(718,314470925933356879279032705049),(719,1085494515534463016),(720,8523364123394603802664),(721,38387453524891682856165417),(722,9187496483733271666740),(723,8892267502764704342056),(724,1153054010523369524),(727,140204444147764),(729,140200551743647),(731,89464348029149190027550728),(732,950370032562618505),(733,124830114095201073207369768),(735,13208364209366676987945),(736,206716307120229),(739,100615582834820),(740,1067474072060362884),(745,136354542321728),(746,1148554809210306624),(747,8781695141206379520040),(748,100614239846440),(749,67706930159798051551756328),(750,15237582624166085640254),(751,9408956502803362537592),(752,1884387),(753,16107708528),(754,628946083992553136999522557980),(755,3579082725447514112020),(758,968384434159108228),(759,1044926382142267432),(760,9445881516149313994911),(761,968374537145172100),(762,140204444582076),(766,206716306792489),(767,115462144229428),(769,16107044928),(772,628946083992661255283329335312),(775,262474118076930293647676858391),(778,206716307038281),(784,9445818456959310045329),(785,3189150858733464753756798055739965689200615446),(789,103363018915880),(791,33854018585804027250196524),(793,900820541056778292),(794,9408879905323732836392),(795,314470925933374897526504087590),(797,239478005799084819327564438349547192587862429046718468),(799,41376582540004405519032963642356564016),(800,34155954726160522683949078),(802,1035946125218201734),(808,38387564200851425974476841),(809,29319845718411576177057817),(819,131957301805228),(828,1441221704109383721),(830,17614319690372887953074616392818409476),(842,544992736026787920),(844,1144046262788145329),(846,132505916678196),(847,4685909895568496771103),(853,1126031860855734429),(857,17114734797),(882,12617965620),(886,1153061707037786271),(888,62871559003799854209179781),(900,9408924968812025708745),(903,1810638),(904,227053312335894),(910,3925084980185476490402000250748499459504652292),(917,8032705751221024314995693410861085),(927,31435023117833409453539345),(930,933445177185382079002013343792),(931,2398355975300804952081),(938,12953509940),(939,1823994134176776196),(940,1842008532686258180),(942,188574767759422),(943,31435871731111196889497625),(948,4685981958109330333737),(949,4219246330294658315468693994274948),(950,7139670653093636022272574553079836),(952,99136086627477144262221829),(953,126458199482470),(954,3318031),(955,3350799),(957,3547409),(958,725166955476254736),(959,14362288228),(960,103366375276596),(963,3449113),(965,3514649),(966,3547417),(969,3383583),(970,3514655),(971,3547423),(972,2040049),(973,103372566488501108851007558),(974,1445703312832929799),(977,3350823),(978,314470925933374897526839713823),(980,136349643104280),(981,3481897),(983,3547433),(984,1148542163887775796),(985,9408879922918737567889),(986,1783483730447679532),(987,314470925933374899175100301343),(989,1842030525603495980),(990,176480139878479),(991,1540284404982276118),(993,11252991316006586122306),(994,391843406701338644),(998,38385793065683884760547336),(1001,3547447),(1003,423386195674996755),(1005,1261030437598470149),(1006,983009019209995691254937231378),(1007,572010485164728342),(1008,99135754586074471641694213),(1009,14161313844),(1015,3547457),(1016,13422485545),(1018,13422977156),(1019,3318111),(1020,34156213156237184156172336),(1023,3481929),(1024,3514697),(1026,14942340130748496445506),(1028,14610298737421724516418),(1030,1010265461698437987236542169117),(1031,139650258878516),(1032,1148550411634614491),(1035,12282265652),(1036,1148518520964980788),(1037,3449175),(1039,1396149423549374486),(1043,628941248031114869486241693846),(1050,3514721),(1051,436896446344929305),(1053,1616862092596879415),(1054,16107044917),(1055,11806488226453558583313),(1056,77380661380308926490812592),(1057,3449191),(1058,3481959),(1061,140749368041524),(1062,31433842382079911780335633),(1064,111225861386506744732450857),(1066,1585320401457242185),(1069,3481969),(1073,11946795060),(1075,1843419),(1076,9195003956),(1080,4422080338314117699579800034803847),(1083,3137905),(1084,14093884491596093415511),(1093,968384431541919879),(1098,12953559092),(1113,8523364151436311257238),(1124,100617059221556),(1131,124807187562548),(1134,72845455382635813050351751),(1140,15235055668),(1144,74961333785319406343454750),(1147,968361341596360756),(1164,4685909891719199383574),(1165,140203907194932),(1166,140202498072628),(1168,17248583732),(1169,108314512900148),(1170,1153058958325850164),(1172,905321391905226804),(1174,1153054010523361332),(1176,16108069005),(1178,16712007905),(1180,17181155380),(1182,4685909891719199383577),(1186,77380661294718541458817076),(1187,99135754491495030840434713),(1192,12617670708),(1194,9408830356931604586548),(1209,1286196),(1211,140198471245876),(1237,69824827285535),(1253,1441187617906696221),(1255,819741999438700567),(1257,17181835484),(1291,14905541226988472623148),(1301,1860056472676524126),(1309,1441187618913443871),(1314,2892057),(1318,3468379737509561810952),(1319,3579060201952221798408),(1323,3383639),(1324,2810185),(1325,77380476908349195665506464),(1326,3383607),(1332,1071984270166614182),(1333,1720444884228038718),(1340,2056412),(1341,17181802716),(1344,140202162249881),(1345,3383679),(1348,14094508165),(1349,16845971589),(1357,141303955308608),(1358,2555846082063747991168796903096350),(1359,9998612718994336612418),(1365,3137889),(1366,4685981958111478136912),(1370,17114800360),(1371,10604191774),(1372,12987016787982040137801),(1373,64987179143083960426365063),(1374,141295700869184),(1375,31133566520765789206003734),(1381,3579091739246523285552),(1383,29319919473864323361112112),(1385,589329584920166268654061821960),(1387,544997681681367081),(1388,77380144655278989489987729),(1389,14362288214),(1390,1720444882952658999),(1394,292766964819157014),(1396,140754200436937),(1400,9445818456959310438560),(1401,7464798319496271834376094674976816),(1409,33249297426092078395867158),(1414,1802455),(1420,1720477),(1422,13577312602189103489072),(1423,136905371713608),(1425,1153054009516851357),(1427,13758963869),(1436,3383655),(1437,116010759012502),(1439,17114603708),(1440,227055460081686),(1443,10330568524684251570193),(1449,227052842434582),(1454,905310946544763025),(1456,14899929238),(1462,2629929),(1464,10200981528),(1466,1544804498760589406),(1470,3449161),(1472,136354274590840),(1482,14094499972),(1483,1085495068646285488),(1486,120410952949917),(1487,1441221704109449264),(1488,194072325898302),(1489,572010484359217183),(1490,572010484359241759),(1493,2810167),(1499,1585329197751697481),(1500,17614157431096058850378158117688090630),(1506,1585329197751713809),(1507,1787965337157812228),(1514,3800421132487614603286),(1515,631424683858633245882367418390),(1517,31435650392705809278074888),(1518,99136086640987943144570948),(1523,34156139369260889183748144),(1524,141303955308644),(1535,14942159953224739758086),(1536,2398324448454548594696),(1539,31433842382079911780335624),(1542,1261038134985170951),(1543,2398346971949840908308),(1544,2398355979149095649300),(1545,11437373174605322436639),(1547,10330568534579856269337),(1555,99135754568056224505602065),(1559,1261048030589820950),(1562,8117414157133750182035),(1563,18777455051249496808386898365258080264),(1564,572010483352567839),(1566,137454121574547),(1568,3579082725450198794288),(1573,1286291),(1574,176475777458198),(1579,108202661339699891323461673),(1581,1761476),(1582,8560329695528098078856),(1588,62870636662092569238446216),(1589,1720444884228038750),(1595,963857191877664901),(1600,1638547),(1601,14430027926),(1602,9150553435095270719608),(1605,76775645027646455489609894),(1608,34156213174255431560069158),(1610,38387564205347329960124464),(1612,38387564200851427920691238),(1627,8486511133003174191143),(1628,210015244132399),(1629,8855401035659521876039),(1630,1044962122310688903),(1631,77380661366797577248817318),(1633,99139185693982980500168729),(1645,4685968442362645954608),(1646,314470925933343356385992605713),(1648,963870386419851397),(1650,314470925933311831188466696223),(1659,13208332683068834390054),(1662,71939277553794800009076881),(1667,1843410),(1670,100616052662425),(1686,131954818097257),(1689,13208440776058034642985),(1691,7379517371482253041727),(1697,1117020816129196073),(1703,99136086640987943144554504),(1708,13208440776058035019846),(1715,1044945627757215825),(1716,14647012062339038109700),(1720,1720444883154198590),(1721,123314603042287727034376258),(1722,31435871731111196889522201),(1726,3800421132487614603289),(1727,235851754471504),(1731,12214804534),(1735,2040001),(1736,31435023117832309941911560),(1737,1441214007528095785),(1739,8781690634858913194150),(1746,1396151622303997977),(1747,1396149973036507155),(1748,130305551278212),(1749,869295345343127702),(1750,4685896368825488072733),(1752,136347026006057),(1753,1585336894333083677),(1760,17114800369),(1765,1761437),(1767,16107118704),(1769,1085494517682479270),(1770,17046683769),(1771,9150589481488032718968),(1773,1261038134314082312),(1774,13209454081026391023695),(1776,9445881519997537714296),(1778,67962582286406772106685809587392741382),(1779,1148554258851373176),(1780,74961333861926786544353400),(1782,9150490359409638965264),(1783,14430052485),(1785,1396146124343336982),(1790,1396172513696210991),(1791,1585329197751574557),(1796,17614157431096058850378155918396276740),(1799,210015244607582),(1806,19949194611138482535448580),(1807,108312969494662),(1818,1720444883154100286),(1822,193528475689054),(1824,855784546460033047),(1828,9445602263833748308127),(1836,67103316034419602213765266),(1838,122060220317767),(1844,1261055728110739476),(1846,122408425186410819356295234),(1850,105785658223679725256687646),(1855,140204444623049),(1856,3210026233039891406868),(1857,7674638256168252850309),(1863,1585320401457192977),(1864,2040033),(1868,1843396),(1872,5192893617573409702023919610232966),(1875,544997683829129289),(1879,111225344855152483302383633),(1881,34156139369260889183625233),(1885,87421443252359),(1886,14093884491596093440062),(1887,115457101755155197662339103),(1888,995348850271772694),(1889,62569327548887949571621000),(1891,10738671751),(1895,4685864846374794895368),(1900,9445723867621696700548),(1918,14765596805),(1921,16712081609),(1922,140203706269886),(1923,1085494518957596873),(1924,9408884439714182586569),(1931,77380661420840224095264902),(1933,137454792704157),(1936,1585320401323089951),(1937,140203907579965),(1938,118211594543254),(1939,1761485),(1944,1148544913002610895),(1945,292768064666525718),(1946,1441187619047546897),(1949,108312164221061),(1950,16712081633),(1953,14899929286),(1955,999917328669024391),(1957,1441187618577842207),(1961,8523395679382683246727),(1963,1261048029516054545),(1965,4685936917165254303785),(1966,122113314174702019078856733),(1970,12618036865012607426579),(1971,1396149423549374502),(1973,138003609215111),(1974,3579082729298489434143),(1975,1802387),(1979,17181581517),(1982,1585320400316342301),(1985,4685968444013859700798),(1989,1720444884026400823),(1996,2089209),(1999,9408924972660920205478),(2001,886453928013460628651850924038),(2002,206716307120201),(2007,1860034479021023257),(2011,1540300898059345942),(2012,716156463458951304),(2021,139654620758117),(2023,1396163716931960851),(2026,7010555477762455486575),(2027,1080973868241920017),(2030,9408965504507206557855),(2033,140204444598494),(2034,15033376864),(2035,2576128491667288936085707345477676),(2037,16644833376),(2042,193520556818509),(2043,252559716987521837668862312452),(2050,99135754568063921825587268),(2071,4685864843627626627103),(2072,4685864843627626627097),(2073,38387195238940657437827097),(2082,1860043277261791305),(2085,15033172021),(2088,999917328065093785),(2091,4685981958111478079561),(2092,38387453493357689371549721),(2098,13577348635934729969705),(2109,1148522920622260288),(2118,11806335077677747380245),(2119,111225344855152482161532969),(2120,14905446628856175190060),(2123,17046683701),(2125,8892344074404334141599),(2144,1540300898059345987),(2149,4685968447862754230310),(2155,9150409306713055330424),(2161,1148555356684542047),(2163,9150301217023463555192),(2165,9150598493085333971064),(2167,9408956492908697215096),(2170,3023169),(2173,4169428084752130891798),(2174,13208377720715449131055),(2179,1148555357825917087),(2182,9408956494009484279928),(2184,981896882443313287),(2190,8523220018653901873302),(2193,1441214007528112145),(2194,4169401061503622692881),(2196,1117016417478754424),(2200,34156213156237184156049425),(2208,140754602811582),(2212,13208364209366677250121),(2218,1117024657037140041),(2228,1085495618804056136),(2229,72845455265533977341075592),(2239,1261055727171215367),(2244,4685981960310971154480),(2254,1080990361453142057),(2260,115457101755155196991250463),(2261,8560226109437932413063),(2263,122113314269300151913152556),(2280,274853518764904977228000968708),(2285,126457259958377),(2290,16643981365),(2299,122113314269304002955452476),(2300,14905446628856040898589),(2301,1860056471602651158),(2310,131957301542989),(2311,15237582615368918556697),(2320,423386198627786759),(2324,1860091655303389209),(2326,16712073441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2742721 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18242b688772351 0x74c33586051202 0x59c4f986e3037e 0x22f4625831f1f32) (w 0x1a406d81210006 0x19c039833d23ca 0x161407c415d852e 0x13ac13340f98af2)) (q (w 0x57207cd05701f2 0x36c09080f90856 0x1cc19e91e500d2 0x114a039c29700ce) (w 0xe3c6c9885106c2 0x1f9442b84e70732 0x160c8fd87f919b6 0x3e630982e90cd6))) (q (q (w 0x4860018f9908a1 0x425c0aec72313a5 0x3e61e6857501f2 0x69c6b9888310f1) (w 0x43c038814f01ea 0x184c2c1866b0ff2 0x2dd4860407185d2 0xba42c1918900e2)) (q (w 0x3e47cc90970c26 0x19c06d8069079a 0x412c14b807323ca 0x3d60df8d0c80e3) (w 0xd0448c8909133a 0x40bc4ce40f98006 0x13a42c4851b1212 0x582087cb190006)))) (q (q (q (w 0x3e448480ff037e 0x289c08789e90682 0xc46289d30e46 0x19c19e82e923ca) (w 0x240207cc0690aea 0x3d645e899501ea 0x13cc07a858916e1 0x1da41748067067a)) (q (w 0x146c58c410f80d2 0x43c45588f9029f 0x1da427980f509d2 0x3e419e82e900d2) (w 0x479406d829700e6 0x27ca07ac07100ce 0x269a07cc57502ba 0x4840ae88cf029e))) (q (q (w 0x15d407a80f909d2 0xa5c039807100d2 0x11343f84069a3ca 0x1cc8f280db00d2) (w 0x1db42e5406780ce 0x3a44033883c80d3 0x330c2954067a3ca 0x13bc2aa87e916fa)) (q (w 0x1ce6c788fa80e3 0x3a4407acae913c9 0x296410b40f98e6a 0x383a087c3fb2182) (w 0x6a090c64f049e 0xc509414f8a16 0x289c73f89e882bb 0x8647ea41658006))))) (q (q (q (q (w 0x5a62108abf1606 0x19e8f2879900cd 0x22f20bbc7f507fd 0x2ba445e418b8856) (w 0xcbc1d38400832b 0xdec1a783f4834f 0x120a0d6c3b106da 0x8f44d741b18b62)) (q (w 0x75617984e283a7 0x280a0ebc07902b1 0xf44d340d181a2 0xf450841db932e) (w 0x426c00d41fd93ea 0x39b442a88048403 0x27d2103cf7d1b66 0xf44fb41d383a6))) (q (q (w 0xf451b420d943a 0x1a2c1b5424593fe 0x141c070424f9e12 0x99e01f89fa81c3) (w 0x14fc07082f518d1 0x9be04e83f30382 0x1bc41ff8085015d 0xa5607084a5015f)) (q (w 0x93e12783f30035 0x2ba033c6d500cd 0x151c12840af81c2 0x47e41e54251825a) (w 0x14d41ff4297840e 0x203a18fc21f087a 0x3bc37043218266 0xe0c78d433b80ce)))) (q (q (q (w 0x2c742cb434180ce 0x3a9c34a87f70a8a 0x1b9c1a088e11eba 0x423c32c8b9f1406) (w 0x21ac3f7885b1e96 0x18b427586db10de 0xfc4ff82e901ce 0xd7c104435d833e)) (q (w 0xd861508be706ca 0xd8e1ca8a6b0455 0x81c1b5d1f923ed 0x24e43a288d905ba) (w 0x170c27587490b9e 0x21bc3f789a3074e 0x19c1eb886d106a 0x2c64367832486db))) (q (q (w 0x1c3a1bdc0670706 0x29e41a043858986 0x1f6c31d43b18aea 0x23841a583650722) (w 0x25cc56b8c0d07c6 0x1fbc4e2819f05d2 0x18a436d886f0f1a 0xf2e033803f117e)) (q (w 0x2eda142c0670509 0x20d43f28153211a 0x36943e88a5d0f16 0xa5a1e6c1090726) (w 0xa2c16c8db31efa 0x2a0c3d587ed1072 0x1e0c3c4878b0f1a 0x156c153428b8c32)))))) (q (q (q (q (q (w 0x44473485e70f16 0xa2c6d589ba852f 0x1794526847d01fe 0x268c487831112e6) (w 0x35f4003810f0242 0x113438282810842 0x160c03e8003233a 0x1ce40d6400780ce)) (q (w 0x30dc21c80fd0c12 0xc8ce844d0222 0x11f207ec4eb00fa 0x3f44ce85cf148a) (w 0x288c27580a91212 0x1c140018583000e 0x26c2003c06700fa 0x46c141405580aa))) (q (q (w 0x3d5c24481d681fb 0x9b2087c0670a0a 0x19c205412180ce 0x75e0338320835b) (w 0x1f92136c5d51421 0xddc417428b96a6 0x24c20242a79e42 0xdd414342d987fe)) (q (w 0x9a44258231077e 0xc86033808704b6 0x18ac1348233077d 0xc841ff82d90126) (w 0x3d72134c0670816 0xb663f78835040e 0x2c2170c2e1117d 0x41c5a340b180ce)))) (q (q (q (w 0x1bb48a0801a820f 0x2441ff43218e46 0xb142984085810a 0x6c056843519fa) (w 0x640428353017e 0xc92048c0670382 0x19c19440ad80ce 0xb160338326817f)) (q (w 0xc42192c0670659 0x19c189431180ce 0xc9e03383708627 0xe0a194c0671129) (w 0x19c1c0432d80ce 0xdc6033878086a7 0x1b921bac067102d 0x19c40c438180ce))) (q (q (w 0xfce03388628707 0x12121dfc067077d 0x19c46443f580ce 0x100603388d687f7) (w 0x23c2202c06711d1 0x19c47b440b80ce 0x11460338754884b 0xda2229c0671235)) (q (w 0x19c48e436980ce 0x26033800888bb 0x20da241c0671c39 0x19c266448580ce) (w 0x122e03389208913 0x249224fc0671245 0x19c07844a180ce 0x1296033892881e3))))) (q (q (q (q (w 0x159a261c0671259 0x19c49c44cd80ce 0x133e03384ce89c7 0x2512254c0670951) (w 0x19c26d44ef80ce 0x13ce03384f689b7 0x254227bc06712a9 0x19c29e450780ce)) (q (w 0x14c603389768a17 0x11f229ac0670b51 0x19c0ff447d80ce 0x14f603385ae83ff) (w 0x17fa1c3c067070d 0x19c2d2453f80ce 0x151e03387b08a8b 0x1c72164c0670591))) (q (q (w 0x19c3f1454b80ce 0x132e03384ca8a9f 0x13022aac06710d1 0x19c1bf44c180ce) (w 0xcae033832a86ff 0xbea0adc06702b5 0x19c34e42fb80ce 0x12ae03384aa8acf)) (q (w 0x25ca1bcc06706f1 0x19c0dc459780ce 0x140e03385028373 0x52200cc0670031) (w 0x19c1b7414980ce 0xed603383b486df 0xa2191c0670645 0x19c182402980ce)))) (q (q (q (w 0x128e03384a2860b 0x5ca107c067041d 0x19c1c6417380ce 0x82e033820a871b) (w 0x6d22d2c0670c65 0x19c31541b580ce 0x976033825c8b53 0x13a180c0670601)) (q (w 0x19c31f404f80ce 0x50603381408b57 0x11aa131c06704c5 0x19c2ec446b80ce) (w 0x3e033800e8b5f 0xe5a09ac0670269 0x19c077439780ce 0x3be600890480cf))) (q (q (w 0x16c65008d7d13e1 0x27c22eac5030589 0x7f450745d99d22 0x25646080950bcb) (w 0x53e06f8501029d 0x90c160827910e1 0x222c0448abb03d2 0xd5c109832a8113)) (q (w 0x2c34078817b04f6 0x3d1c269808881e3 0x13e407883ff0262 0x1912044cf271bde) (w 0x1c3c0448b950016 0x3c628b8b0d0ac6 0x7a4344850105ad 0xefc19386f70df2))))))) (q (q (q (q (q (q (w 0x2e542aa85a902ce 0x2c3438785170862 0x59c28081e882f7 0x350c2608555076a) (w 0x3c40448131172a 0x2c342b1870f02f6 0x1b4c4de40898a2e 0xc1c0f440f19366)) (q (w 0x1be40b384c70d7e 0x13042aa8f43064e 0xc7c340843d00ce 0x2c643878089043e) (w 0x15242b28517161a 0x5ee783801a8113 0x361a044c08905c1 0x90e55b821f831a))) (q (q (w 0xe542c58ba11c79 0xb0612189a51222 0x240a06ac0d5131d 0x3541608997031a) (w 0x2e52044cfeb0112 0x3c9c0968f3b04a2 0x6cc06ac51718b6 0x4b46eb8b60831b)) (q (w 0x6360c688cd1e4e 0x48c05a820f006d 0x58c18081bf038e 0x27c24d805d06a2) (w 0x2d60c682e0806f 0x1b4c4f385051139 0x94670f80ac831b 0x18148ed8a691ea6)))) (q (q (q (w 0x8642bc8669031a 0xda47b38043073e 0xf7c65c8101051a 0x1fbc3e98a83173e) (w 0xe5428b886f10ca 0x17a0c6c4070b2a 0x2e41f58443197a 0x7c012801b07fe)) (q (w 0x43410c8ff71166 0x15846d3833501fe 0xe543e9878d0ef6 0x9616d86db0c0a) (w 0x17ec7a986cd04a1 0x3e2c20d85790cd2 0x20e444184591d1e 0x13b420385171006))) (q (q (w 0x1fbc0128b9e80bf 0x1854276807900be 0x279c44e860523b6 0x7040c686d30db6) (w 0xcb45ce843f0772 0x12140bf84250aea 0xf82012c5950a2e 0x2194541810100da)) (q (w 0x183c19b406d8db6 0x1e61ca82ad066a 0x7b44418e350629 0xa341af80790fa6) (w 0x28541ca8b9f07be 0x1148e840798da6 0xcd419b8f8b01ee 0x297454181a71b4e))))) (q (q (q (q (w 0x279c03c87e50fda 0xe842f486d3142a 0x1654012806d23b6 0xe9c6c38485072a) (w 0x106400f8482804b 0x4343c6848d02b2 0x2f6c6c888030336 0x13b4613857d0b0e)) (q (w 0x101c0e088a505de 0x2e7421f83b90186 0x28b428b817f0aea 0x46b4404593e2) (w 0x129c3da834702ae 0x1e346d38cb923f2 0xd7c5cf828d0fa6 0x47e2000c39507be))) (q (q (w 0x20e4036c2071972 0xe541ef8b9f0002 0x172c1fb8df280f3 0x3df407b908d23f2) (w 0x2e641a81a7040e 0x1e444188810fa6 0x28d4516804511da 0xd6c5cf859513e2)) (q (w 0xac2022c39507be 0x7c00d83ff07d6 0x3fc0868ff71166 0x1f4c2b08da71ece) (w 0x229416d836900be 0x10fc1dc80c30382 0x5fc2128575173a 0xd6c1468a2d0a2e)))) (q (q (q (w 0x286c3058a250c0a 0x7e1ca859513e2 0x1f4c00080b91101 0x61ca83df173e) (w 0x441c888300d9 0xf7c022801f11da 0x27c451a8a2d173e 0x1caa000c3950b2a)) (q (w 0x69c7be80f708b6 0x7c422c401f906a 0x229407f84ed1d1e 0x30c20381c102ae) (w 0xcb45ce843f0772 0x369c00f88ed0aea 0x29745be8787106a 0x43f287e90fda))) (q (q (w 0x28d41ca859513e2 0x145c01289a5145a 0x22405a8485074e 0x3cc00f40018296) (w 0x15d41dc4025834e 0x600080f0808b 0x3faa022c32d0089 0x75c0d940018002)) (q (w 0x30e455b405f8e0a 0x1b618882c506b6 0x1b6036813f0591 0xb2203cc20f017d) (w 0x23342428079190a 0x4188806d03ae 0xefc162406d8e0a 0x9741de8345045e)))))) (q (q (q (q (q (w 0x1b40a540898622 0xffc09c82c880db 0x2e6188814100f2 0x22da036c06d1fd5) (w 0x26bc0eb80b9090a 0x1c14000806d1362 0x265457289008003 0x127c1ff835b1bde)) (q (w 0x176c07f8131024e 0xc62036c0d518b6 0x49c24f83ff0322 0x145c1ac8f250262) (w 0x1b4061cc5b161a 0xffc6f78d2d00ea 0x30c2ed8131024e 0x1a6c586855701aa))) (q (q (w 0x145c4138b6080db 0x3d2a03ac705161a 0x24044ca8d37189a 0x4c409383ff1bde) (w 0xba406a807501fe 0x1d600081b300da 0x20d45ee81bd1571 0x1d42fe886d1002)) (q (w 0x1b42ab84071b62 0x40d98b0d18b6 0xe54207822a80db 0x23e4485861b0b82) (w 0x165423b4075920e 0x1d610f848500ea 0x2a0c080836306d9 0x1d47d2862710ca)))) (q (q (q (w 0x1a6c382806d090a 0x1a3c6cb406d8002 0xefc38786430466 0x127c6f78269080a) (w 0x4c409384411c3e 0x1d2406180d50bb6 0x2c3462d87050d36 0x4b46f44075919a)) (q (w 0x3c9c03a81c91222 0x1d64d28517119a 0x207c0d284bf08d1 0x20ec44187d30f2e) (w 0x29c3358ebd0f4a 0xe5450d8a2d144a 0x142462e83d48187 0x12144f88ded0186))) (q (q (w 0x2e7c172883f114a 0x154c3f28a3b06b6 0x24444d281090b16 0x30c2758ba28187) (w 0x30e4d283951222 0x94c09b8a45040d 0x1e1c6d3801e81ab 0x1f943f487ed14ba)) (q (w 0x20c40868576803f 0x94c16e820701aa 0x7e1ca801f173e 0x27c400f84e311d9) (w 0x28b403a80c30b2a 0x1a6c3a4806d134a 0x52c00083a70e0a 0x17a000c0f11fd6))))) (q (q (q (q (w 0x7e7f280b9090a 0x7c50784851199 0x405c870503ae 0x18c15d40018296) (w 0x229200fc0d901ae 0x55a02fc0611f72 0x1e0c2e783e301a6 0xe542a98ba10fca)) (q (w 0x173c555804280c7 0x1c0439e86668087 0x320a036c3290942 0x37bc19485070bda) (w 0x134417982d280eb 0x1bac7b585bd050e 0x992061c06d0dd2 0x3962069c2ff0416))) (q (q (w 0xca4283851703f2 0xb4c14340d58b2a 0xc14192831304c2 0x35426384d108e6) (w 0x17b42ca80c30e1e 0x1d402c80d300a6 0x141c04b8def07fe 0x1cf41f740c38652)) (q (w 0xd3a06ac3290616 0x35e14280d50416 0x141c06cc5a907fd 0x22c11882ea81e3) (w 0xc4413182c48203 0x43636981348213 0x1e34012412787ae 0x4e608482428263)))) (q (q (q (w 0xedc1a7820b01f5 0x16841f6864301f7 0x43c3be88870612 0x237c1d383d70072) (w 0xe8436d886f0f1a 0x141c2cb80d701b2 0x15a087c1090652 0x173a02bcd591bba)) (q (w 0x3d4c2d0857904fe 0x34b401c805713d2 0x37fc06c89e713de 0x216c02d802513de) (w 0x1e3459c8a83106a 0x21bc432886d10d6 0x35c2838d2d0db6 0x145c2ca810f0652))) (q (q (w 0x49c09c8109074e 0x40848d870002 0xd410940259fca 0xf5c242810c80af) (w 0x967f280250002 0x16e045823905d5 0xc2c06a849b01f5 0x960128ada81b3)) (q (w 0x82c1898101050d 0x48428185d501e2 0x28942ee882e81f7 0x742a885090b9a) (w 0x1c041f483e70aae 0x28d41c48329063a 0x946e58a008203 0x142c2ab81a2821f)))))))) (q (q (q (q (q (q (q (w 0x7436082c70cd2 0x126c04e8511057e 0x1cf418587050492 0x49e06a838901ae) (w 0x15c42b1850110e1 0xaa40a741398e1e 0x128438182cd0dd2 0x2c04181390a82)) (q (w 0xca408480f1057e 0x35c06a873d0616 0x1c1406b837f03ca 0x128c080408383f2) (w 0xafc02c80530cce 0x10dc04580c300ea 0x283c2c580830e0a 0x2444084832901e2))) (q (q (w 0x27c4275869e80b3 0x4244d283a500b2 0x24442c58083146a 0xcc45124059941e) (w 0x16544f884eb155a 0x150a03ac0f1070a 0xd240ea81b100a2 0x1467a9813d019e)) (q (w 0x1a94430813110bd 0x2894335811900a2 0x15e42be85871ea6 0x27c48aa84eb00ea) (w 0x276c28b80f10b2a 0x23341948a1b145a 0x6742058a3503f2 0x2804507808300b2)))) (q (q (q (w 0x9408788ed0002 0x9450788cd090a 0x14fa000c00103f2 0x10ac37085170dee) (w 0x9600080db161a 0xcec78184851195 0x22f2028c001004a 0x402884850676)) (q (w 0x11ac2f94051804a 0x1d6001812480b3 0x1442268001004a 0xc44009805880a3) (w 0x43cc8a0c8027 0x1944462405180a2 0x22d202cc8b71186 0x71c0bc40838026))) (q (q (w 0x1edc59c88fb10ae 0x8842d189b31a66 0x58a061c69b0cd6 0x15e4096905108ce) (w 0x16640e480331212 0x181428a84950186 0x1a6c00180590dc6 0x20c19d80008203)) (q (w 0x401280510202 0x46c78025090a 0x5f42d589048107 0x9417486511332) (w 0x20c5038a0500a2 0x26c2028c0010006 0x20c02881019b1e 0x3a401240518002))))) (q (q (q (q (w 0x6000805113ea 0xffa012c03f1435 0x14947b78011086a 0x14602e8efd0b4e) (w 0x89c23c87971bc9 0x13b44108b030572 0x108430585690406 0x136402889f1069a)) (q (w 0x155c2ac855b174a 0xcbc1d385830a5a 0x26f41ca88ed145a 0x1f7c00089110236) (w 0x165c01289110236 0x3c202ec001007e 0x3aec8b58083877e 0x13644528257038e))) (q (q (w 0x411441785cf1d1e 0xfc02e803713e2 0xfc46680010b06 0xde00084170002) (w 0xdc819819f1379 0xb1201bc0010a5a 0xc041df82870626 0x111a02ec4ff0b3e)) (q (w 0xb8c300862f0962 0x2b3c15582330d06 0xd6c1df80431f06 0x229407889f109da) (w 0x17412b8087013e 0x26f4512839509fe 0xdc2c1852d007e 0x401f88cd0002)))) (q (q (q (w 0x67a01bc001082e 0x1f0a021c52d127a 0xbc47fa80ab096e 0xacc5d0875d0b9e) (w 0xe542168063051a 0x28b44de903120b2 0x44419783a70b06 0xde00080370086)) (q (w 0xe042e383fb077d 0x23344d285af0087 0x18e01b8001007e 0x1c0404586b70039) (w 0x126c1df853501e2 0x22c37a80f08157 0xb3c00e86bd0d82 0x3a624d80ab05ee))) (q (q (w 0xb44230830d0095 0x148c210860b07fe 0x2cec07489f11902 0x1e42cb8a1b068a) (w 0x12e12e84cf0622 0x20e11782350105 0x1f7c26c85570095 0x24440f3810b174a)) (q (w 0x26f40a685830112 0x12e00080830b2e 0x2ae14386eb0155 0xbdc00e8f6f012d) (w 0x3e8a055c49b0156 0x5143d088450072 0x10843058207103a 0x2ac4f8834d1902)))))) (q (q (q (q (q (w 0x435c41785cb0aae 0x160c02580ff09ea 0x286c51689db029a 0xc4403c825d137a) (w 0x14b4041859711da 0x38a025c9a50002 0x2294029804d061a 0x27c46408e8f028a)) (q (w 0x173c2ab84d90156 0x20bc07f87df03ce 0xcfc2dd8343077a 0x165c041804b144a) (w 0x28d44d2825d0622 0xdc2c1852d007e 0xde0008063029a 0x3fc02981af02d1))) (q (q (w 0x181413083bf02c6 0xb140ef808713de 0x153c1ff842b0dc6 0x14947b781b90d9e) (w 0x12e0018a231432 0x41140b1809f13dd 0x172c3ef882f01fe 0x288c465804b0aae)) (q (w 0xc2c187050806 0x12e1978001006e 0x1e6451190331375 0xdc00180010096) (w 0x16bc21585a48097 0x18e20188cb1346 0x1063bb80410349 0xae441084790f2e)))) (q (q (q (w 0x14dc00b8fd709c2 0x80c4878abf1606 0xe241de80ff030e 0x32ec19f83430c16) (w 0x20c12e88eb13de 0x268c1c383110856 0x275c5148a191446 0x18c00185830806)) (q (w 0x401b852d0096 0x2b413c8212806f 0x12e8d583b50482 0x5ea031c6630425) (w 0x14ac36585190826 0x11b402540e98a4a 0x10cc78384f90d9a 0x12e074870f1ba6))) (q (q (w 0x11347ad8a2522d2 0x198c02b40e9865e 0x15d41d8837b0a56 0x2b41cb806280af) (w 0x11436386cf0682 0x1160df832d0aea 0x2b7444182d91101 0x3a44f8804511da)) (q (w 0x28b42c189ab1222 0x116000803f146a 0x3bf4031c0ff1d81 0x18c0b140e9822a) (w 0x84c01a802d0a56 0x2694188837507e6 0xfc4de88cd008a 0x401b858307f2))))) (q (q (q (q (w 0x1a43ee8808808b 0x15cc56540639fea 0x1a62c182df06ca 0x4261cc838f0f69) (w 0x1e1c41a8d7100c5 0x1fa43f687bd1506 0x36b43da86790fca 0x42403485830fae)) (q (w 0x276c2c182bd00d2 0x15c4764063945a 0x15e000803f00c6 0x105a084c03f1379) (w 0x4022810900ae 0x2c7c50c4045806e 0x43e1f9821280af 0x3bf429286cf0a9e))) (q (q (w 0x151208cc6f7022b 0x288c7ad89a30a36 0x160c08a80e91e06 0x652074c0030bc2) (w 0x113407488cb0e6a 0x11401b800100ea 0x84c37b81b880eb 0xc441ba83f3058a)) (q (w 0x40cc4d180e98dc2 0x4960018f031446 0x4943cc800713dd 0xdc000852d00ea) (w 0x1e644dd4007808a 0x792003c045000e 0x160c06c837f024e 0x16c12481f90002)))) (q (q (q (w 0xdfc06b80f103ca 0x7e407d83290e7a 0x11639e84e2806f 0x5c3e280f70a3d) (w 0x35d441781110fae 0x2894306822123f6 0x1145168a1b11da 0x1ea40888583007e)) (q (w 0x12f4452404583f2 0x2d1c194803f1222 0x1143188b410f06 0x1ea42c181111356) (w 0xc6c4d2404583f2 0x11403ac45100b7 0x1c29685e3006e 0x3b6414840378002))) (q (q (w 0x244408587df0aae 0x28d4005873d01ae 0x1ea4194803f01e2 0x48a456c404583f2) (w 0x10e461788a50f06 0xfc39e89f11222 0x26ac08885830652 0x1f7a06bc1f90f52)) (q (w 0x39242ab89110216 0xfc39e856705f6 0x105c06b805b0652 0x14b43d48037008a) (w 0xde000800703f2 0x175410786cf1729 0x363c01b40458242 0x5b454f4007800e))))))) (q (q (q (q (q (q (w 0x24440d281a10176 0x11542b688a507e2 0x1e5c421885b0992 0x894441887d10fe) (w 0x19ac64c8ebd044e 0xcbc1d385830c0e 0x6a01bca2d072a 0x38462e83030826)) (q (w 0x9a410790e703d2 0x3fc01b8a250a12 0x27c404f816702c6 0x1ea40128109065e) (w 0x1c34d8749045a 0xfc2cb88ed0e0a 0x13ac0db40258002 0x4240038583004a))) (q (q (w 0xbc82c40258002 0x1c00085832062 0xcc012402f872a 0x42c18109005e) (w 0x10c3d44025800e 0x9402d831100f2 0x286a01bc0010a5a 0x206c28740438efe)) (q (w 0x326475e822910fa 0x142c155836a8177 0x36cc2e588050aae 0x78427387e5105e) (w 0x9742c18aad1456 0x27c46f680e281af 0x142c16184eb059a 0x79c452855709b2)))) (q (q (q (w 0xef45e285cb0b9e 0x28942dd833f105e 0x276c51688ed01ae 0xfc271808304ba) (w 0x1d242c18037029a 0xc4438280070d36 0x9402d81090086 0x27c201bc0010a5a)) (q (w 0x17a482b851d0896 0x12ba06bc69b0a5a 0xb406b8a2503fe 0xfc1f9835b0426) (w 0x1c143d4838106ea 0xb617483110b06 0xfc271806311d9 0x1d240848037005a))) (q (q (w 0x16c38280070d36 0x96000852d004a 0x284c4f380a10855 0x4aa016c0031366) (w 0xd4403940378006 0x15411080c30f6e 0xb2019c033136a 0xc2c18a1320ae)) (q (w 0x240407f8040805b 0x6d41f88163101a 0x1b8c4f588df112e 0x10634d83870856) (w 0x13747c1809d1acd 0x106c02088bd110a 0x20bc3cb88431ab2 0x44c4112888310fa))))) (q (q (q (q (w 0x18dc75e81e10752 0x160c82b86070cd6 0x1c19783a70002 0x11c0b14041872a) (w 0x1b8c27581b50b9e 0x160c02088c5006e 0xde00380030002 0xdc020c42b00a9)) (q (w 0x1c34d8001005a 0x11ca01bc0250006 0x173c7b784d9012e 0x2c0c41785570836) (w 0x19ac8fd84dd075a 0x26cc4da80550c0e 0x160c01b8111005e 0xc003869b0002))) (q (q (w 0x187c0194037804a 0x42c18059005a 0x9400180070d36 0x16744da402d806e) (w 0x401b802d005e 0xb60128003000e 0x284c215905713cd 0x16bc2d2402f8006)) (q (w 0x62c21589950067 0x2314019899c806f 0xc01b844d20ae 0xe0408c86e08067) (w 0x188a01bc99b079e 0x220c1b2821d0f2e 0xe6c75f8ce51932 0xfc40b188f901fe)))) (q (q (q (w 0x139c278889104ae 0x155c38781810962 0xba482b8995022a 0x263c4cf899d11b2) (w 0xe1c001858301d2 0x22d2023c61f0d36 0xdc1fc804701d2 0x692019c69b0066)) (q (w 0x220c05d8797056e 0x326475e80290f46 0xe241de80ff101a 0x28ac19f8343105e) (w 0x237c188808304ba 0xe1c215899513d6 0x8ec1fe90570d36 0x2017c583005e))) (q (q (w 0xa201bc0030082 0xcfc27583bd174a 0xc44041825d13d2 0xbc001899d0856) (w 0xb4019869b006e 0xbe0008007004a 0x60a01bc0e91335 0x1062c180690412)) (q (w 0xe3c02080e911b1 0xba48c48cdb0732 0x10634d83870b06 0xff402080e9131d) (w 0x19ac13e80370476 0x267201bc5830c26 0xcc001803701d2 0x1c000802d005e)))))) (q (q (q (q (q (w 0x206c7db4025804a 0x4442c18c6b10fa 0x1bac2ab806c805b 0x1a640ea83ad08f6) (w 0x175c00e80d30cd2 0x8e438285090116 0x740ec89f0803b 0x160c088802d144a)) (q (w 0xfc19480f10d36 0x429687a900ea 0x363c01281f9000e 0x84059401d804a) (w 0x483c3c1882f181a 0xe9c08885830fae 0x2f414a402d865e 0x23b42ba80b1186a))) (q (q (w 0x7345168329005a 0xfc45289ab1222 0xb62c18111019a 0xfc016827113e1) (w 0x7400385830222 0x401281f90f52 0x94000852d00ea 0x39a2003c0251b1e)) (q (w 0x10a43c182250756 0x182c388875f1e66 0x3d400ec1110842 0x272419e8a05072a) (w 0xc503852d1412 0x283c39a84e311c6 0x960038001007e 0x85c2c782230cf9)))) (q (q (q (w 0x3d9429c8cf70afe 0x1e2452b8b390ffe 0x3b3c482847d0f06 0x3e4312807d0842) (w 0x2814012899903ea 0x28244e4852d067a 0xfc5078003140e 0x283408080070002)) (q (w 0x1c000803f141e 0x304404b85ee804b 0xd6c1d584dd0a0e 0x10b44f28219044a) (w 0xe5400e90cb0852 0x272419e86510222 0x181c335852d1412 0x238c0018a07140a))) (q (q (w 0x283c012869b070e 0x960038001007e 0x944cc80e903e9 0x1c000803f141e) (w 0x401f8a0f0a4e 0x1e25c8001800e 0x3a44021402593ee 0x9600080250a5a)) (q (w 0x5840b380930245 0xbe3698024805b 0x1cec2b784cd0401 0x1cec00381028067) (w 0x108a01bc02f0002 0xde01b8001005e 0x142016c1cb0059 0x29ec0dc8da90a1a))))) (q (q (q (q (w 0x10639d856b1d32 0x11e01788cd0002 0x1cec1968b230065 0x12ec11880aa8067) (w 0x15639d84c30a6a 0x7da02cd0d70111 0x48843f28783068e 0x42c1cd8b410fae)) (q (w 0x1e402c89110b26 0x27c404689a50622 0x138c15588ed00aa 0x8f42b589bd0a6a) (w 0x28b429680010e76 0xdc023802f13b6 0xce0e28032808f 0xd440b0815b02ed))) (q (q (w 0x18e0e581671d8e 0xe6c79a82b51349 0x188448888a502e6 0x439d856b0386) (w 0xdc02381f9137a 0x2372034c02f119a 0x6e487581e3016e 0xf0425d846315e2)) (q (w 0x130c27189f10a1a 0x1cec2b5808d0a6a 0x534296800107ae 0xdc034802f134a) (w 0x1b6000802f0ba6 0x2fa039c37d1379 0x8f40394075821e 0x1a401780370002)))) (q (q (q (w 0xf04875846280e7 0x20e017800100e6 0xc4403d8e410e8d 0xa4c6a1407b8786) (w 0x45ac7418b970146 0x73c17e80c50056 0xf0c01983110a26 0x2ffc102841c8057)) (q (w 0xe3c3da8a17178e 0x16dc5b689ca8113 0x1f5c9108088812f 0x2260128625006e) (w 0x2944a38113003d 0x16447f384e50812 0x25c50b87750112 0x2294173807b071e))) (q (q (w 0xcc15588ed0056 0xdc39d856b0a6a 0x6740a689db145a 0x40398149137a) (w 0x1f4012862500da 0x1a4017808313e2 0x7e0008f3d008e 0x2332012c56b00a9)) (q (w 0x422015c9bd03f2 0xbc51a4033847a 0x3a44000401f803e 0x278a00fc01f006f) (w 0x15ac2cd4047811a 0x55409b40558396 0x27dc06d827480d3 0x3a442e94007800e))))))))) (q (q (q (q (q (q (q (q (w 0x1ce369804280db 0x3374512407b8a5a 0xd6c0ee8509114a 0x164c16281df0286) (w 0x1b3c2a785b90976 0x27c42178f6f1222 0x234433802d0a4a 0x3a444d288cd072a)) (q (w 0xbc003852d003e 0x3b2016c0010ad6 0x19ac41d90fd0756 0x23b40888a2d074e) (w 0xe400f869b0996 0x269404689f10976 0x401780070a5a 0xbc4d28111085a))) (q (q (w 0x15742eb4083800e 0x1c1428482390876 0x226045801f0d36 0x22451280a70105) (w 0x269404689f10976 0x7c000802d1d22 0xb601780070a5a 0x176402a902f1221)) (q (w 0x14b44d288cd011a 0xba4000802f000e 0x4748801f005a 0x3a4481889a480ab) (w 0xba4000802f000e 0xb602a801f005a 0xb4017806d0001 0x1a02ac173005b)))) (q (q (q (w 0x1e402c891103de 0x1ea42e9802d0622 0xbc000856b00aa 0xc4403a4059800e) (w 0x12ec0058059005a 0x19748d7406d8002 0x91c0af88050fde 0x1314210858d1092)) (q (w 0x276c516866b0502 0x36c44f88c951436 0x1b42e9805905d2 0x1c000802f003e) (w 0x1c08587cc8107 0x1b2c2e487008113 0x44741df8c8b0d8a 0x1c14005813b047e))) (q (q (w 0x15ac188801f0d36 0x2292005c02d0002 0x441ad807f00e2 0x7cc6838215015a) (w 0x2c6d8831102ee 0x289401680890052 0x9ac4f8807d0106 0x7c174806d0d36)) (q (w 0x15ac02a87a900b2 0xbc00380010ba6 0x1e19686aa8003 0x832000c0370001) (w 0x2e0008a1b007e 0x7e45f803d119d 0x30451a818f1471 0x2c369802d8002))))) (q (q (q (q (w 0x21045c08050805f 0x59c0f4830d0a22 0x161424e849b013e 0x165c392809511da) (w 0x28e448880410236 0x1ea401f841700b6 0x2c1eb802f0a5a 0x1b4c005402f8002)) (q (w 0x1b4403384ee806f 0x145c79386e7023e 0xdc0608a39119a 0x42f485e107ae) (w 0x1c3c17a8ec28083 0x82c2928287016e 0x14c3678313089e 0x165c07882c5064a))) (q (q (w 0x104c0084051813e 0x2e04008c5250a56 0x13ec064876a80a7 0xd4c17a805308f6) (w 0x7a46708051077e 0x27c404f81670bb6 0x14b41eb809501fa 0x165c020803f1222)) (q (w 0x16c51c83b30002 0x10429687a9007e 0xbe000802f0d36 0x2a2200fc001003d) (w 0x43ba020c20f0a9e 0x451c84f30d66 0x58c02090e680a3 0x441c2224041813e)))) (q (q (q (w 0x82c14380cb0462 0xc9409480870626 0x439a02ac0f1058a 0x264224825b0062) (w 0xbb445281c704ae 0x14a2018c03f05aa 0x19a420385570f36 0x20d48a484110ba2)) (q (w 0x1fb452b8b3916fa 0x108427587e50fd2 0xf2401883e500b3 0x190c02a835b077e) (w 0x14420b804113e2 0x18c51c86e7012a 0x2d429687a9007e 0x400585e9005e))) (q (q (w 0x6c2d684da805f 0x1c9422985f10e1e 0x3472e40318d66 0x101c6d4857908ae) (w 0x20d421f83410b9e 0x1f3c3e888ed0ffe 0x5344888da5079a 0x27c427586e7134a)) (q (w 0x28e40c78a351bce 0x39d42e7400d8002 0x4dc3c68839176e 0x1fdc27590fd083e) (w 0x1a2028c00104a6 0x21243e9878d1bfa 0xe8c1298bff00a2 0x37fc2ac8a9c80a3)))))) (q (q (q (q (q (w 0x20d420f8bb70b9e 0x1443f287ed1672 0x340ce859711da 0x17944f8860709d6) (w 0x63c25c8de7146a 0x28b4017800b074e 0xdc51c8a01134a 0x1f94846400d8002)) (q (w 0xe4c32983db1d02 0x1440128a0e80a3 0xc4271891111da 0x960008a390e4a) (w 0x1e0c07580210011 0x161402883db1d02 0xa2490640518222 0x1efc87e83691c12))) (q (q (w 0x2ce440f81530042 0x215c3e9878d14ae 0x3acc75782a110c2 0x229432c82ed09e2) (w 0x28b4476826f0682 0x44487d8a390dce 0x181c21480511222 0x340058025082e)) (q (w 0xdc1d3802f134a 0x139c14b40558002 0x18e129835517fe 0x846ff80f30a95) (w 0x1fb43c3883502a6 0x15400b80630fd2 0x28b41d390fb0852 0x9420b86070222)))) (q (q (q (w 0x340178037134a 0xecc50740218016 0x28e401780250042 0x401b800d134a) (w 0x960e085308043 0x74031838900b1 0x1cfc452802511da 0x105c00a84eb0af6)) (q (w 0x14414f89110062 0x182c2108429141e 0x44401089f1011a 0x28e44d2800d0a5a) (w 0xe9c0178037145a 0x304a005c0010016 0x1614113850f1756 0x1b9c61e400d80a2))) (q (q (w 0x2e4039401587fe 0x86005801d87ae 0xebc105829906e1 0x8d41a1833f009a) (w 0x561888079002a 0x178400580211472 0x3752005c0010bd2 0x1b4c10640218002)) (q (w 0x18d41b740258002 0x9601f8024805f 0x145c5868f311701 0x28940008a011472) (w 0x17202ac0250016 0x28ea02cc8cd013e 0x3db43f285571e46 0x18e0008a3907b6))))) (q (q (q (q (w 0x96412f8ea11f3d 0x1c9402e8269010e 0x28e402c867f09fe 0x154296800b144a) (w 0x1660008025119a 0x165c0f48c5d00a5 0x104284809f02ce 0x170c0058a2507ae)) (q (w 0x4012020c025119a 0x1534206883116fa 0x47412983550eae 0x1762ac855b022e) (w 0x11e429787e10eb1 0x2df441a854d0b9e 0x156402e87e90fda 0x45c08e84eb0ab6))) (q (q (w 0x353c037805e80bb 0x2df41298757081a 0x174441c88310fde 0x3fc08e811700ba) (w 0x286c0b7891109d6 0xe419c405f945a 0x15e47ee83bf01e2 0x1e8452e88350b9e)) (q (w 0xd5440287e50fda 0xefc75d80f08073 0x43bc7598fdd114a 0x286c246855b0cb6) (w 0x23340058a251472 0x5c01c40678002 0x2c512805f053e 0x5bc488806709d6)))) (q (q (q (w 0x1b9c1d38a2d134a 0x165c4768a39119a 0x15402089f122aa 0x40128059146a) (w 0x14401d8ad28073 0x2442020c3930b0a 0x19fc02080598062 0x2c51283a709fe)) (q (w 0xe401289a51472 0x376a020c00100aa 0x1441ed87830076 0x1994127403b8b0a) (w 0x5d40d48521050e 0x15d449881990356 0x1b9c19680070682 0xec48880411472))) (q (q (w 0xe9c4d280550072 0x2c0128a250a12 0x3ebc1ee40078002 0x1e3413940518222) (w 0x44441c87ef0fa6 0x19e3ce8bb880bf 0x124c1aa8365181e 0x173c40684df0f76)) (q (w 0x1441c8838b00be 0x1462ad8111002e 0x16041aa8067052d 0x5c2ad80510b8a) (w 0xe447d740518222 0x19e2e5882f00be 0x174462082dd00bd 0x139c626835480d3))))))) (q (q (q (q (q (q (w 0x1604088801700d2 0x3dc126406d80ce 0x1f943ce8c0f14ae 0x20141aa849323f2) (w 0xe2c02f8dff0ba2 0x19c2c0806d0722 0x1c476801700a2 0x4440058a2d13e2)) (q (w 0x15401c8041146a 0x1e01283a7134a 0xbc203816b1b21 0x42268a390a56) (w 0x4440058a250aea 0xe9c4d2803b1222 0x10451a84eb22aa 0xe402a8007004a))) (q (q (w 0x1a41c8805e805f 0xbc4768051176e 0x10451a800709d6 0x944d28a2d074e) (w 0x3a003c0550072 0x28e40058a251022 0x40128007141e 0xbe1d98a38801f)) (q (w 0x940078007141e 0x3e00e80078002 0x171c04982990b51 0xffc0268298803b) (w 0xe618881ad015a 0x82c00e80b918ee 0xd0c19f83af078e 0x3c51c8a25046e)))) (q (q (q (w 0xf5c00580070622 0x1bdc29240078002 0x142a783250dc2 0x1c7cc8001000e) (w 0x2e0028374800f 0x3e0008dd51471 0x7601e803f01a1 0x1060008007001e)) (q (w 0xfbc0458301055d 0xc2c24d832901e2 0x1044de89f10e66 0x13600780070c06) (w 0xde202ac00706cd 0x154026800f0d36 0x26f41bc800e80ab 0x13434d8055000e))) (q (q (w 0x28d424480d4809b 0x3c0038041137a 0xca423f8de08083 0x428b89bd157a) (w 0x11c202ac007001e 0x51c0f28643011e 0x82c1dd8401009e 0x296c8a0827b05fe)) (q (w 0xc8c6f080f1063a 0x3c55e83290dce 0x53464089bd008a 0x15400080070056) (w 0x1134020869b004a 0x3f94020c5c3009a 0x11401981d2808b 0x3c01e8041000e))))) (q (q (q (q (w 0x1042e98a0e8067 0xe2019c033000e 0xcfc1a1907b0416 0xc4403c8007046e) (w 0xe42f080148073 0x1b8200ac00f0066 0x1c00a80339536 0x3c0c7e540078002)) (q (w 0x450e89f3146e 0x286c01e8042802b 0xf4016403980ae 0x61479040418a5a) (w 0x20d43f281a11476 0x16143e88a5d0f2a 0x24441c98c130236 0x105c08488ed0062))) (q (q (w 0x12a41108275007e 0x40038041012a 0x12e318804a808b 0x27fc45f89f913c6) (w 0x12c512404d800e 0xfc20b87a908be 0x165c0208045009a 0x16c00380150072)) (q (w 0xe600a8f990082 0x2332020c0650ead 0xe4c1874045803e 0x122c78b404b800e) (w 0x12d40b884750bee 0xcfc5448a8b0a32 0x56c1d789ff13c6 0xfcc01a812f0266)))) (q (q (q (w 0x7e41ba82c900ea 0xfc02280070622 0x28d201ac039002a 0xfcc1d780350bbe) (w 0x14f400a80390622 0xb8201ac0150072 0xe600a803f007a 0xe41e984991469)) (q (w 0x213201ac015006a 0x121201cc00705ce 0x1c01a8045807e 0x1214003404d9fca) (w 0xe9c01d8058809f 0xd400a804f1cfe 0x244411082a680ab 0x14ec0188557144a))) (q (q (w 0x39fc00389bd08ba 0xd40278055002a 0x15600a8e7f134a 0x64057809107fd) (w 0xa9448781c10b6a 0x2c9c070801b0076 0xa2c7ae401989fa 0xc8200dc0070442)) (q (w 0x2014147848d0712 0x5c487801b17fe 0x228c00c88eb0076 0x10a421380390836) (w 0x288c30682211aea 0x180c4d180030222 0x15451a8a291432 0xe9c00a8035009e)))))) (q (q (q (q (q (w 0x283200cc007009a 0x13400c8a0f1cfe 0x39fc2564019802a 0x6c29e8a348037) (w 0x6600a8019009a 0x2704018800d1201 0x2044ca8007090a 0x27c40b289e5006a)) (q (w 0x644f78015009a 0x1344f8853d0002 0x52a006c0150032 0x39fc00cc03f0596) (w 0x44a434287188037 0x10bc373910d0e12 0x5400d8e7f0e62 0x3400a83b3001a))) (q (q (w 0x176401e80e68037 0x3600d800d002a 0x401087991471 0xfc01e8ada802b) (w 0x18c016401b802a 0x370404a89a51222 0x5400d80310002 0xe0439283f48037)) (q (w 0x30ba00dc0150036 0x17f4437878d0326 0xb601e8031000e 0xe9c4d2803b1221) (w 0x242201ac007090a 0x1c242803b1afa 0xe4232899c8073 0x12144e780350006)))) (q (q (q (w 0x1c1d3800d00fa 0x3bc0018cb6806b 0x1f401a8999141e 0x540168007001a) (w 0x54018801b001a 0x7f460b8904805b 0x1c2fe886f0f1a 0x6c00680450002)) (q (w 0x6e00a8031000e 0x6c01ac53d0959 0xaa00dc015005a 0x6c00a810d1b82) (w 0x76000801c805b 0x3ebc10c8389197d 0x55c20d878306ee 0x28943998a4f0cfe))) (q (q (w 0x26942d889bd1222 0x1e64003852d0326 0xc4003807d089a 0x283a018c01d009e) (w 0xb400e803104da 0x400d8015001a 0x4e0098006805b 0x6c016801d0069)) (q (w 0x35f42424015802a 0xf3c51a401b800e 0x7400a8dce803b 0x1c00a800d089a) (w 0x287479e8fca802b 0x5424c80150002 0x2e000800a803b 0xf62015c6d30055))))) (q (q (q (q (w 0xb600380030e5a 0xb451a803f0489 0x3400e844d146e 0x1b82006c001002a) (w 0x1408a83250dee 0x8451c80070002 0x48a002c00113e6 0xf3c4f840158896)) (q (w 0x1a6c1e8801d800e 0x95401180408063 0x1ebc1298fcf0422 0x88417487ef0fa6) (w 0x545ae4023800e 0x441c1df40158136 0x8c41c886115e6 0x23b400a88a509e2))) (q (q (w 0x147402589110b12 0x36c4174869b144a 0x1c02986e7145a 0x46c1258f4a802b) (w 0x216c41a8af28047 0xe2489187eb0fda 0x229439083bf09e2 0x24443d985b5220e)) (q (w 0x14c00a868b0046 0x1c6d882e90dce 0x567cc80c1067a 0x16d42d9835302a1) (w 0x1c8c3738fe30e36 0x212417c85f48047 0x19a464885bf0cb2 0x88402588ab0046)))) (q (q (q (w 0x233430f8003118a 0x30417480151186 0x3e644d24015800e 0x7401883a7002a) (w 0x14006869b004a 0x53401e83ca802b 0x21ac42d906507ae 0xc6c00386290db6)) (q (w 0x43d41aa4023807a 0x33c3348dff0d4e 0xe441c5872100be 0x286c174806d0712) (w 0x16042bc8111002e 0x1c2428a2d00ce 0x1b9c2cb88ed00a2 0x1c24283a7145a))) (q (q (w 0x450438789d2804b 0x1a6c24083890e46 0x1c242811105d2 0x19c247806c8063) (w 0x14cc1c388e700a2 0x1a6c01280030062 0x8c0038485074e 0x9600a800d000a)) (q (w 0x237c2bc805100cd 0x44434d838717ae 0x27a44f589e7090a 0x572018c0070006) (w 0x1c6d8861f0c26 0x12942258490806b 0x30f400f80398b72 0x1b9c01f80e70a8e)))))))) (q (q (q (q (q (w 0x1784005803d0622 0x1b64006869b0a3a 0xefa00fc5e9000e 0x1dcc01dc381078a) (w 0x2c00f803d0622 0x30f401c401f802a 0xf442a388cd0a3a 0x1784188853d0dce)) (q (w 0x7401d869b000e 0x54188800b003e 0xeca00ac00d0d36 0x8400a800d0d36) (w 0x1a6c9168a38803b 0x741d98001001a 0x56006869b002a 0x7f200ec045000d))) (q (q (w 0xfc0008007090a 0xf444fa401f802a 0x86003848513ca 0xd40128f9900b5) (w 0x5400280210a5a 0x3ddc2374025801a 0x241419080610826 0x12c1c48c070836)) (q (w 0x281c24082211aea 0x266400187230222 0xba401a8025141e 0x540028021003e) (w 0xffa012c007001a 0x11d420a84132222 0x146404280e108e6 0x178428e8547187a)))) (q (q (q (w 0xe6003853d0dce 0x13a41a082a30425 0xa6a01dc00706f6 0x1f740d080c71fea) (w 0x3cc3c98787106a 0x30443f287e90fda 0x42c2c282e907c6 0x1c3c0084041800e)) (q (w 0x301c0248a4e8023 0x116003810b012e 0xa9478284d301b9 0x11ec219868b09f6) (w 0xe2402280610022 0xe42f481e70082 0x161408580cd114a 0xf5c01a869b033a))) (q (q (w 0x28b4507814d05d2 0xec47689db1436 0x106003853d0dce 0xd40cb90e32249) (w 0x7ec07f81ba808b 0x11413b834b090e 0x1dc278809703a2 0x17a401c88a503d6)) (q (w 0x5341eb80350d36 0x286c5168a0f065e 0xf1c373803b11da 0x4003853d1222) (w 0x442da83168073 0x24441e38039144a 0xd82008c53d0082 0x440124039819e))))) (q (q (q (w 0x340028021003e 0x14f44ca4011802a 0x27044f289f10062 0x1400a800d0022) (w 0x40174005803e 0x46748869b0032 0x27c425c803f008d 0x444f9802d132a)) (q (w 0x12008c0010d36 0xfd459f40158032 0x451c80198e4e 0x340028011002a) (w 0x27c425c80e68023 0x160028e910022 0x1c01e826706b9 0x289407f86408023))) (w 0x24447988f250726 0x145c5868a810e1e 0xf5c00888cd1402 0x8c0070d36)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,127),(1,2040039),(2,589889),(3,40),(4,2435096330065307287556),(5,2080951),(6,112),(7,2081016),(8,5172628527641121888511463354982424),(9,16711868599),(11,436899197472710678),(12,17114603703),(13,463924092832505881),(14,8120967193),(17,9408659199252090069017),(19,34155733401252737667211269),(20,824245597589717017),(21,136346220363800),(25,16711139392),(26,925801),(27,2031737),(28,84566322337540276985969015443162952982464792208195613),(31,991319),(33,16644751460),(45,136353804632118),(46,10323037394719272093021225586135656825505437687831),(53,1052283189273656539128162230280),(61,16643989591),(66,110510717673609),(70,123709420019767),(74,1117015861346697240),(84,29319661219451688064376857),(109,16711860310),(112,119860794826897),(131,279803768724214349854148861969),(132,136352327458880),(154,6711410712),(183,34155733464316877956636703),(237,819724409534857270),(278,17181835483),(321,34155954870289455863029782),(335,436896997912944662),(356,12886401174),(386,1581234),(392,1499315),(398,1153058959667986604),(404,1581245),(405,12617810067),(409,2398355982998929981462),(441,136354475982944),(448,1540279),(449,140200014766233),(454,1148536114761793689),(462,34155733495842075348271145),(467,1491011),(479,1548462),(482,1148544910854865071),(487,136905305423913),(505,1458349),(558,17114562753),(574,1261108511648194568),(578,53332085645337),(587,9445881519996463972472),(597,17114693825),(601,279807698175895001061485166640),(604,1843415),(619,38085258954455229361668140),(635,1148538861930127513),(650,1080992019110232105),(656,1148544913472086175),(670,17114800311),(687,9408965508355497402529),(715,157),(745,136354542321728),(754,1117015861346697302),(939,1823994134176776196),(952,99136086627477144262221829),(980,136349643104280),(1050,3514721),(1069,3481969),(1176,16108069005),(1178,16712007905),(1370,17114800360),(1374,141295700869184),(1387,544997681681367081),(1401,7464798319496271834376094674976816),(1470,3449161),(1499,1585329197751697481),(1514,3800421132487614603286),(1524,141303955308644),(1568,3579082725450198794288),(1579,108202661339699891323461673),(1727,235851754471504),(1737,1441214007528095785),(1776,9445881519997537714296),(2120,14905446628856175190060),(2239,1261055727171215367)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2742721 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x400881db1349 0x562ba84f68023 0x2f54423805d1afd 0x1c275803518ae) (w 0x2df43b88756803f 0x174462088312122 0xd402e8117023a 0x8600384eb05d2)) (q (w 0x12cc199821b09ad 0x400382e9006a 0x941c88038804b 0xd94010829f002e) (w 0x13ac174803506be 0x2bca00bc007003e 0x148442d8835077e 0x364c2bc87eb0fda))) (q (q (w 0x7c5128017073a 0x1b9c27582e9006a 0x1c0b78911145a 0x244400a801791da) (w 0x1ea402d804302de 0x3c008852d007e 0x14226800d012a 0x1a6c1e78001074e)) (q (w 0x1c002844d001a 0x284400e8a38801f 0x165c00b40118002 0x283c50d89a5090a) (w 0x1c1d380110046 0x269c00d8a268023 0x145455a80011422 0x1a6c00780110006)))) (q (q (q (w 0x1c002844d001a 0x2b5c1ad8380801f 0xfcc1c64011800e 0xc4400888cd1402) (w 0xf141418a248023 0xb2448883bf01fe 0xfc3d483830702 0x2c29e80950022)) (q (w 0xc4400283d7001a 0x1792008c001001e 0x1c0008015890a 0x6244ed8008802f) (w 0x2edc3698105004e 0x364c8bf815702b2 0x1ac3f587891066 0x1403e800d05d2))) (q (q (w 0x14b40218373000e 0x11f40144009802e 0x13ac03580a90f12 0x284200dc00700fa) (w 0x36c5f4801b0a7a 0xc00985150dbe 0x1a6c00780110012 0x4002844d001a)) (q (w 0x23402d4009800e 0x3e00480050972 0x3c00480190015 0xc28a89348017) (w 0x113400680070d36 0xe0058009000a 0x16001802b0269 0x26002807b002d))))) (q (q (q (w 0x39426984d50abd 0x2294070808501be 0xa742ab832b020e 0x378418e89310546) (w 0xca4255845d0dce 0x283c4f88abd045a 0x42402d80091472 0x3434d80170a5a)) (q (w 0x400380050006 0x400a80048017 0xc14084400f800e 0xc0058311001e) (w 0x2af419484968017 0xeec0008a39137a 0x283c27580a91222 0x5c00489bd1472))) (q (w 0x3400580050006 0x174a002c001000e 0xcc01b80050006 0x10006) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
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
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h28 h44 h58 h59 h64 h74 h92 h106 h108 h114 h123 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2742721 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3658,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z897,Z4130,Z897,Z897⟩,(R u101 (R u65 Z1698 65) 101),(R Z2645 u123 123)⟩,⟨⟨Z172,Z3885,Z172,Z172⟩,(R u85 Z1068 85),(R u101 Z1894 101),Z2838⟩,⟨⟨Z513,Z3969,Z513,Z513⟩,Z1221,Z2047,(R u126 (R Z3209 u122 122) 126)⟩,⟨⟨Z677,(R Z4042 u114 114),Z677,Z677⟩,(R u126 Z1544 126),Z2387,Z3427⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3724,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z945,Z4149,Z945,Z945⟩,Z1773,Z2661⟩,⟨⟨Z189,Z3912,Z189,Z189⟩,(R u85 Z1108 85),(R u101 Z1934 101),Z2869⟩,⟨⟨Z538,Z3987,Z538,Z538⟩,(R (R Z1309 u25 25) u28 28),(R u106 Z2148 106),(R Z3263 u123 123)⟩,⟨⟨(R Z747 u16 16),Z4060,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1569,Z2415,Z3505⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3784,(R u1 Z100 1),(R u1 Z100 1)⟩,Z983,Z1810,Z2693⟩,⟨⟨Z332,Z3931,Z332,Z332⟩,(R u85 Z1156 85),(R u37 Z1972 37),Z2910⟩,⟨⟨Z558,Z4005,Z558,Z558⟩,(R (R Z1390 u92 92) u123 123),(R (R Z2221 u108 108) u123 123),Z3307⟩,⟨⟨Z805,Z4079,Z805,Z805⟩,Z1595,Z2434,Z3547⟩⟩,⟨⟨⟨Z141,Z3832,Z141,Z141⟩,Z1028,Z1845,(R u126 Z2793 126)⟩,⟨⟨Z403,Z3951,Z403,Z403⟩,Z1195,Z2022,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R (R (R Z614 u74 74) u92 92) u108 108),Z4024,(R (R (R Z614 u74 74) u92 92) u108 108),(R (R (R Z614 u74 74) u92 92) u108 108)⟩,Z1511,(R u126 Z2358 126),Z3337⟩,⟨⟨Z823,Z4102,Z823,Z823⟩,(R (R Z1630 u16 16) u64 64),(R Z2537 u114 114),Z3612⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3665,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z908,Z4135,Z908,Z908⟩,Z1724,Z2649⟩,⟨⟨Z176,Z3897,Z176,Z176⟩,Z1076,(R u101 Z1901 101),Z2842⟩,⟨⟨Z518,Z3974,Z518,Z518⟩,Z1225,Z2051,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z690,Z4046,Z690,Z690⟩,Z1553,Z2391,Z3436⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3752,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z957,Z4154,Z957,Z957⟩,Z1785,Z2665⟩,⟨⟨(R Z272 u5 5),Z3918,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1112 85),(R u101 Z1938 101),(R Z2884 u64 64)⟩,⟨⟨Z543,Z3991,Z543,Z543⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),(R (R u106 (R Z2168 u74 74) 106) u122 122),(R u126 Z3294 126)⟩,⟨⟨Z753,Z4065,Z753,Z753⟩,Z1579,Z2420,Z3510⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3792,(R u1 Z104 1),(R u1 Z104 1)⟩,Z989,Z1814,(R Z2697 u114 114)⟩,⟨⟨Z336,Z3935,Z336,Z336⟩,(R u85 Z1167 85),(R u101 Z1987 101),(R u121 Z2941 121)⟩,⟨⟨Z563,Z4009,Z563,Z563⟩,Z1447,(R u37 Z2291 37),Z3315⟩,⟨⟨Z809,Z4085,Z809,Z809⟩,Z1599,(R (R Z2457 u16 16) u44 44),Z3570⟩⟩,⟨⟨⟨Z150,Z3861,Z150,Z150⟩,(R Z1039 u92 92),Z1856,Z2806⟩,⟨⟨(R u1 Z408 1),Z3955,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1200,Z2026,(R u126 (R u121 Z3137 121) 126)⟩,⟨⟨Z618,Z4028,Z618,Z618⟩,(R Z1525 u62 62),(R u106 Z2366 106),Z3352⟩,⟨⟨Z827,Z4107,Z827,Z827⟩,Z1642,Z2594,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3677,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,Z4140,Z926,Z926⟩,(R Z1737 u42 42),Z2653⟩,⟨⟨Z180,Z3902,Z180,Z180⟩,(R u21 Z1081 21),(R u37 Z1907 37),Z2852⟩,⟨⟨Z522,Z3978,Z522,Z522⟩,(R u121 Z1265 121),Z2056,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z713,Z4051,Z713,Z713⟩,Z1558,Z2399,Z3458⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z968,Z4160,Z968,Z968⟩,Z1796,Z2679⟩,⟨⟨Z291,Z3922,Z291,Z291⟩,(R u21 Z1132 21),Z1958,Z2889⟩,⟨⟨Z547,Z3997,Z547,Z547⟩,Z1358,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3298⟩,⟨⟨Z757,Z4070,Z757,Z757⟩,Z1584,Z2426,Z3517⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3821,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1011 u28 28),Z1825,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z363,Z3940,Z363,Z363⟩,(R u85 Z1171 85),(R u101 Z1998 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4015,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,(R (R Z1470 u25 25) u61 61),(R u101 Z2311 101),Z3321⟩,⟨⟨Z813,Z4089,Z813,Z813⟩,Z1603,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3578⟩⟩,⟨⟨⟨Z155,Z3866,Z155,Z155⟩,(R u21 Z1046 21),(R Z1868 u108 108),Z2814⟩,⟨⟨(R Z455 u74 74),Z3961,(R Z455 u74 74),(R Z455 u74 74)⟩,Z1205,Z2031,(R u126 Z3187 126)⟩,⟨⟨(R Z643 u5 5),Z4033,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u126 Z1533 126),(R u126 (R u106 Z2372 106) 126),Z3380⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4111,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R Z1655 u92 92),(R (R Z2618 u49 49) u59 59),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3716,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z936,(R Z4144 u114 114),Z936,Z936⟩,(R Z1761 u114 114),Z2657⟩,⟨⟨Z184,Z3908,Z184,Z184⟩,(R u85 Z1104 85),(R u37 Z1913 37),Z2856⟩,⟨⟨Z530,Z3983,Z530,Z530⟩,(R u121 Z1277 121),(R u121 (R u106 Z2096 106) 121),(R Z3258 u123 123)⟩,⟨⟨(R Z722 u74 74),Z4056,(R Z722 u74 74),(R Z722 u74 74)⟩,Z1562,Z2411,Z3488⟩⟩,⟨⟨⟨Z88,Z3764,Z88,Z88⟩,⟨Z972,Z4166,Z972,Z972⟩,Z1800,Z2683⟩,⟨⟨Z300,Z3926,Z300,Z300⟩,(R u21 Z1142 21),(R u37 Z1962 37),Z2906⟩,⟨⟨Z554,(R Z4001 u114 114),Z554,Z554⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z2196 u41 41) u59 59),(R u126 Z3303 126)⟩,⟨⟨Z774,Z4074,Z774,Z774⟩,Z1588,Z2430,Z3524⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3828,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1018,(R Z1840 u44 44),Z2753⟩,⟨⟨(R Z379 u16 16),Z3945,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1189,Z2011,Z3052⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4019,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,Z1496,Z2333,Z3327⟩,⟨⟨Z819,Z4096,Z819,Z819⟩,Z1608,(R Z2484 u108 108),Z3602⟩⟩,⟨⟨⟨Z159,Z3881,Z159,Z159⟩,(R u85 Z1060 85),(R u37 (R Z1888 u5 5) 37),Z2829⟩,⟨⟨Z471,Z3965,Z471,Z471⟩,Z1216,Z2043,(R u126 Z3204 126)⟩,⟨⟨(R Z665 u69 69),Z4037,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u126 Z1539 126),Z2382,Z3395⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4126,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1659,Z2632,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3660,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z898,Z4132,Z898,Z898⟩,(R u101 (R u65 Z1703 65) 101),(R Z2646 u123 123)⟩,⟨⟨Z173,Z3886,Z173,Z173⟩,(R u85 Z1069 85),(R u101 Z1895 101),Z2839⟩,⟨⟨Z515,Z3971,Z515,Z515⟩,Z1222,Z2048,(R u126 (R Z3210 u122 122) 126)⟩,⟨⟨Z678,Z4043,Z678,Z678⟩,(R u126 Z1545 126),Z2388,Z3432⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z946,Z4150,Z946,Z946⟩,Z1774,Z2662⟩,⟨⟨Z191,Z3914,Z191,Z191⟩,(R u85 Z1109 85),(R u101 Z1935 101),Z2878⟩,⟨⟨Z539,Z3988,Z539,Z539⟩,Z1319,(R (R (R u106 Z2164 106) u108 108) u122 122),(R u126 Z3291 126)⟩,⟨⟨(R Z748 u16 16),Z4061,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1571,Z2416,Z3506⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3787,(R u1 Z101 1),(R u1 Z101 1)⟩,Z984,Z1811,(R Z2694 u114 114)⟩,⟨⟨Z333,(R Z3932 u114 114),Z333,Z333⟩,(R u85 Z1157 85),Z1983,Z2911⟩,⟨⟨Z559,Z4006,Z559,Z559⟩,(R (R Z1391 u92 92) u123 123),(R Z2222 u123 123),Z3308⟩,⟨⟨Z806,Z4080,Z806,Z806⟩,Z1596,Z2435,Z3551⟩⟩,⟨⟨⟨Z146,Z3854,Z146,Z146⟩,Z1031,Z1847,(R u126 Z2794 126)⟩,⟨⟨Z404,Z3952,Z404,Z404⟩,Z1196,Z2023,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R (R (R Z615 u74 74) u92 92) u108 108),Z4025,(R (R (R Z615 u74 74) u92 92) u108 108),(R (R (R Z615 u74 74) u92 92) u108 108)⟩,Z1512,(R u126 (R u106 Z2361 106) 126),Z3339⟩,⟨⟨Z824,Z4104,Z824,Z824⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u58 Z2558 58),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3666,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z920,Z4136,Z920,Z920⟩,Z1725,Z2650⟩,⟨⟨Z177,Z3898,Z177,Z177⟩,(R u21 Z1077 21),(R u101 (R Z1904 u69 69) 101),Z2849⟩,⟨⟨Z519,Z3975,Z519,Z519⟩,Z1226,Z2053,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z692 u16 16),Z4047,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1554,Z2392,Z3437⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3755,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z959,Z4155,Z959,Z959⟩,Z1787,Z2666⟩,⟨⟨Z284,Z3919,Z284,Z284⟩,Z1129,(R u101 Z1939 101),(R Z2885 u64 64)⟩,⟨⟨Z544,Z3992,Z544,Z544⟩,(R (R Z1339 u74 74) u122 122),(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),Z3295⟩,⟨⟨Z754,Z4066,Z754,Z754⟩,Z1580,Z2421,Z3512⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3816,(R u65 Z115 65),(R u65 Z115 65)⟩,Z995,Z1817,(R Z2699 u114 114)⟩,⟨⟨Z343,Z3936,Z343,Z343⟩,(R u85 Z1168 85),(R u101 Z1995 101),(R u121 Z2942 121)⟩,⟨⟨Z564,Z4010,Z564,Z564⟩,(R u21 Z1449 21),(R (R Z2299 u41 41) u61 61),Z3317⟩,⟨⟨Z810,Z4086,Z810,Z810⟩,Z1600,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3572⟩⟩,⟨⟨⟨Z151,Z3862,Z151,Z151⟩,(R Z1040 u92 92),Z1860,Z2811⟩,⟨⟨(R u1 Z411 1),Z3957,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1201,Z2028,(R u126 (R u121 Z3138 121) 126)⟩,⟨⟨Z621,Z4029,Z621,Z621⟩,Z1527,(R u126 (R u106 Z2367 106) 126),Z3359⟩,⟨⟨Z829,Z4108,Z829,Z829⟩,Z1648,Z2613,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z932 u114 114),(R Z4141 u114 114),(R Z932 u114 114),(R Z932 u114 114)⟩,(R u106 Z1749 106),Z2654⟩,⟨⟨Z181,Z3903,Z181,Z181⟩,(R u21 Z1083 21),(R u37 Z1908 37),Z2853⟩,⟨⟨Z524,Z3980,Z524,Z524⟩,(R u121 Z1268 121),Z2057,Z3246⟩,⟨⟨(R Z718 u74 74),Z4052,(R Z718 u74 74),(R Z718 u74 74)⟩,Z1559,Z2401,Z3460⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3761,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z969,Z4161,Z969,Z969⟩,Z1797,Z2680⟩,⟨⟨(R Z296 u69 69),Z3923,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1133 21),(R u37 Z1959 37),Z2897⟩,⟨⟨Z548,Z3998,Z548,Z548⟩,(R (R Z1362 u25 25) u28 28),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3299⟩,⟨⟨Z763,(R Z4071 u114 114),Z763,Z763⟩,Z1585,Z2427,Z3519⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1013 u28 28),Z1828,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z372,Z3942,Z372,Z372⟩,Z1180,(R u101 Z1999 101),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4016,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,(R u85 Z1475 85),(R u101 Z2317 101),Z3322⟩,⟨⟨Z814,Z4090,Z814,Z814⟩,Z1604,Z2477,Z3579⟩⟩,⟨⟨⟨Z156,Z3868,Z156,Z156⟩,(R u21 Z1049 21),(R Z1869 u108 108),Z2815⟩,⟨⟨Z460,Z3962,Z460,Z460⟩,Z1213,Z2033,(R u126 Z3188 126)⟩,⟨⟨Z645,Z4034,Z645,Z645⟩,(R u126 Z1536 126),(R u106 Z2373 106),Z3384⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4113,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1656,(R Z2619 u59 59),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3719,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z941,(R Z4145 u114 114),Z941,Z941⟩,Z1765,Z2658⟩,⟨⟨Z185,Z3909,Z185,Z185⟩,(R u85 Z1105 85),Z1931,Z2859⟩,⟨⟨Z531,Z3984,Z531,Z531⟩,(R u121 Z1280 121),(R u121 (R u106 Z2100 106) 121),(R Z3259 u123 123)⟩,⟨⟨(R Z723 u74 74),(R Z4057 u114 114),(R Z723 u74 74),(R Z723 u74 74)⟩,Z1563,Z2412,Z3495⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3775,(R u1 Z89 1),(R u1 Z89 1)⟩,Z980,Z1801,Z2690⟩,⟨⟨(R Z323 u5 5),Z3927,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1143 21),(R u37 Z1969 37),Z2907⟩,⟨⟨Z555,(R Z4002 u114 114),Z555,Z555⟩,(R (R Z1366 u28 28) u59 59),(R (R Z2217 u108 108) u123 123),(R u126 Z3304 126)⟩,⟨⟨Z775,Z4075,Z775,Z775⟩,Z1589,Z2431,Z3525⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3829,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1019,(R Z1842 u44 44),Z2765⟩,⟨⟨Z400,Z3946,Z400,Z400⟩,Z1190,Z2016,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z596,Z4020,Z596,Z596⟩,Z1500,Z2344,Z3328⟩,⟨⟨Z820,Z4097,Z820,Z820⟩,(R (R Z1627 u16 16) u28 28),Z2485,Z3604⟩⟩,⟨⟨⟨Z160,Z3882,Z160,Z160⟩,(R u85 Z1062 85),(R u101 Z1889 101),Z2830⟩,⟨⟨Z473,Z3966,Z473,Z473⟩,Z1217,Z2044,(R u126 (R Z3205 u122 122) 126)⟩,⟨⟨(R Z668 u69 69),Z4038,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u126 Z1541 126),Z2383,Z3399⟩,⟨⟨Z883,Z4127,Z883,Z883⟩,(R u37 (R u1 Z1666 1) 37),(R Z2641 u123 123),Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3661,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z899,(R Z4133 u114 114),Z899,Z899⟩,(R u101 (R u65 Z1704 65) 101),Z2647⟩,⟨⟨Z174,Z3895,Z174,Z174⟩,(R u85 Z1073 85),(R u101 Z1896 101),Z2840⟩,⟨⟨Z516,Z3972,Z516,Z516⟩,Z1223,Z2049,Z3211⟩,⟨⟨Z681,Z4044,Z681,Z681⟩,(R u126 Z1546 126),Z2389,Z3433⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3742,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z954,Z4151,Z954,Z954⟩,Z1775,Z2663⟩,⟨⟨Z262,Z3915,Z262,Z262⟩,(R u85 Z1110 85),(R u101 Z1936 101),(R Z2880 u64 64)⟩,⟨⟨Z541,Z3989,Z541,Z541⟩,(R (R Z1336 u92 92) u122 122),(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),(R u126 Z3292 126)⟩,⟨⟨(R Z749 u16 16),Z4062,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1572,Z2417,Z3508⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3789,(R u1 Z102 1),(R u1 Z102 1)⟩,Z985,Z1812,(R Z2695 u114 114)⟩,⟨⟨Z334,Z3933,Z334,Z334⟩,(R u85 Z1159 85),(R u101 Z1985 101),(R u121 Z2939 121)⟩,⟨⟨Z560,Z4007,Z560,Z560⟩,(R (R Z1392 u92 92) u123 123),(R u37 Z2278 37),Z3309⟩,⟨⟨Z807,Z4083,Z807,Z807⟩,Z1597,Z2437,Z3564⟩⟩,⟨⟨⟨Z147,Z3858,Z147,Z147⟩,(R Z1036 u92 92),Z1848,(R u126 Z2799 126)⟩,⟨⟨Z405,(R Z3953 u114 114),Z405,Z405⟩,Z1197,Z2024,(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R Z4026 u114 114),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,Z1514,(R u106 Z2362 106),Z3341⟩,⟨⟨Z825,Z4105,Z825,Z825⟩,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2560,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3668,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z921,Z4137,Z921,Z921⟩,Z1728,Z2651⟩,⟨⟨Z178,Z3900,Z178,Z178⟩,(R u21 Z1078 21),Z1905,Z2850⟩,⟨⟨Z520,Z3976,Z520,Z520⟩,Z1227,Z2054,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z693 u16 16),Z4049,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1556,Z2394,Z3439⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z962,Z4156,Z962,Z962⟩,Z1788,Z2667⟩,⟨⟨Z287,Z3920,Z287,Z287⟩,(R u21 Z1130 21),(R u101 Z1940 101),Z2886⟩,⟨⟨Z545,Z3993,Z545,Z545⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),Z2170,Z3296⟩,⟨⟨Z755,Z4067,Z755,Z755⟩,Z1582,Z2424,Z3514⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3817,(R u65 Z116 65),(R u65 Z116 65)⟩,Z996,Z1818,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z346,Z3937,Z346,Z346⟩,(R u85 Z1169 85),(R u101 Z1996 101),(R u121 Z2943 121)⟩,⟨⟨Z565,Z4011,Z565,Z565⟩,(R u21 Z1455 21),(R u101 Z2304 101),Z3318⟩,⟨⟨Z811,(R Z4087 u114 114),Z811,Z811⟩,Z1601,(R (R Z2459 u16 16) u64 64),Z3575⟩⟩,⟨⟨⟨Z152,Z3863,Z152,Z152⟩,(R Z1041 u92 92),(R Z1865 u108 108),Z2812⟩,⟨⟨(R u1 Z417 1),Z3958,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1202,Z2029,(R u121 Z3143 121)⟩,⟨⟨Z622,Z4030,Z622,Z622⟩,(R u126 Z1530 126),(R u126 Z2369 126),Z3372⟩,⟨⟨Z830,Z4109,Z830,Z830⟩,(R Z1653 u92 92),(R (R Z2615 u49 49) u59 59),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3689,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z933 u114 114),(R Z4142 u114 114),(R Z933 u114 114),(R Z933 u114 114)⟩,(R u106 Z1753 106),Z2655⟩,⟨⟨Z182,Z3904,Z182,Z182⟩,(R u21 Z1085 21),(R u37 Z1910 37),Z2854⟩,⟨⟨Z525,Z3981,Z525,Z525⟩,(R u121 Z1271 121),Z2058,Z3247⟩,⟨⟨(R Z719 u74 74),Z4053,(R Z719 u74 74),(R Z719 u74 74)⟩,Z1560,Z2404,Z3465⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z970,Z4162,Z970,Z970⟩,Z1798,Z2681⟩,⟨⟨(R Z297 u69 69),Z3924,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1140 21),(R u37 Z1960 37),Z2898⟩,⟨⟨Z550,Z3999,Z550,Z550⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z2194 u41 41) u44 44) u59 59),(R u126 Z3301 126)⟩,⟨⟨Z772,Z4072,Z772,Z772⟩,Z1586,Z2428,Z3521⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3825,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1014 u28 28),Z1837,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z375 u16 16),Z3943,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1182,(R u101 Z2000 101),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4017,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u85 Z1478 85),Z2325,Z3323⟩,⟨⟨Z816,Z4092,Z816,Z816⟩,Z1605,(R Z2482 u108 108),Z3591⟩⟩,⟨⟨⟨Z157,Z3875,Z157,Z157⟩,(R u21 Z1053 21),(R Z1870 u108 108),Z2823⟩,⟨⟨Z462,Z3963,Z462,Z462⟩,Z1214,Z2034,(R u126 Z3199 126)⟩,⟨⟨Z647,Z4035,Z647,Z647⟩,Z1537,(R u126 (R u106 Z2374 106) 126),Z3388⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4124,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R Z1657 u92 92),Z2623,Z3645⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3721,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z943,(R Z4147 u114 114),Z943,Z943⟩,Z1770,Z2659⟩,⟨⟨Z186,(R Z3910 u114 114),Z186,Z186⟩,(R u85 Z1106 85),(R u101 Z1932 101),Z2862⟩,⟨⟨Z532,Z3985,Z532,Z532⟩,Z1288,(R u121 Z2102 121),(R Z3260 u123 123)⟩,⟨⟨Z724,Z4058,Z724,Z724⟩,Z1565,Z2413,Z3500⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3776,(R u1 Z91 1),(R u1 Z91 1)⟩,Z981,Z1808,Z2691⟩,⟨⟨(R Z326 u5 5),Z3928,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1144 21),(R u37 Z1970 37),Z2908⟩,⟨⟨Z556,Z4003,Z556,Z556⟩,Z1384,(R (R Z2219 u108 108) u123 123),(R u126 Z3305 126)⟩,⟨⟨Z776,Z4076,Z776,Z776⟩,Z1591,Z2432,Z3545⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1025,(R Z1843 u44 44),Z2766⟩,⟨⟨Z401,Z3948,Z401,Z401⟩,Z1191,Z2017,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R (R Z612 u74 74) u92 92),Z4021,(R (R Z612 u74 74) u92 92),(R (R Z612 u74 74) u92 92)⟩,Z1501,(R (R Z2354 u42 42) u62 62),Z3333⟩,⟨⟨Z821,Z4098,Z821,Z821⟩,(R (R Z1628 u28 28) u64 64),(R Z2486 u108 108),Z3608⟩⟩,⟨⟨⟨Z161,Z3883,Z161,Z161⟩,(R u85 Z1065 85),(R u101 Z1890 101),Z2832⟩,⟨⟨(R Z484 u42 42),Z3967,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1218,Z2045,(R u126 (R Z3206 u122 122) 126)⟩,⟨⟨(R Z669 u69 69),Z4040,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u126 Z1542 126),Z2385,Z3417⟩,⟨⟨Z894,Z4128,Z894,Z894⟩,(R u37 (R u1 Z1672 1) 37),(R Z2642 u123 123),Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3663,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z901,Z4134,Z901,Z901⟩,Z1712,Z2648⟩,⟨⟨Z175,Z3896,Z175,Z175⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1898 101),Z2841⟩,⟨⟨Z517,(R Z3973 u114 114),Z517,Z517⟩,Z1224,Z2050,Z3231⟩,⟨⟨Z688,Z4045,Z688,Z688⟩,Z1547,Z2390,Z3434⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3746,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z956,Z4153,Z956,Z956⟩,Z1782,Z2664⟩,⟨⟨(R Z270 u5 5),Z3917,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1111 85),(R u101 Z1937 101),(R Z2881 u64 64)⟩,⟨⟨Z542,Z3990,Z542,Z542⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),(R u126 Z3293 126)⟩,⟨⟨Z751,Z4064,Z751,Z751⟩,Z1574,Z2418,Z3509⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3791,(R u1 Z103 1),(R u1 Z103 1)⟩,Z988,Z1813,(R Z2696 u114 114)⟩,⟨⟨Z335,Z3934,Z335,Z335⟩,(R u85 Z1166 85),(R u101 Z1986 101),(R u121 Z2940 121)⟩,⟨⟨Z561,Z4008,Z561,Z561⟩,(R Z1393 u123 123),(R u37 Z2285 37),Z3310⟩,⟨⟨Z808,Z4084,Z808,Z808⟩,Z1598,(R (R Z2456 u44 44) u64 64),Z3569⟩⟩,⟨⟨⟨Z149,Z3860,Z149,Z149⟩,(R Z1037 u92 92),Z1854,(R Z2802 u114 114)⟩,⟨⟨Z406,Z3954,Z406,Z406⟩,Z1199,Z2025,(R u126 (R u121 Z3132 121) 126)⟩,⟨⟨(R (R (R Z617 u74 74) u92 92) u108 108),Z4027,(R (R (R Z617 u74 74) u92 92) u108 108),(R (R (R Z617 u74 74) u92 92) u108 108)⟩,(R Z1522 u62 62),(R u126 Z2365 126),Z3351⟩,⟨⟨Z826,(R Z4106 u114 114),Z826,Z826⟩,Z1641,(R Z2564 u49 49),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3670,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z923,Z4138,Z923,Z923⟩,(R Z1734 u42 42),Z2652⟩,⟨⟨Z179,Z3901,Z179,Z179⟩,(R u21 Z1080 21),(R u37 Z1906 37),Z2851⟩,⟨⟨Z521,Z3977,Z521,Z521⟩,Z1228,Z2055,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z694 u16 16),Z4050,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1557,Z2395,Z3446⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z967,Z4157,Z967,Z967⟩,Z1791,Z2678⟩,⟨⟨Z288,Z3921,Z288,Z288⟩,(R u21 Z1131 21),(R u101 Z1941 101),Z2888⟩,⟨⟨Z546,Z3994,Z546,Z546⟩,Z1341,Z2188,Z3297⟩,⟨⟨Z756,Z4069,Z756,Z756⟩,Z1583,Z2425,Z3515⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3820,(R u65 Z117 65),(R u65 Z117 65)⟩,Z999,Z1824,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z349 u69 69),Z3939,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1170 85),(R u101 Z1997 101),(R u121 Z2944 121)⟩,⟨⟨Z567,Z4012,Z567,Z567⟩,(R u21 Z1461 21),(R u101 Z2310 101),Z3319⟩,⟨⟨Z812,(R Z4088 u114 114),Z812,Z812⟩,Z1602,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3577⟩⟩,⟨⟨⟨Z154,Z3864,Z154,Z154⟩,(R u21 Z1044 21),(R Z1866 u108 108),Z2813⟩,⟨⟨(R u65 Z447 65),Z3960,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1203,Z2030,(R u121 Z3144 121)⟩,⟨⟨Z625,Z4031,Z625,Z625⟩,Z1532,(R u126 Z2371 126),Z3378⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4110,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R Z1654 u92 92),(R (R Z2616 u49 49) u59 59),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3690,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z934 u114 114),(R Z4143 u114 114),(R Z934 u114 114),(R Z934 u114 114)⟩,(R u106 Z1756 106),Z2656⟩,⟨⟨Z183,Z3906,Z183,Z183⟩,(R u85 Z1103 85),(R u37 Z1911 37),Z2855⟩,⟨⟨Z528,Z3982,Z528,Z528⟩,(R u121 Z1274 121),(R u121 (R u106 Z2093 106) 121),Z3257⟩,⟨⟨(R Z720 u74 74),Z4055,(R Z720 u74 74),(R Z720 u74 74)⟩,Z1561,Z2408,Z3467⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3763,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z971,Z4164,Z971,Z971⟩,Z1799,Z2682⟩,⟨⟨(R Z298 u69 69),Z3925,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1141 21),(R u37 Z1961 37),Z2900⟩,⟨⟨Z551,Z4000,Z551,Z551⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z2195 u44 44) u59 59),(R u126 Z3302 126)⟩,⟨⟨Z773,Z4073,Z773,Z773⟩,Z1587,Z2429,Z3522⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1015 u28 28),(R Z1839 u44 44),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z377 u16 16),Z3944,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1187,Z2009,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4018,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,(R u85 Z1481 85),Z2329,Z3325⟩,⟨⟨Z817,Z4095,Z817,Z817⟩,Z1606,(R Z2483 u108 108),Z3598⟩⟩,⟨⟨⟨Z158,Z3880,Z158,Z158⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1873 37),Z2824⟩,⟨⟨Z470,Z3964,Z470,Z470⟩,Z1215,Z2042,(R u126 Z3200 126)⟩,⟨⟨Z648,Z4036,Z648,Z648⟩,Z1538,(R u126 Z2375 126),Z3390⟩,⟨⟨(R u85 (R u65 Z873 65) 85),(R Z4125 u114 114),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R Z1658 u92 92),Z2630,Z3649⟩⟩⟩,⟨⟨⟨⟨Z35,Z3722,Z35,Z35⟩,⟨Z944,Z4148,Z944,Z944⟩,Z1771,Z2660⟩,⟨⟨Z187,Z3911,Z187,Z187⟩,(R u85 Z1107 85),(R u101 Z1933 101),Z2865⟩,⟨⟨Z534,Z3986,Z534,Z534⟩,Z1305,(R u121 Z2106 121),(R Z3262 u123 123)⟩,⟨⟨Z743,Z4059,Z743,Z743⟩,Z1566,Z2414,Z3501⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3782,(R u1 Z92 1),(R u1 Z92 1)⟩,Z982,Z1809,Z2692⟩,⟨⟨Z331,Z3930,Z331,Z331⟩,(R u21 Z1145 21),(R u37 Z1971 37),Z2909⟩,⟨⟨Z557,Z4004,Z557,Z557⟩,(R (R Z1389 u92 92) u123 123),(R (R Z2220 u108 108) u123 123),(R u126 Z3306 126)⟩,⟨⟨Z804,Z4078,Z804,Z804⟩,Z1592,Z2433,Z3546⟩⟩,⟨⟨⟨Z139,Z3831,Z139,Z139⟩,Z1027,(R Z1844 u44 44),(R Z2778 u62 62)⟩,⟨⟨Z402,Z3949,Z402,Z402⟩,Z1193,Z2019,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4022,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,Z1503,(R u106 Z2356 106),Z3335⟩,⟨⟨Z822,Z4101,Z822,Z822⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z2487 u108 108),Z3610⟩⟩,⟨⟨⟨Z164,Z3884,Z164,Z164⟩,(R u85 Z1066 85),(R u101 Z1891 101),Z2837⟩,⟨⟨Z512,Z3968,Z512,Z512⟩,Z1219,Z2046,(R u126 (R Z3207 u122 122) 126)⟩,⟨⟨Z671,Z4041,Z671,Z671⟩,Z1543,Z2386,Z3424⟩,⟨⟨Z896,Z4129,Z896,Z896⟩,(R u101 (R u65 Z1692 65) 101),(R Z2644 u123 123),Z3656⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
