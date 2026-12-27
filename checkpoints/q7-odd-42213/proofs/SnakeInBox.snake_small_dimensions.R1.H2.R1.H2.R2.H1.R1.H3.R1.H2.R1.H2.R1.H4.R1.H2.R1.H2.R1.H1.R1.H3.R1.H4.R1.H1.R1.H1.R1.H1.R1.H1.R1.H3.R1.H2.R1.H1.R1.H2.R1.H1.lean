import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2755665 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 57349) (lf 57349)) (node (lf 53328528793629) (lf 116561655005256) (lf 53328528793629) (lf 53328528793629)) (lf 106115691307167) (lf 52232909938719)) (node (node (lf 110510650499207) (lf 3424615) (lf 110510650499207) (lf 110510650499207)) (lf 88858040197222780681601030) (lf 56630151012359) (lf 128108608659657)) (node (node (lf 86321931657363) (lf 109961363914776) (lf 86321931657363) (lf 86321931657363)) (lf 1433647) (lf 7315628109) (lf 679987)) (node (node (lf 119307817394313) (lf 125355600674856) (lf 119307817394313) (lf 119307817394313)) (lf 30239992635415) (lf 122610110881991) (lf 3326221))) (node (node (node (lf 2483134469) (lf 3490121) (lf 2483134469) (lf 2483134469)) (node (lf 87046201075363972919820304) (lf 138552693194836) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 4362477601) (lf 6510338081)) (node (node (lf 24740957921293) (lf 3539315) (lf 24740957921293) (lf 24740957921293)) (lf 1035927981531652230) (lf 44535120453701) (lf 893035)) (node (node (lf 1237015) (lf 10469531676) (lf 1237015) (lf 1237015)) (lf 16040452263) (lf 7449731143) (lf 8389615707)) (node (node (lf 102815008792731) (lf 12080472116) (lf 102815008792731) (lf 102815008792731)) (lf 8254906427) (lf 119311307448473) (lf 3490077))) (node (node (node (lf 2617434119) (lf 3490133) (lf 2617434119) (lf 2617434119)) (node (lf 811043) (lf 15772450916) (lf 811043) (lf 811043)) (lf 1614019) (lf 13134568226422339960868)) (node (node (lf 918828892453707908) (lf 3539325) (lf 918828892453707908) (lf 918828892453707908)) (lf 1044931881915941000) (lf 119311039013001) (lf 15906480301)) (node (node (lf 84023517438318590189256710) (lf 13087522846) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11879702697) (lf 53331750363153) (lf 16040845503)) (node (node (lf 121506840682651) (lf 138550679928886) (lf 121506840682651) (lf 121506840682651)) (lf 68723570745373) (lf 14967087323) (lf 3457321))) (node (node (node (lf 40133315338247) (lf 3408225) (lf 40133315338247) (lf 40133315338247)) (lf 125905424130181) (lf 117111478853765) (lf 130857454854310)) (node (node (lf 82209907429036952849072136) (lf 117657408552976) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7315267629) (lf 1794253) (lf 16040960177)) (node (node (lf 118209782145159) (lf 14227767331) (lf 118209782145159) (lf 118209782145159)) (lf 3557187603) (lf 102157552558725185994768402) (lf 3252619)) (node (node (lf 52231030431759) (lf 14228676692) (lf 52231030431759) (lf 52231030431759)) (lf 7084401006900703232156) (lf 68725718556701) (lf 3391797)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178821) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 35736342749201) (lf 126457259802696) (lf 35736342749201) (lf 35736342749201)) (lf 12819325111) (lf 14967070935)) (node (node (lf 84122371432581) (lf 3178861) (lf 84122371432581) (lf 84122371432581)) (lf 96218610196615) (lf 118211393167559) (lf 15638257833)) (node (node (lf 117108525670547) (lf 125354526933016) (lf 117108525670547) (lf 117108525670547)) (lf 7449485359) (lf 15906513101) (lf 2040021)) (node (node (lf 972861642219094152) (lf 136350717116456) (lf 972861642219094152) (lf 972861642219094152)) (lf 1396146124410372118) (lf 122060287959238) (lf 3522835))) (node (node (node (lf 11074084997) (lf 3244363) (lf 11074084997) (lf 11074084997)) (node (lf 106113677910169) (lf 14362173526) (lf 106113677910169) (lf 106113677910169)) (lf 106115691323553) (lf 6913040483)) (node (node (lf 86321394720901) (lf 3449251) (lf 86321394720901) (lf 86321394720901)) (lf 10920940888539839889416) (lf 57729259970569) (lf 1941739)) (node (node (lf 17044108140551) (lf 10469769244) (lf 17044108140551) (lf 17044108140551)) (lf 8781505959783715618958) (lf 16040730831) (lf 2072701)) (node (node (lf 120409073885339) (lf 105565330604086) (lf 120409073885339) (lf 120409073885339)) (lf 104466222637210) (lf 977398781112287384) (lf 3211553))) (node (node (node (lf 9597689991) (lf 3473751) (lf 9597689991) (lf 9597689991)) (node (lf 29139809902597) (lf 15772467302) (lf 29139809902597) (lf 29139809902597)) (lf 55530505183301) (lf 1892455)) (node (node (lf 87420906365063) (lf 3309953) (lf 87420906365063) (lf 87420906365063)) (lf 10994736881380318609442) (lf 8560262138234951729288) (lf 1648378493627121710)) (node (node (lf 87421443301511) (lf 10603986974) (lf 87421443301511) (lf 87421443301511)) (lf 106114751766697) (lf 14027448465) (lf 15973728446)) (node (node (lf 8117414157133615939732) (lf 116561118134336) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139101174472891) (lf 1810525) (lf 3195179))) (node (node (node (lf 13745036271621) (lf 3539297) (lf 13745036271621) (lf 13745036271621)) (lf 810742502202318980) (lf 125908377182341) (lf 1908841)) (node (node (lf 7674638247921714299016) (lf 15771762704) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7315365933) (lf 1925327) (lf 15906513073)) (node (node (lf 1261025489527685128) (lf 15435874339) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 92484965266054652776169490) (lf 186923151433810) (lf 3350935)) (node (node (lf 122606352326807) (lf 1597536) (lf 122606352326807) (lf 122606352326807)) (lf 35738356244535) (lf 139103053766813) (lf 3522869)))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1204359) (lf 1204359)) (node (lf 35736342732825) (lf 138551887888456) (lf 35736342732825) (lf 35736342732825)) (lf 12819292319) (lf 122609976598687)) (node (node (lf 110511187370117) (lf 3211631) (lf 110511187370117) (lf 110511187370117)) (lf 127004935774343) (lf 127007083520135) (lf 15638241481)) (node (node (lf 99516071190661) (lf 136349643374616) (lf 99516071190661) (lf 99516071190661)) (lf 4228243471) (lf 13758931085) (lf 2072757)) (node (node (lf 17044376608787) (lf 12080144436) (lf 17044376608787) (lf 17044376608787)) (lf 12752183446) (lf 122060220711062) (lf 3424537))) (node (node (node (lf 11074183301) (lf 3178833) (lf 11074183301) (lf 11074183301)) (node (lf 106113677893777) (lf 15301640288) (lf 106113677893777) (lf 106113677893777)) (lf 106115624304800) (lf 59930162520101)) (node (node (lf 112710479126669) (lf 3187075) (lf 112710479126669) (lf 112710479126669)) (lf 97318121808009) (lf 12101532530700077023240) (lf 68726792429613)) (node (node (lf 47830433718279) (lf 15771861020) (lf 47830433718279) (lf 47830433718279)) (lf 35737416622097) (lf 13893165199) (lf 68727731888189)) (node (node (lf 981886983952629915) (lf 116560447045686) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723570860085) (lf 1794139) (lf 3309861))) (node (node (node (lf 10134610055) (lf 3178845) (lf 10134610055) (lf 10134610055)) (node (lf 55528894275589) (lf 16644923512) (lf 55528894275589) (lf 55528894275589)) (lf 55531042086981) (lf 108202919607636519910162470)) (node (node (lf 927828394321764486) (lf 92368640737296) (lf 927828394321764486) (lf 927828394321764486)) (lf 1532079) (lf 745549) (lf 1958095)) (node (node (lf 118207768879239) (lf 15771877406) (lf 118207768879239) (lf 118207768879239)) (lf 12953460909) (lf 14027399313) (lf 8389402689)) (node (node (lf 18144022454295) (lf 126456722931776) (lf 18144022454295) (lf 18144022454295)) (lf 106115557138589) (lf 51133398294557) (lf 3326251))) (node (node (node (lf 22541666230281) (lf 3375461) (lf 22541666230281) (lf 22541666230281)) (lf 1368103) (lf 1630279) (lf 66527500755017)) (node (node (lf 1204243) (lf 86871619387416) (lf 1204243) (lf 1204243)) (lf 15906250925) (lf 1679437) (lf 130857723101360)) (node (node (lf 153933775577096) (lf 100066832859176) (lf 153933775577096) (lf 153933775577096)) (lf 1387141674136125476) (lf 121510330671253) (lf 3383707)) (node (node (lf 7010483411371519295630) (lf 15436636262) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 34638307647519) (lf 139103053652125) (lf 3506487)))) (node (node (node (node (lf 1089541) (lf 3375433) (lf 1089541) (lf 1089541)) (node (lf 35736342700049) (lf 126458065109076) (lf 35736342700049) (lf 35736342700049)) (lf 35738356260897) (lf 53332690051153)) (node (node (lf 110512261177481) (lf 3482023) (lf 110512261177481) (lf 110512261177481)) (lf 819750800968704134) (lf 7896134315035445444742) (lf 16712016041)) (node (node (lf 117108525670533) (lf 92369446043676) (lf 117108525670533) (lf 117108525670533)) (lf 12819243183) (lf 5436465223) (lf 2039929)) (node (node (lf 50031738740763) (lf 117659824472116) (lf 50031738740763) (lf 50031738740763)) (lf 1531963) (lf 136903762043081) (lf 3277083))) (node (node (node (lf 1105927) (lf 3375445) (lf 1105927) (lf 1105927)) (node (lf 864779649745649808) (lf 16643981408) (lf 864779649745649808) (lf 864779649745649808)) (lf 565315) (lf 13134568226422340206660)) (node (node (lf 774704907479523460) (lf 3342715) (lf 774704907479523460) (lf 774704907479523460)) (lf 1044931881915957412) (lf 119310502125705) (lf 15906676941)) (node (node (lf 47832446984211) (lf 98966650126366) (lf 47832446984211) (lf 47832446984211)) (lf 11215908654132681343016) (lf 1712209) (lf 68726792364093)) (node (node (lf 51131384602653) (lf 126456051843126) (lf 51131384602653) (lf 51131384602653)) (lf 68723839311901) (lf 6376087635) (lf 3309863))) (node (node (node (lf 13355901063) (lf 3342685) (lf 13355901063) (lf 13355901063)) (lf 95119098552453) (lf 97926681115943859833552900) (lf 131407277777063)) (node (node (lf 1187857) (lf 9664225296) (lf 1187857) (lf 1187857)) (lf 1417261) (lf 876635) (lf 16040911023)) (node (node (lf 118209782145171) (lf 12080021539) (lf 118209782145171) (lf 118209782145171)) (lf 11879653521) (lf 5704933395) (lf 3162371)) (node (node (lf 52231030448159) (lf 138551351017536) (lf 52231030448159) (lf 52231030448159)) (lf 139101174472861) (lf 68725987057741) (lf 3244337))) (node (node (node (lf 79791760533807327459983364) (lf 3506533) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 56628540153895) (lf 56630687899719) (lf 66527500738601)) (node (node (lf 10109185075051814371347) (lf 100065759117336) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 12684992653) (lf 5436448781) (lf 1007699)) (node (node (lf 119307817394327) (lf 109962437656616) (lf 119307817394327) (lf 119307817394327)) (lf 169328817643556) (lf 1540282755446358086) (lf 3227913)) (node (node (lf 1318945) (lf 16643981379) (lf 1318945) (lf 1318945)) (lf 12953575611) (lf 53332690034775) (lf 3309885))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 155653) (lf 155653)) (node (lf 18144022437905) (lf 117661166649416) (lf 18144022437905) (lf 18144022437905)) (lf 12953575599) (lf 52232641437727)) (node (node (lf 92919001325703) (lf 3457383) (lf 92919001325703) (lf 92919001325703)) (lf 88859811084653856798556166) (lf 56630687883271) (lf 128108608659625)) (node (node (lf 99516071190675) (lf 116558433779736) (lf 99516071190675) (lf 99516071190675)) (lf 3288719399) (lf 7315496973) (lf 1666398938913718322)) (node (node (lf 720660063086346376) (lf 126455112319016) (lf 720660063086346376) (lf 720660063086346376)) (lf 34638307581975) (lf 122610110881943) (lf 3457297))) (node (node (node (lf 4630618117) (lf 3539273) (lf 4630618117) (lf 4630618117)) (node (lf 88521357631641) (lf 14362083414) (lf 88521357631641) (lf 88521357631641)) (lf 11806208975238779502624) (lf 6510321745)) (node (node (lf 42333143965709) (lf 3252619) (lf 42333143965709) (lf 42333143965709)) (lf 1384489) (lf 40136939708425) (lf 909419)) (node (node (lf 17044108140563) (lf 109961632350236) (lf 17044108140563) (lf 17044108140563)) (lf 12819226767) (lf 7449862223) (lf 8389615675)) (node (node (lf 120407194837147) (lf 15772057652) (lf 120407194837147) (lf 120407194837147)) (lf 12819341499) (lf 136903762026649) (lf 3522845))) (node (node (node (lf 4764917767) (lf 3539285) (lf 4764917767) (lf 4764917767)) (node (lf 1351717) (lf 136354743648356) (lf 1351717) (lf 1351717)) (lf 1630403) (lf 15906676933)) (node (node (lf 25840603766799) (lf 3383707) (lf 25840603766799) (lf 25840603766799)) (lf 385069) (lf 8560262142083443769540) (lf 139104127393965)) (node (node (lf 84023517546408279781031942) (lf 109961766567966) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106114751783057) (lf 12396576851988690042896) (lf 1949918)) (node (node (lf 121506840682645) (lf 12885450816) (lf 121506840682645) (lf 121506840682645)) (lf 95509714830349899919622172) (lf 14832853147) (lf 3506473))) (node (node (node (lf 22541666164743) (lf 3440993) (lf 22541666164743) (lf 22541666164743)) (lf 99517413499013) (lf 125907571875973) (lf 127558852591782)) (node (node (lf 114909770817673) (lf 9664462864) (lf 114909770817673) (lf 114909770817673)) (lf 4094009381) (lf 1925325) (lf 16040927441)) (node (node (lf 6715326495144419672198) (lf 14362001443) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3959873587) (lf 1744981) (lf 3260675)) (node (node (lf 86441664369572614550798358) (lf 14362001475) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 9298023808194401632412) (lf 105181121531399715726917660) (lf 3424565)))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 1106053) (lf 1106053)) (node (lf 53328528793617) (lf 13422649416) (lf 53328528793617) (lf 53328528793617)) (lf 12819325087) (lf 122610245099679)) (node (node (lf 92918464454789) (lf 3244397) (lf 92918464454789) (lf 92918464454789)) (lf 127005338443943) (lf 127007486189767) (lf 136904835915945)) (node (node (lf 86321931657349) (lf 126454038577176) (lf 86321931657349) (lf 86321931657349)) (lf 4228243495) (lf 14027432077) (lf 2039989)) (node (node (lf 972865490711134344) (lf 138549740404776) (lf 972865490711134344) (lf 972865490711134344)) (lf 1396149973036613654) (lf 122060287959190) (lf 3277079))) (node (node (node (lf 13221568645) (lf 3260747) (lf 13221568645) (lf 13221568645)) (node (lf 106113677910161) (lf 15772336214) (lf 106113677910161) (lf 106113677910161)) (lf 106115557105825) (lf 106993846205060452603936802)) (node (node (lf 95117487743109) (lf 3473785) (lf 95117487743109) (lf 95117487743109)) (lf 10920940892388331929608) (lf 12101532530700077023300) (lf 1958123)) (node (node (lf 30238650343447) (lf 125354795368476) (lf 30238650343447) (lf 30238650343447)) (lf 1450033) (lf 14027448463) (lf 8389615725)) (node (node (lf 120407194820755) (lf 12214362166) (lf 120407194820755) (lf 120407194820755)) (lf 1548349) (lf 1117012018962530456) (lf 3326241))) (node (node (node (lf 10134560903) (lf 3490135) (lf 10134560903) (lf 10134560903)) (node (lf 55528894308389) (lf 136354877866086) (lf 55528894308389) (lf 55528894308389)) (lf 55531042054213) (lf 57731273252903)) (node (node (lf 96217938927759) (lf 83572547584016) (lf 96217938927759) (lf 96217938927759)) (lf 1433773) (lf 8560262142083443769480) (lf 1958119)) (node (node (lf 100615985504407) (lf 125354929586206) (lf 100615985504407) (lf 100615985504407)) (lf 97318390276241) (lf 14027432137) (lf 15973728446)) (node (node (lf 8117414157133615939724) (lf 117660629778496) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103916399665309) (lf 53332555817045) (lf 3244331))) (node (node (node (lf 22541666164741) (lf 3162467) (lf 22541666164741) (lf 22541666164741)) (lf 1026915284316102788) (lf 7822338331541218279556) (lf 66527500755045)) (node (node (lf 7674638256168252850316) (lf 136349106503696) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7315234829) (lf 1794243) (lf 130857723298000)) (node (node (lf 153933775577110) (lf 16643981347) (lf 153933775577110) (lf 153933775577110)) (lf 1482805) (lf 186922681647172) (lf 3416479)) (node (node (lf 105014031999119) (lf 15301640259) (lf 105014031999119) (lf 105014031999119)) (lf 35738356211759) (lf 139103053717709) (lf 3359031)))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 1597575) (lf 1597575)) (node (lf 53328528777241) (lf 117661971955796) (lf 53328528777241) (lf 53328528777241)) (lf 12819226783) (lf 14967038111)) (node (node (lf 110512261111941) (lf 3244399) (lf 110512261111941) (lf 110512261111941)) (lf 127005875364007) (lf 127008023109831) (lf 15638241449)) (node (node (lf 117108257235077) (lf 138548666662936) (lf 117108257235077) (lf 117108257235077)) (lf 7449600047) (lf 14832738445) (lf 1876181)) (node (node (lf 32437673631771) (lf 13087703092) (lf 32437673631771) (lf 32437673631771)) (lf 12282282134) (lf 119311441764553) (lf 3473689))) (node (node (node (lf 13221666949) (lf 3293521) (lf 13221666949) (lf 13221666949)) (node (lf 106113677861009) (lf 15435874400) (lf 106113677861009) (lf 106113677861009)) (lf 869299194305052832) (lf 55531981545509)) (node (node (lf 112711552868493) (lf 3219847) (lf 112711552868493) (lf 112711552868493)) (lf 128104447385737) (lf 12101532530700077006856) (lf 13429720636300764741676)) (node (node (lf 47832447000599) (lf 136349911810076) (lf 47832447000599) (lf 47832447000599)) (lf 35737416605737) (lf 16040845519) (lf 8389501021)) (node (node (lf 981886983952621714) (lf 117659958689846) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738221977645) (lf 6376104027) (lf 3326245))) (node (node (node (lf 11208351879) (lf 3244381) (lf 11208351879) (lf 11208351879)) (node (lf 88255274378863047984037892) (lf 16912449643) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 55531042021381) (lf 13208337187768711561254)) (node (node (lf 927837190414786694) (lf 98965710602256) (lf 927837190414786694) (lf 927837190414786694)) (lf 1925295) (lf 745551) (lf 1958063)) (node (node (lf 118209782161559) (lf 136350046027806) (lf 118209782161559) (lf 118209782161559)) (lf 11879686289) (lf 941365585509941392) (lf 8120967233)) (node (node (lf 34636831121435) (lf 12885778496) (lf 34636831121435) (lf 34636831121435)) (lf 139101174472885) (lf 53332555767885) (lf 3440943))) (node (node (node (lf 40133852274697) (lf 3391845) (lf 40133852274697) (lf 40133852274697)) (lf 30239724216359) (lf 47834058006599) (lf 66527500754985)) (node (node (lf 1812127763) (lf 10200834072) (lf 1812127763) (lf 1812127763)) (lf 12684992677) (lf 5436448837) (lf 130857454665904)) (node (node (lf 88520954929301) (lf 105564391079976) (lf 88520954929301) (lf 88520954929301)) (lf 169328817643570) (lf 990910679573102740) (lf 3490055)) (node (node (lf 8191210140627843104918) (lf 1925187) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11732417495893935505438) (lf 995415378645057692) (lf 3522871)))) (node (node (node (node (lf 872488965) (lf 3408201) (lf 872488965) (lf 872488965)) (node (lf 53328528744465) (lf 14227955796) (lf 53328528744465) (lf 53328528744465)) (lf 4362592289) (lf 6510338141)) (node (node (lf 110512261243017) (lf 3359091) (lf 110512261243017) (lf 110512261243017)) (lf 1035927981531660455) (lf 8486430125394151096454) (lf 15638012073)) (node (node (lf 7822230220957885309074) (lf 98966515908636) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 16040468655) (lf 6376005711) (lf 25233924200)) (node (node (lf 10404369013426501156891) (lf 12080382004) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4228358203) (lf 119311441666201) (lf 3326235))) (node (node (node (lf 1543577607) (lf 3391829) (lf 1543577607) (lf 1543577607)) (node (lf 303139) (lf 16912449632) (lf 303139) (lf 303139)) (lf 581699) (lf 13134568226422340206628)) (node (node (lf 918820095555379332) (lf 3391869) (lf 918820095555379332) (lf 918820095555379332)) (lf 8560081976655523119240) (lf 128106595147913) (lf 15906676909)) (node (node (lf 30238650327047) (lf 100066161770526) (lf 30238650327047) (lf 30238650327047)) (lf 11215841098488869093392) (lf 53331750412361) (lf 14020088513050138345532)) (node (node (lf 10478164998020239958042) (lf 12214689846) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 33538661785629) (lf 6376087579) (lf 3326247))) (node (node (node (lf 13356032135) (lf 3211615) (lf 13356032135) (lf 13356032135)) (lf 125905692598437) (lf 117111747322053) (lf 128108608413863)) (node (node (lf 26939175837705) (lf 13087408144) (lf 26939175837705) (lf 26939175837705)) (lf 3288703013) (lf 12175328519692063703106) (lf 16040714415)) (node (node (lf 100615985488007) (lf 12214255651) (lf 100615985488007) (lf 100615985488007)) (lf 12953460881) (lf 6107619411) (lf 3187075)) (node (node (lf 34636696870935) (lf 13422362691) (lf 34636696870935) (lf 34636696870935)) (lf 103915996946589) (lf 68725987057693) (lf 3277107))) (node (node (node (lf 79791760605864921497911300) (lf 3539301) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 56627600613383) (lf 47833655336967) (lf 57731139051561)) (node (node (lf 10134659219) (lf 105563317338136) (lf 10134659219) (lf 10134659219)) (lf 15906349229) (lf 6241755205) (lf 1007667)) (node (node (lf 119307280507017) (lf 116559507521576) (lf 119307280507017) (lf 119307280507017)) (lf 103915996881045) (lf 1540282755446358038) (lf 3326217)) (node (node (lf 18144022470681) (lf 16644595832) (lf 18144022470681) (lf 18144022470681)) (lf 106115691372719) (lf 53332690001999) (lf 3326269))))) (node (node (node (node (node (lf 548869) (lf 3522881) (lf 548869) (lf 548869)) (node (lf 35736342749209) (lf 13422559304) (lf 35736342749209) (lf 35736342749209)) (lf 12953575583) (lf 12913153249393756454942)) (node (node (lf 110511187370119) (lf 3506535) (lf 110511187370119) (lf 110511187370119)) (lf 88859811120685952352403462) (lf 98530627489893313900199942) (lf 16712016103)) (node (node (lf 117108257235091) (lf 117657945423896) (lf 117108257235091) (lf 117108257235091)) (lf 4228259887) (lf 14027432133) (lf 2072825)) (node (node (lf 7969714099905612644488) (lf 11275165736) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1396149973036711974) (lf 119311441649815) (lf 3522833))) (node (node (node (lf 4630814725) (lf 3162443) (lf 4630814725) (lf 4630814725)) (node (lf 88521357631633) (lf 125358687682646) (lf 88521357631633) (lf 88521357631633)) (lf 106115691421873) (lf 6510321697)) (node (node (lf 9887797121270329483268) (lf 3375481) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 22542605918217) (lf 44535120453641) (lf 876643)) (node (node (lf 30238247673875) (lf 116558702215196) (lf 30238247673875) (lf 30238247673875)) (lf 16040583343) (lf 14027448519) (lf 8255135803)) (node (node (lf 102814874558611) (lf 136351522422836) (lf 102814874558611) (lf 102814874558611)) (lf 12685107355) (lf 136903761928345) (lf 3359007))) (node (node (node (lf 4765048839) (lf 3359063) (lf 4765048839) (lf 4765048839)) (node (lf 29140078370853) (lf 138553766936676) (lf 29140078370853) (lf 29140078370853)) (lf 1613893) (lf 130307497435301)) (node (node (lf 43432789811215) (lf 3211649) (lf 43432789811215) (lf 43432789811215)) (lf 483373) (lf 7969930299079227113608) (lf 9298226494919463764140)) (node (node (lf 100615582834835) (lf 116558836432926) (lf 100615582834835) (lf 100615582834835)) (lf 12953460911) (lf 12396644407632502292496) (lf 1949886)) (node (node (lf 121506840682637) (lf 13087801408) (lf 121506840682637) (lf 121506840682637)) (lf 106115557187765) (lf 14967070875) (lf 3522857))) (node (node (node (lf 40133852209159) (lf 3490145) (lf 40133852209159) (lf 40133852209159)) (lf 125906229502117) (lf 125908377247941) (lf 1071984270166769830)) (node (node (lf 6493974569610265067656) (lf 125353990062096) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3020201997) (lf 1695939) (lf 16040927409)) (node (node (lf 7895918115861830975622) (lf 786467) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3691405331) (lf 1531274456545771588) (lf 3293443)) (node (node (lf 86441664369572614550765582) (lf 14362894422) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 9298010295745849426076) (lf 139103053766869) (lf 3473717)))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 1204357) (lf 1204357)) (node (lf 53330676293663) (lf 15772221512) (lf 53330676293663) (lf 53330676293663)) (lf 105015642808479) (lf 14967070879)) (node (node (lf 110510650499205) (lf 3309933) (lf 110510650499205) (lf 110510650499205)) (lf 100616656707719) (lf 127008023060679) (lf 128108608430249)) (node (node (lf 99516339658901) (lf 10201423896) (lf 99516339658901) (lf 99516339658901)) (lf 3154436111) (lf 14832738501) (lf 2072805)) (node (node (lf 972865490711117960) (lf 100067638165556) (lf 972865490711117960) (lf 972865490711117960)) (lf 11437260579116744491030) (lf 118761685827734) (lf 3375385))) (node (node (node (lf 11074117765) (lf 3293515) (lf 11074117765) (lf 11074117765)) (node (lf 88521223381137) (lf 136353804124246) (lf 88521223381137) (lf 88521223381137)) (lf 869299194305052832) (lf 1876069)) (node (node (lf 112709673787525) (lf 3506553) (lf 112709673787525) (lf 112709673787525)) (lf 10920940892388331913224) (lf 12101424440460528091144) (lf 1941613)) (node (node (lf 47830836387863) (lf 126454307012636) (lf 47830836387863) (lf 47830836387863)) (lf 35737416622121) (lf 14966972615) (lf 8389615709)) (node (node (lf 837756402579759250) (lf 13087719478) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738222026805) (lf 1117012018962432152) (lf 3178789))) (node (node (node (lf 11208302727) (lf 3539287) (lf 11208302727) (lf 11208302727)) (node (lf 55528088969221) (lf 138553901154406) (lf 55528088969221) (lf 55528088969221)) (lf 46734143692805) (lf 13208364209916567371846)) (node (node (lf 113810124972175) (lf 85771570872336) (lf 113810124972175) (lf 113810124972175)) (lf 1532077) (lf 8560262142083443753096) (lf 16040911055)) (node (node (lf 118208171548823) (lf 126454441230366) (lf 118208171548823) (lf 118208171548823)) (lf 11879686313) (lf 114912724066449) (lf 8389599329)) (node (node (lf 8117414157133615890572) (lf 12885688384) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100906021021) (lf 68725987057755) (lf 3260715))) (node (node (node (lf 40133852209157) (lf 3309923) (lf 40133852209157) (lf 40133852209157)) (lf 1026919682362613892) (lf 8412634141899923931268) (lf 57731273498697)) (node (node (lf 7674638256168252850312) (lf 138548129792016) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879686309) (lf 1925339) (lf 130857723297968)) (node (node (lf 153933305790472) (lf 16912449571) (lf 153933305790472) (lf 153933305790472)) (lf 33538661834789) (lf 1531274456545771588) (lf 3514795)) (node (node (lf 122606218043535) (lf 15302418532) (lf 122606218043535) (lf 122606218043535)) (lf 35738356211743) (lf 121510330736797) (lf 3408183)))) (node (node (node (node (lf 1597587) (lf 3227975) (lf 1597587) (lf 1597587)) (node (lf 53328528777233) (lf 14227865684) (lf 53328528777233) (lf 53328528777233)) (lf 7084410014100092207262) (lf 14966972575)) (node (node (lf 92919001391241) (lf 3285391) (lf 92919001391241) (lf 92919001391241)) (lf 127005338427527) (lf 127007486173319) (lf 136904835899561)) (node (node (lf 117110136316053) (lf 86871887822876) (lf 117110136316053) (lf 117110136316053)) (lf 91277957943850287122137102) (lf 15906480269) (lf 1876149)) (node (node (lf 50029859676187) (lf 109963242962996) (lf 50029859676187) (lf 50029859676187)) (lf 104465886920854) (lf 136903762043093) (lf 3490073))) (node (node (node (lf 13221798021) (lf 3342673) (lf 13221798021) (lf 13221798021)) (node (lf 725166411895472272) (lf 876640) (lf 725166411895472272) (lf 725166411895472272)) (lf 106115624206496) (lf 59930430971973)) (node (node (lf 95118293049477) (lf 3277179) (lf 95118293049477) (lf 95118293049477)) (lf 128104984289417) (lf 114912455614661) (lf 13429788191944845393964)) (node (node (lf 30238650327059) (lf 138548935098396) (lf 30238650327059) (lf 30238650327059)) (lf 26941055115281) (lf 14966972559) (lf 8389500989)) (node (node (lf 1286173) (lf 12214599734) (lf 1286173) (lf 1286173)) (lf 35738221977629) (lf 8255152219) (lf 3211559))) (node (node (node (lf 13355835527) (lf 3277149) (lf 13355835527) (lf 13355835527)) (node (lf 88255274414894044026257412) (lf 16913358972) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 97926090784102505085681668) (lf 13208364209916567142438)) (node (node (lf 927837191354318991) (lf 100065222246416) (lf 927837191354318991) (lf 927837191354318991)) (lf 1925307) (lf 876623) (lf 16040714415)) (node (node (lf 100615985488019) (lf 138549069316126) (lf 100615985488019) (lf 100615985488019)) (lf 106114751733905) (lf 5839167571) (lf 211114555015232)) (node (node (lf 34636831121431) (lf 15772155968) (lf 34636831121431) (lf 34636831121431)) (lf 106115557073053) (lf 68725987057749) (lf 3178801))) (node (node (node (lf 40134926016521) (lf 3424613) (lf 40134926016521) (lf 40134926016521)) (lf 56628003282983) (lf 56630151028807) (lf 57731273269289)) (node (node (lf 3422740499) (lf 92369177608216) (lf 3422740499) (lf 3422740499)) (lf 11611185293) (lf 6241787981) (lf 129757943038128)) (node (node (lf 119307280507029) (lf 11274838056) (lf 119307280507029) (lf 119307280507029)) (lf 169328347856932) (lf 1761367) (lf 3522823)) (node (node (lf 8191210140627843072142) (lf 1597547) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115691405495) (lf 1135028616763637916) (lf 3178813)))) (node (node (node (node (lf 2483101701) (lf 3424585) (lf 2483101701) (lf 2483101701)) (node (lf 53330676293657) (lf 15772319828) (lf 53330676293657) (lf 53330676293657)) (lf 35738221944865) (lf 53332690051105)) (node (node (lf 1155085) (lf 3391859) (lf 1155085) (lf 1155085)) (lf 1035923583082487942) (lf 8486466157489704943750) (lf 136904835670185)) (node (node (lf 7822230220957683957892) (lf 100066027552796) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819226791) (lf 7449747535) (lf 16712016089)) (node (node (lf 10404369013426501148690) (lf 125356405981236) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 8254890043) (lf 136903762043033) (lf 3391773))) (node (node (node (lf 2617319431) (lf 3424597) (lf 2617319431) (lf 2617319431)) (node (lf 319523) (lf 126459138850916) (lf 319523) (lf 319523)) (lf 680003) (lf 13134550210374361710628)) (node (node (lf 918828891648401540) (lf 3416479) (lf 918828891648401540) (lf 918828891648401540)) (lf 1044928033423917192) (lf 119311039013061) (lf 16980484301)) (node (node (lf 47832447049751) (lf 105563719991326) (lf 47832447049751) (lf 47832447049751)) (lf 11215908654132681342992) (lf 53331750412305) (lf 16980484317)) (node (node (lf 10478164998020038606860) (lf 15772074038) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 68723570810925) (lf 6107586587) (lf 3375401))) (node (node (node (lf 7305658333200028598407) (lf 3318163) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 99517145063557) (lf 125907840344261) (lf 131407143297191)) (node (node (lf 44531361882121) (lf 109960827043856) (lf 44531361882121) (lf 44531361882121)) (lf 4094042157) (lf 1695949) (lf 16040960233)) (node (node (lf 118208171532423) (lf 12885426211) (lf 118208171532423) (lf 118208171532423)) (lf 3691421747) (lf 5839151123) (lf 3195139)) (node (node (lf 52228882915351) (lf 13423370312) (lf 52228882915351) (lf 52228882915351)) (lf 139100905971869) (lf 68725718556749) (lf 3309875))) (node (node (node (lf 84122371432583) (lf 3359079) (lf 84122371432583) (lf 84122371432583)) (lf 56628540203047) (lf 56629748359175) (lf 66527500509225)) (node (node (lf 10403111059) (lf 10201096216) (lf 10403111059) (lf 10403111059)) (lf 15906218125) (lf 7315497029) (lf 811091)) (node (node (lf 88520954912905) (lf 117659019165736) (lf 88520954912905) (lf 88520954912905)) (lf 103366241058964) (lf 1540278906820018198) (lf 3178765)) (node (node (lf 18144022470673) (lf 16912449603) (lf 18144022470673) (lf 18144022470673)) (lf 106115691372703) (lf 53332690001951) (lf 3277119))))) (node (node (node (node (node (lf 155655) (lf 3547567) (lf 155655) (lf 155655)) (node (lf 53328528793625) (lf 125357748158536) (lf 53328528793625) (lf 53328528793625)) (lf 105015911309471) (lf 12913148743045081579550)) (node (node (lf 110512261111943) (lf 3539303) (lf 110512261111943) (lf 110512261111943)) (lf 100617059377319) (lf 98531217785703672605851654) (lf 15638257865)) (node (node (lf 99516339626131) (lf 10201333784) (lf 99516339626131) (lf 99516339626131)) (lf 3288719375) (lf 14832771277) (lf 2040037)) (node (node (lf 972865490711134356) (lf 15771959336) (lf 972865490711134356) (lf 972865490711134356)) (lf 1396149973036711958) (lf 122609976533143) (lf 3490067))) (node (node (node (lf 10000343173) (lf 3195211) (lf 10000343173) (lf 10000343173)) (node (lf 106113677910173) (lf 126458199326806) (lf 106113677910173) (lf 106113677910173)) (lf 106115691421857) (lf 12986944728738600452128)) (node (node (lf 9887797121271134789636) (lf 3408249) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 10920940892388331929636) (lf 57729259986953) (lf 1007723)) (node (node (lf 47830433718291) (lf 117658213859356) (lf 47830433718291) (lf 47830433718291)) (lf 16040452239) (lf 14966989007) (lf 13946297033705294348346)) (node (node (lf 120407060603027) (lf 138550545711156) (lf 120407060603027) (lf 120407060603027)) (lf 12819325083) (lf 1117012018962530504) (lf 3440927))) (node (node (node (lf 79187223900077411688054791) (lf 3408215) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 55528357437477) (lf 15435915366) (lf 55528357437477) (lf 55528357437477)) (lf 46734412161093) (lf 1062977070777794724)) (node (node (lf 43432789794823) (lf 3244417) (lf 43432789794823) (lf 43432789794823)) (lf 876603) (lf 8560226109437932765320) (lf 1957999)) (node (node (lf 118207768879251) (lf 117658348077086) (lf 118207768879251) (lf 118207768879251)) (lf 11879702673) (lf 14027448521) (lf 1818814)) (node (node (lf 6936696433977169445004) (lf 109964048269376) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557187741) (lf 122060556427418) (lf 3162411))) (node (node (node (lf 40134925950983) (lf 3514795) (lf 40134925950983) (lf 40134925950983)) (lf 125906229436549) (lf 117111747289221) (lf 130857387475110)) (node (node (lf 7674566190327676371080) (lf 126453501706256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7315234853) (lf 1794255) (lf 16040730801)) (node (node (lf 1253401) (lf 15301640227) (lf 1253401) (lf 1253401)) (lf 3959840787) (lf 1531274456545771588) (lf 3326211)) (node (node (lf 88521357615255) (lf 786499) (lf 88521357615255) (lf 88521357615255)) (lf 1564735) (lf 121510733455517) (lf 3506485)))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 1597573) (lf 1597573)) (node (lf 18143888220177) (lf 136352864600136) (lf 18143888220177) (lf 18143888220177)) (lf 12819292335) (lf 14967038159)) (node (node (lf 92919001325701) (lf 3342701) (lf 92919001325701) (lf 92919001325701)) (lf 127005875314855) (lf 118210990497927) (lf 16712016101)) (node (node (lf 117108525703317) (lf 15771828248) (lf 117108525703317) (lf 117108525703317)) (lf 7449468967) (lf 15906480325) (lf 2072789)) (node (node (lf 1269787) (lf 105565196386356) (lf 1269787) (lf 1269787)) (lf 12752183462) (lf 999917878962077846) (lf 3408153))) (node (node (node (lf 13221601413) (lf 3342667) (lf 13221601413) (lf 13221601413)) (node (lf 106113677893785) (lf 138552827412566) (lf 106113677893785) (lf 106113677893785)) (lf 106115624304816) (lf 59930162520133)) (node (node (lf 95118293082253) (lf 3539321) (lf 95118293082253) (lf 95118293082253)) (lf 128104447402149) (lf 12101532526851584983048) (lf 68726792429645)) (node (node (lf 30238247673863) (lf 10469859356) (lf 30238247673863) (lf 30238247673863)) (lf 26941189333009) (lf 16040714439) (lf 68727732019293)) (node (node (lf 981871590655615122) (lf 109963377180726) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064504349) (lf 1117012018828214424) (lf 3227941))) (node (node (node (lf 13355786375) (lf 3490139) (lf 13355786375) (lf 13355786375)) (node (lf 55528894341157) (lf 16643981419) (lf 55528894341157) (lf 55528894341157)) (lf 55530236715013) (lf 13208364209916567371814)) (node (node (lf 96217938911367) (lf 86871082516496) (lf 96217938911367) (lf 96217938911367)) (lf 1925293) (lf 647245) (lf 16040911023)) (node (node (lf 100615582834823) (lf 10604077086) (lf 100615582834823) (lf 100615582834823)) (lf 106114751766673) (lf 14027432081) (lf 8389599297)) (node (node (lf 1302559) (lf 125357211287616) (lf 1302559) (lf 1302559)) (lf 106115557138605) (lf 68725718605909) (lf 3309867))) (node (node (node (lf 40134925950981) (lf 3342691) (lf 40134925950981) (lf 40134925950981)) (lf 1026919682631049348) (lf 8412670172895966150788) (lf 57731273498665)) (node (node (lf 7674638256168252833928) (lf 85772107743256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685025453) (lf 1053962173398220994) (lf 1071986469257216176)) (node (node (lf 1261025489527685128) (lf 98967321215016) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1387141674136125476) (lf 186923151433796) (lf 3547567)) (node (node (lf 122608365592719) (lf 15435874371) (lf 122608365592719) (lf 122608365592719)) (lf 34638576148511) (lf 139103053717661) (lf 3473719)))) (node (node (node (node (lf 106662426886276) (lf 3342663) (lf 106662426886276) (lf 106662426886276)) (node (lf 53330676293661) (lf 125358553464916) (lf 53330676293661) (lf 53330676293661)) (lf 1581121) (lf 1004422578034032798)) (node (node (lf 110511187435657) (lf 3342703) (lf 110511187435657) (lf 110511187435657)) (lf 127005875298439) (lf 127008023044231) (lf 16712016073)) (node (node (lf 99516339626117) (lf 10469269532) (lf 99516339626117) (lf 99516339626117)) (lf 11879702695) (lf 8707854109071898083468) (lf 1745077)) (node (node (lf 50029859659795) (lf 116560312827956) (lf 50029859659795) (lf 50029859659795)) (lf 104465886920854) (lf 119311441764505) (lf 3522841))) (node (node (node (lf 7231862348606289805445) (lf 3342675) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 864779649745649816) (lf 1925216) (lf 864779649745649816) (lf 864779649745649816)) (lf 106115489988768) (lf 57731139018789)) (node (node (lf 112711552835717) (lf 3309947) (lf 112711552835717) (lf 112711552835717)) (lf 792726454291169416) (lf 119311039013063) (lf 16980484325)) (node (node (lf 47830836371475) (lf 92369580261406) (lf 47830836371475) (lf 47830836371475)) (lf 35737416572945) (lf 16040714383) (lf 8389369917)) (node (node (lf 51131384569883) (lf 125356540198966) (lf 51131384569883) (lf 51131384569883)) (lf 68723839311925) (lf 6241869851) (lf 3227943))) (node (node (node (lf 11208417415) (lf 3293533) (lf 11208417415) (lf 11208417415)) (node (lf 99517413531813) (lf 138555109113976) (lf 99517413531813) (lf 99517413531813)) (lf 97926681079912863791333380) (lf 131407277777095)) (node (node (lf 927837191354310790) (lf 105562780467216) (lf 927837191354310790) (lf 927837191354310790)) (lf 128655344124076) (lf 745539) (lf 16040911055)) (node (node (lf 118208171532435) (lf 11274616867) (lf 118208171532435) (lf 118208171532435)) (lf 12953460905) (lf 6107603027) (lf 211114554818624)) (node (node (lf 52229017165847) (lf 136352327729216) (lf 52229017165847) (lf 52229017165847)) (lf 139101174472877) (lf 53332555767837) (lf 3211569))) (node (node (node (lf 40134926082057) (lf 3457381) (lf 40134926082057) (lf 40134926082057)) (lf 30239321546759) (lf 43435608825863) (lf 66527500738633)) (node (node (lf 5570224147) (lf 98966247473176) (lf 5570224147) (lf 5570224147)) (lf 15906218149) (lf 7315529805) (lf 1007715)) (node (node (lf 88520954929289) (lf 13087604776) (lf 88520954929289) (lf 88520954929289)) (lf 1387141674136125476) (lf 52232641372183) (lf 3178761)) (node (node (lf 8191210140077751713934) (lf 1925315) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 106115691405471) (lf 1826911) (lf 3277117)))) (node (node (node (node (lf 4630585349) (lf 3457353) (lf 4630585349) (lf 4630585349)) (node (lf 53330676293649) (lf 136353669906516) (lf 53330676293649) (lf 53330676293649)) (lf 4362575921) (lf 6510338129)) (node (node (lf 15944059559941) (lf 3506547) (lf 15944059559941) (lf 15944059559941)) (lf 1035927981128999046) (lf 1646665) (lf 9150634525732254580904)) (node (node (lf 7822230220957885309060) (lf 105563585773596) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11745419407) (lf 6375989319) (lf 16712007896)) (node (node (lf 87421711769747) (lf 126455917625396) (lf 87421711769747) (lf 87421711769747)) (lf 4228341787) (lf 136903762026697) (lf 3440925))) (node (node (node (lf 4764803079) (lf 3473749) (lf 4764803079) (lf 4764803079)) (node (lf 417827) (lf 15301697636) (lf 417827) (lf 417827)) (lf 811075) (lf 13134568224772871192612)) (node (node (lf 918828892453732493) (lf 3441021) (lf 918828892453732493) (lf 918828892453732493)) (lf 1044931881915957384) (lf 114912455598217) (lf 16980484269)) (node (node (lf 47832446984199) (lf 10603749406) (lf 47832446984199) (lf 47832446984199)) (lf 106114751783081) (lf 53331750395977) (lf 139104060407996)) (node (node (lf 10478164998020239958028) (lf 136351656640566) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 68723570810909) (lf 104576584825608357357961242) (lf 3408169))) (node (node (node (lf 1122313) (lf 3375457) (lf 1122313) (lf 1122313)) (lf 125906229469349) (lf 112713432342661) (lf 130857454854342)) (node (node (lf 82209907429028706310520840) (lf 116557896908816) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 3288702989) (lf 1679555) (lf 16040960209)) (node (node (lf 118209782210711) (lf 13422362659) (lf 118209782210711) (lf 118209782210711)) (lf 3959857203) (lf 6107586579) (lf 3227907)) (node (node (lf 52231030431767) (lf 14227767363) (lf 52231030431767) (lf 52231030431767)) (lf 139100905906333) (lf 51132995575837) (lf 3375413))) (node (node (node (lf 92918464454791) (lf 3408231) (lf 92918464454791) (lf 92918464454791)) (lf 56628540137479) (lf 56630687948871) (lf 15638257893)) (node (node (lf 84672462880915) (lf 13087473688) (lf 84672462880915) (lf 84672462880915)) (lf 8707709976289488437388) (lf 5167947789) (lf 811059)) (node (node (lf 119307817394325) (lf 11275075624) (lf 119307817394325) (lf 119307817394325)) (lf 1499191) (lf 1540282755446259734) (lf 3244301)) (node (node (lf 35736342749213) (lf 16913031292) (lf 35736342749213) (lf 35736342749213)) (lf 12953575607) (lf 53332689936415) (lf 3326271))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15e2393c6a70e4d 0x17ec2bc4a5988f2 0x9741be4a5b88fe 0x15542bd4a5d822e) (w 0xfe420182d694bf 0x298e45e887294c3 0x1e343b888450afd 0x299e2fe8a6582de)) (q (w 0xdca534c5fd0afd 0x183c2c44a6b86ba 0x29be461884494db 0x1bfc1c44a719032) (w 0x230c3f54a738ca6 0xe1c53bc78d14eb 0x22ea53cc35d02d6 0xc841cb48bb917a))) (q (q (w 0xf7c16b840f0e8a 0x5aa53dc73f079a 0x29bc3c64a7d8266 0x15ea540c57b14ff) (w 0xd741c34a838e02 0x15a2543c13d150b 0x5342c54a898aaa 0x29a60968a689517)) (q (w 0x2672546c705134d 0x295a547c9a70d6e 0x2a4e3858a918e22 0xfde1fb840105ad) (w 0x1932200c2290315 0x16945004a958c52 0x168450f4a978b46 0x240a54cca97141e)))) (q (q (q (w 0x2a6448889010b3e 0x28e42d28a049533 0x1e7254ec9071537 0x230c41c479d917a) (w 0x22a43cf4a9f908a 0xdbe1b781bf0fc6 0xca2550c8bd1005 0x8a44a44aa38da6)) (q (w 0x2a9e20281f0954b 0x15e4554ca9f0ad5 0x226c3814aab8aaa 0x168450a489b8ee2) (w 0x22a43f14aad940a 0x28142cd8a228fc7 0x2ac6247805c955f 0x184c559c4050e8d))) (q (q (w 0x220c44c8848956b 0x2ae653a87de956f 0x1b2c3a24abb870a 0x253455fc3ff157b) (w 0x10441ca4ac19276 0x2b1634e871e9587 0xe42563c6fd0c79 0x22f441d4ac98822)) (q (w 0x159c566c8611597 0x21922b3c5550c4e 0x2a843f0486590ce 0x2b244d44aa18846) (w 0x1dac3f08374959f 0x2b4e246858c95a3 0x1e7c41ec8a91079 0x2b5e0df856d15ab))))) (q (q (q (q (w 0x189a553c229154d 0x2b662b78acd959a 0x2b6e309848f0b1d 0x245256ec66b1461) (w 0x88c0f84adf845e 0x2b8e34b871e95c3 0x16de2dd85b70c4d 0x26922ddc34905ad)) (q (w 0x2982572c9950b4a 0xc341c24ae7943a 0x116c2b943118622 0x2bae1ab843695d3) (w 0xdd2576c7eb0709 0x1c2c5464aef86ba 0x269408a8a1e95e3 0x2bd635b873e95e7))) (q (q (w 0x287a3d0c76d0f41 0x2be63828af78e1e 0x2bee388870f132d 0x136c3e7885d1059) (w 0x1b4c16b4afd8592 0x1c144d24aff8d56 0xe4a581c7111603 0x1c2c4ca4b05851a)) (q (w 0xd5c2174b07941e 0x2c2e24780169613 0x2c3635b86d30dd9 0x2c3e11484050869) (w 0x1f4616487690fa1 0x229a55dcabb15dd 0x24d2588c7e1117a 0xd7455d4b138e22)))) (q (q (q (w 0xff414683949577 0x2c5e37f863c962b 0x132a545c6131515 0xb5a58cc4c90a0a) (w 0x22f43f04b1b85da 0x27ee4fd8016963b 0x2c7e2f886bd0e7d 0x2c8642088670fcd)) (q (w 0x2c962b58b2386ea 0x16945164b2786ba 0x16745014b298b36 0x20fa594cb29141e) (w 0x15ac595c8771132 0xa1c1ca4b2d8c7a 0x2cc620482d6965f 0x15b2599c71f1221))) (q (q (w 0x210259ac3770e02 0x17544894b3790ce 0x2c2e2218b0a9673 0x273259dc3570581) (w 0x88c4a44b3d845e 0x2d06356873e967f 0x15ac5a1cacb114d 0x2d1e461887c968b)) (q (w 0x2d2e3298b4990e2 0x15aa5a6c6b70dd9 0x1f3c1644b4f8e02 0x2d460d385c68f9f) (w 0xb025a9c34d0581 0x10d25aac34904ae 0xd3437a4b5786ae 0x1dac3f64b598d7e)))))) (q (q (q (q (q (w 0x2bbc1ae87e1070e 0x25064a0801696b7 0x1bb25aec5db037d 0x1a6c1608b5f85ee) (w 0x1a6c1ab82be96c3 0x8bc1ec843696c7 0x2d9e45488be96cb 0x632574c5ed15d1)) (q (w 0x152c2664b698216 0xdca5b6c45b16d7 0x8344784b6f8e02 0x2076454881c96e3) (w 0x1d7a5b9c0751195 0x243e58b759146 0x245ba882896ef 0x941544b7589b6))) (q (q (w 0x2dee1ae837096f3 0x206a5bec8a31051 0x171a5bfc83b117a 0xe125c0c1a30bd2) (w 0xf7c16b4b8386ba 0x92c31e4b85879a 0x1d9e3b48766970f 0x136c3be88b11049)) (q (w 0x159437e86388ed3 0x1dae3b5883b10e6 0x1fc4439c8671095 0x2e2e12582a69713) (w 0x1bb25c6c5d70ad1 0x19ec31e4b8f8d5a 0xfd42184b918496 0x160425b84989727)))) (q (q (q (w 0x29841a886f31666 0x16c221875111f6 0x1d0c3a2852d121e 0x244c32e865b0e32) (w 0x1fc41c54b338e0a 0x4cc2bc884b0eda 0x17dc23889990aaa 0x160438f476d87ce)) (q (w 0x1c2c4c6876d1097 0x271a3b6c65b04e2 0x26a25cac9cf0896 0x196c4254b978ea2) (w 0x1fac1f38b829097 0x2e5a5ccc8390ee2 0x26cc534893b080a 0x20e43b888451732))) (q (q (w 0x1c7c25c82c0972f 0x90c4e58a610692 0x1f7c5358375076e 0x26cc1c287eb0ee2) (w 0x15a438085551456 0x11c42218499172e 0x212c1f3852d0baa 0x9c418e82990eda)) (q (w 0x10ca3b6c65b00b6 0x15542bc484b8756 0x19743b68744972f 0x1db632e87431666) (w 0x1baa5ccc6c10dd5 0xb5c5cdc6f305e2 0x185c25b84ed173b 0x160420484110b52))))) (q (q (q (q (w 0x1c7c3a187450a5a 0x196c2b1876d0526 0x16043a142938cba 0x2e6c362476d8e3e) (w 0x1c1c25b8b9b8dd6 0x126427084ed0e3e 0x110c3a1852d0c2e 0x2e642774b9f80b6)) (q (w 0x1c2425b8a1d05ae 0x14b430684990e3e 0xc745cf840b0e86 0x15d4394805b0886) (w 0xa4c32e865b0e8a 0x2e7e3848a129733 0x196c1498b990eda 0x2e241c442938cba))) (q (q (w 0x4cc1ae857f1733 0x2e8e29286f29743 0x2082533c12d14cd 0x1f0e3e1882190ce) (w 0xfda3cbc76f0f2d 0x89c21b843507aa 0x2e9e2258564974b 0x2241ec83d117d)) (q (w 0x2bb23afc7610ebe 0x2dfc25647618ee2 0xc5c21748bf8ade 0x154c3754aed863a) (w 0x2eae38085689753 0x14e43754bad86ea 0x1bcc28486c4975f 0x6840f94bb18dda)))) (q (q (q (w 0x2ed6038816e9767 0x2ede4ca844b1339 0x26ba5dcc7d1112d 0x1f125ddc9b70896) (w 0x1dbc3f947c58ede 0x2ef60d081ca8fe7 0x281a3b7c76f0fd1 0xb223f4c453089a)) (q (w 0x1f2c1644b7796ee 0x2efe37f83848f97 0x136a5e0c077095d 0xf1416b48299052) (w 0xf6c1e582d69787 0x2f164ea891f0797 0x68e30681a30b8d 0x1db25e3c05f02e1))) (q (q (w 0x1e3a5e4c65d0cb6 0x206a3f0c7e1117a 0x141c3754bcb94c6 0x2f3e41084aa979b) (w 0x207a5e8ca630f7d 0x2f4e3c9881f9132 0x234603b807311a1 0x2f5610e8213123d)) (q (w 0x1e3a5ebca7702dd 0x1d640044bd99596 0xd6c5d247598eb6 0x2bc41258a448eb7) (w 0x29bc3ef4bdb8e0e 0x1f0644c87c097bb 0x17dc3a44bdf8f26 0x1974238857917c3))))))) (q (q (q (q (q (q (w 0x2f9653f857c97c7 0x2f9e2aa813314fa 0x29a44aa841117c5 0x8745f389c10aaa) (w 0x2e642be4be388e2 0x2fae099835d17d3 0x27644aa83fd0861 0x2fb60fc821d040e)) (q (w 0x2fbe1c8841112a9 0x5ac5f8c121025a 0x1f7c1bc83ab17da 0x2fb642287710f1a) (w 0x27645f9c3ff0e89 0x262c5ed8bed17c6 0x2bc45f589c1051e 0x9c42388a2f0aaa))) (q (q (w 0x2cce5e48b330cba 0x5aa5e4c76f06e9 0x15a25f1c56917b2 0x8fc1ba4beb97b2) (w 0xa4c5994bed8476 0x2fd6115842c9667 0x1e42533c20714cd 0x15545f147919152)) (q (w 0x2fe6096893a97ef 0xdd2599c7051665 0xe225fdc1710fc2 0x1c042be4bfd86ba) (w 0x300603b816e97ff 0xaa2149c2931441 0xe22601c24b0cf6 0xa4a3b8c7710fd6)))) (q (q (q (w 0x3aa149c7051666 0x2f4c0b74b33815e 0x301e1a980ea980b 0x3fa604c0771805) (w 0x25ca605c109033e 0xa4a606c9a9051e 0x230c40c42938e12 0x12642968742981f)) (q (w 0x16c221871f0b3a 0x3046149865d0cb6 0x196c14985a50e3d 0x230c3de42939822) (w 0x1c7a3f5c7eb1823 0xfb45c14c138b3a 0xe345c4857c982b 0x305e40c84aa9713))) (q (q (w 0x25125e1c3cf1785 0x2ae41b94c19827a 0xc742048b9c9837 0x2e844da4b9d946e) (w 0x2a74511899b173a 0x14b424c849f096e 0x1c2c3a287430bee 0x1c64138871f0eda)) (q (w 0x196c02d844308e2 0x21c232dc2930cba 0x52c1c8476d9186 0x307637f863a973b) (w 0x14243764c1f86ea 0xc7c06b4c218de6 0x308e03b82aa863f 0x1932612c2ed04d5))))) (q (q (q (q (w 0x2f0a613c57d0dfa 0x30a621a84310686 0x10d2615c5e11511 0x32c0764c2d868a) (w 0x30c62f08568985f 0x30ce0c9819515f9 0x59261acbd902d1 0x12ca61bc00d0016)) (q (w 0x2d9c43a4b7f96fe 0x2d9e0ac89fa90eb 0x30e652f8a9f0ad1 0x30ee03b807111b9) (w 0x30f61e98a551785 0x30fe1e383d505ad 0x10da620c35105ad 0x2fac0b44c4386a2))) (q (q (w 0x2b3e567893c97d7 0x311632a8ab70af9 0x2b3e090812d159d 0x21fa623cc050961) (w 0x16c1c94c49917a 0x1bf43294c4b80b2 0x313e342871e989b 0xe44625831d0539)) (q (w 0x31460a9858d0726 0x11e45448a9f0af9 0x178459a4c538aaa 0xfec61f4b35877e) (w 0x2e4a62ac435086e 0xd441a282d7187e 0xd145e14b9398aa 0x310e1e78c4298af)))) (q (q (q (w 0x15b441ec83d0e75 0x316e34b8a0c98b3 0x18e262ec86710f1 0xd441fb4c5f9656) (w 0x220a630c431086e 0x312441d48839132 0x3046608887c9077 0xe4418b814f0539)) (q (w 0x11c43334c49871e 0x3196363874298c7 0xffc3a28659071d 0x20fc3f28b348cb3) (w 0x319e590856c966b 0x9c4634c1210725 0x31b644c887698d7 0x31be0c58027030d))) (q (q (w 0xfdc638c3170869 0xfda639c3cf1786 0x31d62188437069e 0xfdc1a180cb0651) (w 0x31d41e78bc318e6 0x31de090839098e7 0x10dc1fa83fb1881 0x1f9c1bb4c418862)) (q (w 0x21045c888670dfe 0x178444c856510ee 0x2106125844b166a 0x229243bcc4d0af9) (w 0xb5a63cc57f14de 0x6841d44c7b87ea 0x31fe1ff838e98fb 0x9e013802906f9)))))) (q (q (q (q (q (w 0x2822640c1a10391 0x289a641c67d0ce6 0x2112642ca190aaa 0x112c2be863d0eda) (w 0x2c6a3b6c62908f2 0x13c33148458632 0x30b65308c2c9637 0x22643c6cb0e85)) (q (w 0x28461947678ece 0x32260fe81bb037e 0x3140618c330782 0x1e7c3d381e503c6) (w 0x1d425940c583fa 0xfec638838e8783 0x10d41fd8bc28f4f 0x3240764c71886e))) (q (q (w 0x1b4c365829c9917 0x2cc2646c745071e 0x1b1c3a24b31881e 0x3246190838e991f) (w 0x193a649c40f0e8a 0x201c4024c958c52 0x325e18b8394900b 0x194a64ccb310721)) (q (w 0x327623c8c9b8c52 0x1e5264fc3ff0721 0x30d42b74c5d98ba 0x21f460784ae986b) (w 0x220243ecc9d0896 0xf2416b48819152 0xb441f248a987ae 0x325c21a43e58596)))) (q (q (q (w 0x155461c4c0f87f6 0x325e53884b09873 0xe52650c3451151 0xf9c3a34ca387fa) (w 0x202a653c387194b 0x2df622b84db16fa 0x2702654c14b1591 0x3102655c955027a)) (q (w 0x1d1a620cc7118ae 0x26e262bc2d70816 0x2912638c94d027a 0x9aa656ca110896) (w 0xc7a657c02d05ea 0x110c24e405380a6 0x126e221849a863f 0x11ba24cc4430931))) (q (q (w 0x1104235446f8882 0x11b6220846c88d7 0x2f6a24ec6a90d89 0x1a8435a46c58e0a) (w 0x1ace35086b28d6b 0xa12140c23d0501 0x8f41414285847a 0xda611f83688507)) (q (w 0x11622b0c43d0ac1 0x10e422b44598872 0x121621d848488af 0x1b22243c43b090d) (w 0x10e422a46c98d46 0x18ae352862a88ab 0x952129c23b04a5 0x56c58a42558476))))) (q (q (q (q (w 0x5760ae8ada962b 0x2d8256dc66d1939 0x4cc5674b61869a 0x2f6e1158c74959f) (w 0x22639c22b18e5 0x1d7400447658eca 0x263b180088ebb 0x11a3b1c773008d)) (q (w 0x1e1c07c40478eea 0x3e63c480f88ee7 0xb223bac7c70591 0x1f3416447878f92) (w 0xc563e983148593 0xda23c4c7db06d1 0x209426d43698fba 0x1f2641384da8f8f))) (q (q (w 0x136a3e6c82b09b5 0x20bc26d47d3905a 0x158641b856089b7 0x18aa2dfc84f0b7d) (w 0x21b431547db90de 0x18ae435862a8fbb 0x1c0a412c89d0e05 0x227c38148279142)) (q (w 0x20ae45a87268e07 0x1c9a416c8b90e4d 0x230c3d24727916e 0x209645e88248f4b) (w 0x1e523c1c8990f05 0x219c3b1479590ce 0x1dce43387728ec7 0x1e8a2dfc8670b7d)))) (q (q (q (w 0x201c3c247a3900e 0x11e40380468f0b 0x1dd207cc80701f1 0x22c43e347759162) (w 0x18ae458862a8f8f 0x1e1a3aec8b30eb9 0x22cc3e447879166 0x1de645187788f93)) (q (w 0x1eda3d7c8a30f5d 0x228c40547b79146 0x202e4518814900f 0x22406c8951019) (w 0x22541644009912a 0x1f3644a87cc8593 0x20ca407c85d101d 0x217442b481590ba))) (q (q (w 0x1d9642e8764905f 0x1ffa3e9c85d0fa5 0x20043d947ff9002 0x1e6e400879a8f67) (w 0x1dea3ddc8010f75 0x20043fd477b9002 0x1e0640087808ff7 0x5a3d5c8010f55)) (q (w 0x139400b480193ee 0x1106220801689cb 0x5a419c9f5002d 0x137c00b44438886) (w 0x13ae275801689bf 0x5a41bc977002d 0x277400b484f93da 0x21764f0801690af)))))))) (q (q (q (q (q (q (q (w 0x5a433c9c5002d 0x279400b486b93fe 0x21be4d6801690db 0x5a44ac9f1002d) (w 0x27a400b489991fe 0x227e4c98016913b 0x13ba00bc8db002d 0x3c2774015802a)) (q (w 0x4e00984ee801f 0x1f72277c2410fb5 0x90431547db8482 0x1f761df88408c57) (w 0x307a3b6c66d0ed9 0x2c5c1b848418496 0xd7c5bb48a18496 0xdcc12488a386c2))) (q (q (w 0x298c45048b186f2 0x544fd48a1963a 0x22ce528800f0026 0x22d60a781450881) (w 0x22de0a7814513f5 0x22e61f6813d070d 0xe1a45ec28f0cc5 0x2c441b948c38fe6)) (q (w 0x23fe5a2871a91b7 0x1a8417084fd15f9 0x1bb24bbc63b0c7a 0x26b634489938d96) (w 0x1d0c3a383250829 0x157423d875e938b 0x13224eec57b0afe 0x5140a788b50886)))) (q (q (q (w 0x265433b899c916b 0x291433b8a1093c3 0xe3c204884493cb 0xa3c34482bf057a) (w 0x27b6201843493d3 0x31ea4f8c8a91942 0x10dc2188343069e 0x27de1fd843493eb)) (q (w 0x16324f8c9f10861 0xc8c07249ff8242 0x202422a4b458632 0xdf465781cc983f) (w 0x15642ab8b7498eb 0x32765ec856e98f7 0x32be2eb8ca182e2 0xdca658cacb0add))) (q (q (w 0x32ce58e8acb169e 0x32d613a827b16ed 0xd3e1a7834305ad 0x325265bc1250ebd) (w 0x17dc3a14cb984f2 0x182c5c04cbb8d8e 0x50c004878a9703 0x32f6092816a8287)) (q (w 0x49465fc365070d 0x330e1fe83909983 0x26fc4a98cc582be 0x33262e58564998f) (w 0x2d02665c6130e8d 0x18cc4124ccd8b92 0xffc202893a999f 0x334e091816a99a3))))) (q (q (q (q (w 0x14cc66ac6091165 0xe1a66bc7450e8e 0x29d42b48cd98e02 0x5ac3c7878d1596) (w 0x14440604cdb8256 0x337e13c865299bb 0x219a670c48914d9 0x338e0078013002a)) (q (w 0x339603b844b0965 0x3ba673c2770711 0x322a054c0a9011a 0x10142194c8b8102) (w 0x18c094816e99d3 0x32de0978cb699d7 0x1ff2676c12b070d 0xe6e1cd83f30592))) (q (q (w 0x11b23fec3e70865 0x163a236c511005e 0x322c4fd4cef8c22 0x17042fa4cf18152) (w 0x2d9e0b08b668beb 0x33ce21e84390ac9 0x298267aca610e8d 0x10443a34cf78d7e)) (q (w 0x33ee1138ce899f3 0x1a843e388890d69 0x33fe1fb843299fb 0x340619e87750fa9) (w 0x1ad2418c7c71061 0x164c2c54d0385c2 0x341e03581709a0b 0x2742684c6a50c75)))) (q (q (q (w 0x1d0c36386cb1972 0x34361ff87469a17 0x2552687c6ff0ca5 0x5644354d119566) (w 0xc141c24d1382c2 0x8f411d82a89a2b 0x34661158ce89a2f 0x2b0268dc6131279)) (q (w 0x10c3294d1d998a 0x348667c893c9a3f 0x348e18483031929 0x18ec692cc6d1155) (w 0x31ea693c6290e36 0x33cc2b4856f08a2 0x274c68689ba9a53 0x34b661e837c9a57))) (q (q (w 0x1932697c71112d9 0x1c444ec4d318a46 0xf4c1e889349a67 0x34de1ff842e9a6b) (w 0x5c268fc0411a3d 0x34e638d88af0f2e 0x1c6a69dc71113f9 0x22bc38d4d3d914e)) (q (w 0x1e54456871a9a7f 0x5bc3cb88ae9a83 0x10446654d438e36 0x351e49e89a91a8b) (w 0xe126a4c61312a9 0x1aa467b4d4b87ce 0x353636586f299ef 0x27ba6a7c6290c71)))))) (q (q (q (q (q (w 0x27026a8c9c3157e 0x22ac38d4d538e22 0x355e1548d558f82 0x190627d85010c81) (w 0x1a8468187d1111d 0x356e3888a529ab3 0x34766a98d1d1a8d 0x796182830703c9)) (q (w 0x1d22183c5010c71 0x29346a48d5d8d96 0x1d243638cb89abf 0x25546a484051abe) (w 0x1c5c5104d5f8e22 0x35040b54d618e22 0x358e66883909a83 0x1e5c0b54d659a8e))) (q (q (w 0x35a6246865e9acf 0x347a6b5c6cb0d0e 0x184c49d4d6d8c52 0x35c62a884c69adf) (w 0x34226b9c0770961 0x14ec2584d098d42 0x35de01a84409aeb 0x12ca6bcc07702e1)) (q (w 0x3dc2b44d7b8a82 0x54009884e81ef 0x1c445224d7d801e 0xab26c0c74d1aff) (w 0x2b4a6c1c24d00d6 0x1e540b54d858b26 0x36265ef82ac9b0f 0x20844564d8b82e2)))) (q (q (q (w 0x363e36586649b1b 0xe5a6c8c34505ad 0x27546714d9382be 0x1d4c3a689d899c7) (w 0x2aca6cbc7111b2b 0x354a6ccc9551a92 0x3504090812b193e 0x365c3a687111b32)) (q (w 0x366e6aa82aa9b2f 0x20d26cec35b11a9 0x13e405285430f02 0x1a8435286388f03) (w 0x367e0958388906b 0x1d0a6d0c6871b1d 0x36963078da38da2 0xe3c0b08c930539))) (q (q (w 0x354c66886491aca 0x220c4554d1d9a3a 0x342c6a9c71b1157 0x357a685cd471a36) (w 0x346e38d88a5168e 0x365c103821d1a15 0x1d3468d8d1c9a17 0x365c103821d0546)) (q (w 0x9c41cb4d0b9a16 0x347600a84429a37 0x357e3e9888d0d65 0x132a685cd0b1b01) (w 0x19e46c04d658a72 0xccc3e74d0b9a16 0x4c4364333865a 0x36065158015001e))))) (q (q (q (q (w 0x342c3a68711145d 0xf441ad8cfa9a17 0x33c61128cf09b2f 0x197a6d3c48d0b21) (w 0x1d444eb4da98d96 0x116c2624dab9a16 0x182402588b30a96 0x123c67085890b1a)) (q (w 0x36be59887469b5b 0x22ca6d8c5af0b15 0x2a4a6d9c5f10bd2 0x32326d5cd0b1b56) (w 0x36d61ff8c9f02c2 0x3016259812b1809 0x187c0b78bd319c9 0x1c5c50f8db10242))) (q (q (w 0x1dc521867b02ce 0xaaa30fc5f7141e 0x9e465c8bd39822 0x339636386cb1496) (w 0x187e685861f1459 0x36c62ea8717143d 0xb7431d86f70e75 0x22ec53182e105b6)) (q (w 0x78c0cc87c89b6f 0x340419e83ef0fae 0x150429d853f1b6e 0x1e9443181e50c4e) (w 0x5bc3c7878d0f22 0x219431341998256 0x32e42a0888503c7 0x10cc525822b11d6)))) (q (q (q (w 0x1d241e786c70d96 0x254c309840519ea 0x25ac1958db10332 0x105c4fc8a51149e) (w 0x283c03b8a430cf6 0x6661518db5137e 0xd440f2ca610e89 0x22cc36081e4867b)) (q (w 0x1bc43a186090c1e 0x1e4443186270a72 0x294433d8ce5067a 0x184c20287488f23) (w 0x1e440b7812b12a6 0x19ec0cc8ce51b62 0x26fc50780771486 0x187c54982a31b6a))) (q (q (w 0x6666d58d0b145a 0x187e2fb8d0d137d 0x1fbc4418c651971 0x4ac652838b0f23) (w 0x1c44758d1912a6 0x17dc67a8351079e 0x2aca3d2c27914a2 0x1e540b74c658bee)) (q (w 0x36c65eb838a99cb 0x31944a9812b194a 0x35ac52582790f4a 0x19bc516861f0bee) (w 0x1e965168d6b1496 0x290a5fac35b17e9 0x6646d58d0b0f4a 0x32e429086528f4b))))))) (q (q (q (q (q (q (w 0x319613c86290cde 0xd8c1b283f116ed 0x2dde0958d9f0716 0x25ac03580630f22) (w 0x19bc16c89f9149e 0x1e465288cf504f2 0x4ac3f98ca50715 0x1d241f38db09b6f)) (q (w 0x36dc4438cb90d8e 0x9e4337812b0f22 0x254a3c8cd6b1496 0x30823c8c7911566) (w 0x18ea6dbc6870d96 0x2ddc12382a705c2 0x21fc3f987c514c6 0x16fc3814b77910e))) (q (q (w 0x157c39085cd032e 0x1d743e48a5706ca 0x121437888130d7a 0x32e43298c650d8e) (w 0x27e4527896b16ee 0x19bc13c862909e2 0xd6c6db8a4b032f 0x1ac031807111d6)) (q (w 0x36da2e6c54b093e 0x1d8a381c6cb067a 0x9340cb80c70902 0x1f1415582a90656) (w 0x4ac6328887110a 0x91c5dc40c784f2 0xaa41b183f10d92 0x1f046cf838b1972)))) (q (q (q (w 0x1e343c98a75168e 0x19bc06382790256 0x17343818a4b02de 0x254c459812b0a96) (w 0x1e4430486130c1e 0x25ac1518db5137e 0x28b45218a51149e 0x66424f8dab1a16)) (q (w 0x14e431340c78f4a 0x1a1c24684ca832f 0x151c2a588b28333 0x254c6cb88ea8903) (w 0x81c10d893313ae 0x342c0638213043a 0x17363a88a10818f 0x5c23b1c7511441))) (q (q (w 0x1d44522479198ba 0x334c683875e8f4b 0x1c2c0634b7799d6 0x2ee63f98886818f) (w 0x104c3a34c5d870a 0x33262ab8cc899d7 0x18f23b0c7610f79 0x8ec1208d1717a2)) (q (w 0x345e0958db09a17 0x27226cbc6131289 0x184c49f4dab8e12 0x9e45e986529b6b) (w 0x5ba5e9c66f0c52 0xc945e14bdf97be 0x8ac5ed8c731852 0x30a61a88d9097b7))))) (q (q (q (q (w 0x1d0a639c2791a2d 0x17544e04d178d56 0x36de43086269b23 0x34726dcc35b086d) (w 0x133268ec489091e 0x36f62a68dbb88be 0x2c6658c846f0991 0x198c32f83210531)) (q (w 0x36f60468dbc9b7f 0xae265802b0985 0x23422f854d0989 0x37063638c948997) (w 0xd1c16b840b0e89 0x1b4c3a24dc386a6 0x371e3a88a2e9b8b 0x37261a380cb01d5))) (q (q (w 0x372e36984130e89 0x3926e6c7511395 0x370c3794dcf8192 0x374609589469b87) (w 0x18e26bdc0731af5 0x277a224c4490d5e 0x2cdc2b24dd399e6 0xe126ebc8791bab)) (q (w 0xe226ecc3eb04fa 0x1d9465b8ddb84fe 0x19326eec7cf0f96 0x1b226efc51d0a32) (w 0x1b2c3774de19122 0x378e143838e8ddf 0x197a6f2c6090b11 0x15ba6f3c6cb0d0e)))) (q (q (q (w 0x196c3304de988a6 0x14bc24d465b8cbe 0x161c24c46578cae 0xe526f5c0590a5a) (w 0x35a6f6c2710242 0xc7a028c53500a2 0xffc4f84def8a5a 0x1bdc37e8c5893e3)) (q (w 0x37c637c873a98b3 0x1cec31c86f91bad 0x54c0c34df398b2 0x37de365833c9beb) (w 0x2c6a6fcc04f0935 0x1ae437a4b1b809a 0x37f63b783769bf7 0x54c2c54dff8486))) (q (q (w 0x380e35f873e9c03 0x16c190865d0539 0x38160a9858c8cbb 0x162c703c52d0935) (w 0x5240c54e098b1a 0x310c53084309c17 0x383e09e8a5e9c1b 0x38464bc86711305)) (q (w 0x384e0c3804b0319 0x11e452c8cbb0c99 0x1d6440484569977 0x385e05780ee9c2b) (w 0x30e2626cc4d14b1 0xa4c3304e19827a 0x2a7c5d34e1b8cbe 0xc946484e1d94b2)))))) (q (q (q (q (q (w 0x59402580e89923 0x7a42c1823500a2 0x388607482349c3f 0x15fa711c44b0add) (w 0x15c14e4e2588f2 0x31fc1c88c911c4f 0xe42714c3ff17e6 0x38ae1ff87470b06)) (q (w 0x1d9a716c2e719f9 0x136c4ee81270262 0x1c242d449dd9052 0x2adc3264e2f8e3e) (w 0xd3c21b4e318afe 0x2adc3294e338462 0x1d2418d8c3e9c6b 0x2e9411384050862))) (q (q (w 0x19b42258b2c9c6f 0xd142174e398c52 0x29bc5a38c269c77 0x38f618b829c984f) (w 0x15aa40cc8190961 0x17dc52f4e3f98be 0x16cc2dc85689c83 0x3916099857c9c87)) (q (w 0x10dc21883a71089 0x392653a88a49c8f 0xdcc6c3cd870fcd 0x393638389ea9c97) (w 0x5aa657c213195d 0x84c2eb8c9d993a 0x39461d387469c9f 0x5aa729c5d519e5)))) (q (q (q (w 0x175c2b74e55843a 0x27bc66f89749caf 0x10ec33486850d32 0x391272cc883087e) (w 0xdca72dc43d0876 0x1b4c3a44e5d9642 0x3986452871a9cbf 0x11842b94e6394de)) (q (w 0x122c32f4e658232 0x19e431e448b8dae 0x39a62cb8a8a9ccf 0x39ae33b870d13d5) (w 0xdf2633cc6706e5 0x1d344f34e479c8e 0x1c3c4fe4e6d93fa 0x6ba737c9e70e9a))) (q (q (w 0x1c6a738c22f0452 0x92c7334d8d9b1a 0x34f2733c43f0872 0xf6439f4e7394c6) (w 0x39de1ab8b649ceb 0x394c2eb89fd1242 0x39ee1ab8b0e9cf3 0x374a73ec09b0311)) (q (w 0x8bc4f389210bae 0x10ec66f4dd393be 0x1d3469d4e7f887e 0x3a067318e449a77) (w 0x1d22741c3a50361 0x1e02742c6d10c2a 0x36d46d3478181ba 0x27f26d3c1210256))))) (q (q (q (q (w 0x3a1e4f3874d0e1a 0x21ea461c8c31099 0x29fc0b54e898ede 0x162c296858c9d17) (w 0x3a2e745857c9d1b 0x3a3e44d87df06e5 0x319a748c7f3150d 0x319e2eb8439087a)) (q (w 0x39fa749c49314d9 0x14bc3a14e7f8cea 0x3a5e36887489d2b 0x27ba726c66d1c99) (w 0x1642c54e99990e 0x1c244ef40598b12 0x3a761db8a6a9d37 0x163274fc70b1321))) (q (q (w 0x1c144fe4ea1809e 0x3a9602b858c9d47 0x3a9e1ec8af513d5 0x3aa621c843d0ad5) (w 0x159232dc6cb0cb5 0x2cdc5cb84ab0c32 0x21c443c8a6f1042 0x10f421d8b910cf6)) (q (w 0x196a30cc43f0872 0xd643794eab8d0a 0x14e42a086c711b2 0x10e421d84ab0c9a) (w 0xafa726ce4d087e 0xefc1b94ead8106 0x26447338ea69d5f 0x175c69d89751242)))) (q (q (q (w 0x298c67985c91cf2 0x33ce3a689fd1596 0x33d269dc66b13dd 0x1afc42385790bee) (w 0x10ec3a989c319e6 0x33ce39f843d13e6 0x3aba73cc67d0e35 0xd5c37a4ea786ba)) (q (w 0x51c08180fe9d63 0xaf41a082a09d67 0x19e438d4eb58582 0xae418e84349d6f) (w 0xc643784eb98682 0x2d0e5a1871a9d77 0x23fe21c843d11fd 0x10f475ece5d0ad5))) (q (q (w 0x12343324ebf8872 0x3b0e34c871e9d83 0x1a144ed8e7f13dd 0x2e4474f4ec58d2e) (w 0x396a763c87f14c6 0x277c47e8e53153e 0x3b2e2cc8ae29d93 0x26ac2d2859f1d91)) (q (w 0x2b8c76589e313ce 0x3b12764c70513fa 0x1a3c4ba89eb1d8e 0x10fc21c871f0d32) (w 0x3b1676489db1356 0x1c1c4c8861913d5 0x3b244ed89e70e16 0x168c4ef859d13c6))))))))) (q (q (q (q (q (q (q (q (w 0x39344f746199d8a 0x20fc32d8b47103e 0x1c144fe8e531072 0x276c30c89750d32) (w 0x279c2d189df1d92 0x16a438f46199d8a 0x15d474d85630cb7 0x3b2472d88491cb2)) (q (w 0x393630c88fd1356 0x5b272cc0b101dd 0x3a6274dcea917b2 0x4ac5a38db51cfe) (w 0x277c7548e9b1072 0x1dc72689e30e12 0x186447e8ec913b6 0x10dc4e14db59356))) (q (q (w 0xeac0b881f9043a 0x1dbc3cb89ab14d6 0x150446c83591086 0x3aa441f881f095a) (w 0x186447e870913be 0x3b244ed843b0872 0x3a7c6da897513ce 0x2bbc12182c0895b)) (q (w 0x23641ac870b1322 0x1dbc256805f00e6 0x1c244ef8ea91086 0x23f46da89750d32) (w 0x26ac76489db0c32 0x27bc6d38e4e895b 0x27ac3fd866b0786 0xb8c4f1882d13b6)))) (q (q (q (w 0x396c1ce8e6b0e1a 0x1dbc537889b15de 0x20e475f88ff0ea6 0x10f41ae8ea91086) (w 0x27f426b843f0872 0x27e44f389ab0e9a 0x1c444c844d7895a 0x1d344fe84d70c33)) (q (w 0x135e25689f913ce 0x277a46cc5470de5 0x27f426b88ff8e1e 0x12b44fc89e70e9a) (w 0x369e13882b889af 0x27e26dac2a30d3d 0x1c6a726c4ad1cde 0x1afc4d68d3b9a76))) (q (q (w 0x25d41ab842f14c2 0x27cc38689eb1d6e 0x277c2b28acb114e 0x10e421e85c91c9a) (w 0x1d344fe87531386 0x393e25689f913ce 0x24844c8835d18cd 0x393c1d583d907a6)) (q (w 0x1d4c3a689c313fa 0x12b44fc89e71356 0x7224d5ce4d13be 0x27e2633c22f021a) (w 0x23fa726c4ad1cda 0x26ac26b88fd19e6 0x12b44fc89e71c9a 0x10e4335863891ff))))) (q (q (q (q (w 0x100c6e24cf3887e 0x23fc735c8a91c9f 0x279c4f987531386 0x23fe72684ad13f2) (w 0x166c0cc86e90581 0x19a433b89db0136 0x18e44ba89ef0486 0x298c7338cf30c7e)) (q (w 0x135c47e843f0872 0x12b44fc88ff13c6 0x7944e144d78d5a 0x27e44f389f30ea6) (w 0x393435f86cb095a 0x27e426b88a71a76 0x39ac4e141e5895a 0x279c4f987530e7e))) (q (q (w 0x39344d584ad13f2 0x27ac30c81e5095b 0x1adc25641e59c9a 0xaf20f2c1e51c9a) (w 0xd5c62444ad851e 0x27cc1ff84351bee 0x2140c544d783ca 0x1ba635d86468c33)) (q (w 0x27e247fc30f0d91 0x35424d5ce870e0e 0x24fa4f9c1e50ea6 0x17f409082711586) (w 0x15e42be8c9b127f 0x10f421d8a6f168e 0x374a624c66b03ca 0x27f44e184d70e1e)))) (q (q (q (w 0x312441c874d0ea6 0x394c75144d793e6 0x27ce41c870913be 0x15e42be893f0ca5) (w 0x10ec4f98a6f168e 0x24fe0f2843f087a 0x25d44f9c5a51589 0x24fc336866f13b6)) (q (w 0x24fc75589ee927f 0x26ac4f584d713f2 0x24fe1ff839489af 0x7943a983ff1385) (w 0x278c0f281530722 0x54c1c849ab89ae 0xa72679c1e51893 0x312c149849b158a))) (q (q (w 0x54c2c5858d0a5a 0x33cc18e81e50b3a 0x135c4f189ab13f2 0x278c0f281530726) (w 0xe4a26bc9e709ae 0x13c70249ab851e 0xac287846e93c7 0x2a0c1c44cf38986)) (q (w 0x3c00a885c9a77 0x16ea6a8ca1d0026 0x13c18f45bb867e 0x374e26184cd0a5e) (w 0x2b6c23c82a5095d 0x194c18782809c9b 0x8344674e538c9a 0x8745b84e67843e)))))) (q (q (q (q (q (w 0x4c00a889896e3 0x1d12735c90f001e 0x2a0c1c34e6d9662 0x39fe0fd816a9cdf) (w 0x22f2451c8a306e5 0x339c12946838d06 0x1f2c3b287af027e 0x1142be47af8f9e)) (q (w 0x22943f98a6f0712 0x297a743c13f115e 0x4f474cc7f110e6 0x1f4c3934e9b950e) (w 0x1db62aa876c9d3f 0x11e456d8ab70afd 0x1dc23c8a669d47 0x3b161fd8de29d7f))) (q (q (w 0x25ac763c74d12c9 0x18f2766c70b1d93 0x90411d8ecf8896 0x196632c829c9da3) (w 0x25aa697cecd1a5d 0x3f40b24ecd8e36 0x4846a04ed3851a 0x3b5e5a185689dab)) (q (w 0x259276cc07102e1 0x278c0c54edb8ea6 0x398653a8e609dbb 0x3b7e38d8e490711) (w 0x15ea770c1330711 0x8a42184b999732 0x2f863638be09dc7 0x3b82772c70912c1)))) (q (q (q (w 0x2a2211ec23f047a 0x1b2c5d84ee18baa 0x33fe1148cfe9dcf 0x2f0a774c20f02e1) (w 0x30b67068c43185a 0x1262621c3ff16ad 0x2362297c6610a5e 0x1c244b548d98da2)) (q (w 0x10b2706c9611d8e 0x1cb42b4442d86ae 0x1f7c3f3889b166e 0x8fc706855517da) (w 0x383669789590482 0x25943a98abf12b9 0x8f44ad866b12d2 0x2c74453871b14ea))) (q (q (w 0x8f6697895917da 0x25b44adc70d12cd 0x256a11ece0d047a 0x2f24457495b8cf2) (w 0x25b411d895b0e36 0x34bc4ac823f1c1a 0x257676d895c92b7 0x25945c68e77122d)) (q (w 0x256c4ab895d12da 0x8f447985551c1a 0x245e6fe88ae847b 0x2d024adc3ab06ed) (w 0x26c2d3495d8756 0x25aa5a0c1870306 0x1f7c5f6423d847a 0x8f66978959047a))))) (q (q (q (q (w 0x2fb66978bed12b1 0x8f44218dfd8ede 0x8f6706896d0e0a 0xdc469ecb1d1a79) (w 0x3b6e36988a89d8f 0x25b411e870f12c1 0x2c842b4423d9c1a 0x3bae33d8ed09c1b)) (q (w 0x31b41bb87350c7d 0x388c421883f0ede 0x25944af85d50896 0x1c1c2cc896d12ce) (w 0x1c2438f870512c2 0x90411d823f0d32 0x8f44b18d2f12b2 0x19ec03b8d0a8477))) (q (q (w 0x259c479895f0896 0x1c7c383859d0b32 0x8ec4ab823d12c6 0x3bac6fe887a847f) (w 0x1a3c34b896712be 0x3b9411d8957047e 0x25ac33b8ed08477 0x8ec766423f8476)) (q (w 0x19ac6b589688483 0x25ac11e89630482 0x229c11f895f0476 0x2fb43f28b1d18da) (w 0x1c3c4b0870d12ce 0x8fe0a38ad2847b 0x90635f86cb1cd9 0x25b231fc3d9163d)))) (q (q (q (w 0x1c4c236423d847a 0x3b22236c1cd0ae6 0x23f211dc23d0476 0x10fc3ed423d89ae) (w 0x13be21f84ee89af 0x14221fc43f0c55 0x396c11e405183da 0x8fe2cd823e83db)) (q (w 0x3252315c66b1935 0x19ac6b647db8cd6 0x23f61ad8d1891e7 0x349a4abc3d118cd) (w 0x164c6d649598cd6 0x25861178b9292bf 0x46e08d800d023d 0x1c0a08fc66f1971))) (q (q (w 0x5e470f470389c6 0x13240198b1892c7 0x19cc33c8a3c92cb 0x172c2e984da92cf) (w 0x25ae3148b8692d3 0x24024b6cc831c21 0x25aa569cc3b16e6 0x32ea5b9c66b1ce6)) (q (w 0x229a5c3c87f108e 0x1c6a5f6c71b1966 0xd745e448db91b6 0xc4c3b082a69877) (w 0x47c13c866f1a46 0xd7456887be8ec3 0x15644134c678496 0x340c3b284550e42))))))) (q (q (q (q (q (q (w 0x25dc00f84a309fa 0x30ec43d863d0c76 0x319c15482a7007e 0x1f3c3ba880f1112) (w 0x194c632837f03ca 0x1d8431482790cde 0x47c351824b06ba 0x157c41347618476)) (q (w 0x31ec413455f8e4a 0x33f4403872308aa 0x1c8e11d84fd1052 0x209c3ac8557183d) (w 0x1d8439187250abe 0x18ec25184fd05c2 0x79461d887b0c7a 0x47c3518c6506fe))) (q (q (w 0x194c154803f054e 0x8ec31482790cde 0x1c8e12883748abf 0x112c392cb7f0ac9) (w 0x18c15448078aaa 0x8ec70a497784f6 0x319e5908378983f 0x18f240ac8151119)) (q (w 0x2d1c40f8c6d1c9a 0x15545d38839107e 0x29bc69d488d8c52 0x49c2be4c8394ea) (w 0x18f264dc4790aba 0x297a65cc3751d12 0x193a65dc16b14fe 0xc261848305177e)))) (q (q (q (w 0x2efe31484790c99 0x35f2685c13302d9 0x32a44aa4d199482 0x15ea693c9131382) (w 0xa3415e4d2f824e 0x39241c34d3b8106 0x4726b6c12b0e36 0x2dd26bec0110016)) (q (w 0x297c2bc812708fe 0x216c3024b758476 0x11e42be4dad8f92 0x2b6c5dc83889bfb) (w 0x4e41b283889c23 0x387e16d82549c2b 0x39260a38103030d 0x4cc75b8c831149))) (q (q (w 0x396e7318a5e9c9b 0xada731c1211d45 0x1d345284e7386ae 0x3b3652a8c2c9d93) (w 0x233e46782151229 0x233c100820b1199 0x18e417386b4919b 0x5a173c6fd0c7a)) (q (w 0x23a4009800f002a 0x1dbc5318840802f 0x233e38d88af114e 0x23a602b805b0b1d) (w 0x3b46025804f0b1d 0x3b9609686010af5 0x30ca775c817090d 0x8ec0624c338476))))) (q (q (q (q (w 0x322611d8c88818b 0x32d2458c23b1161 0x8ec3ac4cb58476 0x2611d80088eb3) (w 0x31ea3aec23b0eb9 0x8ec3b34c7b8476 0x1d7e11d875e8ecf 0x1f3a3b2c23b0ec9)) (q (w 0x8ec3e847cf8476 0x1f2e11d87ca8fa3 0x1e1a3bac23b0ee9 0x8ec16447878476) (w 0x34a611d8d288593 0x2bf20a1c23b0285 0x8ec1994afd8476 0x340611d8d008667))) (q (q (w 0x35625bbc23b16ed 0x8ec1cd4d598476 0x32de11d8cb68737 0x27726eec23b1bb9) (w 0x8ec45149dd8476 0x8ee11d87ae9147 0x1bd23d7c5c10c2d 0x165c5164eed8a72)) (q (w 0x168c4824eef9222 0xafa2caceef0b2a 0x240a777c083051a 0x27ea778ca130b3a) (w 0xa0a779c1010216 0x26e2141c7650f72 0x1f3a3dcc9b70cd6 0x16547784ef58eca)))) (q (q (q (w 0x92c4be4ef18e32 0x15044764ef7944a 0x13f435a4ef99422 0x92c314896b0c76) (w 0x1dde3ac87769df7 0x1d943d84efd80f6 0x1edc1404eff84a6 0x16d474f42818f96)) (q (w 0x3a7e56588251a52 0x2272780c1331975 0x28dc00a800f0026 0x1af42a586ea9e07) (w 0x3c1e3b384da9e0b 0x226c1bb863118b1 0x15b442188390ede 0x18c611884328adb))) (q (q (w 0x2d1c1c486ff0c9d 0x316645788a50fe6 0x101447c8a8711e1 0x162a784c3e707fe) (w 0x92c1ba4f0b82b2 0x25aa787c35d1e1b 0x388c225883f18da 0x3b6e76d87449e23)) (q (w 0x3c4e15f80290571 0x3c5617e82fb0399 0x5444748ed11561 0xd3c05580e49da3) (w 0x4b465d40ab8112 0x198a78cc2051e2f 0x20a278dc291092e 0x1d2a78ec5fb0bf2)))))) (q (q (q (q (q (w 0xed41b9474b9662 0x3c862238f069e3f 0x118408985a10ae5 0xd7409983869e47) (w 0x3c9e1ff89bc9e4b 0x28dc35586851c35 0x3cae1ab89869e53 0x28ac76bc5551dad)) (q (w 0x2944355868d1ad2 0x1dbc5658bac9e5b 0x1c6c5d6c8af114e 0x3cb44c3824b1e5f) (w 0x19e47954f2d94a2 0x3cce13886669e63 0x92c25987c30559 0x1bac33f8d190896))) (q (q (w 0x5c2a9854100ea 0x1aac195898706b6 0x138c2748f030d52 0x1f0e1ab8a0d09da) (w 0x28343e1867d1e55 0x29523e1cf2914a2 0x3cd6520870d0e9a 0x3cc67948a511e62)) (q (w 0x17242ea873f14a9 0x3cb479a4f378d52 0x3c0c3e18f311e6e 0x109427684e909c6) (w 0x3c0a3e1cf2914a2 0x13b427484e30e9a 0x3ca4798ca511e5b 0x1f0c50e870f14aa)))) (q (q (q (w 0x3cd67308a868f87 0xab279cc67f0cc1 0x16c32f4f3b8496 0x39841c24f3d8cc2) (w 0x1c447968a549e7f 0x3ca43e189a314a2 0x20a440584868f87 0x28743b68a0c9017)) (q (w 0x90c79885a30b4a 0x138c27682671a32 0x1db6088837d09d2 0x1db46c085830e85) (w 0x60c0c68a550242 0x1aac01381110e22 0x1db627684e909c6 0x3c0a796c1530725))) (q (q (w 0x13a4271859d1d92 0x3b263888a5509da 0x28744988b431855 0x185a7a0c115021a) (w 0x13b42748d17080a 0x9aa764cec91e87 0x3d041be818d0562 0x138c1678d190cd6)) (q (w 0x29543b684ed09d2 0x3b243e18a490e22 0xac638a8429084a 0x261c4b682791b35) (w 0x278c0428083137a 0x20040a8818b00be 0x29441588d811c92 0xcac3b68ec90e16))))) (q (q (q (q (w 0x10a427684e909c6 0xac63e18a49084a 0x1db61ae82791e7d 0x39261f38f270ce6) (w 0x3caa764c70f14a9 0x268c3e18a491c92 0x3ec0c64e498562 0x1fac15540fb8316)) (q (w 0x261c13c8b830fd7 0x19a4195805f056a 0x9e43f583869e57 0x172462947eb86ba) (w 0x1a7405e8a0d0396 0x10a427182cf06aa 0x2f63e18a49084a 0x92c1c38ab906e9))) (q (q (w 0x346405e89870397 0x1c243838a1d023a 0x5240a881b31456 0x63407d81211002) (w 0xb541ae8f2b0316 0xf9c27684e909c6 0x268c3e18a490852 0x3924528871f0562)) (q (w 0x5140a78800817b 0x13415a829c859f 0x26f4167818b0726 0x3924528871f017a) (w 0x2f63e1842905a6 0x24c43868eaf14a9 0x634125810b1482 0xcac3348f2b054e)))) (q (q (q (w 0x1f043f68b1d04f2 0x4841ae83870fde 0xcc32342b598de 0x90c125818d1482) (w 0x19cc3f582a700be 0x1f0415a871f14a2 0x261c13c83870fde 0xffc4de835d06ae)) (q (w 0xcac05e8c6f0242 0x292421483e70d52 0x2f615889a30f86 0x3d0a15ac2791705) (w 0xd6c5d442cf8aea 0x1aa427484e30d56 0x138c1678d810b36 0xb3e05e84ed09d2))) (q (q (w 0x22bc3f982b51e4d 0x19a452483e70e36 0x150440342d3930e 0x28ac03a8d191e6e) (w 0x316c3478a1d1e06 0xb4c52885a30b3a 0xd6c1ab8017130e 0x109427684e909c6)) (q (w 0x2f415889a30f86 0xe2a05ec2cf0cd2 0x5aa158c2790256 0x80c63942cf8256) (w 0x10141ff8951137a 0x5c4c3807107ce 0x2f4735835b06ae 0x292427184e909da)))))))) (q (q (q (q (q (q (q (w 0x80c0b740178f86 0xb4e3558744817b 0x1e5c0b64017802e 0x109613c8e4c85ab) (w 0xe423e1c2790555 0x29523f5c38f1c4e 0x4cc64148018e22 0x31ce3b38eea9753)) (q (w 0x34661c487011c89 0x389e0a381050311 0x110a724c1530315 0x8b40c2810b0202) (w 0x3bae3a98a369c9b 0x28dc00b875313a9 0x294477589d49e4f 0x3cde3a98a509e57))) (q (q (w 0x4cc66cccd91c89 0x229453788af0fe6 0x18ac2bb838a9e7f 0xb8c174863a9e83) (w 0x5c3a889d49e87 0x3c9c528870514aa 0x1c1452a4017946e 0xd7c1b08cb49e4f)) (q (w 0x12143b388169e8b 0x3d1e225896a902f 0x31327a4c2490559 0x1ddc03c4c4d88f2) (w 0x120c09f887680f3 0x21de2ea8f268eef 0x3c9e35583e70e89 0x1fcc5a38d0f0709)))) (q (q (q (w 0x9e438d88af114a 0x3d360a6858e9e97 0x6127a7c0770559 0x3a927a8c58d1bf2) (w 0x2d1c6264f5380b6 0x19d44464c4d94de 0x2e2c6088c94911b 0x1aa435586ec9eab)) (q (w 0x3c444c34f57802e 0x3d5c3348c5b0d32 0x287443b8f291492 0x28dc38587091346) (w 0x21dc3478a4090ef 0x15542b248779eae 0x18e45e584aa98b7 0x2f2e08781868c73))) (q (q (w 0xdc203ec07d0315 0x92c1b84ab99572 0x3ca602a849a9e23 0x2ae61ae824b1571) (w 0x3adc09582d5115d 0x101403b89bd12a2 0x261c5208a0d07fe 0x26b433f86870e8a)) (q (w 0x1aac376887714a2 0x236a506c0170d52 0x21dc5288f598756 0x1c3c11885f29eb7) (w 0x13b427184370e7e 0x31da7aec0170d52 0x26f40b58f5f87fe 0x3d6c498835d0426))))) (q (q (q (q (w 0x28dc2a98f5d07b2 0x1e5c52a84e909c6 0x20044d1871b115e 0x15aa7adc87714a2) (w 0x21dc7984f5d8896 0x1bb4334869b1eb6 0x5c35486ab0de2 0x3d6e3558bf29e63)) (q (w 0xf9c20282b112a1 0x1c6c45787f305a6 0x1aac00b86ed0cd2 0x261c43b8a510d52) (w 0x29247ad89bd1e62 0xb4e48789d5141a 0x1512487c44b1965 0x55460545459062))) (q (q (w 0x2836093816c9063 0x302e12684530c79 0x9ee13d84830c55 0x21dc5288eeb05a5) (w 0x1943ae87d685a7 0x1d7a775c33b00da 0x1d9a798c7cb04ee 0x185a7b0c1270262)) (q (w 0x1aac3a28d170822 0x346268bc4ed09d2 0x3466099803f007a 0x10d27b1c39f0335) (w 0x2a1c4a84f6587fa 0x3d5a4a8c3e7080a 0x1d42584f578cd2 0x345e2ba8d169ecf)))) (q (q (q (w 0x3caa7b4c09701d9 0x1d344004f2b90ee 0x21dc52889a31003 0x4fc3af4f6b946e) (w 0x28dc43b8f369edb 0x169e2d3818a9e6f 0x1aac58786170e91 0xb4c00b84ed09d2)) (q (w 0x15d479b89d512a2 0x26f438d88af0fe6 0x21dc5288f6b1a2e 0x1dde13f877692a3) (w 0x275618583130c9d 0x28dc43b880114a1 0x345e2cd8e7c9003 0x2924125867f1481))) (q (q (w 0x1fcc3b782b506e2 0x26f43768d3f06ba 0x5c35486ab1eb6 0x20044d18f271e56) (w 0x261e4c3887714a2 0xdc41388243056d 0x22bc3f9876f1706 0x1a6c2a980950e36)) (q (w 0x26f437886ed06ba 0x20044d189871eb6 0x138c3558f2b1e4e 0x294400b86a909d2) (w 0x9ba274c2d310ee 0x92c61d46ab8d26 0x8bc2f9873e930f 0x158c3a6843714aa)))))) (q (q (q (q (q (w 0x5c35484ed09c6 0x294427483ab146e 0x5e79582d310ee 0x3b22271c22f1795) (w 0x165c2718931077e 0x25445158017143a 0xb4c40089a309d2 0x3c9c1c340179e56)) (q (w 0x48438d88af0fe6 0x26f41ae887714a2 0x28ac169801702a6 0x5e40089a312a2) (w 0x5a169c44b158d 0x4c40b640179eae 0x4b46a044e980c6 0x120c2be44ed840a))) (q (q (w 0x1592354cf610ece 0x28ea400c451060e 0x24c63a788778e22 0x1a9c16387891135) (w 0x1e262da889a858f 0x1a8c68482a51929 0x2dd423f8d3092a3 0x243af82c71052)) (q (w 0x268e5a38a6f0aaa 0x26f63e688550bc5 0x3d8472188590bc5 0x2294537857d0af2) (w 0x15a42b584fb0872 0x28764538acb0aaa 0x2812515c4d30bc5 0x1d4c4984a378896)))) (q (q (q (w 0x292635282c69483 0x47c70a86a31e0d 0x34243e44a5184f2 0x121c70a8813054a) (w 0x114c68c8a5118e6 0x342c72184fb0896 0x1e5c3f985690ad6 0x229c5318acb115e)) (q (w 0x391428f81ed168e 0x29bc0998a5f0aaa 0x247a0f6c71b114a 0x273252ac91d193e) (w 0x2f2e4ec8ac78baa 0x276461dccc312a9 0x327c4da4d319382 0x34c42ea8bcb1a7f))) (q (q (w 0x2b2c52085690e22 0x48438d8555114e 0xa12698ce5b025a 0x39f615482ad0606) (w 0x594764c05718fd 0x8840e789b5193e 0x59630e80f10aea 0x27340b28c311475)) (q (w 0x254426d87ab0e22 0x3504038851f0c3a 0x268c0938a0d0afa 0xdac0b385691c86) (w 0x29bc45787971482 0x22945a3827b1a62 0x298c31488011816 0x155438d88a71596))))) (q (q (q (q (w 0x214428f87c682cb 0x13ec72185e3143a 0x2b2c2aa85690ad6 0x3d844b447ab914e) (w 0x15a430e85fb1a82 0x1c6c4538acb0aaa 0x1d9c031816c92a3 0x1c24349a39ec2)) (q (w 0x3d844d188130afa 0x2732003c4db0f92 0x34fa243c9d312a2 0x29bc28f857d0242) (w 0x31fa506c555114a 0x45c0838833052e 0x30ac49783d106fa 0x26ec5298a470486))) (q (q (w 0x229c5318acb1a12 0x283400341178e36 0x1c44243811712a2 0x390c27d844b08a6) (w 0x1e5c2aa85690ad6 0x29bc4538acb115e 0xaa2003c71b114a 0x5940034117808a)) (q (w 0x15aa003ca411a62 0x1a0b2cacb0872 0x1c6c453816503da 0x330c49b40078aaa) (w 0x396c0b2c121025a 0x1c4b88a4112e6 0x121e2fb8d0c83db 0x29044b9897103da)))) (q (q (q (w 0x3d8c3b941ed800e 0x33041b2820f0406 0x1e6c3bd876700f6 0x112c2298d1909b6) (w 0x29f46858e4309f6 0x391428f85690ad6 0xd960998a5f0aaa 0xd923bdc4051ab9)) (q (w 0x1fcc3cb88a71596 0x25d44c288ad115e 0x7b438d88a514de 0xb141b44007800e) (w 0x16d473e889b04aa 0x11cc4ee87b50f62 0x1d743b284ef00ee 0x49c0998f61183e))) (q (q (w 0x29bc2bc843b0262 0x1c344db41ed89f6 0x2452481ec858b 0x10ec09881270266) (w 0x2bd20f6ca6f0af2 0xb0c14243698b92 0x39f470f82550556 0xa1635b89b684ab)) (q (w 0x49c0f68479183d 0x29bc2bc843b0262 0x146c26d41ed89f6 0x2460f8a491ae6) (w 0x49c09984391ec2 0x34844d442c38aee 0x24be11389489067 0x28ea506c74f13a5))))))) (q (q (q (q (q (q (w 0x226a50eca310e1a 0x1ec412a4a418e4e 0x29263ae87650f6a 0x32b2660c715139d) (w 0x1c545184d198e2a 0x34fe1ff84309a63 0x387e1548e1f0555 0x2702793ca3509b5)) (q (w 0x1c546bf4f2b858a 0xfce18983f29e6f 0x1c698874d1e6d 0x7c2518c1e800f) (w 0x7c2518b7c9a63 0x3cde2be816d0a3e 0x254430e801f02e1 0x15ac2b488af0f2e))) (q (q (w 0x1c6c4538acb0aaa 0x297c7218f3692a3 0x15542b4856b09f6 0x3d6e3a6898a9eaf) (w 0xde41af8f430785 0x3bea7b5c98f0496 0x3bee12583790766 0x3dbe4c68ac91271)) (q (w 0x18a444d8f6b1df6 0x178c26985b518e6 0x134e21d87650ff2 0x92c77dc73906f1) (w 0x3dc64cd8f6b919e 0x298c3b7844b09a6 0x4b409881330242 0x2b2c2b4856b09f6)))) (q (q (q (w 0x268c4478859114e 0x29bc2aa85790876 0x1e5c72d8127114a 0x3dce0da871b115e) (w 0x273c4ec8b8506d1 0x3caa1b4c0170602 0x308c1388f2b8726 0xd7c3e783690666)) (q (w 0x178c26c85b51136 0x6d44d188590242 0x9143b284d70f2e 0x1ed460f84791cfa) (w 0x4c40938d310eba 0x13ec53785790876 0x15ac2b481ed0266 0x22bc3e288a71596))) (q (q (w 0x155472d871b114a 0x173c50689dc86d3 0x3dcc60f847306d2 0x10ec72d8131024e) (w 0x13ec4528a6f0af2 0x2b2c2aa85690ad6 0xde21b4c71b114e 0x266c506c24b076a)) (q (w 0x298c3b784d3139a 0x13ec09681330242 0x223c42c81310ad2 0x29bc2bc843b1346) (w 0x1e5c72d8127114a 0x15542b5844b115e 0x134e38d88a71596 0x134c6158f6b1235))))) (q (q (q (q (w 0x15542b488af0ede 0xda438d88a71596 0x8444e989dc89a7 0x15e4239843b0ba2) (w 0x307c0b889290aaa 0x1e5c1b484d31a62 0x396c0988127115e 0x229453785790876)) (q (w 0x15542b4856b09f6 0xda638d88a71596 0x134e1e182c90fed 0xdd41bc835f05ba) (w 0xde23fbc9d3131e 0x10844c787f70372 0x15542b488af0ede 0xc0c38d88a71596))) (q (q (w 0x1fde39b83788843 0xde44cd4c23931e 0xab42108c23083a 0x7c0128d070552) (w 0x15542b4856b06d2 0x22bc3b787c50f2e 0x1c38d88a71596 0xde417486b486d3)) (q (w 0x266c467824b0843 0x3d8444788af0ede 0x229453785790876 0x15a42b584fb1cb6) (w 0x1c6c4538acb0aaa 0xaac18680de9847 0x226c1af87cf065e 0x29c11084d90b6a)))) (q (q (q (w 0x28d44ee40a78bc6 0x91405385d101bf 0x128423984d71cfa 0x34c460f817108f2) (w 0x1f143cb8c2303da 0x4b409988af0f0a 0x3d8442c8765082e 0x1df43ae87b50f52)) (q (w 0x15e421d81270eb2 0x396c09888a514de 0x15542b4856b09f6 0x29e38d88a71596) (w 0x3dc460f847301bd 0x15ac27d80a70b9e 0x2b2c457876f0ad2 0x396c0988127114e))) (q (q (w 0x29bc2aa85790876 0x178a053c71b114a 0x1fe43ba882f09b2 0x6e416e83c30fea) (w 0x266c1ba837906be 0x1fdc4cd40df882e 0xaa4156830301be 0x15a42b584fb004a)) (q (w 0xda4053806b1a0e 0x1dbc3e287970aaa 0x1c6c4538acb115e 0xb0c79b40a7800e) (w 0x10e42748a6f1342 0x1a941b0889a81bf 0x5b47ab8d310d4e 0x146c79341b98afa)))))) (q (q (q (q (q (w 0x15dc7b08c1f1ae6 0x6e421c84e9024e 0x390c2748a6f01be 0x15a42b584fb0872) (w 0x223c35a40df8aaa 0xde41b08f431346 0x233c125862f06ea 0x10e4531876f1336)) (q (w 0x15542b4856b09f6 0x2b2c456882101be 0x22944578797114e 0x15a406f8f710e36) (w 0x22bc3b787970aaa 0x208445288a71596 0x29c003871b115a 0x6e6003899a81bf))) (q (q (w 0x148c3da864d1cf9 0xab41818afd0f0e 0x328c4a741ed8552 0xb7456781ed1376) (w 0xde437f835f083a 0xab413881b906ea 0x9409085770552 0x342c0b681d709f6)) (q (w 0x341c2b4856b1c86 0x37c002800100d6 0x1f143cb8555014e 0x229c56588af0ede) (w 0x1638d88a5168e 0x263c053c3fd1579 0x4c45ba8753133e 0x229453785790876)))) (q (q (q (w 0x24e4099898d1342 0x174c2e58e5b025a 0x229c56585550ad2 0xf6421940df8e36) (w 0xab44c7832b07fa 0x341c01281f9043a 0x269c48d80df00d6 0x15a42b585d50bae)) (q (w 0x2b2c45787c50f2e 0x263438d8555114e 0x396c09689390266 0x3d0c3a983c281bf) (w 0xdd41bc87f906be 0x233c12587650c5e 0x298c457876f08a6 0x10ec72d8131024e))) (q (q (w 0x2e344528a6f0af2 0x15542b485d50ad6 0x6e638d88a71596 0x3d8460f847309b5) (w 0x75e21d8131024e 0x7b6698862502e1 0x15a42b585d30372 0x49c098843b01be)) (q (w 0x1e5c2aa8e5b0af2 0x29bc4538acb115e 0x10c206fc71b114a 0x6e6202822707b2) (w 0x2b22110c74d134d 0x29f46a089bb0242 0x15a44a8861d129e 0x1406f85fd1d52))))) (q (q (q (q (w 0x2b2c45787970aaa 0x16003871b114e 0x1e1d9824f06f1 0x25ca06fc00512fd) (w 0x2dd44c18753014e 0x172c2b584fb08a6 0x15542b488a514de 0x4c438d88a71596)) (q (w 0x4b449b813312e2 0x261406f89511cb6 0x4c40f6800512ea 0x254472d8579024e) (w 0x15a42b584fb01be 0x29bc0028975130a 0x229c45287971596 0x29e2aa871b115e))) (q (q (w 0x173c06fc8771335 0x26d4654894883db 0x3262161c139026e 0xccc211430d802e) (w 0x3d4396889a8667 0x18a423f84db0ece 0x379c51943698086 0x7b406f8a0506d2)) (q (w 0x15a427d80a7047a 0x2294537857908e2 0x15ac22584531cb6 0x155438d88a71596) (w 0x4341e88c7483db 0x105c4948b3d06d3 0xb1c5288c72883b 0x1a9444d80f50012)))) (q (q (q (w 0x7b435384d509b2 0x29c11e84530896 0x13ec5a388af0fe6 0x229c56585690ad6) (w 0x229453785790086 0x7b672d85550e36 0x20a43d687b704a9 0xe0470f42c78f8e)) (q (w 0x1eec12a44a19136 0x95621f84ef0f5a 0x13ec11e82c3183d 0x16d416342c38086) (w 0x292407a82551136 0x1ec42da84a084ab 0x1d9426d82c789de 0x11e412a81390ece))) (q (q (w 0x155416184730946 0x95602184fb047a 0xb0e4d3870d1339 0xaa413881211e55) (w 0x28cc3408d8e8943 0x9e451884d5940a 0x9415482710942 0x396c12a844d003e)) (q (w 0x15e423888af0f8a 0x155438d88a514de 0x1d3c660898e84ab 0x9e45bc8c1e8943) (w 0x3c1a26ccd3108f2 0x95230ec44d08e6 0x2b2c2b4856b0942 0x241c2aa871b114e)))))))))) (q (q (q (w 0xb1a12ac0a703da 0x113430e87670eca 0x4e426c8d310aaa 0x391a163c4fb0086) (w 0x2cf4086895707a2 0x266c00b841714aa 0x11c426a841c8943 0x9c44cd85550af2)) (q (w 0x136460f80250552 0x8f42508139058e 0x172445787c50242 0x29bc2bc804309f6) (w 0x396c2aa871b114a 0x4e425042c7814e 0x37c61582c71a62 0x29c11e890704aa))) (w 0x15ac27d85c90242 0x10c4538acb0ad2 0x1c6c4528a6f0af2 0x7b60f68e5b0aaa)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,50779349004302458756079641),(3,1387164214929825837),(4,1805979735667294212),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,235),(19,103366240837765),(21,8560262142083443769477),(35,130868802688602808906743815),(40,122607224676495),(41,113260906135695),(44,122060287959175),(60,178283313818643190094904737796),(62,7969714099905612619911),(83,6198651001501764984857),(84,62871559003799854209179781),(85,4746561748331088942179590742327429),(94,10330316306611169271816),(98,4683326650489069047411050351887272877389692945),(99,8412530502476195242009),(111,8322285620),(123,1531274456545288211),(124,15975249690491451785235),(125,972865490711109768),(139,89464347894028006462652423),(141,954862087519273109),(143,13208364209366676987945),(161,212945636025492529259076435972),(174,972895730502197383),(178,58337423061389404214075415),(203,12987449133546267705376),(204,8523368657784785150088),(209,120960977199261),(220,139101174227101),(229,30527664589261646565023766),(235,17614299407966004495187798652459606020),(241,15827743316089871400992),(242,1491011),(246,27916242345519999125110092872116764713),(272,1135006070264832052),(285,28317776298909169624835092882556359134184931999748),(286,548888),(287,1040449724912705683),(288,1139541013557993655),(297,10773348923201055662084),(317,108203325431501441642864647),(320,262460819745340580137078677510),(321,252559716987521837668862312452),(322,1139541010067259446),(329,1121523314164293729),(344,93695551328666361425813529),(346,11437445230550093045801),(353,98964368818228),(354,139100435546166),(356,1806001728584532012),(359,1261038134381240345),(361,107598235323379625314820132),(362,238045945315336),(371,901327947572963502295234478148),(387,107598235323386772811522116),(388,886458763716739078921877053478),(390,12282331286),(392,1396146124410445839),(394,126941269622481847775969294),(399,1035945575865442438),(409,8194885793539350070424046468931616),(414,130857588760753),(423,1053948428160475281),(434,39190326541199315507543640824677730869109844148249),(436,564567155955470666312765907097),(439,227799103071384261606997467148),(461,32038895686789422668677150),(480,99135754491495030840434705),(485,1053946228801650845),(498,1135011022027219100),(505,11732629165626513375262),(507,1053948428495978655),(512,7969862721992052097160),(526,564567155955470666312295645212),(528,110023613337786942260420644),(530,299612623073582792313586130969),(534,869299194304995488),(543,213861857525859),(544,108311694327940),(545,109411205955716),(548,107599010100150317097787465),(554,11953868503918762827780),(555,11953940561512800755716),(556,11953940565911115702276),(565,954875284611965060),(566,544758907139040309621623595156),(567,1026937276964839556),(576,1117012568382709880),(578,12027664488512367419398),(579,12953509983),(581,127558852665545),(588,963883583378350214),(589,1035941177416278150),(590,1135037413527748780),(598,8560329682331811217544),(613,7969916788280344584325),(617,307041168638452088749129302044),(619,222108194734179),(621,15053020595190753755202),(623,112709740839044),(625,7969952812676565639318),(626,113809252466820),(628,1261055727171215367),(629,120406322233476),(630,4464580488032076161049),(631,224307217989731),(663,70126220897290830721892486),(674,262472305868950137102397882384),(687,59488956659663841706005026728650768388),(688,15052948535398095282194),(691,240188780772717486580787871776),(694,20771662138202652383727483969669079090),(714,977398225181523992),(723,614082944839218294160335487112),(731,12986944727088527310875),(733,1053948428160475305),(735,129661795582611912733114394),(742,1135017063770292289),(762,1135029716476592284),(780,7969898751338826875015),(782,144294679154210597108698960016868626284550),(783,1116998818513805366),(789,13208413748962578186278),(792,7121298999746992775313),(796,267426484283635819374929559620),(799,139101979811997),(800,13134550210374026240036),(811,1076488417469587590),(812,70427050260019001909633158),(813,9187523501482879549592),(814,131404995559591),(833,1040457421293019305),(852,8296352310013454361379438493581316),(853,8596993480850920480900),(857,1639370194458083372),(858,1639378441399271468),(866,136897519493157),(868,201218077605934),(884,1044961020786090148),(887,1062977070912110768),(897,127007351972033),(913,1387164214124494853),(914,257519336601526065335468851208),(915,1819522427433730106),(933,1071985369074294956),(940,1751936540138848260),(941,1053948426348372113),(942,1769950938648330244),(943,1787965337157812228),(944,886396201694690895436865437737),(945,1135023660840157249),(946,1823994134176776196),(947,1842008532686258180),(948,9924825742699498405954),(949,126034501659974905484714052),(950,36573843430014714292641833),(951,3547445),(952,1860016886029533206),(953,15827675737901775372307),(954,1751958533056086060),(955,108211478896886720403791879),(956,3252489),(957,127008492757151),(960,24483625863555102776827908),(961,3481873),(963,1769972931565568044),(964,15237452008780970213426),(968,196264973246472),(970,3514649),(971,3547417),(973,3350811),(974,3416349),(976,3514653),(977,3547421),(978,1135032457134612545),(979,106115154436256),(981,513166414500883000288617107126252527099908),(983,1004424227301474462),(985,3350821),(987,3252519),(988,8486529194685113376822),(992,3481897),(993,89464348038150891925479432),(994,3547433),(995,14352044320389790793794),(996,14499618272979467206722),(997,1783483730447679532),(998,14794766178158820032578),(999,1819512527466643500),(1000,1842030525603495980),(1001,14942340130748496445506),(1005,13208413752811003355174),(1006,309515538334606165947242061853),(1008,2531609),(1009,3449141),(1012,1026930671908069381),(1013,1035932380182200488),(1017,3547447),(1021,3350845),(1022,869298093987987519),(1023,3350847),(1024,881516070503235683983752314957),(1026,3547457),(1027,257522056942897136030431387656),(1029,2150187984958800258232302042628102),(1030,3285317),(1031,3318085),(1034,2990417),(1035,212949263467218831024366600196),(1036,15200585535083281694728),(1038,3449161),(1039,3481929),(1040,3514697),(1042,1878068121400131634),(1043,1945622115810689074),(1044,14610298737421724516418),(1045,1801508028924248122),(1046,1837536825943212090),(1048,959367336615452819),(1049,999904674687926302),(1050,1603340298196131908),(1051,756685010740740136),(1053,2941269),(1054,12581242475300793319484),(1056,107605761626497342771732521),(1058,1053947328648847525),(1061,869299193499615293),(1063,1026900988382969956),(1067,900800198816596040),(1070,954843394345042004),(1074,3514721),(1075,864771401797632064),(1077,1134987379439861884),(1078,963850593599782998),(1079,819735405523927094),(1081,3514711),(1082,3121509),(1083,12147720288),(1086,2109625644956453574011460675485704),(1088,3449191),(1089,3481959),(1094,255046176864326375480163336233),(1098,1035908187637710950),(1100,684627416702812184),(1101,1860053722890649650),(1102,80273342496864),(1103,810728206269186100),(1104,126034354072493372836585513),(1105,6247244621162532862840330510188548),(1108,1139539361538744494),(1109,3088743),(1112,6247244621162532862840330510475270),(1113,1117012568181407864),(1114,574469467639090998014450401412),(1115,9150409303414520447096),(1116,11437373174605322534943),(1117,3416445),(1118,1044962120432017577),(1119,27808430157957108704247816),(1121,1544768760739938326),(1126,711654512695975969),(1128,756683907134595081),(1132,127557242003632),(1133,544992733543440434),(1140,999917878961823879),(1145,13208413748962577801223),(1150,106115489849489),(1151,201218077605927),(1159,15385039467770274086965),(1163,1697890048424689700),(1175,869283249305419806),(1176,99513923272769),(1183,106115154362518),(1184,711649014467035166),(1196,544994935452770340),(1197,1387212592636117028),(1198,139102985756733),(1199,9150553451591300604024),(1200,1053948427958984857),(1201,37056632180424777868648959363538632844),(1202,574473094970082794893888102536),(1203,1035953266741813289),(1204,123314344747336099095494722),(1205,107598235332395619655786537),(1206,1035937876733272169),(1211,89464348038143194538647559),(1219,1950114167680049193),(1225,129757943226544),(1237,127005875314838),(1238,129757875667113),(1246,2515281263158786803703400460992540),(1250,999904682876256414),(1258,13208337187768711503919),(1264,8412616116501197168692),(1265,7969961814377993674887),(1266,9298185943824139755625),(1268,1053969318680010888),(1270,106114684674208),(1272,1139539361538695328),(1273,136902687924377),(1274,8633945524590527905937),(1275,869295345209041056),(1277,1116972980930379896),(1279,118761685827607),(1286,11363649248705133223965),(1294,8322318432),(1301,105181121531399714988720156),(1307,900775457254449221),(1312,1022660578532739117140299694130),(1324,12618036868861838114889),(1325,12618036870511105556559),(1326,846776247090651269),(1327,1540282755446382614),(1328,128655814025388),(1329,3416421),(1330,28412966809682178847457288),(1331,3579060201952221798408),(1332,12618009843414641926169),(1333,169328817659957),(1334,118761685901510),(1335,3383639),(1336,2810185),(1337,886458763716739087168616841238),(1338,3383607),(1339,2547993),(1340,2287643992258695602198),(1341,76473266007791357574488214),(1342,1261055728110796825),(1343,2810137),(1344,1265563178176757782),(1345,1540282755446104086),(1346,1396149973036736534),(1347,11437373172956055117855),(1348,186923151450197),(1349,118761685508249),(1350,136901278269492),(1351,1067452076055625780),(1352,136351589564536),(1353,12147720312),(1354,13208364209916567396422),(1355,1121515614495211592),(1356,977347095474798616),(1357,977365239832772680),(1358,977347096280104984),(1359,2810197),(1360,11400380605617169367072),(1361,855780697969049742),(1362,869283249036984350),(1363,7121159369465303056526),(1364,188571949088836),(1365,423386199433461828),(1366,977365238222061640),(1367,977365238222078024),(1368,64987179143083960426365063),(1369,14899749023),(1370,14429986975),(1371,2941271),(1372,11474329710398745780265),(1373,279253417023815716),(1374,1892542),(1375,15503728823),(1376,869281596346646558),(1377,100616455315606),(1378,136903694819497),(1379,864759854173691968),(1380,12282224790),(1381,3416405),(1382,12581116359116990316576),(1383,864738961506115607),(1384,229251731570724),(1385,900803498021822473),(1386,2793757),(1387,227806659927749087301925576716),(1388,29319919527918515213860896),(1389,13208332683068834390054),(1390,1026887242541228128),(1391,7121168378863580069916),(1392,57429843203460139597349006),(1393,16711876809),(1394,8006697660043565269044),(1395,954869236693827668),(1396,7969952819276588228756),(1397,106115489931424),(1398,106115489980583),(1399,169328482099236),(1400,16711122996),(1401,9150274193224595308596),(1402,139103590645948),(1403,139104864895060),(1404,16979525716),(1405,16979230772),(1406,262470492037476332793191841836),(1407,16040542380),(1408,139100301492276),(1409,16979525684),(1410,100616656568455),(1411,109959216431156),(1412,106115624304809),(1413,968384434159108228),(1414,1139538264442929327),(1415,106114684543129),(1416,3088693),(1417,99516272312348),(1418,869295344739147911),(1419,13134550210372348305444),(1420,574473094970082794893887996036),(1421,127558852092039),(1422,3416373),(1423,139101979771037),(1424,2793781),(1425,187470289715236),(1426,3136315825087020679204),(1427,3136315825087154921508),(1428,977365239832690760),(1429,2924885),(1430,31435797993682746101760036),(1431,855784546259771542),(1432,128655679742124),(1433,62870636653085369849487502),(1434,128150748948012475185659933),(1435,3514709),(1436,9297843613625530097688),(1437,1044941227764777096),(1438,725165861937872960),(1439,725165861937872926),(1440,614082944839078682571887001748),(1441,22885113960),(1442,7047444454062500708488),(1443,3383655),(1444,2941285),(1445,13171443699621292458022),(1446,1139541563179573424),(1447,186922681532467),(1448,999920078253432979),(1449,1044930232648499336),(1450,8560158544446727987336),(1451,106115624149152),(1452,1139538263033618601),(1453,279253417023799318),(1454,85838345315539250143535116),(1455,1071984266475577509),(1456,1071967223843987592),(1457,905329639316308104),(1458,1139516820409262233),(1459,9150553435095270719608),(1460,7969714102104837128325),(1461,8560262140434176311432),(1462,8560262144832491298952),(1463,169330361204789),(1464,711652310518341665),(1465,4464575992129231691817),(1466,31240779577655527425639675988981227375052806209540),(1467,119996218070693340481052697),(1469,1387141674270367780),(1470,2150183033198643116711202311913476),(1471,12581147876616525348872),(1472,1139531116677685405),(1473,1396149973036736550),(1474,1139539361270186141),(1475,125732122626613409284243529),(1476,215426352397781691466688806934),(1477,89464348029142593159110694),(1478,1531277205324840989),(1479,130857454403693),(1480,107598124629397786098835497),(1481,1053948427959009437),(1482,8412616123095850721344),(1483,1540282755446382662),(1484,28412966863738020437475350),(1485,76171108339870595209101516),(1486,104465886863513),(1487,136903559659604),(1488,28412966809694825110355993),(1489,1071984268556165296),(1490,1053948427489239197),(1491,12544240884268099321929),(1492,15237433991081509568537),(1493,186923151433779),(1494,1697907642758242340),(1495,130857723297873),(1496,76171108339870595208839340),(1497,67102393593621030745907350),(1498,10330361346455935041553),(1499,8412616116498780954676),(1500,2941239),(1501,8412616117598292582454),(1502,66497856896837421320347788),(1503,108202919607636520111628361),(1504,99135754459968184181399577),(1505,1053948428361834670),(1506,7084401004151520624668),(1507,153940822065177),(1508,238047824592932),(1509,1135012665455452224),(1510,1071986469257322701),(1511,15827774833589406449732),(1512,2924841),(1513,31133566412661804285370376),(1514,864776896871931929),(1515,1400637077976170504),(1516,2793753),(1517,1053948427824783505),(1518,2810165),(1519,1337586683192983560),(1520,12751593567),(1521,3394583760613008416790),(1522,1265559329550417942),(1523,3210116313280386695193),(1524,26297162157928486757777430),(1525,27808430166941764950343688),(1526,4464580486932766097461),(1527,1135007721478651934),(1528,9297983240056982413335),(1529,15973490871),(1530,869299194304913553),(1531,3394592769461530599446),(1532,6715326459403781218327),(1533,1955580071587937984520),(1534,1396146124611698710),(1535,1540278906014556182),(1536,10330505466592283009046),(1537,89464237222577360865640456),(1538,2109568691251464597811078703030280),(1539,7674624745369370738828),(1540,89464237222577360865640473),(1541,107598235323386772274356229),(1542,8523260544995784310824),(1543,869295345141809302),(1544,2941225),(1545,136904768675993),(1546,11437274089915827929119),(1547,15200585535083281694788),(1548,7822131103828367826967),(1549,170978085085234),(1550,13134568226422339821604),(1551,247610980104290664207699984388),(1552,130857454641328),(1554,1026918033095172228),(1555,124825649627337670324174870),(1556,128655813984433),(1557,1531292598621872157),(1558,128655813943456),(1559,62870636662092569238446216),(1560,1531292598487629853),(1561,2150128559605231334346751075393563),(1562,27808430103891370167156744),(1563,963857191877664901),(1564,423388948346871830),(1565,9298028308493077807134),(1566,869298644079460476),(1567,1053948428361777309),(1568,1053948427959181472),(1569,106115154387104),(1570,272378244514514778272773226518),(1571,257515709381291294091886379016),(1572,118210252169369),(1573,13356163207),(1574,124825428261900238379884582),(1575,16711999704),(1576,8486475169635688054937),(1577,3800443658184346378262),(1578,8633945521841279074461),(1579,1053964370273730719),(1580,113945317250806005604073494),(1581,1531274456680013892),(1582,1616826354777866278),(1583,12581165904211053658180),(1584,1053948428294553759),(1585,130857387212871),(1586,13208332683068297371689),(1587,187470759501860),(1588,12282282007),(1589,12281241623),(1590,3481957),(1591,972865490711134341),(1592,8486322015906839584791),(1595,12752183319),(1596,1697908742404227094),(1597,262468981064678267941168398340),(1598,855787295844065437),(1599,12953510054),(1600,66497856896837421320347796),(1601,15237433991081509568534),(1602,1035945576267300947),(1603,1892574),(1604,386578382959305069783817540949021254983697),(1605,62871559003799854343397511),(1606,104465886937222),(1607,1556591),(1608,16040517807),(1609,1499311),(1610,13208364209916567396390),(1611,12654934852911363571720),(1613,12618036865012607426579),(1614,3394583752916427022358),(1615,12953510038),(1616,3394583752916427022344),(1618,1818687),(1619,1396237933966934038),(1620,12282224793),(1621,9297978755151536250903),(1622,9298185943824139460677),(1623,3579051193653321211912),(1624,229254349103172),(1625,1878047778421571637),(1626,2150190453584585897409895756611588),(1627,14647012062339038109700),(1628,31435797993673398306619428),(1629,3468379745756368805910),(1630,1261038134381191187),(1631,1396149973036482579),(1633,106115154305174),(1634,118210453495967),(1635,9150553440590747844638),(1636,1531277205727518788),(1637,14429962399),(1638,139100838273117),(1639,126035018155287723565793317),(1640,106115690315806),(1641,1261025489930362899),(1642,9150589481488167305336),(1643,1117010918779633784),(1644,846844681832268996679970267158),(1645,27808430076882417256488985),(1646,887303695062114436),(1647,108202698242201285109932073),(1648,118761685901513),(1649,981897982156210240),(1650,1932061834005889032),(1651,11437229051169969717255),(1652,869298093987987615),(1653,14899601567),(1654,11437260579116744433689),(1655,7969961827575153287318),(1656,5030552625516973389041000359534712),(1657,586853704731496090487578239174),(1658,128657760198828),(1659,139104127295679),(1660,14899667103),(1661,869298093987979421),(1662,37480722203628425615786028),(1663,70729281737441757120159897),(1664,32038895664264827462058000),(1665,1639378441399271473),(1666,999917329072070806),(1667,1261030437799796741),(1668,1603340298196131876),(1670,14899749047),(1671,13208337187766832357414),(1672,1135029164841074718),(1673,9298127387684947132540),(1674,11437229051170506792998),(1675,7933005268139210096788),(1676,9298059832589212622917),(1677,104465886789671),(1678,70730204196258027646017668),(1679,13208337187768711176199),(1680,999904682673963038),(1681,13208337187768912715823),(1682,3088741),(1683,1134975279442411544),(1684,841831266974935055394060419076),(1685,122052971855926),(1686,7121258459652959666300),(1687,12617996332616565071891),(1688,247610980067397176060280905734),(1689,105565263986752),(1690,869298644079050780),(1691,106115490046128),(1692,544992731664162824),(1693,8560113501852780404871),(1694,20737630312),(1695,106115490046112),(1696,544992731664162838),(1697,4464580457792821968904),(1698,14429905055),(1699,968379477296332830),(1700,1135029716073283614),(1701,1396220891536703526),(1702,127558852673712),(1703,13134568226422474448964),(1704,981901280825409620),(1705,24093073512),(1706,19932323944),(1707,4464580462741496823816),(1708,37480722140567033904218156),(1709,12147720299),(1710,15503966398),(1711,269902968788186869195566759980),(1712,12147720276),(1713,869295343463219230),(1714,8560262138234951237713),(1715,238046415101974),(1716,1071984270166909129),(1717,15503909065),(1718,36573843245363280944029721),(1719,1004420926617862174),(1720,8560194582591139094664),(1722,99135754568059523376398344),(1723,108312969494662),(1724,1261048030589878297),(1725,99135754568056224505602065),(1726,954862087519248519),(1727,125356473286756),(1728,981902380337037398),(1729,89464348029139843910148101),(1730,1040449725718405270),(1731,169876694179862),(1732,10367538570177045364744),(1733,31433842382078812738494472),(1734,22079807592),(1735,127558852591782),(1736,9297978721614351212598),(1737,968378385771577503),(1738,138551350992993),(1739,1004420928631373854),(1740,1135025316550377502),(1741,4464580466589988864008),(1742,869294795519344656),(1743,11437229051169768464409),(1744,127007083511974),(1745,1818831),(1746,1761487),(1747,1044931881915940903),(1748,15571148998),(1749,136902083248192),(1750,262472306053458110236139733022),(1751,128657760116908),(1752,18740379517029239962648584),(1753,9335169515514481582200),(1754,9150634525732254580777),(1755,15348127970173423058976),(1756,106115489857681),(1757,70125667467949770584162437),(1758,8560262140434175893637),(1759,8560329690579020873862),(1760,13208945174268498190374),(1761,8781704148955860033681),(1762,1556655),(1763,1135024760351801409),(1764,7674633752569565028492),(1765,1433759),(1766,963875881762955350),(1767,53198639737299335484866695),(1768,7895918079571503816727),(1769,591805464962424588981524570308),(1770,1932094823381745732),(1771,1607835650211070020),(1772,11437445232199360462895),(1773,11437445226701466550279),(1774,3456759802610970293228846808983953707041439748),(1775,13208337187768711651407),(1776,215511728767022),(1777,104465886994601),(1778,120411020517574),(1780,1531279404817883141),(1781,122608969900183),(1782,104465885880343),(1783,1035950524204638342),(1784,14020088505352483135548),(1785,7707625167042290613445145177653308),(1786,7969961814378463568020),(1787,128658364178609),(1788,1035941177416278153),(1789,1044961021591658672),(1790,12618036865013211799574),(1791,1950149352387682354),(1792,999917878961954969),(1793,139102986404013),(1794,972895730301067417),(1795,1035950523265114246),(1796,8486475169636828758150),(1797,7969714103204348756103),(1798,169880721203282),(1799,12617996332616766644255),(1800,255046176679795867854066466838),(1801,972865490711117959),(1802,1396163716931960851),(1803,62870636653085369849487496),(1804,3468402264857574301727),(1805,1121527164670107745),(1806,255046176938135870873455444041),(1807,6004316231099598000573751083728900),(1808,4219177001118470015299023543566472),(1809,1531279404817883209),(1810,12618036868861838041110),(1811,7969961830870668173448),(1812,126456790704296),(1813,119311441600695),(1814,37480722203628425615786021),(1815,1121523864927010968),(1816,272378244514564324466885181462),(1817,8633945524590729207953),(1818,12654934865557425012774),(1819,1053964371548692637),(1820,3800484189481279758372),(1821,106115624304815),(1822,1035925232349929606),(1823,32644834507279763442909252),(1824,1540353673946374166),(1825,186923352809557),(1826,12617964804669589348377),(1828,7969961814378463568008),(1829,2213848007115335213078),(1830,534850246823776878918754173062),(1831,1581231),(1832,14899699867),(1833,7261830578286269596025549368918022),(1834,1261061226339966998),(1835,1531277205324726301),(1836,62871706577752443885592712),(1837,4464580491881843695638),(1838,187470759501874),(1839,14899724463),(1840,20871848040),(1841,45640750174646680762785830),(1842,8117540287063193264261),(1843,711647912471830561),(1844,118211795476633),(1845,981897982155882520),(1846,130857588678828),(1847,103374594981762692249214998),(1848,8043649699386536173714),(1849,869287647956467848),(1850,1139540462862344349),(1851,1139516819939500185),(1852,206716306792489),(1853,106114214781081),(1854,6004321182859828938078344638955526),(1855,1261024940040331286),(1856,36573843357968116377640985),(1857,981888633220071579),(1858,13893091487),(1859,13909236889828251287559),(1860,2924853),(1861,3210102802479961022486),(1862,118761685901462),(1863,4501446951832616607794),(1864,15975272215088604815391),(1865,127008090284239),(1866,14899863751),(1867,14899863742),(1868,1400671166997897238),(1869,28412966877252667945951263),(1870,1387177409069375541),(1871,312047773396463397028901846949616248358679174914818052),(1872,972895727079465095),(1873,31133566520765789206003734),(1874,972895730300936327),(1875,1387177408398270493),(1876,22817710147),(1877,2040039),(1878,8560081976655523029127),(1879,1387177408264028189),(1880,1062977069368484009),(1881,968373436022988947),(1882,70126183859670450447646854),(1883,206716307021865),(1884,8560158541147924627616),(1885,1071986467646464175),(1886,3136315825087490465842),(1887,31133418915280303409061913),(1888,8781695141207319584934),(1889,16711876777),(1890,106115154436265),(1891,4464580473187864035364),(1892,106115154239623),(1893,16711868617),(1894,1135013221117460604),(1895,107598235323386772274618404),(1896,67103352950436192794558599),(1897,529893651406141811864989008023),(1898,680110071166009369),(1899,544992735691202645),(1900,1261030437799796753),(1901,1139539361538752701),(1902,65289927183388373549236359),(1903,4464580470438883541014),(1904,1531292599292977237),(1905,869299194304913561),(1906,12617982821817683009561),(1907,76170960756910256521871532),(1908,1261023840260202504),(1909,12130544221903226470881691335905116169),(1910,129757942775889),(1911,8560113505701406646407),(1912,1121515609998917656),(1913,9150292209824074612856),(1914,262463237744553761983627837444),(1915,8412679160296561352741),(1916,9298059812248247607377),(1917,11363757359288130379812),(1918,178283314408939000453610389508),(1919,247607956756593339174915981316),(1920,3468379745757912367129),(1921,119860593524832),(1922,1139541563179376841),(1923,262470492037476332790507159556),(1924,93698872323617310477033496),(1925,999917878961954963),(1926,1387164214124494889),(1927,1387164214258737193),(1928,11363649245956354228265),(1929,1044931881915957381),(1930,8744747577974843482260),(1931,3468379745756368855065),(1932,3468379745758583447577),(1933,1044962121572753543),(1934,119687567288493311217205314),(1935,1387144422915194909),(1936,17614096571487847391846150224063021060),(1937,990909029500002437),(1938,11437373172956055117849),(1940,1035941177416278159),(1942,118209782268057),(1943,4464580490782197588004),(1944,17613609726801645310645872814238875652),(1945,130857387474983),(1946,36573843357957120254713887),(1948,130857387729062),(1949,89464348029142593159110664),(1950,130857454854279),(1951,13909236883231651323929),(1952,59489240657964740403864085509127462950),(1953,13134550210374361653293),(1954,2150190453584401461496005454520324),(1955,881444743842984925567394422825),(1956,89464347812967061796225029),(1957,36573843430019112808931369),(1958,8191327264457341788313),(1959,89464347903039054343864345),(1960,4665489063924219245439207366377620),(1961,118761685573767),(1962,272378244514577812723161440294),(1963,56831393532348857358355310152226381846),(1964,851246857006260274),(1965,1134999473195065384),(1966,1531279404348096585),(1967,12953509911),(1968,15089828501747556081668),(1969,10404369016175280226331),(1970,869295345208918175),(1971,99135754491495030974652433),(1972,62871559003799853940744334),(1974,119989097627488584571437060),(1975,810730399923077150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755665,get4 s2755665 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755665 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x956386874f14a5 0x2bf20f6ca3503d9 0x226a163c47f04ea 0x1d4c69944a1873a) (w 0x1d4c4c744d58baa 0x244a26ac4d509b3 0xda2317c8f70e22 0x1b843a24369845e)) (q (w 0x24e42028cfb0d03 0xf6464f898d1c1e 0xda458946e19cea 0x269c370891a86d3) (w 0x29c316862f06d2 0x229453785c90242 0x175c2ea8e5b0e36 0x1c541b446e189aa))) (q (q (w 0xb0c2eb85d50b92 0x29c26a86e10c5e 0x356c4d042c38baa 0x15a416181ec89ab) (w 0x155438d88a71596 0x34cc1b4862e83db 0xda664f89c08587 0xe441fa83fb05ad)) (q (w 0x1a9444d46e1802e 0x178443b472d8d4e 0xcbe19787ca8f0b 0x1ea612282dd06f1) (w 0x108612584211081 0x1eee25184791cf9 0x263a3fbc5d10785 0x1edc73e47f99a66)))) (q (q (q (w 0xb1e15487cb058e 0x20be52d8a5916f9 0x29ea43bc70d1775 0x5c4958a3d0482) (w 0x36a2120c8770e1a 0x291452688778cfe 0x18742e885cf0482 0x92c60f849f08f2)) (q (w 0x90623884fb0b92 0x1eec39b8421183d 0x223c3da824106f2 0x48411e87670eba) (w 0x298c457876f0f8a 0x2b2c2b4856b09f6 0x29bc2bc8043114e 0x396c2aa871b114a))) (q (q (w 0x28ec57a8a308483 0xdcc12583ab0e6e 0x17462e4836106ea 0x1dd416387f50fed) (w 0x1cdc3d48303083e 0xde415482ad06be 0x904124801f06ea 0x174402184fb047a)) (q (w 0x15ac4528a6f0af2 0x15544538acb0ad2 0x1c6c45787c50ede 0x9544e942419cb6) (w 0x26ec4208a3f193e 0x396c09082410d42 0x229c53188af0ede 0x11cc22b42418e36))))) (q (q (q (q (w 0x214442a87c7101a 0x135a12ac4fb0bc6 0x107e23984790fa6 0x2df4404847f087d) (w 0x1cc444d841f08ae 0x290221fc4fb04aa 0x1746239841f0fa6 0x906053824103d9)) (q (w 0x26a23dac70d1461 0x39b23ddc91d07b2 0x5c59847f5802e 0x17742e788288fef) (w 0x21563fb8396901b 0xaa2197c335065d 0x1f2c197830300f2 0x28aa03cc23d0ebe))) (q (q (w 0x1e4153432f899e 0x1e2203cc23d196a 0x92c27d861d09ae 0x1cb457785690ad6) (w 0xcd623c855506ba 0x1d9445288a71596 0x1e2638d88af0ede 0x15a42b584fb183d)) (q (w 0x16d41ce882c919f 0x29c11e87888b6b 0x2bbc12588ce8f13 0x4e4053823d0f12) (w 0x2b2c457876f027e 0x1e262aa871b114e 0x1e24416c24915dd 0x1e2638d88af0ede)))) (q (q (q (w 0xe861c283a11135 0x29bc2bc878903d9 0x90438d8e5b114a 0x327c4dd42418aaa) (w 0x254638689ce8f13 0x1c34484495793b2 0x174425083729347 0x155420f861d06c2)) (q (w 0x274c1ae8788883f 0x107c2b544a18e5a 0x15a42aa85cb0ba6 0x48411e87530942) (w 0x229c56588af0ede 0x29bc72d85790086 0x1d342aa871b114a 0x307c6988f488943))) (q (q (w 0x226c41784d68ba3 0x1fec1e1839d0e5a 0xdd4408880f048a 0xc1b0845706e6) (w 0x24fc4dd400394de 0x9c418182c713a6 0x1ea41ba82a906be 0x34c42e88249105a)) (q (w 0x8f43a98003183e 0x22bc3b787c50242 0x10c4538acb171a 0x1c6c4528a6f0af2) (w 0x172c2508e5b0aaa 0x229c565856b0ba6 0x2b2c2b485550e36 0x9042aa871b114e)))))) (q (q (q (q (q (w 0x7b4120874d014e 0x1d9c44784208007 0x1754163c45306c2 0x15a42b583750ba6) (w 0x396c021824b047a 0x1dbc4528a6f0af2 0x29c1208a63115e 0x155438d88a71596)) (q (w 0x10143a240038006 0xe00181ec8483 0x252a0f6c47b083d 0xc0e38689b719f2) (w 0xe764da8cf91291 0xaa208bc03f022d 0x45c2be80410076 0x270467c8954822f))) (q (q (w 0x17dc50e85fd0606 0xdd432082c68607 0xb1e12585690ad6 0x107e67c85fd12a9) (w 0x29bc1258117058d 0xc45287c50606 0x1dbc4538acb14c6 0x29c11e871b115e)) (q (w 0x34344e742c78aaa 0x32d43274303936e 0xde2210c36106be 0x1d62250c2450776) (w 0x954428857d0272 0x1dca12ac4fb0bc6 0x195426b45d18272 0x136c139889b0a46)))) (q (q (q (w 0x1d9c11d882b066a 0x17440048765119e 0x1fcc45683af036e 0x2294396882d168e) (w 0xd741b98e431d0e 0x15542b4856b09f6 0x2bbc12288a71596 0x8ee38d88af0ede)) (q (w 0x1d7c0f681390af9 0x9542fd8f1d16fa 0x15ac72184fb0476 0x29bc4538acb0ad2) (w 0x1cb4457876f105a 0x1c6c1ae8e87114a 0xc053823d0aaa 0x1dbc1638f0f058e))) (q (q (w 0x18120f6c71b115e 0x1f243b3885b026e 0xa94258423b89b6 0x204427784570caa) (w 0x22b441088a5168e 0xb1e64f89cc84ab 0x26d219ac6cb1e71 0x17dc26bc9cd1a1a)) (q (w 0xc0f6874f0e9a 0x148c3b3825489df 0x15f411d81390a36 0x1774398843f1136) (w 0x2bbc72183730baa 0x30c453785690ad6 0x1dbc41688a71596 0x3a1c452872d115e))))) (q (q (q (q (w 0x8ee2aa871b06ba 0x8ea12ac2790ca9 0x7b400180a7047a 0x1dbc2778f0f09de) (w 0x22720f6c71b115e 0x203c3d8423b829e 0x1042588e1f08ae 0x147c28d857d0076)) (q (w 0x1042be44578002 0x1ec423d80671c3e 0x422b87d316fa 0x2634686898e8003) (w 0x115e0a7886a8083 0x1c444d387151489 0x24e2277c1ed1336 0x17f42fb898d19f2))) (q (q (w 0x13bc2fe8d270e22 0x13be0f68003014e 0xaa22f1c139197d 0x38543b38025003e) (w 0x267419a899e8c0b 0x190600b8a608c3b 0x29ea16bc01705ad 0x5c1fb4773802e)) (q (w 0x1e2600b8ba487ef 0x2e123d4c0171761 0x5c1e5480f802e 0x20b600b8bc28797) (w 0x2e6a417c017187d 0x5c62a4851802e 0x28ae00b8c6093bb 0x2112520c0171881)))) (q (q (q (w 0x5c4544845802e 0x292600b8c569153 0x3a4f4c01713d1 0x5c4fa400f802e) (w 0xd3e00b834e93eb 0x52009c0170025 0x5c19e4015802e 0x294600b8cf4867b)) (q (w 0x30a252ac01717b5 0x5c6e14a61802e 0x2bd600b8c2c94f7 0x27c2589c0171bed) (w 0x5c5c949f1802e 0x2de600b8d1c9663 0x1d6a5bec0171b5d 0x5c71b475b802e))) (q (q (w 0x2e4e00b8e32970b 0x16ea4b0c01712c1 0x5c67f45bb802e 0x2e9600b8ee69737) (w 0x2aa3a5c0170e95 0x5c76d40ab802e 0xe861b183a0802f 0x267a5d8c70d147d)) (q (w 0x2f0e49c898f0ef6 0x2f0c394870d1afd 0x44b4860504f2 0x15a42b585d309aa) (w 0x1411e81ed0aaa 0x22bc3e287f30bee 0x229453788a71596 0x13bc38d88ad1042))))))) (q (q (q (q (q (q (w 0x17e42fd85fd0e52 0x1d4c15180030f6a 0x1d3452940018f6a 0x8ee0a2823a89ab) (w 0xa9a277c82d06f9 0x241a302c2430656 0x8bc4944bdb954a 0x2b2c56385689847)) (q (w 0x27642aa871b114e 0x308c57a4ac78002 0x2b2c6158ac70e9a 0x14483871b114e) (w 0x227a614c74d0546 0x30a44cd489f801e 0x30a615181ed0e9a 0x15a42eb8d350861))) (q (q (w 0x25545658229080a 0x287438d85fd114e 0x155461489a71226 0xa8c00281ed0006) (w 0x1f3a563cac70002 0x1d3c5634c2987d6 0x30b46ca8a1c985b 0x60008ac7082e)) (q (w 0x241c4cd841d1399 0xf2c648874a883b 0x24a4086837d07b6 0xf2e483899b136a) (w 0x3adc4538acb1511 0x172420e474b8002 0x140f6862d0baa 0x30c4000874b0546)))) (q (q (q (w 0x3adc4538acb0aaa 0x3d0220ec74f0002 0x47c13c83a107e6 0x1021f9cb470c52) (w 0x17242fb85d70586 0x18b420e8ed701be 0x1400181ed0002 0xb0c5e1474b8546)) (q (w 0x175c4b487ff07e6 0x7b42aa85fd0bf6 0x18b42fb8005047a 0xc76b85c9083a) (w 0x22bc3f988a50546 0x37c000874b1d6e 0x1d4c15181ed083a 0x420e8a3a8003))) (q (q (w 0x40f6899b0e22 0x5443540018546 0x5400988948007 0x104c5244005801e) (w 0x1c444d042c38e8e 0x452982a303da 0x29c47a4001883a 0x1b4c41640a78002)) (q (w 0xfce6a98a9483db 0x3e220ec411071d 0xcfc417474b8322 0x1ffe1ff84350862) (w 0x28760b38bdb15e9 0x25fa563c35d1d0d 0x7b42174bc38002 0x1a6c5aa86410f52))))) (q (q (q (q (w 0x28ca0f6c3570136 0xf3c3204c2d990e 0x10c261fc435086e 0xcfc1a4882d0c82) (w 0xf543204c3f987e 0x31061ab8435086e 0x2a7c6fe4c559252 0x3186497892898af)) (q (w 0x1d2467d86d3105d 0x1902639c40506ae 0x4c44f4c758d76 0x20c150489f802a) (w 0xb0415c89ad1933 0x1a4c320825b0d76 0x100c1ff8357133a 0x2bac1e485ba9947))) (q (q (w 0x20da65fc229161e 0x10d241bc00f002a 0xf5c1e486410b76 0x8a456f4cc195d6) (w 0x2d0c5c64adf9982 0xfd42dd4adf95be 0x27da67ac4370862 0x33d41e488a90b76)) (q (w 0x33d6314863a93ef 0xea41c781e71da5 0x394a0f3c39105ae 0x4c0014cff9a3e) (w 0xecc3e74003801e 0x102c16b4d0b875a 0x23fc31544138826 0x11ec2be48ff952a)))) (q (q (q (w 0x349e314863c9a3b 0x30b2698c70d1301 0x1b1c3a44c2d8c52 0x347609f8d1c9a67) (w 0x1cfa59fcb3f1251 0x17a47814d35901e 0x203c35f8b1f0e7e 0x103c49487f70da2)) (q (w 0x35fe30d8ed69ae7 0x241a6d4c5551d01 0x229453789b51c8a 0x15546d6851f0e36) (w 0x3b5c2ee81e50b66 0x29bc1b28f569b5f 0x22b43f987971596 0x1c6c45788a7114a))) (q (q (w 0x241c6e1c13d0002 0x28ec6d781e5136a 0x2cf26d7cd7f0e22 0x1a6c15f4de79262) (w 0x1d3c4e64df786b2 0x1c4451d8c551c1f 0x44bf89291bce 0x31542f080de98ab)) (q (w 0x31566d78d7f1dae 0x9c41478c451465 0x147c291838f0242 0x25246d684111592) (w 0xdfc26b4c4593ce 0x15542ee8c4509da 0x315476b85b30bee 0x35fc483800112fe)))))) (q (q (q (q (q (w 0xc3226bcd7f01be 0x8ee12b825d0476 0x59c11d87850795 0x17dc000897f09ae) (w 0x31541bf8d7f1dae 0x2f143fb8de28797 0xa3443343db87b6 0xc343fb80fd071e)) (q (w 0x7340e4837d05ea 0x36b217ac3db14ba 0x16cc2ea85dd1b86 0xf6e6d4851f1dae) (w 0x266a26bc5d51335 0x2e1a1e5c3cb1afe 0x318470744ed9596 0x1e160fc8d41025a))) (q (q (w 0x112c229803f00f5 0x3d5c2be816d0406 0x36b43bc812d02d6 0x17742ea85b3101a) (w 0x28ca03dc5550ad6 0x1bfc561864d051e 0x1ffc4e683b706e6 0x180c2be89490242)) (q (w 0x1e1403d851f0a46 0x1dbc5658a6f168e 0x229c45289b50f2e 0x241c38d83db115e) (w 0x25fc4f383cb0aaa 0x17542f089290002 0x1d3c59e43db9dae 0x404085889c8a47)))) (q (q (q (w 0x4620897e8ef3 0x178449483db0a46 0x17547078ed70baa 0xd3416b43db9dae) (w 0x3d8c2e845238682 0x15ac012875f0bc6 0x1554563835d06ea 0x22bc3b787f3115a)) (q (w 0x178e3cd88a71596 0xd961b281331ead 0x28ec3d584530f69 0x229c56585550ad6) (w 0xe723c2c9e70e36 0x4b473f479b8bee 0xd943c2879b0f57 0x1fcc3cb8acb14de))) (q (q (w 0x22bc45388a5115a 0x35fc4f389070e36 0x20023c2c3db0002 0x298c56587b5185a) (w 0x15544de871b114e 0x59c11e8ed70b66 0xf6c51d839d0c06 0x1e6e2fb87851afe)) (q (w 0x108c1af8d2315f9 0xf9c78f80071466 0x1dbc5a38a310d96 0x1c343a18747100a) (w 0x7fc38d88af114a 0x177c68689cd076a 0x26d41ce86030f36 0xf2c76b85b30bee))))) (q (q (q (q (w 0x28ec3c28167047a 0x15aa1cec3db1afe 0x1e6e2d98dad09f6 0xcbc42c85e310a5) (w 0x2b2c2aa85b30f36 0x2cf4660432f914e 0x24a419788b9139a 0xd7451d8167047a)) (q (w 0x20a2197c8af0fe6 0x1744552875f0c06 0x273401281b71982 0x3c7c57783730ad6) (w 0x1dbc565832f0bbe 0xd7445788a7115a 0x28ec1ce871b158e 0x59c11e8d7f12fe))) (q (q (w 0x42aa83db0f0a 0x6de1e58ed70b66 0xcbe09681fb1a81 0xe764d48cc11381) (w 0xf2e4b88d0d12e5 0xf6e206840705ad 0x2b3a203c1211871 0x79a206c121193e)) (q (w 0xffc217833f0692 0x16ce4f883d903cf 0x23e447d891311de 0x24744f4892c8ba3) (w 0x27422efcac1044e 0x2dd42ef89a913d2 0x7e40b8805f003e 0x177e2aa8131025a)))) (q (q (q (w 0xe742f1cd63159d 0x4b4754856b0bbe 0x1e5c5658a6f0242 0x22bc45388a51cb6) (w 0x15542ba85d10e36 0x175c2ea85cb014e 0x17460db8ed70ba6 0x1322216c3d90859)) (q (w 0x1d4c2e845df8d36 0x1e163a6862e8ba3 0x244a3cdc1331cb5 0x89c053874d085a) (w 0x15545c688ef11e2 0x2b2c09e8f0911f6 0x22bc4538e5b0fe6 0x1e6c47d87850e36))) (q (q (w 0x29e0db85d10ea6 0x25c44b98f5f1cb5 0x5c217442d8002 0x24d42e8c3ff06ae) (w 0x2cc41ce4785923a 0x1e163a68785045e 0x14b618f852d1d29 0x44b88c9f12e5)) (q (w 0xd4322846e90a7 0x131c16086f50a1e 0x15044d7809b0d36 0x327c29c88d506ae) (w 0x19160fc82330c4e 0x11c43228c430739 0x2b2c53788610af2 0x158c3c28b8d1072)))))))) (q (q (q (q (q (q (q (w 0x185a1cec74d0aaa 0x19163a387450a66 0x1a6c4e78e1d138d 0x338a42cc5550d26) (w 0x1dcc2a588b98bd2 0x2e3452c891f138e 0x218442f8acb14de 0x2c7c45c49bd8aaa)) (q (w 0x297635f83df0ee6 0x235c306854f19c5 0x80410a893d1066 0x26f43138a5d123e) (w 0x2d6437685390a52 0x1afc4d689d110b2 0x27644d4830d069a 0x484429874d073a))) (q (q (w 0x8bc4f842159cb6 0x25c44b9898b1232 0x1dca1cec0010f0a 0x34d23c2c30d0d7e) (w 0x396a419c6df0da6 0x247c3c288538242 0x175c1ce89d91352 0x85610a85c90baa)) (q (w 0xf6473a86810865 0x17542eb898b1232 0x10141148a890b92 0x229c09e8acb126e) (w 0x44b9871b1cb6 0xe760db80a7042a 0x2b7c3a68e7b1955 0xdfc2aa8e5b027a)))) (q (q (q (w 0x18cc2da889a8d03 0x1a0410a47858ece 0xe761ce81b7014e 0x1a06306861519c5) (w 0xdd41b987230f09 0x4e44ab87858ad6 0x229472d876f1596 0x2b1c1ae88af114e)) (q (w 0x2764388898f0e36 0x8541ce8ed70baa 0x59c11e81b70aaa 0x2c423740a7814e) (w 0xb04179873e842b 0xe7634d834d0d7e 0x1d4c0534859861a 0x26f60db8e5a814f))) (q (q (w 0x48464f840d11f5 0x26f605389bd136a 0xa1c61f882d03cd 0x1e6c4834a5d98fe) (w 0x29c0db89bd0f37 0xa1c11d84ee937b 0x484163423b98fe 0x30fa277c9b51872)) (q (w 0x8ee64f823b02e6 0x6d459e810d05e9 0x247c2f087f885eb 0x17244da823b05ea) (w 0x8ee216899b09de 0x1c540f68a371461 0x2b2c2b289cd0e22 0xbd62aa8a5f108e))))) (q (q (q (q (w 0xbd409e8a1d1399 0x30fc2f08c2285eb 0xbd44e687111476 0x29c4de823b1786) (w 0x8ee053899b036e 0x26d40968ac91291 0x6dc72d8121120e 0x29c0db879b014e)) (q (w 0x183430a8f0285eb 0x29c498823a885b 0x270211dc0a71336 0x26c1ce445788ae) (w 0x1e6e01288ce89df 0x112c51986831461 0x1d2a341ca0508f2 0x214c163474b86c2))) (q (q (w 0x226c319843e858f 0x15e401287310b9e 0xdcc61885690ad6 0x2b2c5378a3b15de) (w 0x229c4528cc10ede 0x4f438d8aa5115e 0x396c16389b506ba 0x25fc4f38555139a)) (q (w 0x1e143cd42c78002 0x10fe2b5856906ea 0x26d409084ef0619 0x229c56585690b92) (w 0x1c6c2aa874f1476 0xb1c72d800112fe 0x6dc11d80a705ea 0x25fc4da856b0d06)))) (q (q (q (w 0x11c44538acb0002 0x1c6c4528a6f0af2 0x13be05381b70aaa 0x10fc041849f0b4d) (w 0x15d42b18b410ef2 0x10fe4f387190aaa 0x169e1d9824f06e1 0x10fa341c3ad0f9d)) (q (w 0x4e478f8929167e 0x1d3c277835d027a 0x2b2c53785790086 0x229c45281210ede) (w 0xb1c38d8e5b115e 0x42aa897f05ea 0x29e11d80a7036e 0x6de09681210bc5))) (q (q (w 0x1a24365834d0dd9 0xb1e00988368477 0xfda17ac3f505ad 0xfd677184370692) (w 0xada17ac3fb05e9 0xafa1fdc2890106 0x3c8221fc2b70d56 0x18a440044ef889a)) (q (w 0xae22f1ca631596 0x248a355cf1304de 0x1de64e38a111cee 0x94a3c2c7b71051) (w 0x193c523425385c6 0x1a943518271051e 0x29bc5a38a8318d2 0x1a9c45388a5104a)))))) (q (q (q (q (q (w 0x1d3451a46a58d4a 0x1d4c51a46a7814e 0x356a3dbc0a70f37 0x1a9e05389a10d4e) (w 0x1ffa3cdc79b13a5 0x1cb445247f9845e 0x274a400c35d0e36 0x26ec2fb87b71a1a)) (q (w 0x29c2aa86a71002 0x2614352871a8f6f 0x1a9c40089bb0002 0x63db80a70aaa) (w 0x30c42f083bf1079 0x56c0aa89fa814f 0x1a2c29786628d4b 0x1a9e22f84c48a5f))) (q (q (w 0xc32276c4ed174d 0x3aac4cf47b7916e 0x20de762882c9003 0x1ede12b825d0f6d) (w 0x40c45b8b0513f5 0x175461c483d8222 0x2bc426b8c3890a7 0x233e2eb8c3889af)) (q (w 0xe442fb812109ad 0x37da498c3ff0e8e 0x1b3c33049bd8132 0x15ac5ec8a7c943b) (w 0xd544754a378aaa 0x2a962fe8a5e9513 0x38d47224ac1827a 0x2b1e30688b29587)))) (q (q (q (w 0x2b7e2aa8c57174d 0x3d5a582c21b11d5 0x1fc4565879510e6 0x1ddc3b34b758fda) (w 0x21aa3bbca5b09b6 0x3c725e1c08f0106 0x375c31e4bc58ebe 0x12ac3638bae97b3)) (q (w 0xe1a5d7c479177e 0xb544264c2d8fda 0x31061218da685ab 0x1dde5378b470eed) (w 0x9ba622c5d517c5 0xafc176852f0016 0x317c2b24c55857a 0x317e559893898af))) (q (q (w 0x15545d38a9f1a39 0x31a640f84b0953f 0x13b6314855509d9 0x1c2c68ec0011471) (w 0x4b456489529a6b 0x20dc1be4d5b8242 0x1d444eb883d0f6e 0x29744eb47b79522)) (q (w 0x15d454987b70ea2 0x1c2c00089bf0002 0x1ab462b47b79a6a 0x2d1c2258629175e) (w 0x2e9c41f881f1072 0x321c525483d8aaa 0x1ae422e864694bb 0x1c540f68a0e9523))))) (q (q (q (q (w 0x29bc42f86270a82 0x23ac09e85fd14be 0x7e4114823312a6 0x38c5aa41ed987e) (w 0x35ec5d286f311d6 0x292c40f86890d96 0x112c5d38adf107e 0x461f85551486)) (q (w 0x17c5f540e386ae 0xd5c12f86930582 0x2d543204adf9222 0x2fac2fb805f0e8e) (w 0x38c507869b1872 0x7b4488813315be 0x17544eb8c3f03f2 0x42aa87290ea2))) (q (q (w 0x7b62fb8c8681c7 0x148a30ac615158d 0x38c54945238816 0x1c2c00087b71a3a) (w 0x1ede04c8d7081c7 0xf54563c6d30f51 0x17f462f4adf905e 0x4cc26b8baf8bee)) (q (w 0x2b9447b8931131a 0x1c7c4cf899d09da 0x263c34c8eab0e0e 0x269c4cd87510baa) (w 0x135e00080e3134a 0x38c26b80011601 0x135e565856a81c7 0x112c2aa8aa91bf9)))) (q (q (q (w 0x2b961288b269263 0x13242668525063d 0x1e5459b8f569603 0x315e3ef87e714de) (w 0x1ea297c28f0a5d 0x155470e407b8a3e 0x34d65908f1e98bf 0x29626b1c35d171a)) (q (w 0x2aa62aa844b1552 0xfac58e800715f9 0x29c42554d7f87d2 0xc5e18b82a094e3) (w 0x15aa6d4c3ed1d35 0xc2c1cd46338c66 0xd7469a8c309b5f 0x102e2058bb29a6b))) (q (q (w 0x45d9c75114ad 0x370e00089d71a3a 0x23ac5c685411599 0x7e411782331266) (w 0x375e70c89be959b 0x254c2fe8acd1886 0x155451c85d5161e 0x378e1ab80011222)) (q (w 0xc326f3c2291ec9 0xffc21782f3080e 0x254c2fe8dd706ae 0xb0451c85d5161e) (w 0x378c507809b0d36 0x295c000891106ae 0x29aa6ebcdc30002 0x33a44df8de38756))))))) (q (q (q (q (q (q (w 0x12c26fbc3571eca 0x16dc0b4880703ae 0x15046bd80a3013e 0xefc0df81bb00e6) (w 0x89c115893311d6 0x1dbc3cb8df703f2 0x20fc40f88430f46 0x15542b48acb10c2)) (q (w 0x40718a390baa 0x2fac252862683af 0x4b42fe820714d2 0x29bc43081d712a6) (w 0x17542b488391596 0x75e00085551472 0x189c17985f716f9 0x201e02f80dd0582))) (q (q (w 0x185470ec54b0de9 0x48418681f705f6 0xf94069880702d2 0x6ec58a818f085e) (w 0x23ac4df83bf16ba 0x89c1158a7d1266 0xdac2028df703f2 0x210c3d1876f0f2e)) (q (w 0x15a4565886111b2 0x295c51c85d50aaa 0x35920fbc69b06ae 0x2fac313847100be) (w 0x4b42fe820714d2 0x29bc43081f712a6 0x17542b488391596 0x283c34d8a390b56)))) (q (q (q (w 0x15542ba856303ae 0x59c6e1800114ae 0x15a20ebc0e31bae 0x2cdc7228a5f00f6) (w 0x1f7c3f38a6f0f2a 0x7de102816a80f7 0xdcc22983610d51 0x2c746598a6f09b6)) (q (w 0x1e342ee85cf0c06 0x5ac5f18cbb0f1e 0x3152301c12d040a 0x1a2c147852f1636) (w 0x4cc2aa807a8a5f 0x14be383852e80f7 0x201e10283ed14f1 0x2e1a58dc7511465))) (q (q (w 0x14bc58d862909ae 0x15542ba849f0896 0x135e0eb80e306d6 0x9c452f8ab71929) (w 0xe3c09085f70d8e 0x104456487470e8a 0x135c3a88a9c956f 0x75c34c871f0002)) (q (w 0x135c3a88a3089af 0x1e1226bc1d70e0e 0x17ec2fc8cff0892 0x317c5a38c6d0f0b) (w 0x20fc498862908f2 0x14bc5d389d11072 0x273c4f985d5138e 0x8f426b88fb139a))))) (q (q (q (q (w 0xdac15185550aea 0x75c383837f01c6 0x127c34c8e2e89af 0x59c0eb85751637) (w 0x2adc301894898ab 0x1d444f383b70aaa 0x1024422460381c6 0xe3c25c84ad057e)) (q (w 0x12b61478409917a 0x1a7456286031466 0x1d440eb8c55140a 0x75c38387511462) (w 0x30e42fe893c8c07 0x273c1bf81b7156e 0x6de4e685d50e0e 0xa3c29784090e3d))) (q (q (w 0x180c0db89d10d16 0x38c1b5857509ae 0xd7475e41b783ae 0x155450289b50896) (w 0x10263a880e3076e 0x10244f98751120d 0x1c1c518440983ae 0x10240eb875109af)) (q (w 0x26d403d8a6a8813 0xa8c1db84090ea2 0x10260db81e501c6 0x4e478e82510ebd) (w 0x24c462f844917b2 0x31b454f844b0c52 0x15542ea8ba7107e 0x180c75589d08c07)))) (q (q (q (w 0x6dc4d481e501c6 0x23ec4f989c7139a 0x273a345c40903ae 0x75c3458a9f8e0e) (w 0x188461c468b8812 0x17543458133188a 0x6dc20489a9139a 0x29c452c41b78aaa)) (q (w 0x11e4276861b0c46 0x28442258a3b0aaa 0x6dc0eb891313e6 0x13b67558a4c8813) (w 0x10260eb81b70812 0x1024345c7071489 0x3154204c1b703ae 0x2f662fe8f1894e3))) (q (q (w 0x28ec5ec8ab712a9 0x33fe0db89d90812 0x2b1467f84ad1499 0x6dc5388a110d3a) (w 0x17e46bf44ad83ae 0x29e43c784510a3e 0x29f451b8be71e02 0x27f425689c10266)) (q (w 0x2764204821d01c6 0x6dc34581b71476 0x1a6441e41b783ae 0x1ffc49444098bc2) (w 0x102648384091846 0x28ca256ca9d1d85 0x12b424f84090a5e 0x10261b580010aea)))))) (q (q (q (q (q (w 0x12b62f083bf0ad9 0xf5441783250f51 0x105c59e8435086e 0x15b425689288adb) (w 0x2baa256c62d06ae 0x3aac519456d905e 0x28de2258e3e8fff 0x1a6441e872f0959)) (q (w 0x241c4da835d146e 0x18a420485550896 0x3b0c0eb44098ffe 0x38c0008409153a) (w 0x310a204c1d7036e 0x1a6438f8c9f02f2 0x28de75589b8895b 0x2c3c4a68c711549))) (q (q (w 0x8bc417843694e3 0x33fe3568eec954b 0x29bc1ab8eab14e1 0x17545d38839095a) (w 0x8bc2b64a718aaa 0x75c53881b68adb 0x1e1462f4a718812 0x18a430184791262)) (q (w 0x20e45a380e30546 0x15545d3883f18da 0x29c432d46038baa 0x158c24f86030d32) (w 0x102411e81d70aea 0x196e7558a088c07 0x3aac485478593e6 0x38623c2c78514e3)))) (q (q (q (w 0x2c3c4a18d658bfa 0x17541ab84ad135e 0xcfc21a44ad93e6 0x2d8219fc56d0806) (w 0x15b637987a90982 0x34341c885f7080d 0x35944784d7f87fe 0x32526e1c5d50f12)) (q (w 0x1dbc5a383771882 0x15a41df88431072 0x23e41ae8dc311de 0xd5c2b686c71afe) (w 0x1e142ea862d0aaa 0x12b44808ac50d3a 0x6dc30180e30812 0xef41cd440983ae))) (q (q (w 0x297c1c4830b03b2 0x4cc7928a7d14d6 0x1dbc3cb87f306ba 0xc2e41c8a6f1086) (w 0xafa1cdcc550811 0x12b614788bd0972 0x79c2f0882f1251 0x15d46488c431afe)) (q (w 0x1a6438f856d02ce 0x10da25cc62d06ae 0xeac53e860383f2 0x155444d8e8f0f1a) (w 0x1cc42b4469d86ba 0x1a7403d830b14d6 0x28cc31484b9136a 0xd5c50289e71d56))))) (q (q (q (q (w 0x6dc20b82a30aaa 0xe6c071840903ae 0x130417b86f480f7 0xae478982bf04de) (w 0x28dc314864f04e2 0x16a42b686c71afe 0x1a641ab871f0616 0x105c1b585750ac6)) (q (w 0x59c31681d7036e 0x17542b48839168e 0x38c2aa840900f6 0x30c43fc892a80f7) (w 0x17f452c88471596 0x281c297894b147a 0x1c1c48489f31bce 0xe6e1b585550aea))) (q (q (w 0x314a204c9f3140d 0x2c3c4a584b9827a 0x1c1c1ab89b7147a 0x127c2d485d500f6) (w 0x1a6438f85630aea 0x2422297c1d7036e 0x3aac29787070812 0x38c1ab84d70736)) (q (w 0xe6e03d81d7036e 0x102603d84d703ad 0xc2c3838d7f136d 0xe6c20485d50ad2) (w 0x105c071855500f6 0x255203dc1d7036e 0x81c49a88ed0eb6 0x30e465d85d70436)))) (q (q (q (w 0x8bc19f430b8266 0x3aac41e8a4c867f 0x175c4f98a110d32 0xe6e51d833f126a) (w 0x10bc2eb882f1269 0x2fcc1ab8d7f1922 0x17f4688440987fe 0x2704185852f8bee)) (q (w 0xe6c4898a3b0812 0x6dc03d8707148a 0x11fc783407b83ae 0xeb41b941b78906) (w 0x178c41287cd1056 0x1ec3948555163a 0x30b431480e306ba 0x2e220ebc0e306ba))) (q (q (w 0x11fc09c83eb04fa 0x16d474f87670fa2 0xdcc3918569075a 0x2b2c41285e30b4e) (w 0x1ec3948555163a 0xc2e31480e306ba 0x1d9c1cdc45315c9 0x15b64618a5e8813)) (q (w 0xdda2f1c21d1975 0x329a34ecb2d0dfe 0x1cc62b588430fe6 0x1a762b58b210d39) (w 0x1e1613f848317d1 0x26fc1ae85550e61 0x17dc2fe895319f2 0x209a398c00101c6))))))))) (q (q (q (q (q (q (q (q (w 0x1d7c393819b01f2 0x18a40eb878507d2 0xd7403d87290aaa 0x1f343cc8a5d01c6) (w 0x11442298f1d0fa6 0x27e42aa8d630e62 0x33e44df85f90bf6 0x42fb85fd12a6)) (q (w 0x32fc4eb419b81c6 0x376436441d79222 0x2d1c6438a4b152a 0x159442188390fe6) (w 0x225c4b484db08a2 0x4e4204835d13f2 0x75c0cd8577027e 0x17e44a98cf9137e))) (q (q (w 0x17dc68e85fd0bf6 0x27e403d80e30aaa 0x29bc52f419b8002 0x1554225856b1072) (w 0x102635f82d683af 0x131a2bbc13d137d 0xe7429687f51066 0x15d40a7869b13d2)) (q (w 0x111404d88590136 0x2b2c0eb856b141e 0x297c61c88470b92 0x75e03d80010aaa) (w 0x75c296c8cf1265 0x16d466741d78002 0x30e41b983750ad6 0x1dbc56585a70fa2)))) (q (q (q (w 0x213442383e907d6 0x26fc1ae8a5f0ada 0x38c000855503ae 0x14b20ebc07b0e52) (w 0x24440eb89d7067e 0x75e68e819b0002 0x321c3658f050c29 0x16d61f48c288b4f)) (q (w 0xeac6438b1f0c29 0x112c5548ebd1496 0x20ec64a47278aaa 0x172436382710ad2) (w 0x1a6c1ce8b61057e 0x292c5548a0f0136 0xc3435f834d0476 0x1cc60008555137e))) (q (q (w 0x1dbc1b980070d05 0x296c4b485691086 0xc2c3f688471bb2 0x283c34d85a71496) (w 0x24cc3b287670e4e 0x4fc09c839b12a6 0x1cc41ae813d1ac6 0x27e403d80e30aaa)) (q (w 0x254a185c1210002 0x275c398813d197e 0x34740eb81210616 0x4488807b0336) (w 0x290c386807a8337 0x1dca0cdc0010336 0x17c42f181210d7a 0x1ec67c85f70c2a))))) (q (q (q (q (w 0x44df8d1d0336 0x1464252878083af 0x17dc00d85790c4e 0x33e40b88007037e) (w 0x1dbc3d18a6f10c2 0x210c41c8acb0f2e 0x24cc1da8b8d0bae 0x874071855503ae)) (q (w 0x66c00089bf1a3a 0x75c5ec895283af 0x75e000819b1a3a 0x290a185c5f719f1) (w 0x40eb84a58e1a 0x1dbc53541d780f6 0x15b420c884d0af3 0x4cc1ae8f0114be))) (q (q (w 0x1f441d98a6a8833 0x25a41f483eb163a 0x17ec53c8be30f1e 0x1cc610e8e550d07) (w 0x75c09984191472 0x66c00089f90aaa 0xf9c42541d781c6 0xb8e17184d28ee7)) (q (w 0xc2e2fe830b12a5 0x33cc36a86cf063d 0x10bc37986b71152 0x283c1ab869b0dea) (w 0x218431385390a82 0x24cc5c685d71596 0xff4115822711d6 0x15542ba8563162a)))) (q (q (q (w 0x1b5618589f703f2 0x16ca0f3c1e713ed 0x4b429681670aea 0x16ac18586d512a6) (w 0x14b62b181670aea 0x16ce2eb821317c5 0x17dc2fe8c7312a5 0xf9c54484328dab)) (q (w 0x3c042b681f90436 0x16cc49983d90daa 0x14b44df835d0266 0x66c0eb89d71a3a) (w 0x1ec07180010aaa 0x14b63c6816a8337 0x66a0fbc12d03ed 0x1cc203dc07b0e0a))) (q (q (w 0x10641bf81e50aaa 0x17c445c44198266 0x1e062d28ae28e63 0x2c923c2c13f0f09) (w 0x15a23e6c24b0896 0x2cdc5c647d19646 0xf02412c7e70fa7 0x1b9419e48278a82)) (q (w 0x112c125869c8dcb 0xe8653a83a08d3b 0x2ed2415cb231719 0x81c65d483b8436) (w 0x3b62425c12d107b 0x1d6c49548598436 0x2cb23adc8e51296 0x1f363e688b98dfe)))))) (q (q (q (q (q (w 0x1fb45ba8b1d1e1d 0xb5616a8a5e9187 0x1f36125844b0f99 0x13ba477cd8902d9) (w 0x2bb43f544ef8872 0x128445849f3871e 0x4c4421876f1163 0xd744618388946f)) (q (w 0x1b4c3fa48c38266 0xf7e40783df14bb 0x2102544c76f06f1 0x131a4aec37912ba) (w 0x20941bc4aa988de 0x2bbc31b856a904b 0x2134423876f1596 0x2b962aa813314be))) (q (q (w 0x25e258ac7e102d9 0x2f9a591c8f50b4a 0xf9c325843103f2 0xdcc79283890756) (w 0x4cc1ae8b7518ae 0x33e06782d69713 0x20ac4998b1316c9 0x292c488855506ba)) (q (w 0x20ae12587050002 0x26fa203c5d7080d 0x292c4158bb5957e 0x1c14000819b1312) (w 0x24ca415c0011606 0x2b36566822f0bae 0x28e25ecc7111349 0x20ae38280011056)))) (q (q (q (w 0x1292614c22912a5 0x20ae38280011056 0x1bb2616c0850305 0x2c4c3658abd19ee) (w 0x20ac62ac6691883 0x189a62bc7051496 0x1bb2653c8eb0a82 0x14e45ac4ccf8d8e)) (q (w 0x19a4620890a99ef 0x19e45184d119056 0x16ec15f4d1d92fe 0x370e38689669b13) (w 0x33de3138cf70619 0x30e4430812118e2 0x175c5c685fd1596 0x24b40fc894d1466))) (q (q (w 0x260c19f8cc1197e 0x15546888c551b86 0x20ae62b882b0cd2 0x315e4ce867912dd) (w 0x3154638cdc31305 0x19a46208a469a23 0x20ac3828a4f0002 0x370e42f81969057)) (q (w 0x1f044418c0b0abd 0x18a43f687ef14c6 0x10c26ebc35d0496 0xe241f3813d1852) (w 0xd7413c8dd7056a 0x379e1ff89f29853 0x379c4df8c2917b1 0x2444324870d1486))))) (q (q (q (q (w 0x30a6527819b1312 0x15da6fbc66f0949 0x175c2bbcc3907fe 0x17f45b2842f1266) (w 0x32fc4a98a3906ae 0x30a46fb89891222 0xbd2614c7051056 0x1c344a54e179c2e)) (q (w 0x9c41218aba9c67 0x328c4db8d890582 0x1c441ff83f90136 0x10bc1f3870d140e) (w 0x19a44d18d3106ae 0x4339866b0002 0x303a4d1c82b1852 0x28e255dc2290296))) (q (q (w 0xd741b987e70fa6 0x101c1ca47d38aaa 0x1fd42fb83211472 0x19043e989bf1a1a) (w 0x24cc45483d70756 0x268c1e989a507b2 0xc8437644078e0a 0x22a435b87d39b12)) (q (w 0x1de449585bb0136 0xf641e487291232 0x1bb435b8a308ef3 0x1ade04d8d890642) (w 0x242445485bb1619 0x2602607c3c911ea 0x2bbc1424c29961a 0xc8414382430dda)))) (q (q (q (w 0x3222142cd890582 0x282c4a181bf0146 0x25404d88cd11ba 0x1e8c5378a5b050a) (w 0x2e3442188390ede 0x19ac33485550bae 0x2812051c3010002 0x30a465f80a30d6e)) (q (w 0x19ac339866914c2 0xf241d588a90002 0x8f4607877907b2 0x19ac33986691346) (w 0x28e41584070002 0x26c45485bb0fa5 0x265447b896f151e 0xf4c1e487290146))) (q (q (w 0x19ac33986691346 0x28e41584070002 0x18a47a38a63170d 0x2b32142c6750aaa) (w 0x8a451c89530bfa 0xa1425244078aaa 0xa145758988850b 0x2444051882b080e)) (q (w 0x1292142cb030e0a 0x26942aa86750d3a 0x290c1928b4c8d3b 0x16ec334866d086a) (w 0x101c34e89890336 0xeac1e483d31152 0x293c051882b050a 0x2142c7051222))))))) (q (q (q (q (q (q (w 0x28c14284078ce2 0x333442040a39056 0x2c745658a630ad2 0x210c3cb8858850b) (w 0x1ade3438c408d3b 0x1de63828a4b141e 0x28e436a85b31265 0x211c14284a48dab)) (q (w 0x23aa3e9c55514be 0x1e3c42c882b91fa 0x1c3451c8a43050a 0x17dc3e9812d12a6) (w 0x230a3e9c5551a1a 0x26943e989bf04f2 0x37dc4fc8a4f0146 0x324c3f547d38e0a))) (q (q (w 0x1f4e38887d29187 0x1b544d1cae50949 0x4cc527819b0aaa 0x79c4df8bd90dab) (w 0x59c2ba87d31312 0x1de63bc87050146 0x15542d98a371719 0xeac4fc8a4f1472)) (q (w 0x26941ec89330146 0x1de4454830107a6 0x48465d47d38e0a 0x28de4fb8b2f03f2) (w 0x293c0cd89a3137e 0x66c36a861e8337 0x28c45483d70c82 0x262438283d3134a)))) (q (q (q (w 0x66e38287790fa6 0x433982a31a21 0x1de62e283a88c3f 0x54007801310ad) (w 0x31543358c708fa7 0x31044cf49a39a62 0x26bc35b89b8951f 0x7e478b8cd0959b)) (q (w 0x2b9456689f7085e 0x4334866b151e 0x7e43fe49f786ae 0x4cc1ae8f010ada) (w 0x79c38682c5133a 0xd5c0b3857513ee 0x15b600089a30e22 0x94e577825314d5))) (q (q (w 0x2e222b6c61f0ad9 0x34444b783cb0cd6 0x187c000898512ea 0x28c0cd856d0bee) (w 0x186c3108be28797 0x28ca310c1330aaa 0x15b433486211882 0x66c000866b0146)) (q (w 0x18840f38acc8c43 0x40b385750cd6 0x18861e580a30336 0x31cc38685b31255) (w 0x17dc2aa85fd1c66 0x66c31083cb0ada 0x1ed22b6c0a30266 0x3c922b6c56d0c42))))) (q (q (q (q (w 0x79c16247fd994a 0x15d4310856d1347 0x1c441e580a302ce 0x15b654488ae8797) (w 0x26dc310c2870d55 0x27de17a8a368d57 0x2a3a51bc7e106f1 0xd92547c66b0cd2)) (q (w 0x29bc3968795166e 0x29ac3ef87e714ea 0x2b341b2c55506ba 0x16ec31081e5151e) (w 0x19a4316866b1a22 0x16cc4cd4a8f8002 0x4cc0f283651236 0xf4c1ec855506fe))) (q (q (w 0x29744b845b38756 0x27de24389f694bb 0x29742dd8b0d0d55 0x19a44548a8f0b66) (w 0xf5c1d5861f0002 0x66c1e583d30792 0x19ec3e6419b8146 0x12a42538aaa8797)) (q (w 0xb56099800105aa 0x1292253c70d13c1 0x26941e5c5550796 0x16ce36a89be8953) (w 0x16cc0f383ff002d 0x15d44d284a91312 0x28c382871102ce 0x2dd43fe41e78336)))) (q (q (q (w 0xb540f285f71762 0x19dc253837f0266 0x66c24f81e70002 0x59c2ba89a30146) (w 0x19f433b8d310146 0xb560f380010336 0xd961bf81e506c9 0x22a41b289f70589)) (q (w 0x129c16a83ab07ae 0x19f433b8d310146 0x79c000819b093e 0x19e44a840a38e22) (w 0x79e33b89508337 0x24f474d89e91351 0x17dc78283e70d02 0x19a464386cb157a))) (q (q (w 0x25cc47d809b131e 0x40f389c70336 0x79e051870513ae 0x79c4e8866b12ad) (w 0x1c144eb80010e52 0x1afc11d41e78146 0x2b944d487f50477 0x274464386cb0bee)) (q (w 0x66c4b9898f0cd6 0x28c38289d70002 0x28c394895703ce 0x1afc3fa40a38e22) (w 0x1a143438a0e8337 0x1afc17786ec83cf 0x1fd474d89be858b 0x17dc1f38953058a)))))) (q (q (q (q (q (w 0x321c3658abd0b4e 0xb561a38c2e858b 0x170414c819b0e7d 0x198424888b3063a) (w 0xb14245865f1e0a 0x66e64386cb157a 0x283a0d4c1a90b8d 0x79c3828b030336)) (q (w 0xb166eb82b48337 0x254a1a3c66f19e9 0x19bc488884b156e 0x185467c43658616) (w 0x1e458f813712a6 0xed41d983ad1266 0x33342b44079949e 0x1f9c6368b37068e))) (q (q (w 0x297c03c83790fca 0x1efc4238453022e 0x28c2aa8285165a 0x59c314866f0496) (w 0x66c52589a506ca 0x1e6382830b1486 0xeac1ef88251265 0x290c125855500f2)) (q (w 0x1c1451c8705134a 0x1f7c2e5877680f3 0x2c9c1ba87d108a2 0x28e41ae85550736) (w 0x26fc13c8dd71c2a 0x292c125866f00f2 0x293c4fc89a51486 0x1e6386819b0e0a)))) (q (q (q (w 0x1e408bc7051311 0x4de1ed81f480f3 0x26220cdcbcf1109 0x1e438289a50796) (w 0xa161d58a8880f3 0xd9603882191b15 0x5ba1cdc42d19f1 0xe8c1f043ad80c6)) (q (w 0xb5c361873e8767 0xd7478f43cb901e 0x122e1ed8b9c87c3 0xaaa253c24506e1) (w 0xbc66e406780ce 0x16ce30485908953 0x2a422ddc5971c01 0x19bc4b5461f8d22))) (q (q (w 0x1aae2cd8ed08d03 0x31ea361c5971c4d 0xb846ac46d5887a 0x1f362ad8ee48eef) (w 0x1f0a3e8c439183d 0x19ec7a347c38ce6 0x202e21d880a8ffb 0x12b21fac22907e9)) (q (w 0x10ec0db44ad8d1a 0x10ee0958806836f 0x3d52184c27d0611 0x92c2af468d8cde) (w 0x201e3368bbe8abf 0x2aa412c44b1119 0x19bc6eb40ab8466 0x25461ec8ade911b))))) (q (q (q (q (w 0x5c24abc66d00f5 0x157a4b5c21900e6 0x194a4d1cb470f82 0x356c2f149e9836e) (w 0x293c20c89bf0616 0x244451c87050146 0xc2e38289a50e0a 0xc2a20cc4531965)) (q (w 0x19a42d345e39952 0x1c14527807903ae 0x7b439345a78146 0x24cc1ae85a7141e) (w 0x178c4df8a391ac6 0x1c142aa89a50146 0x236429187488b4f 0x20cc5ac45238da2))) (q (q (w 0x148c16187431b66 0x372c4078b1f0c2a 0x169c525866d141e 0x293c03c81d70cd2) (w 0x26fc51c8d631266 0x15544d280a30bc6 0x148e38284a50e0a 0x2d841ce86d11b65)) (q (w 0xb5c3bc8644873b 0x324c1ce87f716fa 0x218467b439d87be 0x2e3461c8acb0242) (w 0x26c1ce89330bae 0x75c33485550aea 0x28e410685fd149e 0x26fc29189530146)))) (q (q (q (w 0xc2e03c830b0e0a 0xa3c6438deb1b1d 0x283c3368a4b1356 0x28c0eb86690616) (w 0x1e438289bf149e 0x28e42fe8da9094a 0x28c4d2852312a6 0x2ee432940798e0a)) (q (w 0x1e6388807883af 0x131a185c7710f19 0x1bfc5f4439d809a 0x260a291c1331586) (w 0x169e4b389810cd6 0x347403c87530145 0x178e38680790002 0x8ee55e823b0fed))) (q (q (w 0x3c146d4842d1291 0x8ec50285f7136a 0x28c433b86cb190e 0x1d4c00086691336) (w 0x8ee03c80a30bc6 0x178e4ce866b133d 0x1d4c322cadd1465 0x8ec03c80a30002)) (q (w 0x8ee04d8b528147 0x266a051c70d0145 0x1c4405147278ea6 0x19dc3358a088147) (w 0x281c3388a3c8ee3 0x1fdc1c747718ee2 0x2672419c28f0fef 0x2fea4fbc96f0cf6)))))))) (q (q (q (q (q (q (w 0x257252ec0770496 0x25761258b1d14c6 0xdd2540ca8102d5 0x2a261b081271b0e) (w 0x2a062ae81271501 0x1c1bc82511145 0x2a4611889dc951f 0x9ba555c0310ae5)) (q (w 0x2ade15c8f1305ee 0x1e4a18cc31905ad 0x110c45e4ac398d2 0x2b3617982d6917b) (w 0x2c5a547cd0b151d 0x2b761288723089e 0x2982084c10913f5 0xcdc1564adf8792))) (q (q (w 0x4c00a8440855b 0x2992232c46908ca 0xeb2234c06508f6 0x4c423443ad8262) (w 0x11ee1ef8b1e88d3 0x185a572c13317f1 0x227a581c4dd09c2 0x15ea2f5c5e50bd6)) (q (w 0x5144d54b0d8ab6 0x199c29b805c9357 0x44c44e4495892a 0x3240734105820a) (w 0x4fe09f8ce681cf 0x3c4229bc3ab1141 0xc7445448a186ba 0x320a58bc435086e)))) (q (q (q (w 0x2c747864b2f84f2 0x2d4e1ae8b4d8fda 0x29aa5acc5270de1 0x5a5bac16b0fc2) (w 0x2a8a5c3c3d70c82 0x9e476f4aa38196 0x3425c4c35d0ce6 0x90c3a4853507f6)) (q (w 0x22a41b886d30652 0x9c41f3842f0756 0x22943f98c83150e 0xd5c09e835d115e) (w 0x2562068ccc10466 0x2d8a5cec6ad0496 0x2a0c1b94bb18136 0x1e3c3c68b1d14de))) (q (q (w 0x2cba5dfc12d02d6 0x8cc21a4b2f827a 0x239c2a08a08979f 0x2fe613c8c4c97b3) (w 0x2fee09e8c790e35 0x22943f98a6f1cdd 0x19e4607c71b115e 0x30a662c871a983f)) (q (w 0x283a617c1331075 0x105262ac8eb00e6 0x3c3262cc2cb059a 0xd1c43d8c698ede) (w 0x398a638c35d0496 0x31ce1c7839104e2 0x31e63c68a6f1505 0x31ee1098d871e19))))) (q (q (q (q (w 0x3c42561cac302e1 0x30446014c898ede 0x28dc0b84c1195b6 0x14b6641852c946f) (w 0x2fa41c486fd03ad 0x2fa62cf8ac483af 0x148e291870103ad 0xde2649cb871bcd)) (q (w 0xd747634ca39d12 0x33367308b829983 0x2b6a66ec3df137d 0xf6c1ca4ce784f2) (w 0x934227863c99eb 0x31ac56d424d8cf6 0x11e45378b470afe 0x33de2028e8498d7))) (q (q (w 0x148a685c13316e9 0x148e13c84790266 0x3cfc61383e71a65 0x3c92688c133114a) (w 0x1b1c5f94c1b9836 0x34c667388071362 0x10144d88a871289 0x1b2c55e8bf307ce)) (q (w 0x1fcc5a38d311432 0x2bec73c88af114a 0x34c638780a312f6 0x2512699c5f70afd) (w 0x1d142fb840517f6 0x2d1c40386c70e86 0x1c3c051871b114a 0x31026acc4790cee)))) (q (q (q (w 0x26c46ac8a190d12 0x34c41ab8b871a6e 0x28c38787531392 0x280450b8a1515f2) (w 0x37f2698c0a30e1e 0x11c466c4d598e02 0x1e343328a7514de 0x4cc6d8816f04e2)) (q (w 0x34c63868d3099b3 0x34ca291c6750a45 0x4cc4528d1114de 0x261c38889969a23) (w 0x25ec50b8eb7115e 0x26c2699c70f0146 0x34c435b8d331926 0x28c57c80a30e1e))) (q (q (w 0x1c1450f4c938e1a 0x324c699c9c90ea6 0x324e38780a3142a 0x32fc4a285fd01a1) (w 0x26c43888997142a 0x1c3c0518c930ba2 0x2c62068c8af0ede 0x17c15d85df006a)) (q (w 0x3d6421981f902de 0xe2423883e704e2 0x16ac0998d111e4a 0x1fcc3cb80d11206) (w 0xd74335871b115e 0x1adc4cb89b11432 0x1c442e8869b06ae 0x324c6988575143e)))))) (q (q (q (q (q (w 0x1c14051870f142e 0x28c50a8d330e1a 0x322445740d18e1e 0x32261f38be08d6f) (w 0x324e49682131215 0x2562156c0750559 0x10ca65fc73f0d5a 0xde2698c4050452)) (q (w 0x1ac7b04d338496 0x10d419188a89ab7 0x25411980ed086e 0x2af45234d6386aa) (w 0x1d946ec8a8e9b0f 0x362609c8f6c951f 0x36a63518807148d 0x2b6c3e4830f1bc1))) (q (q (w 0x34423e4cda9100e 0x192c2bf480788f2 0x273a325ca6f1906 0x2f026d4c9d10cd6) (w 0x152c0074bc188f2 0x15746974dd78a8e 0x309c1c186548abb 0xffc6c34383968e)) (q (w 0x1d4c4e94c279376 0x1e6e613879a9a5f 0x2cb2613c82f085d 0x19ec2258cb90e02) (w 0x1e6c5274d878496 0x19323cdca471d56 0x160c695464d9aa6 0x291e5148a350ea6)))) (q (q (q (w 0x34ba26ac70d09a9 0x26ec5238d2b993e 0x11c42c64a47946a 0x1c6c4528b47152a) (w 0x28fa697c6a30cd6 0x22ba26acd2f09aa 0x2612697c2071ace 0x19cc4e98a530ba2)) (q (w 0x34bc38d87530e9a 0x13540af894f0242 0x28a44dd8a35148e 0x1a643f544d58f36) (w 0xffc5f9871f1922 0x1c14529875113a6 0x388c5958d4e929f 0x17543838a3f0896))) (q (q (w 0x1c145294a478d42 0x1c1c51f4a47948e 0x16645238a0a9657 0x26ec3848a1b129e) (w 0x19b45954a478c92 0x19244a785991416 0x293c51a89bb148e 0x24343cd8a2909aa)) (q (w 0x26ec0a98d2a89ab 0x1e6e51a8705149e 0x54c64f875113a5 0x13543cd8a3514a6) (w 0x20d226aca291376 0x77c0b5479b8896 0x2dbc2b441d983b2 0x2a545a48d08921b))))) (q (q (q (q (w 0x1a8e351866f0496 0x253e1438357184d 0x26ee21783a914c1 0x2c0c11a846f0f6d) (w 0x253c62181e9186e 0x1b4c02b831f0fd6 0x34343a28c7f0da2 0x1c1c64f8eab07fe)) (q (w 0x272438f85990b4a 0x9cc79847b78d2e 0x309e28180a4948f 0x15b61da856d0e35) (w 0x1b342c28c4b0931 0x161633086630726 0x2b8429a804901a5 0xa620bdc17b03e6))) (q (q (w 0x198e330865f00b6 0x30c2366cb8f0e75 0x11345924ae19cba 0x4ac6a04b8f8492) (w 0x324602c849a986f 0x380a684cb211eb9 0x1e457c4d2b87ae 0x1cc5004079945a)) (q (w 0x112c6a74d2f91be 0x37860398d389acf 0x354205ec0710179 0x68a6c0cd810146) (w 0x124c32f41a38bce 0xd4c07744938dae 0x14d406a465f8aa2 0x16c19a453583de)))) (q (q (q (w 0xef42534de790ee 0xec00f86d4894f 0x5ac0b8856f0ad2 0xf401f86529bd7) (w 0x3fa6fbc8f302de 0x28c4d84e2782b2 0x1d4450a4e339366 0xffc4e44e359442)) (q (w 0x38fe41789249c6f 0x2854723c7050ec5 0x39563828a209ca7 0x285c50a85fd18e5) (w 0x3aac50c870707fe 0x52c4a281531426 0x394c4e487b71402 0x391c71b47b78722))) (q (q (w 0x217a3dbca150f6e 0x16e43e44c73989a 0x29bc5a384491bfa 0x1e3c3c6851b14c6) (w 0x1924532816f188e 0x146e23c866d0c52 0x28622dcc82f0861 0x3b0c4bd4e379d56)) (q (w 0x1edc2ba849f0b52 0x2514138841c9c8f 0x391c03b8a671822 0x38dc23c870b132e) (w 0x285c3db8903142a 0x83b 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,1135026966690889852),(2,1035947774888738918),(3,1387164214929825837),(4,1805979735667294212),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,139101174481085),(19,103366240837765),(21,8560262142083443769477),(32,999898077618159668),(35,130868802688602808906743815),(40,122607224676495),(41,113260906135695),(44,122060287959175),(51,89464347903039054343880711),(60,139104865665144),(61,761166618121920597),(62,7969714099905612619911),(81,16979255381),(83,37783433354946641343717405),(84,62871559003799854209179781),(85,58337533764408135539343493),(94,10330361345906179227665),(98,4683326650489069047411050351887272877389692945),(99,8412530502476195242009),(103,837764099362381959),(104,2072663),(111,8322285620),(113,761165517469425716),(115,62870046294216368882516103),(123,1531274456545288211),(124,15975249690491451785235),(125,972865490711109768),(130,959350843269759072),(132,74961259836229473207877752),(139,139099496185896),(141,954862087519273109),(143,13208364209366676987945),(155,67102135271650004401569934),(159,11437373169107428777991),(161,212945636025492529259076435972),(174,972895730502197383),(178,58337423061389404214075415),(189,36059163474342033440765002573530923145),(203,12987449133546267705376),(204,8523368657784785150088),(205,13245230663270069223492),(209,120410818732189),(212,999920078253678749),(219,262474421489161483201370275844),(220,139101174227101),(229,30527664589261646565023766),(235,257522661221262924919569956886),(236,1261060126694170649),(241,15827743316089871400992),(242,1491011),(243,128108607766600),(246,1892447),(251,1261055728781877273),(266,68916594024816563794845828),(272,1135006070264832052),(285,8560194568845431963801),(286,548888),(287,1040449724912705683),(288,15973490847),(294,13134536697924534214661),(297,93098061459255695694430212),(298,108202919607636518030991401),(317,108203325431501441642864647),(320,262460819745340580137078677510),(321,252559716987521837668862312452),(322,238056951423012),(329,1121523314164293729),(342,89464347903048400192700433),(344,93695551328666361425813529),(346,11437445230550093045801),(353,14899576991),(354,257522661737839316826474324009),(355,981897982156013608),(356,1806001728584532012),(359,1261038134381240345),(361,107598235323379625314820132),(362,7674633752569565028488),(363,12483674284),(369,307041168638452088749129244700),(371,901327947572963502295234478148),(378,106115691372716),(385,1026942767542566966),(387,107598235323386772811522116),(388,108210298305266000844955695),(389,1265541735216627734),(390,12282331286),(392,1396146124410445839),(394,126941269622481847775969294),(395,1035927981732978822),(396,105015844151468),(399,1035945575865442438),(407,4464580488029794443289),(409,8194885793539350070424046468931616),(410,15504023718),(414,15973490865),(415,106114214764697),(419,13134568225872583925796),(423,106115355779217),(434,31434469602905265302347793),(436,1135013219036790838),(439,227799103071384261606997467148),(449,1022571721747150195295640870967),(461,112162468257888),(462,70125372288515545213755527),(464,15237452002731508555814),(470,10330568516987066195975),(473,7084410015749225414812),(480,99135754491495030840434705),(485,9335043405927480148125),(493,105015642783903),(495,139100905988253),(496,1387144423049437213),(498,1135011022027219100),(505,4464607518978239930438),(506,869298093518217369),(507,106115691282591),(509,6494042136800291659911),(512,7969862721992052097160),(515,544992185599828041),(516,139104127238318),(517,8191196629828961018006),(518,824206564859781143),(521,12819202207),(524,15385039467769401614341),(526,75264044941172009836642377),(527,76170517814317273087467607),(528,3991983132392807325053001755908692344842821636),(530,299612623073582792313586130969),(534,122609238007904),(541,292764215905869849),(543,54408155911284314405404804),(544,108311694327940),(545,109411205955716),(548,107599010100150317097787465),(554,11953868503918762827780),(555,76167972019532010070442038),(556,11953940565911115702276),(562,1031444175731146949),(564,3468379739159299039239),(565,954875284611965060),(566,544758907139040309621623595156),(567,1026937276964839556),(573,139101979730077),(576,1117012568382709880),(578,12027664488512367419398),(579,12953509983),(581,100616857968793),(585,127558852731087),(586,8523328098446211088519),(588,963883583378350214),(589,1035941177416278150),(590,1135037413527748780),(592,1387137825308483613),(594,139104864895076),(595,11363757328498919055401),(596,108313439338637),(598,8523373153686153199785),(604,31133234447846165530992671),(613,7969916788280344584325),(617,307041168638452088749129302044),(618,7181353014),(619,16710926432),(620,864790092622602292),(621,15053020595190753755202),(623,112709740839044),(625,7969952812676565639318),(626,113809252466820),(628,1261055727171215367),(629,120406322233476),(630,138555176222822),(631,262470492295739760873408970758),(653,20771276772418671401920975528800731144),(657,3800421132487614603289),(662,28412966742131483441569814),(663,9298028276053927780439),(666,1004407731942195343),(667,126037490032514844821200937),(674,262472305868950137102397882384),(686,1540282755445891091),(687,7261835529744121302002566739337220),(688,15052948535398095282194),(691,240188780772717486580787871776),(694,4464580475936642990109),(699,5030515484291413950490211112362015),(700,238048294395957),(706,8560329701025589420198),(714,977398225181523992),(723,1035953269896061033),(729,120410953269398),(730,14905446628856175190060),(731,12986944727088527310875),(732,869299193365397661),(733,999917329071923353),(735,129661795582611912733114394),(742,1135017063770292289),(744,139101174423721),(751,7969898772232433639560),(753,8486529193585601749044),(757,9335047913926496256052),(762,1135029716476592284),(769,106115489988641),(770,10921269719486788083750),(778,1117015316825890936),(780,7969898751338826875015),(782,810739199237718068),(783,125907840344228),(784,574473093752453557095543177385),(789,13208413748962578186278),(791,83571205636120),(792,7121298999746992775313),(793,12544240888116390019109),(796,267426484283635819374929559620),(799,139101979811997),(800,12953575596),(802,1035953266741813344),(805,124825465155388385798840342),(806,4464607518978239905862),(811,1076488417469587590),(812,70427050260019001909633158),(813,136902620266568),(814,131404995559591),(815,7416370328337436999816),(817,8781695141205104771240),(832,13134545706772720951337),(833,210278847096134445764877484664558861518613615036538902),(837,138555176222820),(838,33249260523574189116170278),(846,1535780801998954513),(849,3948067158065498464297),(850,9150409306713055330424),(851,65289669028073076425818245),(852,8296352310013454361379438493581316),(853,8191322753158112985223),(857,1639370194458083372),(858,1639378441399271468),(859,13909299928128272351273),(865,968391028141875336),(866,136897519493157),(868,201218077605934),(870,940906369503238031822543355964),(874,32039670540121858879045636),(880,106115154411670),(882,15637946545),(884,1044961020786090148),(887,1062977070912110768),(897,127007351972033),(913,1387164214124494853),(914,257519336601526065335468851208),(915,98964167204916),(918,227056332455986),(920,9335047910077265846336),(933,130869245478019521155612691),(940,1751936540138848260),(941,8412584547317232926736),(942,1769950938648330244),(943,1787965337157812228),(944,886396201694690895436865437737),(945,1135023660840157249),(946,1823994134176776196),(947,1842008532686258180),(948,9924825742699498405954),(949,126034501659974905484714052),(950,36573843430014714292641833),(951,3547445),(952,1035953272043544681),(953,869291495843684413),(954,1751958533056086060),(955,4575283464424686755886),(956,1004423126179086523),(957,127008492757151),(960,16711753881),(961,3481873),(962,3800421137435417001991),(963,1769972931565568044),(964,106114684543133),(968,196264973246472),(970,3514649),(971,3547417),(973,13134563722822712729673),(974,3416349),(976,3514653),(977,3547421),(978,1135032457134612545),(979,106115154436256),(980,9298230997419579277484),(981,1261055726500159513),(983,1004424227301474462),(985,3350821),(986,16979361888),(987,1121512867729973332),(988,8486529194685113376822),(989,9334903781686459678748),(992,3481897),(993,89464975227449398050234376),(994,3547433),(995,14352044320389790793794),(996,59487618020630001987182269152577003586),(997,1783483730447679532),(998,1540281106178498585),(999,1819512527466643500),(1000,30225949719762040749342724),(1001,981897982156275784),(1005,13208413752811003355174),(1006,309515538334606165947242061853),(1008,2531609),(1009,3449141),(1012,1026930671908069381),(1013,1035932380182200488),(1017,3547447),(1018,15973408940),(1019,12282331302),(1020,869295344739131545),(1021,3350845),(1022,107598198429891477224464425),(1023,16710942816),(1024,136901278089268),(1026,3547457),(1027,113945095885364726577160217),(1029,262474119257666047147497807878),(1030,119688268305299409180672066),(1031,139100905914525),(1034,2990417),(1035,212949263467218831024366600196),(1036,15200585535083281694728),(1038,3449161),(1039,3481929),(1040,3514697),(1042,31133566511758590756855849),(1043,99135754568056224505733137),(1044,14610298737421724516418),(1045,9150454358652784410640),(1046,106115557138606),(1047,106115557081245),(1048,959367336615452819),(1049,127005875339433),(1050,1603340298196131908),(1051,869298644213735593),(1053,10330613552982870114321),(1054,29319919505400513788321814),(1056,107605761626497342771732521),(1058,105015844151461),(1061,3579091736499086155801),(1063,1026900988382969956),(1064,9298230997419579539660),(1065,4612122919274128515094),(1066,100616858026134),(1067,900800198816596040),(1068,1261061224729354257),(1070,954843394345042004),(1074,3514721),(1075,864771401797632064),(1077,1134987379439861884),(1078,963850593599782998),(1079,819735405523927094),(1081,3514711),(1082,3121509),(1083,15504023750),(1086,2109625644956453574011460675485704),(1088,3449191),(1089,3481959),(1094,93997782959226897801060393),(1098,1035908187637710950),(1100,684627416702812184),(1101,1860053722890649650),(1102,80273342496864),(1103,981897982156111924),(1104,11363649245956488470569),(1105,6247244621162532862840330510188548),(1108,139101174472878),(1109,3088743),(1112,6247244621162532862840330309050374),(1113,1117012568181407864),(1114,574469467639090998014450401412),(1115,9150409303414520447096),(1116,31435797935134300738838564),(1117,3416445),(1118,70126220757662196286144644),(1119,27808430157957108704247816),(1121,126456589377704),(1126,711654512695975969),(1127,3579091736499086139414),(1128,756683907134595081),(1132,127557242003632),(1133,544992733543440434),(1140,999917878961823879),(1143,31433842382078812268707848),(1145,13208413748962577801223),(1150,106115489849489),(1151,906280312082334367367880622150),(1158,12545173129390964834357),(1159,15385039467770274086965),(1163,1697890048424689700),(1175,869283249305419806),(1176,3800484190580992712726),(1183,106115154362518),(1184,711649014467035166),(1191,7121298996997744025757),(1192,8560316177031829520541),(1195,51081027052388001851809865),(1196,544994935452770340),(1197,1387212592636117028),(1198,126039851738175487900819497),(1199,9150553451591300604024),(1200,106115154288793),(1201,37056632180424777868648959363538632844),(1202,574473094970082794893888102536),(1203,1035953266741813289),(1204,123314344747336099095494722),(1205,1261048032200433681),(1206,1035937876733272169),(1211,89464348038143194538647559),(1219,1950114167680049193),(1225,129757943226544),(1233,8621046651157975999391358970568708),(1237,1040432130579177619),(1238,129757875667113),(1245,106115624304794),(1246,110512261349521),(1250,999904682876256414),(1258,13208337187768711503919),(1262,869295345208918173),(1264,8412616116501197168692),(1265,7969961814377993674887),(1266,9298185943824139755625),(1268,487301963811353673864738312059618219671556),(1270,106114684674208),(1272,139101174423712),(1273,8486371573100698853544),(1274,869298094457749649),(1275,8412526037910505988148),(1277,1116972980930379896),(1279,118761685827607),(1286,11363649248705133223965),(1294,127558852403366),(1301,106115489857695),(1307,2213847999418753818632),(1312,106115154485408),(1315,2150098843603716459575852614696964),(1316,122057469034655),(1320,14899749036),(1322,106115020087441),(1324,12618036868861838114889),(1325,12618036870511105556559),(1326,30528070408622419048923161),(1327,1540282755446382614),(1328,12953534641),(1329,3416421),(1330,28412966809682178847457288),(1331,3579060201952221798408),(1332,12618009843414641926169),(1333,169328817659957),(1334,118761685901510),(1335,3383639),(1336,136899399041048),(1337,886458763716739087168616841238),(1338,3383607),(1339,2547993),(1340,2287643992258695602198),(1341,1071984268622946449),(1342,1261055728110796825),(1343,2810137),(1344,423386195876323347),(1345,1540282755446104086),(1346,1396149973036736534),(1347,11437373172956055117855),(1348,3209972179399069605907),(1349,118761685508249),(1350,136901278269492),(1351,28320028682343657189770627135904773739536898375684),(1352,869295345208893585),(1353,12147720312),(1354,13208364209916567396422),(1355,1121515614495211592),(1356,977347095474798616),(1357,977365239832772680),(1358,977347096280104984),(1359,136902083379264),(1360,11400380605617169367072),(1361,7010555477762455625873),(1362,869291496783978649),(1363,7121159369465303056526),(1364,4706083592785844875715963922743428),(1365,8117540287062857785477),(1366,977365238222061640),(1367,977365238222078024),(1368,64987179143083960426365063),(1369,14899749023),(1370,14429986975),(1371,71637415128336662732808358),(1372,11474329710398745780265),(1373,869295345141801113),(1374,1892542),(1375,15503728823),(1376,12618009843415648755743),(1377,31435023117833409923325960),(1378,136903694819497),(1379,9298203973619302129836),(1380,12282224790),(1381,3416405),(1382,103916332499109),(1383,864738961506115607),(1384,229251731570724),(1385,900803498021822473),(1386,2793757),(1387,227806659927749087301925576716),(1388,29319919527918515213860896),(1389,13208332683068834390054),(1390,107605761608481293115760645),(1391,139101174472881),(1392,37782068178777850683736093),(1393,16711876809),(1394,819741999438700567),(1395,954869236693827668),(1396,7969952819276588228756),(1397,106115489931424),(1398,106115489980583),(1399,169328482099236),(1400,16711122996),(1401,9150274193224595308596),(1402,12953493664),(1403,139104864895060),(1404,16979525716),(1405,16979230772),(1406,262470492037476332793191841836),(1407,16040542380),(1408,574473699433001609407595872390),(1409,122609909473438),(1410,9150233644883486449689),(1411,109959216431156),(1412,106115624304809),(1413,968384434159108228),(1414,1540282755714834454),(1415,106114684543129),(1416,3088693),(1417,15503728817),(1418,169876224393224),(1419,1139516820409344160),(1420,574473094970082794893887996036),(1421,1121513966302068809),(1422,3416373),(1423,139101979771037),(1424,2793781),(1425,9187455922190305001496),(1426,3136315825087020679204),(1427,3136315825087154921508),(1428,977365239832690760),(1429,16710983780),(1430,31435797993682746101760036),(1431,124825391327875843876003871),(1432,106115154313373),(1433,62870636653085369849487502),(1434,128150748948012475185659933),(1435,3514709),(1436,9297843613625530097688),(1437,1044941227764777096),(1438,725165861937872960),(1439,725163659088871452),(1440,614082944839078682571887001748),(1441,22885113960),(1442,7047444454062500708488),(1443,3383655),(1444,2941285),(1445,13171443699621292458022),(1446,1400675013006606377),(1447,186922681532467),(1448,999920078253432979),(1449,1400675013140848681),(1450,8560158544446727987336),(1451,106115624149152),(1452,1071986468653228208),(1453,279253417023799318),(1454,85838345315539250143535116),(1455,1071984266475577509),(1456,1071967223843987592),(1457,905329639316308104),(1458,1139516820409262233),(1459,9150553435095270719608),(1460,7969714102104837128325),(1461,8560262140434176311432),(1462,8560262144832491298952),(1463,169330361204789),(1464,711652310518341665),(1465,4464575992129231691817),(1466,2213857015963857395734),(1467,119996218070693340481052697),(1468,8043748802220925706372),(1469,1387141674270367780),(1470,14899667116),(1471,12581147876616525348872),(1472,1139531116677685405),(1473,1396149973036736550),(1474,122058743996573),(1475,16980123837),(1476,4464575966839457521686),(1477,89464348029142593159110694),(1478,1531277205324840989),(1479,25692699261630871540932613),(1480,107598124629397786098835497),(1481,869298094659051665),(1482,8412616123095850721344),(1483,1540282755446382662),(1484,28412966863738020437475350),(1485,7121289985950399848601),(1486,8744301683124866555945),(1487,136903559659604),(1488,28412966809694825110355993),(1489,1071984268556165296),(1490,9298203975272059240620),(1491,12544240884268099321929),(1492,15237433991081509568537),(1493,186923151433779),(1494,1697907642758242340),(1495,7121253913717503615028),(1496,905329639316308121),(1497,1135043453593067585),(1498,1117019714133884982),(1499,8412616116498780954676),(1500,2941239),(1501,8412616117598292582454),(1502,66497856896837421320347788),(1503,28412966764657727915679769),(1504,812120101642940573180854870041),(1505,9297920205609078169724),(1506,2150175607069896720337864199553028),(1507,153940822065177),(1508,238047824592932),(1509,1135012665455452224),(1510,1071986469257322701),(1511,869299193499558033),(1512,2924841),(1513,31133566412661804285370376),(1514,864776896871931929),(1515,1400637077976170504),(1516,8486403073003550941265),(1517,869283245211238424),(1518,2810165),(1519,1337586683192983560),(1520,12751593567),(1521,3394583760613008416790),(1522,1265559329550417942),(1523,3210116313280386695193),(1524,136903493492905),(1525,27808430166941764950343688),(1526,4464580486932766097461),(1527,1135007721478651934),(1528,9297983240056982413335),(1529,15973490871),(1530,869299194304913553),(1531,3394592769461530599446),(1532,1022569908321486752808014635049),(1533,36573843389496062548303903),(1534,1396146124611698710),(1535,1540278906014556182),(1536,10330505466592283009046),(1537,89464237222577360865640456),(1538,2109568691251464597811078703030280),(1539,7674624745369370738828),(1540,89464237222577360865640473),(1541,107598235323386772274356229),(1542,8523260544995784310824),(1543,36573843389496062011432982),(1544,255046176679795866753950859272),(1545,136904768675993),(1546,11437274089915827929119),(1547,15200585535083281694788),(1548,7822131103828367826967),(1549,26296424243129542303432729),(1550,13134568226422339821604),(1551,299612018352387029025778114582),(1552,130857454641328),(1553,869283249036984348),(1554,1026918033095172228),(1555,9887945740058032709636),(1556,36574064795469738422878230),(1557,1531292598621872157),(1558,7416311777694326096007),(1559,84628386433217748785111057),(1560,1531292598487629853),(1561,2150128559605231334346751075393563),(1562,27808430103891370167156744),(1563,4464580470437675524121),(1564,423388948346871830),(1565,9298028308493077807134),(1566,869298644079460476),(1567,106115020169376),(1568,139103792062657),(1569,106115154387104),(1570,37782510914158511813500950),(1571,257515709381291294091886379016),(1572,118210252169369),(1573,13356163207),(1574,124825428261900238379884582),(1575,16711999704),(1576,8486475169635688054937),(1577,3800443658184346378262),(1578,9150485859658302169097),(1579,8412526037911579992116),(1580,864796144030818462),(1581,1531274456680013892),(1582,1616826354777866278),(1583,31133566520768538924982345),(1584,869283245211238428),(1585,130857387212871),(1586,13208332683068297371689),(1587,187470759501860),(1588,1950114167545806889),(1589,124828342847467733249613897),(1590,3481957),(1591,972865490711134341),(1592,3984960646211910934569),(1593,106691540967680800759291942),(1594,130307497402559),(1595,12752183319),(1596,1265563178176503830),(1597,250093206342352544623625445398),(1598,855787295844065437),(1599,12953510054),(1600,66497856896837421320347796),(1601,15237433991081509568534),(1602,1035945576267300947),(1603,1892574),(1604,7449862207),(1605,62871559003799854343397511),(1606,104465886937222),(1607,1556591),(1608,69521425955105635424600263),(1609,8486204919017993150497),(1610,13208364209916567396390),(1611,12654934852911363571720),(1612,69519950026403262925840521),(1613,12618036865012607426579),(1614,3394583752916427022358),(1615,12953510038),(1616,3394583752916427022344),(1617,196266852524068),(1618,1818687),(1619,7140022242270630699450970076160032),(1620,12282224793),(1621,9297978755151536250903),(1622,9298185943824139460677),(1623,3579051193653321211912),(1624,229254349103172),(1625,1878047778421571637),(1626,2150190453584585897409895756611588),(1627,14647012062339038109700),(1628,31435797993673398306619428),(1629,3468379745756368805910),(1630,1261038134381191187),(1631,76472675504760984815050788),(1632,4464580473187998277668),(1633,106115154305174),(1634,118210453495967),(1635,9150553440590747844638),(1636,1531277205727518788),(1637,14429962399),(1638,4464580474287509905446),(1639,129757942775919),(1640,106115690315806),(1641,1261025489930362899),(1642,9150589481488167305336),(1643,1117010918779633784),(1644,4827787959666002072814074915397640),(1645,27808430076882417256488985),(1646,9335169497919006900278),(1647,108202698242201285109932073),(1648,118761685901513),(1649,981897982156210240),(1650,1932061834005889032),(1651,108202661339699891323461673),(1652,869298093987987615),(1653,14899601567),(1654,11437260579116744433689),(1655,7969961827575153287318),(1656,5030552625516973389041000359534712),(1657,586853704731496090487578239174),(1658,824253300950163606),(1659,13893116063),(1660,14899667103),(1661,869298093987979421),(1662,37480722203628425615786028),(1663,127555160875089),(1664,32038895664264827462058000),(1665,1639378441399271473),(1666,999917329072070806),(1667,1261030437799796741),(1668,1391667815899611209),(1669,3210003715043231006745),(1670,14899749047),(1671,13208337187766832357414),(1672,113945095885364726375833625),(1673,9298127387684947132540),(1674,11437229051170506792998),(1675,7933005268139210096788),(1676,9298059832589212622917),(1677,104465886789671),(1678,1026913082138239072),(1679,13208337187768711176199),(1680,999904682673963038),(1681,13208337187768912715823),(1682,3088741),(1683,13134550211474074664996),(1684,841831266974935055394060419076),(1685,139102986444973),(1686,7121258459652959666300),(1687,7822320286348798533641),(1688,869298093987979417),(1689,1387164214594281513),(1690,37782068178780599597047837),(1691,106115490046128),(1692,544992731664162824),(1693,8560113501852780404871),(1694,20737630312),(1695,106115490046112),(1696,544992731664162838),(1697,4464580457792821968904),(1698,14429905055),(1699,968379477296332830),(1700,1135029716073283614),(1701,1396220891536703526),(1702,127558852673712),(1703,13134568226422474448964),(1704,981901280825409620),(1705,24093073512),(1706,19932323944),(1707,4464580462741496823816),(1708,12618036865012607639574),(1709,123615875086324775648419849),(1710,15503966398),(1711,269902968788186869195566759980),(1712,12147720276),(1713,9334989356133740912785),(1714,3579082729299831611423),(1715,107598382910852910686052425),(1716,1071984270166909129),(1717,15503909065),(1718,36573843245363280944029721),(1719,1004420926617862174),(1720,8560194582591139094664),(1721,9335128966623616827420),(1722,99135754568059523376398344),(1723,108312969494662),(1724,1261048030589878297),(1725,99135754568056224505602065),(1726,954862087519248519),(1727,869295339571175509),(1728,9335034403677772824780),(1729,89464348029139843910148101),(1730,1040449725718405270),(1731,3726683702386955296809),(1732,14647106643980540108804),(1733,31433842382078812738494472),(1734,22079807592),(1735,127558852591782),(1736,9297978721614351212598),(1737,968378385771577503),(1738,138551350992993),(1739,1004420928631373854),(1740,1135025316550377502),(1741,4464580466589988864008),(1742,869294795519344656),(1743,11437229051169768464409),(1744,127007083511974),(1745,1818831),(1746,1761487),(1747,1044931881915940903),(1748,8486529200182671515712),(1749,136902083248192),(1750,262472306053458110236139733022),(1751,32038895686789422534418462),(1752,18740379517029239962648584),(1753,9335169515514481582200),(1754,9150634525732254580777),(1755,15348127970173423058976),(1756,106115489857681),(1757,70125667467949770584162437),(1758,8560262140434175893637),(1759,8560329690579020873862),(1760,13208945174268498190374),(1761,15201058422391413899296),(1762,1556655),(1763,1135024760351801409),(1764,7674633752569565028492),(1765,1433759),(1766,963875881762955350),(1767,53198639737299335484866695),(1768,7895918079571503816727),(1769,591805464962424588981524570308),(1770,1932094823381745732),(1771,119860794826885),(1772,11437445232199360462895),(1773,11437445226701466550279),(1774,3456759802610970293228846808983953707041439748),(1775,13208337187768711651407),(1776,4464580480333280124945),(1777,169337474703413),(1778,120411020517574),(1779,15504023687),(1780,1531279404817883141),(1781,6896712543703496560642099014533145),(1782,104465885880343),(1783,1035950524204638342),(1784,14020088505352483135548),(1785,7707625167042290613445145177653308),(1786,7969961814378463568020),(1787,59488632185676933159020274686785429511),(1788,1035941177416278153),(1789,1044961021591658672),(1790,12618036865013211799574),(1791,1950149352387682354),(1792,999917878961954969),(1793,139102986404013),(1794,972895730301067417),(1795,1035950523265114246),(1796,8486475169636828758150),(1797,7969714103204348756103),(1798,169880721203282),(1799,105561505865824),(1800,255046176679795867854066466838),(1801,972865490711117959),(1802,1396163716931960851),(1803,4219219100147671792618166002262152),(1804,3468402264857574301727),(1805,1121527164670107745),(1806,1062977069167222960),(1807,6004316231099598000573751083728900),(1808,4219177001118470015299023543566472),(1809,1531279404817883209),(1810,12618036868861838041110),(1811,968374535534575763),(1812,126456790704296),(1813,119311441600695),(1814,37480722203628425615786021),(1815,1121523864927010968),(1816,272378244514564324466885181462),(1817,1139528367697477686),(1818,138552692867137),(1819,136903425572948),(1820,3800484189481279758372),(1821,106115624304815),(1822,1035925232349929606),(1823,7822288785896458846236),(1824,1540353673946374166),(1825,186923352809557),(1826,12617964804669589348377),(1828,7969961814378463568008),(1829,2213848007115335213078),(1830,534850246823776878918754173062),(1831,1581231),(1832,14899699867),(1834,136903425753172),(1835,1531277205324726301),(1836,62871706577752443885592712),(1838,187470759501874),(1839,14899724463),(1842,8117540287063193264261),(1843,711647912471830561),(1844,118211795476633),(1845,981897982155882520),(1848,8043649699386536173714),(1849,869287647956467848),(1850,1139540462862344349),(1852,206716306792489),(1855,1261024940040331286),(1857,981888633220071579),(1858,13893091487),(1860,2924853),(1861,3210102802479961022486),(1862,118761685901462),(1863,4501446951832616607794),(1864,15975272215088604815391),(1865,127008090284239),(1866,14899863751),(1867,14899863742),(1868,1400671166997897238),(1870,1387177409069375541),(1872,972895727079465095),(1873,31133566520765789206003734),(1874,972895730300936327),(1875,1387177408398270493),(1877,2040039),(1878,8560081976655523029127),(1879,1387177408264028189),(1880,1062977069368484009),(1881,968373436022988947),(1882,70126183859670450447646854),(1883,206716307021865),(1884,8560158541147924627616),(1885,1071986467646464175),(1887,31133418915280303409061913),(1888,8781695141207319584934),(1889,16711876777),(1892,106115154239623),(1893,16711868617),(1894,1135013221117460604),(1895,107598235323386772274618404),(1898,680110071166009369),(1902,65289927183388373549236359),(1904,1531292599292977237),(1905,869299194304913561),(1908,1261023840260202504),(1909,12130544221903226470881691335905116169),(1911,8560113505701406646407),(1912,1121515609998917656),(1913,9150292209824074612856),(1914,262463237744553761983627837444),(1915,8412679160296561352741),(1916,9298059812248247607377),(1917,11363757359288130379812),(1918,178283314408939000453610389508),(1919,247607956756593339174915981316),(1920,3468379745757912367129),(1921,119860593524832),(1922,1139541563179376841),(1925,999917878961954963),(1926,1387164214124494889),(1927,1387164214258737193),(1928,11363649245956354228265),(1929,1044931881915957381),(1930,8744747577974843482260),(1931,3468379745756368855065),(1933,1044962121572753543),(1935,1387144422915194909),(1937,990909029500002437),(1938,11437373172956055117849),(1940,1035941177416278159),(1942,118209782268057),(1943,4464580490782197588004),(1945,130857387474983),(1946,36573843357957120254713887),(1949,89464348029142593159110664),(1950,130857454854279),(1953,13134550210374361653293),(1954,2150190453584401461496005454520324),(1957,36573843430019112808931369),(1958,8191327264457341788313),(1959,89464347903039054343864345),(1960,4665489063924219245439207366377620),(1961,118761685573767),(1965,1134999473195065384),(1966,1531279404348096585),(1967,12953509911),(1971,99135754491495030974652433),(1972,62871559003799853940744334),(1975,810730399923077150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755665 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22f260dc35d1835 0xa3c15e8d3b011e 0x17845fb48bd9356 0x391e34c8b3a97ef) (w 0x394e6c386fd1eb9 0x396e3078609113d 0x1e1a730c0d11331 0x121436a88130742)) (q (w 0xd1c17082a68743 0x298c45787c5048e 0xd8c3c34247914e 0x1b2468f88910712) (w 0x1fcc45280010742 0x3d440b42e1915e 0x1f0c1c58385007e 0x1fcc13c830913aa))) (q (q (w 0x3b3a01fc2e10f8a 0x381c2c640f59d12 0xb862cb81530b76 0x377c1b1c4750955) (w 0x16ee2ac85688743 0x126a40bc6730e35 0x204422a48918a4a 0x298c60e87229c0f)) (q (w 0x1f9260ec251163a 0x268e1ae87df1346 0x5b25eecbdd1c89 0x211421b4e6380ee) (w 0x81c0b54e6d8862 0x2ad468681629cdf 0x15f637c857c9cef 0xf8a73dc0d114ad)))) (q (q (q (w 0x39f61d182cb0806 0x21b2740cec9193d 0x3c7a743c145029e 0x3a265658b1d169e) (w 0x18a44ea8d230845 0x22945a388af100a 0x193c44083149d37 0x20604080e6862b)) (q (w 0x39e2aa8bdd14d5 0x1592440c3bf15c1 0xb4e5658a6305a6 0x2aaa2b2c27917f9) (w 0xd0c4174aab806a 0x182e305858a95c3 0x75a5eecdd70999 0x5ba74fc27908f2))) (q (q (w 0xc2e032827f0616 0x2bba141c3f10505 0x2f7c6014d3d9a7a 0x179c0074bdf80ee) (w 0x84c6a04ea98bda 0x3b1602f81889d7b 0x32e2763c0771a71 0xefc1bc4ec98c52)) (q (w 0x6ce2e181b29da3 0x1d6228fc51f1015 0x1154404877506ce 0x202e33e8f4e86cf) (w 0x3b2222cc4f308b1 0x9e45a54ec98496 0x2d2e33786290d02 0x3c445a5844f1345))))) (q (q (q (q (w 0x1c040534b4b86ba 0x1c1425240a78df6 0x3b5e3608e1c9da7 0x3a76cc1470b19) (w 0x227a5bccb790912 0x17062e085270a0e 0x3b6e4ce8825133d 0x265276fc10b0309)) (q (w 0x1a1434b899f104a 0x3b9e03b8cae9dcb 0x396a776c32505ad 0x346c3274f079842) (w 0x3c661188db89e13 0xf9c20282b11271 0x1bcc17d8eec9e3b 0x1f0a776c3a30dea))) (q (q (w 0x90c7674f2180ea 0x391c795cc6d1e4f 0x1b4402480d69e63 0xbe437880eb01de) (w 0x10d4320840305f6 0xd6c1198b0f086e 0x3cde1f287ea8093 0x3aac1ad8a91085e)) (q (w 0x20841e04a9187fe 0x47c024888511a6 0x185a442c6c70dc6 0x1b441138a610ef2) (w 0x1d143a38431085e 0xffc5728c388c2f 0x17544cc8617080a 0x393c4178a8d1336)))) (q (q (q (w 0x269447b8709132e 0x185c5d7899a8c2f 0xfe453046179332 0x185c1178aa50862) (w 0x10ca30bce4f105e 0x1c1c4ce4779905e 0x1b1c365899f023e 0x1e341f38b470e8a)) (q (w 0x4ac038883b1b62 0x89c118893911a6 0x2ebe4d2899b03f2 0x16e279cc6131709) (w 0x36c41f387450da6 0x4ac4cd820700ee 0x2ebc30b8f391272 0x3c74647811e8b73))) (q (q (w 0x133279fca75168e 0x154405480ef042a 0x5bc469805f06b6 0x267479f878d1076) (w 0x1c24627899f0e0e 0x16e44ca86970b32 0x4ac4cd8207175e 0x269430b8f391272)) (q (w 0x2c4c3428f06842b 0x8522dcc6cb190e 0x185c2dc899f04f2 0x38a44c64215934a) (w 0x185c2dc82a3042a 0x15046024215934a 0x19b4469898d00e6 0x26545db8f191a6e)))))) (q (q (q (q (q (w 0x16644a8899d132e 0xd5c38386990e12 0x81c10a896f1d86 0x267c79c89391336) (w 0x8564d286170b72 0x1b9441dc9ed1549 0x23dc2ce822f0e3e 0x85630b89a5042a)) (q (w 0x2b1230bc22f1075 0x17c798483b8b32 0x23dc7118caf107e 0x267c2ce86290cda) (w 0x26545db85b91d86 0x176c383883b133a 0x265c10a891b1336 0x27b64d28a8d0e12))) (q (q (w 0x153c3718e5b0e85 0x1fcc6a54aa58092 0x1c9441187450e02 0x150403a8827110a) (w 0x263413c8aa511a6 0x23dc2ce8c510e3e 0x26744fb8bb71dce 0x176c2dc8707133e)) (q (w 0x25bc54682151236 0x1c244cb849f13da 0x26522dcc9a51336 0x16e64d285b91d96) (w 0x38c4ce866d1001 0x3aac76d40e38e0e 0x2654071896f0e0e 0x246c4d28a8d0bc2)))) (q (q (q (w 0x16e44cc8997042a 0x4cc0968f6e81c7 0x23dc1098bf70242 0x265c07185a51336) (w 0x85448d89a5151a 0x269438485b91332 0x25bc772899681c7 0x1c7c761899d0e12)) (q (w 0x246c54685db0e0e 0x26644d280e3042a 0x246a071c99b0b72 0x1ab46674215905e) (w 0x28ac1a2882e8b73 0x27d23c4c789044e 0x266a400c9dd15c2 0x2afc4cf48238e9a))) (q (q (w 0x221607180010ce6 0x277614c84030e89 0x221430e8de70d96 0x19e462b8673133e) (w 0x187615180e30002 0x1af4411c823134d 0x22162a580e30dea 0x47c3298c65007d)) (q (w 0x91c5318b471816 0x1c6c45788a7114a 0x2214348899d0c52 0x127c4d0899109e2) (w 0x267c339898d04f2 0x38c30e89991ad6 0x18ac2388588807f 0x1c34110424784f2))))) (q (q (q (q (w 0x2d1c1238885933a 0x19cc4c6871b114a 0x396c0718d6b133e 0x2672123c61d1332) (w 0x1b1c12187db0c3e 0xfc195833d054e 0x22943e28b47048e 0x19cc4cd871b115e)) (q (w 0x166c6b5899f04f2 0x38c4c6861d1332 0x267c79088d2807f 0x38c1958b1306b6) (w 0x209c2258884848f 0x38c33e854f11a6 0xe7c72185be910b 0xb6c3ba87c712d2))) (q (q (w 0xaa43d687b30612 0x11342518e1f0f86 0x1fcc45689a11322 0x229c56588af0f8a) (w 0x19f438d88a5168e 0xe142b5847504f2 0x195437f86f70dfa 0x1b2c4cf82790c9e)) (q (w 0x267435c86f10d8e 0x229c56588af0fe6 0x19f438d88a5168e 0x12446942db89e2) (w 0x221416d844b104e 0x91c45688211336 0x19f438d88af0f8a 0x263401f899501c6)))) (q (q (q (w 0x47c2dc8d668093 0x2654151899f0d3e 0x19f438c8c870c5a 0x19fc37642db932a) (w 0x11c42d943098d96 0x195444f8121073f 0x1d0c36386d11852 0x1aec184899f04f2)) (q (w 0xc2672d89950cfa 0x294418482db1339 0x2d1c12380491cb6 0x229c45287c514c6) (w 0x265433e871b115e 0x2664071898d007e 0xffc624403f8c3a 0x18744cc803f0093))) (q (q (w 0x91e6ef8626807f 0x172403186fd0daa 0x1cfc48d8d39171a 0x269c00b86bd0c7e) (w 0x13c41038d070e9a 0x184c72d899b1272 0x18744cc89a10bee 0x2b2c45787970ce6)) (q (w 0x21944528b47114e 0xfc47b8817115a 0x38a16dc3ff01c6 0xb6c02043098e9a) (w 0x16e64cf841706fe 0x3c7421780171045 0x22bc3f985b9131a 0x267c01f88f7102e))))))) (q (q (q (q (q (q (w 0x1f0c4c6401781c6 0x294446982db00e2 0x5c195835106b6 0x267c40b88af0f8a) (w 0x5e071803f11ee 0x3b9c48d863f0441 0x266c610867f176e 0x38c01f88f71cb6)) (q (w 0x35ac4ca86cb1626 0xb6e30e8999002e 0x7e40fd8215086d 0x263449c812b1a86) (w 0x1d2416583ff080a 0x19f403b82db14a2 0x2c4c3658d6b132a 0x38c01f88f7002e))) (q (q (w 0x37ea00bc61d1332 0x32446f2403f8a96 0x1b4032875e842b 0x16e62cb858885b7) (w 0x14a62e085290e85 0x35435582a11761 0x25bc21b82330aa6 0x2e1c6868ab5002e)) (q (w 0x263c37386d30d96 0x39842e087530e86 0x266c2f589970a0e 0x336c49c45bf8a52) (w 0x263c3a38ab507ce 0x84c73087530082 0x266c48d85bf11ee 0x227c2f585e9132e)))) (q (q (q (w 0x141c2e085c90a52 0x14a62cd8e008083 0x126643b8de70931 0xe22020c0411045) (w 0x16fe3808559148e 0x266a2e0c52514d9 0x376a30eca8d0ea2 0x396c643469f9a3e)) (q (w 0x398433486cb1e0a 0x1ca454689a50bc6 0x1c9c4d245e38e1a 0x2692355c729151a) (w 0x2de42c746f78ea6 0x1eb655a84d88e4f 0x269434d8eb109b1 0x1af42a58729151a))) (q (q (w 0x25bc00b84d88f67 0x1ca454689a50f66 0x396c387899b132e 0x1a6c75847b39cc2) (w 0x3adc02087c392de 0x2d1c35f88a50e7e 0x1b1c54a8a51170e 0x1ecc355898f0e86)) (q (w 0x11c4386899d0bc6 0x2694730848d133e 0x23da355c729151a 0x16442cd81211a82) (w 0x178c48d82010b12 0x2694730899b0d56 0x10222f1c729151a 0x227c2f4873f0352))))) (q (q (q (q (w 0x24e2204c80f163e 0xc9420485e30f5a 0x39844cd87470e86 0xc963948a8d134a) (w 0x265c26c80170f85 0x396c2a586bd0e1e 0x2a344d28e61064a 0x18c2192c99b0e52)) (q (w 0x368c192440986b6 0xc961928e610c1e 0x124a2f1c60f0e85 0x2e1c26c46318cfe) (w 0x1eb635e86ab8e7e 0x394416b86bf0d55 0x26943a186d30b8e 0x227a355c729151a))) (q (q (w 0x2a344d286ab0f5a 0x1eb472d46ab8e52 0x26944cd8e610d56 0x1bc2355c729151a) (w 0x25bc58483570e82 0x1d4c4c78017170e 0x1047308e5b0d7a 0x1eb63948a8d134a)) (q (w 0x1ece2c881790b11 0x1ecc238819b1529 0x358c57588d30a82 0x263c00b8b8712de) (w 0x1b1c19289950cee 0x321c4cf8e610e86 0x1d4c3948a8d134a 0x17ac4cb8bb70f5a)))) (q (q (q (w 0xc944cd86ab0082 0x1ca454689a5133a 0x15d473082208083 0x1066d280408337) (w 0xe4a110c4970b19 0xd6c077415982b2 0x32407545eb8466 0x3ae41781c88193)) (q (w 0xd0c1a7882f1779 0x119435c85168393 0x119619180d6869f 0x21a43b78b6f1719) (w 0x2d0228bc8611596 0x37dc77a46ab8452 0x11aa3d6c6291a46 0x1002017c02f0a22))) (q (q (w 0xbbc18c4401829a 0x12ec6fc42ef8746 0x20218cce8d0b1a 0x19243e440818a9a) (w 0x115600f845488d7 0x12ee09181290ebd 0x15ac2b484fb0fa1 0x144637e8cb889f7)) (q (w 0x22722a6c7511445 0x28c48247c38ea6 0x28c4be47c99206 0x8244a4482392f6) (w 0x1554440420991c6 0x287c0518a2c910b 0x341c1d6875e913f 0x14d61918534875b)))))) (q (q (q (q (q (w 0x309a03cc70500f1 0x54c74348d385d6 0x2ae16680aa9237 0xf2a01fc691007d) (w 0x19d45e043cb8be2 0x26461778eec92d3 0x157a4cac14f1db9 0xb2c310455f86ba)) (q (w 0xb4e22582d28c43 0x7224cec66f1d91 0xcdc1b241c98462 0x14b6099852c86cb) (w 0x3d424cfc6751d3d 0x10e41b349a19d1a 0x4be097830a86cf 0x16fa185cb1d1a65))) (q (q (w 0x19ac3d6443d887a 0x28443388a4c8b7f 0x2534335894a8f5b 0x29343358a4493db) (w 0x29e053888093ef 0x29b652286791315 0x262a546ce0d15dd 0x21ba552ca110cfa)) (q (w 0x1d9a570c4431c0a 0x5c40368065197a 0x2dbe17a838e80cb 0x22725d7cd15054d) (w 0xdf25dbc14702a2 0x2c40404bbd8222 0x173c13c851e8103 0xe24722857b0bba)))) (q (q (q (w 0x29d45378569027e 0x15543c7878d1596 0x281209fc35d0266 0x1164257451f8e9a) (w 0x1c2451044598962 0x2f066488588895f 0x3752602c67b1e75 0x24476f4c278dfa)) (q (w 0x2d365a683889893 0x15546fe8a7f1cc5 0x210c37f8bc894ff 0x2f261258e531b0e) (w 0x30ea45cc8b91649 0x29ca61dc121025a 0x22bc45287f3168e 0x29ce3398279102e))) (q (q (w 0x1a3262bc21b11d9 0x12b42c2468d84f2 0x233c49a4585851e 0xffc3a3894f0bee) (w 0x244c5178c3b18fe 0x19b450887810b32 0x1c242c28a21149a 0x1c1c38f8357148a)) (q (w 0x107a632ca3b0cd2 0x2fc465d441f8bee 0x244c517821d083e 0x19b450887810b32) (w 0x1c1c3848a451442 0x197a5f8ca3b1d86 0x186c5f14c91815e 0x270230dc5551976))))) (q (q (q (q (w 0x484099812d17de 0xa30dca3b0c36 0x1b4c6758c210c1a 0x2fd41ad8cf7105e) (w 0x86c4768669080a 0x84c49a821d13b2 0x28ec30d820712aa 0x365230dca570002)) (q (w 0xfd46554bef8c2e 0xd7453583890756 0x97c4fb43f59382 0x2f0c43582c10522) (w 0xfd44d381110206 0x269a1fac66904e2 0x21ac1218103151a 0xfd47568f130572))) (q (q (w 0x1fcc3b7875313b2 0x24d42eb8b8d1086 0x19a451d855517de 0x186c4898a570002) (w 0xd5c6ca43f59382 0x1d4c1ab89d8951b 0xfd652b8a3b07ea 0x34ec77782ed0619)) (q (w 0xbb61bf886b08ae 0x2c041a681750619 0xcc45e82c10f5a 0x2f0c176800b0062) (w 0x327c6ca40338cd2 0x15d41fa8033028a 0x244c52b80011476 0x8ec3d640338c36)))) (q (q (q (w 0x27da0bac669117a 0x96412d82ed1356 0x28ea0bac66902ea 0xb0211dca571b2a) (w 0x2f0c176835704c2 0xc34419814513ee 0x2bb20bac66902ea 0x15c150861707ca)) (q (w 0x27dc5d8871506ae 0x2af2176c1750f5a 0xfd61ab89ad18ea 0x186c489823b05da) (w 0x2e92419ca570002 0xd5c365809b16c2 0x19a4176883313ca 0x186c4898a570002))) (q (q (w 0x17f446742ed8476 0x8bc4aa8cab126a 0x5d41768b410d56 0x158c2ba80330476) (w 0x244c52b80011476 0x2afc4ee40338c36 0x379c19a8d950d96 0x262c5368673149a)) (q (w 0x28ec52b80010066 0x1a2a0baceab0067 0xcc0ba8a4d0cde 0xa9457741759316) (w 0x21343cb876f02da 0x15540998a5f1732 0x114c4d1423b86ba 0xaa400f84fa854b)))))))) (q (q (q (q (q (q (q (w 0x29d43e08b371c2a 0xdd43ef87e50fce 0xd743c28279164a 0x92c34542ed8aaa) (w 0x13ee4d3898b0066 0x11342238bc51899 0xbb400f855e8c37 0x2d1c3e0861b0552)) (q (w 0x2c941ba87df0fca 0x9e40ba89fd14a6 0x269c1ae87851316 0x186e27d85551476) (w 0x38544cf888d05d9 0x9e427d861b0272 0x269c1ae81751316 0x2e5c2388d8e85db))) (q (q (w 0xd741ba87df14de 0x29340f680330d0a 0x186e4d3827109f7 0x128c50885a50991) (w 0x1f045cb82a900be 0x1f7c3f2829314de 0x2c941ba84fb088a 0xcc34281750c36)) (q (w 0x8ec489835d0aaa 0x269c1768a4d03da 0xcc3628a3b1316 0xcc38c8a931316) (w 0xbb661788ec8527 0x1bfc119895b13e9 0x1b144138b9111da 0x1dbc40f8c6d15e2)))) (q (q (q (w 0x175c5d38843107e 0x25845088cad126a 0x262c51d85550f02 0x27043838a4502ea) (w 0x128e4ec80330526 0x175c2b4824b18cd 0x34fc49a89a70756 0x1c1c5228b311482)) (q (w 0x25542fe8a8289f7 0x2c7453782271e1a 0x175c3c7878d126a 0x291461d8be302d6) (w 0x13ec0fc89130e0e 0xa4c4e089d90946 0x155451d80331316 0xca251c03315e2))) (q (q (w 0x1b2c70d44fb95e2 0x1a1620887448c37 0xa72355c60d0e8d 0x11141cb865d073a) (w 0x152c4c5824b1172 0x1b4c35580030d16 0x1044742861b0d0a 0x48409689550d2e)) (q (w 0x1554489821d1976 0xa4c4e081751476 0x1e0401984a309f6 0x270451d841f0066) (w 0x31ac43843978526 0x293452287fd083e 0x262c51d8eab0e0e 0x13ec01982931382))))) (q (q (q (q (w 0x2932149c3971422 0x1c1c7558a4512ae 0x244c52987811422 0xca1cbc0330526) (w 0x28ea1cec2930d32 0x2fc4276441f8a5e 0x29f43418f008947 0x13b610e85550266)) (q (w 0x1ec27684a31381 0xcc51d89fd14a6 0x2d8203dc3970526 0xbd4363816900be) (w 0x2cc44a78c9503f2 0x212449a87971106 0x30e452f85d7109a 0x30ec5228c651476))) (q (q (w 0x29343838c7f04e2 0x1c7c2d48357095a 0xa4c03d89d9073a 0x59c2b185750066) (w 0x1ec4ec841f072e 0x1ec20f89d88947 0x9c44de88ec80f7 0x1ec7808b990436)) (q (w 0x128c4e0835d0266 0x59c1ce871f0b52 0x15542b18575072e 0x2bc414980331476) (w 0xa4e6b0807b8066 0x28ba1cbc71314d9 0xe5c51080331ad6 0x19cc5268aa50e32)))) (q (q (q (w 0x51c43540339316 0x375c262439782a2 0xa4e1498a2e873b 0x259220fc71513c9) (w 0x123c04d825f0d36 0x28bc2cd810310d6 0x44438b8a2100f6 0xb043738d688947)) (q (w 0xae34d8eb50056 0x1a6c015848d1d69 0x54c0a8839704ba 0x1ec517859b1a2e) (w 0xae04d87171442 0x1a6c51d8a8d0581 0x128c3858a570136 0x3b346ca402b8056))) (q (q (w 0x128e2138dc4891b 0x28ec2468d95187a 0x3a0c58444ad86fa 0x8bc52886410c12) (w 0x3fc12b8d950452 0x12b412e886b072e 0x1c5c510807b145e 0x36da256ca3b091a)) (q (w 0x294452285f705a6 0x1316121825704be 0x175c26283fb1a59 0x8bc1ab8ef9126a) (w 0x7e451d8d950466 0x12b40a880830306 0x288403d8a2f083e 0xfee0158a110e2e)))))) (q (q (q (q (q (w 0xfec256c70b14ad 0x13b62fb8ad887f7 0xadc34988e9195a 0xd5c77c84c50582) (w 0x28bc2eb8d950466 0x2f0c086893500f6 0x5fc088810310d6 0x1c2c52b841f07f6)) (q (w 0x28840158a1103f2 0x13ba015ca3b0e2e 0x295a20fc5570ab2 0x62c2ce8a3b091a) (w 0x40c1cb8bc30056 0x1ec51783fb0222 0x15a2015c7171442 0x18621fdc56f083e))) (q (q (w 0x28ea20fc1510b36 0x321c526448d891a 0x123624684ac898b 0x18aa277cd950959) (w 0x28ea27dca4d04f2 0x1c0c27d44ef89de 0x189c00184711df2 0x1824307858d148a)) (q (w 0x21942c587150bee 0x1c6c45288ad168e 0xcc0fc898b06d2 0x175c25682330056) (w 0x13bc51d822f126a 0x288403d8a2f091a 0x1a9c77c43698e2e 0x183c31380030a72)))) (q (q (q (w 0x13ee2fb85870c12 0x16242388a730989 0x1c6c456886509f6 0x54c1cb81771382) (w 0x1ec51783690242 0xac01981f91316 0x24d42eb84ad0466 0x28ec38b8a21045e)) (q (w 0x209a1b4c48d09de 0x1c6c45688211a32 0x28bc1b4859b1422 0xac019898b00f6) (w 0x2884256823311da 0x12342778a3b0e2e 0xce1ae899c8057 0x15bc7ae85010da9))) (q (q (w 0x17742a243698896 0x31c511448d8b9e 0x12b63168bc91332 0x5c2262c75100f5) (w 0x1272277c16b1ab6 0x269a17ec2fd0a2a 0xc262b1830915f6 0xe1a239c4731ae9)) (q (w 0x13ee53a8a6f17fe 0x263a233c4670ae5 0x38e38c80e30c3a 0x25e24780971c99) (w 0x316a280c7970179 0x2bc603452f8baa 0x266c07186f68a8b 0xbe01782fe8aaf))))) (q (q (q (q (w 0x341230cc5411ecd 0x322a30ec15f0c26 0x15fa32ec35b0aa2 0x5c4cb4683825a) (w 0x269c2e8896f0612 0x155c4c7899b0e9a 0x269200bc0e3134a 0x66e4cd80e30336)) (q (w 0x1d344d3870d0081 0x26644cd80e3134a 0x81c6a040418336 0x24e42abc12b0613) (w 0xc943868ab513c2 0x23dc4c6874d134e 0x266c00b80e3134a 0x1364020819b1332))) (q (q (w 0x5e07189a51336 0x1061ab86891a99 0x15ca071c04d0541 0x80c6a1419b8a0a) (w 0x14c4794432580e6 0x3b428580c089b3 0x3061658343168a 0x2eba1a1c74d1445)) (q (w 0x9ce13987f30f8a 0xf9c2028ced128d 0x14c657a80168a0b 0x181630f8605007d) (w 0xf9c20282b1128d 0x1b2c33f86628563 0x1a1641680168cc7 0x25f2353c70d1449)))) (q (q (q (w 0x1afc32089871612 0x1c6c4578b870e7e 0x1c443868a25002e 0x2e1c65f8a268d8b) (w 0xffc2e88abd1dee 0x1c345128711002e 0x19ac6208a268def 0x1bdc4d986c50cd2)) (q (w 0x1eba362c70d144a 0x321c202873d16b2 0x1bde55e86cb1626 0x9c45d88e231405) (w 0xf9c2828ccd120a 0x2b2c45787f306ba 0x2c22282c71b114e 0x261c4be85051bc6))) (q (q (w 0x5c38d88af0ede 0x19ac50985c90e22 0x1a9c36286f7144e 0x1a9e38880168a0b) (w 0x230a282c70f0a09 0x26cc39ec3ff0ba2 0x141636286f70a0a 0x26cc0388bd70561)) (q (w 0xd0c51742b187fe 0x2a841b943438a0a 0x359a282c35d076a 0x288a362c71b1a4a) (w 0x1bde1a189cb0ea6 0x284a1e9c3d3002d 0x1d3451044ad895a 0x84c763478581a2))))))) (q (q (q (q (q (q (w 0x20ce13c8c28905b 0x3352441c5d71441 0x54411048b98c1e 0x22f63c089428443) (w 0x53c5f983210cb1 0xffc64f838f0e3e 0x1ec2ea8d7e8cb3 0x1c6454d8b290146)) (q (w 0x1b1c34648c3952e 0x185c504832b067a 0x248c3838a071d56 0x1ec0b38b231102) (w 0x1c6459485550146 0x233e1ae85a5152e 0xd5c5878d651179 0x1ec2ea8017119e))) (q (q (w 0x2ca454b8a9b0146 0x26ba45ec70b0e32 0x16962d288bd1186 0x169438f86990cb1) (w 0xddc3f489a2917b 0x92c49183bf0066 0x185c5088a0106ba 0x1b943828709160e)) (q (w 0x25e450388bd135e 0x1c7c50486990d1e 0x16962d28719189e 0x16923f4c0851c15) (w 0x1ec51045a58f02 0xa944ce48bd945e 0x15a2152c35d1e1a 0xc7456648c38baa)))) (q (q (q (w 0x26442608b631c8e 0x2b1421a84370746 0x3342467c69706ae 0xf9c57285fd14f2) (w 0x289c09582b091d3 0x23844be89471366 0x233475583ff11d2 0x175428b86268563)) (q (w 0x334247bca13124e 0x23dc1f38bbf1836 0x22f420288cd0562 0x154432083d507ae) (w 0x10dc1d589910a72 0x1c244678697086a 0x26c2158cae30b32 0x1fac50c86c70d1a))) (q (q (w 0x1c1c7558745142e 0xa9451243d792f6 0x15a47708c8512fa 0x175453587e7166e) (w 0x25c434e8ee091ef 0x1fac47b89b31b3a 0xf5c1a287071d56 0x10c41d583c9117a)) (q (w 0xcac1a28a6107f2 0x166438488cf0562 0x7646d742b195c6 0xef41c4857b0e5a) (w 0xd7453581331e4a 0x1dbc3cb87f30aaa 0x3b8441c8a6f1086 0xf5e13c8b4c8793))))) (q (q (q (q (w 0x377234ec7011185 0x2c7453a8a6b077a 0x1564229878f0f1a 0x32740b583f107de) (w 0x81c0958cdb17c6 0x14c2461c5d506ba 0x2ad44a142b18562 0x282c4ed88c311ef)) (q (w 0x38bc62189af0cb6 0x28443838a070d32 0x24e63848a010e0a 0x1faa4a7c2a50cb5) (w 0x1e9c75587eb87fe 0x24e44bc894f135e 0x1c243838a01140e 0x1fae1f287ea8f4f))) (q (q (w 0x14c415885a50f4d 0x1e9e3828a108563 0x169415887071211 0x1c6454c8ae29273) (w 0x2b8c480494f9202 0x23d41528a7092af 0x2afc3f5495b919e 0x23e23f5cb311a7e)) (q (w 0x233c1b587eb12b6 0x158c4ab85990f92 0xac44808939129e 0x2b8a158c5310b4a) (w 0x24e638c8901153a 0x1c1c51982a51461 0x233c50a897f189e 0x17c64888e2929f)))) (q (q (q (w 0x29f40b689490406 0x4fc4948b8514a2 0x8ec51d88810bee 0x288c38281330aaa) (w 0x166451a8a1512fe 0x28141ae88cf129e 0x14c415887091272 0x3aac79b423b8b4a)) (q (w 0x2cc469f8c4307fe 0x1faa49cc9af0e0a 0x24e44da88cf0e0a 0xac4298836b0476) (w 0x25e41258ed08477 0x26bc7158e2e8563 0x1a6438f83bf14d6 0xc7618e82a08fd7))) (q (q (w 0x23da3f5c7eb0f4d 0x29f40b58a030256 0x1bb2467c7e70f2a 0x1cec35686351b82) (w 0x15bc61882710df2 0x28045048c7f0bc2 0x233c4d787090b0a 0x23043828a11077e)) (q (w 0x1f9c3b78b47166e 0xd5c0fc87eb0fbe 0x281a2c2c6990e3e 0x196a2c2c5850e0e) (w 0x18d650589db1186 0x26bc310882f1a6d 0x28043838a070c6a 0x2844502835706d6)))))) (q (q (q (q (q (w 0x250c38486990e0a 0x16162c28923044e 0xa945dd8a9111b9 0x1e54504868110b2) (w 0x1f943f38eab18da 0x1c1c5028a070562 0x1ca42c2897906d6 0x3c32158c7091402)) (q (w 0x281c58e8acb0d3a 0x237442c87070f1e 0xac44918231140a 0x16144bc87091402) (w 0xac63d385a50476 0x25ea2c2c70117c5 0x25fc4be89710792 0x216411588d48c43))) (q (q (w 0x210c5f1879715ca 0xf242ea8ee10aaa 0x289a31ac1f9082e 0x289450982a51d56) (w 0x1cb409f465b9366 0x4fe1ae855514fa 0x1a5c50c861b1429 0x29f409f878c8c37)) (q (w 0x285461788de827f 0x1f7c75789250462 0x186a34ec35d0f1a 0x1a7453a838904f2) (w 0x7e41ae8133027e 0xac438288bd0cb6 0x26d209fc23b0e0e 0x196c09f89b10c6a)))) (q (q (q (w 0x1c1c11d8705117a 0x188209fc2b11d96 0x4fc4c58ecb082e 0x311209fc2b10e0a) (w 0x25fc4be855502ca 0x1034622416592f6 0x2fda30dc555082e 0x25246308cc30242)) (q (w 0x121c541462183f2 0x1e3458e8a6f1e1a 0x4b4243c16b0f1e 0x7e430d8a310c42) (w 0x1e3c3808ad08c37 0x3d7c310c16b188a 0x7e430d8ef71446 0x4b466189448c37))) (q (q (w 0x7e424346358242 0x186c50b8a130c6a 0x1c7c2cc88bd02ca 0x1c1434b81f9027e) (w 0x1c24383823b0562 0x1b7c5b0849c827f 0x391a0b2c54b0982 0x121e005808704de)) (q (w 0x20bc1c881e90469 0xa8469b83ff1a1a 0x131a0f4c099010e 0x12742438def0a1e) (w 0x7a472382f714a2 0x59455b86f30642 0x2b1441d869706ae 0x8d20b2ceab0e0e))))) (q (q (q (q (w 0x10bc6eb882f0d56 0x7a62a8864104de 0x26d42ea88e91871 0xc8657283e714f2) (w 0x1a40db85d90c4d 0x36c45d08a8910be 0x26c446f85fd1752 0x251450d8a151432)) (q (w 0x1a61f38ae50642 0x284c51188c3144d 0x251c4d98a29144a 0x101400985b100d2) (w 0x34dc21781e50542 0x9c412181e905e6 0x13043698b631c8e 0x1bb429c85510a96))) (q (q (w 0x3aac46c81650dea 0x2b1438288bd0e0e 0x4fc1ab8be91076 0x7e42d282b10d2e) (w 0xe32034c36b0476 0x23c409e85fd1d32 0x23e41f3840506ba 0x7a41798d37085e)) (q (w 0x1b4c5b18e4704e2 0x59437a86ed0982 0xd5c34b836b0e0e 0x1f244828903120e) (w 0x4fe5628be91076 0x242c1528e2911f1 0x240c3838eab1212 0x244a0b2c8f50e12)))) (q (q (q (w 0x4fc0b241e981a2 0x8ec2d280691202 0x4fe385801680d3 0xd741eb406980d2) (w 0x18245a88b0a82cb 0xac6304858a8477 0xc8616b86410751 0xe521c6c3511dad)) (q (w 0x10d2026c04d0096 0x1c5c00b43d787fe 0xb5616a88a8890f 0xd14530882f1901) (w 0x2054359449d844e 0x244a27bc4f70a86 0x98c5de45438056 0x17542ed89248b63))) (q (q (w 0x2c245898e3c8bb3 0x20dc646461b885e 0xffc7408c7f0c36 0x3a0430d8c7e8c6b) (w 0x18d400b461b87fe 0x196e0688a228c6b 0x24ea20ec41d1401 0x1a762fb85fd1566)) (q (w 0x271a38bcc6d1669 0x1cb64e789c91792 0x5a3d3cbc91489 0x81c60040c7818e) (w 0x71a3e4ca1112aa 0x107450941b38366 0x252c5e48942838f 0x1f9c6138b90883b))))))))) (q (q (q (q (q (q (q (q (w 0xefc59a837918da 0x1ea23f5c5e10496 0x166438f47a996be 0x20de6098912902b) (w 0x1ec1e4c7510791 0x3b8403d483b8146 0x28c26248cf8146 0x237624f8068898b)) (q (w 0x119a46fc5f91619 0x2baa233c00f1d52 0x23a60fc82131c7e 0x23c641382d31035) (w 0x25ea47bc14d19dd 0x374247cc9790896 0x12b451249398266 0x178e36b85e2895b))) (q (q (w 0x10dc3f881f919c9 0x1b5e1f38845070e 0x262a422c12b0f91 0x166450849438ea2) (w 0x167c5084947917a 0x1f84391459f928e 0x2c923f0c06d02e2 0x5b2288c2510a22)) (q (w 0x398a4a3c7f10f2a 0x291c65b838914ee 0xd741bf81e50f96 0xfbc1f88559048a) (w 0x81c66d8be30c42 0x180a4a7c5d50256 0x81c64e46038756 0x7ec5ba49578256)))) (q (q (q (w 0x7ee4928945077e 0xedc60d841b16e9 0x256e051807b0266 0x25962c48e951781) (w 0x1ea0abc1570b15 0x2c024b7c0a31856 0x8ac21a498d88c2 0x17544688ca0931f)) (q (w 0x25ec47c8a9112fe 0x262c0fc87090e16 0x1a5c1ff8705086a 0x1b94347898100d2) (w 0xf461e880168d1f 0x25c24cbc609058d 0x26144ba88c30d1e 0x15ba347ceab1306))) (q (q (w 0x24641ae83bf1cba 0x23d432c861712e2 0x1c744bf85d50d1e 0x5c382898b0dca) (w 0x112c55a89370e16 0x1c1c4c0870912f6 0x2a44468468f80d2 0x81c4618ca112e2)) (q (w 0x25fc2ea8c1311ea 0x260449b844b0d1e 0x1c1c55a801712f6 0x26144ba870b0e12) (w 0x262c0348eab1306 0x1124235468f8e0a 0x2d1c63685fb0bf2 0x175441c883f18be))))) (q (q (q (q (w 0x19b447c897f0a5e 0x262c4bd89810c52 0x25f438287090e0e 0x127c755898312ea) (w 0x94a297c68f00d2 0x32e2129c7650f62 0x3d6a347c45304a2 0x1c2e29789890e1e)) (q (w 0x28c0bac74d02e9 0x1c7629789890002 0x1ec6297874d1311 0x260c2d3847107e5) (w 0x1d0c64386c70b12 0x1c344c0852f1312 0x377c34f86d49187 0x18dc47c87031306))) (q (q (w 0x2e342b786270dfa 0x2b2c5a3886504a2 0x22944568bad0fe6 0x175c4c288af114e) (w 0x18de278897b06ba 0x1c6c3348c410b4d 0x17dc30482c70c6e 0x369438689811186)) (q (w 0x24dc1008711002e 0x25f43d8898b156a 0x2624385897b0e3a 0x1c342d346378a5e) (w 0x19a43a6898b1882 0x5d400045a78e36 0x14bc4c4897d1046 0x1c4655a81758ac6)))) (q (q (q (w 0x262c3868e231301 0x14bc4c485d70e9a 0x23d238ec8a71596 0x1c744bc859b059e) (w 0x8040ba88af0f2e 0x26242d38711126e 0x1c2c4bd41758a5e 0xb1a0bac63702ea)) (q (w 0x208c2f885e91b4a 0x265c52842c78e1e 0x1cfc6d286bf0d7a 0x1c3c41183d9058e) (w 0x8c41ad8e58858f 0x24641638f5a859f 0x5d60ba852f1312 0x262c55e8b8713e5))) (q (q (w 0xffc29789890e9a 0x298467d42c792e2 0x5d60ba82c68b4f 0x25fa163c12b0649) (w 0x122447b417582ea 0x12263438ec0864b 0x18de21a8adf0861 0x1bfc37e863306e9)) (q (w 0x229c56588af0ede 0x39402788908c67 0x39626c80af1666 0x25fc3a9817512e5) (w 0x1b4c75d874482eb 0x250c0ba81168e17 0x5d44c4852f12e6 0x184c161411792fe)))))) (q (q (q (q (q (w 0x436086801682eb 0x85627386090429 0x2a0a297c4110d55 0x98c00b47118242) (w 0x95e12b801684c7 0x5a1e2c3c5002d 0x45400b43cf879e 0xdf61be8016822b)) (q (w 0x5a08ec36b0239 0x40c00b4107820e 0x44608880168207 0x5a38ac715002d) (w 0x97c00b425d84ba 0x996132801684bf 0x9a2133c267002d 0xdac136426986d6))) (q (q (w 0x9be1b5826e84db 0x5a1bdc37b002d 0x2a4c00b43dd87ba 0x1ec65aa80168e3b) (w 0xf92013c027002d 0x358400b43e586d6 0x224652a80169047 0x35f2461ceb3002d)) (q (w 0xdac08d48d186d6 0x10fe1b5843e8237 0xeca47acc3f002d 0xdac55b43b386d6) (w 0xae015801686d7 0x5a47bcbbd002d 0xa4c00b45438a86 0x5e2d880168527)))) (q (q (q (w 0x16c62298b4f0e45 0x119247cce37143d 0x234470941eb83d6 0xfbc1f887ce88cb) (w 0x243b2878b0282 0x50612283788013 0xe223c5c0731dd1 0x317408f48d1928e)) (q (w 0x10ac194491984f2 0xb4616883e31cfa 0x3d32194cd79141d 0x19c3b243e38c26) (w 0xf4c4eb4067948e 0x42673281088857 0x21d66a788751be5 0x2eca49bc59319c1))) (q (q (w 0x123c58c494381a2 0x25c61198530928f 0x31c418283990eed 0x1a3416b8b53056a) (w 0x1b1c36986a7142e 0x2af43a2870d1432 0x2282182c4f11442 0x1d3418249739622)) (q (w 0x18243078a151aa2 0x1d0a182ca5115ce 0x1b5c6d349758c12 0x10bc69783e71b62) (w 0x4ac0fd83d51726 0xd7416682cb11d2 0xdac37646d7839e 0x3a8c71882710d8e))))) (q (q (q (q (w 0x3bc409e84790bfa 0x285c33686290dae 0x3b0c3828a21142a 0xd5c34c813f0e0e) (w 0x23e450f8069093e 0x2c3c55a8e2e86d7 0xe442c181c68daf 0x10ba474c3ff1a1a)) (q (w 0xdac0fd8ae712a2 0x2ad477889450256 0x4fc34c83570aea 0x23a44d887051442) (w 0x1a424f87071d86 0x1b5c60c41fb943e 0x1d142fb86c71c62 0xdac4a246d78e8e))) (q (q (w 0x11e436b84050c82 0x23a44d881fb1426 0x3b0c50b86290cda 0x23e41ab86990e0e) (w 0x7ee50f8069093e 0x1f944d18c6d0499 0x185c49283bf1142 0x1c1438f8a210dca)) (q (w 0x18a4034813f0b3a 0x28521b5ceab1432 0x28640958165018e 0x1b5e31685751d56) (w 0xdae36b836b1205 0x285a36bc71903f5 0x25ec1b588e98e0e 0x365c5c2436b8dae)))) (q (q (q (w 0x28c03d46d7928a 0xe1434f800880f7 0xe1638085590712 0x292a492c74d00f5) (w 0x6cc0e64979957e 0x24320d9c2cd07aa 0x2e0a0e6cb1d1596 0x291c21e890d83b6)) (q (w 0x6ec17580230326 0x29ac3f387a1037e 0x74c1c340238ab2 0x4ec1c441d183a2) (w 0x1d7c3bf41d384ee 0x74c1758277814a 0x111c0fe81d1037a 0x1cec2b78023089a))) (q (q (w 0x1fb444086f90ab2 0x1e841ae85e1039a 0x1dbc46087e7166e 0x24341c4402394d6) (w 0x326415c41bd86ba 0x37c42b443898582 0x1f9c3b78b371182 0x166c0a88184887b)) (q (w 0x40426f48c1810a 0x1fec447490d8216 0x327a1e1c6b50786 0x1a445ee47fb9236) (w 0x25fe22587ea92f7 0x28b24c0c54d1395 0x26044c1ca2f0e0a 0x26166368d269303))))))) (q (q (q (q (q (q (w 0x112c3368243166a 0x3aac51380691c8e 0x26024c4c981145a 0x1fe4493498b993e) (w 0x262c48d808f1312 0x1c1c5098a2f144a 0x260409f870900f2 0x90c72347f9945a)) (q (w 0x388c41f8c6d0c7a 0x289c314844b0cda 0x28b231ec5d51d56 0x3ae41c4491b8e0e) (w 0x20fc0c08c6d1e4e 0xd5c34c856f0c7a 0x2ca42ea844b0cda 0x260451181671de2))) (q (q (w 0x3aac5138a250c52 0x28b448d8ec3145a 0x1c14517463d8ff2 0x18f6516863d0ff3) (w 0x206c53187fd027d 0x19d42a0844b0782 0x289c3838069144a 0x1c244708a131d56)) (q (w 0x18f44be8a230466 0x260c5118dcd145a 0x1d1417786ec9237 0x288c03c8dc69303) (w 0x272c48d853080f3 0x2e7c516498380f2 0x1ff422587169313 0x1c1c5178a251dee)))) (q (q (q (w 0x25f47558a270e0a 0x18f44c1898900d2 0x1c5e51680791396 0xf9c3de8a750569) (w 0xf1c03a84310556 0xcac1ad8a6111c2 0x4fc30b82790cea 0x289c03489611366)) (q (w 0x246c31e897d1d56 0x249c51680791396 0xaae37b80798e2e 0xc3e18783131999) (w 0x3d72189cb0913e5 0x1c2425643c78daa 0x24143838b1b12fa 0xaac37b8a2d00d2))) (q (q (w 0x24e44d942ab9396 0x10dc5ea443195ca 0x190458444ad83f2 0x1c5e62b89128c7b) (w 0x1d3c46c833d1399 0x99432347bd8da2 0x33dc00948e18d76 0x84c1df8d0a9237)) (q (w 0x22c613a88b0924f 0x2eb2022c0450501 0xa06457876f1df6 0x24e6223853f0955) (w 0x13ce2b784f31bd5 0x1af458f870b101d 0x1ce42b7497d8a96 0x1dfe3bf88d29307))))) (q (q (q (q (w 0x26265078e251459 0x32c441a8307078d 0x2b2c225863304a2 0x28fa183c8a714c6) (w 0xdf2319ca0b0f36 0x19c3e7479b84ba 0xc1a033c37f03ca 0x1dbc2258aef0742)) (q (w 0x1fcc34f88ad1042 0x2d1c1ae8629115e 0x1d9c7034307914a 0x262e1f78a86906b) (w 0x20fa4cbc2331ed1 0x388c225866d130a 0x19ec78d8116930b 0x19b46b349998cd2))) (q (q (w 0x26766c889b09337 0x17662ec88831269 0x108a035c06b146d 0x73445345b58b6a) (w 0xd0e1a180789107 0x1a124d2cea10311 0xd4251c37d0946 0x28e24d3c111031a)) (q (w 0xb4c45349ab827e 0xe7450289b38e36 0x347452885870c12 0x90c131825d1462) (w 0x178409f8a390946 0x28544d386a70056 0x4440c4818d1846 0x98e160811684bb)))) (q (q (q (w 0x163212ec71504b9 0xc6c24d843502ee 0x19043a286db0db2 0x9c04883cf0d0a) (w 0x3714342425d84ba 0xc6e1e786410583 0x178416988a71d6d 0x28c468e85311846)) (q (w 0x1e6c1218267022e 0x444015831b06fa 0x2abc353859d1472 0x121c1a18a1504ba) (w 0x19dc38a884e84bb 0x6c42e28a508947 0x9aa1e2c3cf078a 0x2aba36cc37d0c7a))) (q (q (w 0x6c468e82b11366 0x28c436c82cd04ae 0xf141be82430e2a 0x2cf41148c230bc2) (w 0x28545db84170a62 0x40c353802b1186 0x9741a18487113a 0x5442c6425d9356)) (q (w 0x1b6671d8320878b 0xf3c34286d305a1 0xb4620b8b3d07a6 0xada36dc6711e95) (w 0x10a436d811704ae 0xb444dd83e70c82 0x16c02a8a051466 0x11c42478497009e)))))) (q (q (q (q (q (w 0xac44da8e71078a 0x54400580110ff6 0xd0c12e813f1472 0xdf412b864080ab) (w 0x9e46ab42d1884e 0xb441e2c11700ea 0xdf4121823311c6 0x14d43d942d1884e)) (q (w 0x10a624b815100ba 0xa4408b80751aad 0x28cc214853584e2 0x90c11988e305a2) (w 0x4fc51c842706fa 0x19dc38a8a3085a3 0xb443fd89b4884f 0x4fc51c800b084e))) (q (q (w 0x5fc557834304ba 0x45a168c0550302 0x229c75b84299612 0x19c42258d2714c6) (w 0xf1236dc37d0486 0x90c36d8a3104be 0x28cc160867106fa 0xe444da823311c6)) (q (w 0xb0609f8a3902a2 0xa5402e83270ccd 0xc9c06a42958d0a 0x14d402e84950cce) (w 0x8a414a837d0486 0x125c213823311c6 0x5fc0c082d10582 0x28e40a88055155e)))) (q (q (q (w 0x9742438a15027e 0xd5c08b40558686 0x97612f811680bb 0x14c214acc25086d) (w 0x8bc298405580aa 0xb463a680548583 0x5a1e2cf2b107d 0x99c47b4017879e)) (q (w 0x109e353802a84cf 0x18240d742d185a2 0x1d3401544958c26 0x1b6e5dc8cde8a6b) (w 0x283c5948b0b0b19 0x27ea3fdc9fb02a2 0x23c247bc14702a2 0x1d12478c67b0896))) (q (q (w 0x23c408b49a78c82 0x99c3cd88f19486 0x9aa133c37d0486 0x1c5416683f91612) (w 0x292a0d8c8c30362 0x9ae169866d1332 0x9ac3cdc7151485 0x189c43081b113f6)) (q (w 0x8bc0fc85f70c12 0xdf412185410452 0x1a9c01585d504ce 0x14c40bf897111d6) (w 0x9ae09f8487143e 0x294412b826511e1 0x17541be824304d6 0x25c4015817f11d6))))) (q (q (q (q (w 0x121c50f86a70a62 0xb4418d8b29027e 0x109a0bfc34300aa 0x8cc03e426b8baa) (w 0x27ec15881b080fb 0x14c411482c111ee 0x161c1ce41b1827e 0x29440c48a0f0c12)) (q (w 0x5c013803504ce 0x287c135837d0362 0x4fc4b888eb090e 0x44408189fa804f) (w 0x1fea013c13f004e 0x1b6201ac00b0022 0x261452182650c82 0xd42c684971496))) (q (q (w 0x54415881af0486 0x5fc01380110582 0xc6c2438a1f04d6 0x4fc298822900aa) (w 0x1e6a01ac2d10686 0x45c03a88bf0896 0x1634238805b1ce6 0xd43fd81510a82)) (q (w 0x2c4b888eb02fa 0x9ac0bf80270022 0x15418d8487143e 0xb441a1813f0a62) (w 0x5fc0138151134a 0xd0c02a82d10636 0xd645c8742804f 0xa5202ac1491859)))) (q (q (q (w 0x2e6a0a4c37d0452 0x5fe1be825706ae 0x5260bf87150291 0x52400b83f71dc5) (w 0x347412b863c802f 0x9c29a8a150002 0x1a9c243837d0293 0x15dc217417f8e2a)) (q (w 0x22ca0d8c5fd14c2 0x1d1458185c50a66 0x6c41fc83a90e8e 0x5c4a98a1f0baa) (w 0x4fc243802b1472 0x5e01385750d4e 0x2c0c015c5270aa5 0x5a0d8c7430de2))) (q (q (w 0x238a00bc31b02fe 0x23344a4892903fa 0x7f63898a4282ff 0x14c2132c8b7193d) (w 0x2b04133c9530452 0x233c41c8a6f04d7 0x18d42d28a39137e 0x214ac027093e)) (q (w 0x45c01382950ce6 0x2bcc3c28a148583 0x9c2d282c105a3 0xb0624f8017022a) (w 0x169408a82d1004d 0xa521a1c49f002e 0xdec1a180a30292 0x454013869b1676)))))))) (q (q (q (q (q (q (w 0xb0438a809b002e 0x5c08a82d08293 0x2cea08ac13f004e 0x1dc44b6808304be) (w 0x283c42b80010cd2 0x5c0818111004e 0x4fc08a81490c92 0x19c4336879a8293)) (q (w 0x99a14ac149027e 0x29642fe82950002 0x1554467883914de 0x52409f8027022a) (w 0x99c2038a3884cf 0x9c08a813f0292 0x97c1488a3c8293 0x5241ab8b3b057e))) (q (q (w 0x19f425181170106 0x5c08181110cee 0x1d34519425f8cd2 0x99e013807b0292) (w 0x347214ac2911761 0x124414a892510ee 0x45a133c267004e 0x99c28f40838106)) (q (w 0x97e013825f00f6 0x97c133c74d1139 0x1ec00b81030222 0x2b044a9425f804e) (w 0x2afc58989bf161e 0x25bc41c8a6f1472 0x43412f89331496 0x5260138149002e)))) (q (q (q (w 0x27ec740826b137d 0x20e453781030222 0x524000893312de 0x28e40138017021a) (w 0x45401381490002 0x8cc5ec4017827e 0x8044dc85671886 0x2c3c4a68ac10bfa)) (q (w 0x112c3ee811706ae 0x127c7558707147a 0x30c441c8a6f0bc2 0x45a081c0170aaa) (w 0x40c519410d8d32 0x2f2451e41039d56 0xcfc08b87070223 0x3aac00b8103125a))) (q (q (w 0x37fc1c441038b4a 0x45c42183bf0d32 0x185c4128ba7122a 0x101438383511296) (w 0x155475584030c82 0xdfc2ea85a50206 0x233a08ac01706ba 0x17dc52c88471596)) (q (w 0x40c2aa81150e8e 0x267c08b41158b4a 0x12e408a414986ba 0x4562ea85a50206) (w 0x97e4db89611255 0x17dc19f8d0d1239 0x97c4128c5f022e 0x343434e425f8e0e))))) (q (q (q (q (w 0x20e45378a590bee 0x175408a825f1862 0x4562d281030aaa 0x17dc6868a6b1369) (w 0x20e43b78a6f14b2 0x5c1df8c311086 0x4542d281030aaa 0x4f419f814884bf)) (q (w 0x1e2400b89491252 0x97c2d281031252 0x25844944103822a 0x45412f8103136a) (w 0x51c18c80fa8207 0x24ac1df802281f7 0xf042258bbb1296 0x218c531881d0c66))) (q (q (w 0x19640bf862710c2 0x1b947618617022e 0x17540b38017047a 0x1c7c33487070a82) (w 0x3aac4b285f7156a 0x1c6408180790b3a 0x2352011c5a5093e 0x45c32c844b0066)) (q (w 0x239c3838ec311ca 0x167475580170046 0x169438c810300f2 0xf9c44682b48047) (w 0x10d448e892d1256 0xd6c08b86590c2e 0x8cc75580171d86 0x40c03c859d0e0e)))) (q (q (q (w 0x2612019c0230e32 0x213c44a81158496 0x17ac29581ea8293 0x52463780890156) (w 0xe8c07d82d705f2 0x45c21b843507ca 0x3b0c383835b0e3e 0x8cc01981b508ca)) (q (w 0x3aac00b85d50046 0x1e42ce87290ac6 0x8e2d287190206 0x185c22587eb1251) (w 0x169400b86e51462 0x3b0c08b87070e3e 0x40c03c859d0046 0x261c43d40238e32))) (q (q (w 0x314452286811382 0x3b0c3838cad022e 0x1c1452685a5093e 0x8c03d80790b3a) (w 0x8e38c8eab002e 0x3aac0a683190801 0x1c1425740338b3a 0x7ea055c0230113)) (q (w 0x19a07dc7190046 0xec43e282731a02 0x221c09c806f00ea 0x339c7088c111696) (w 0x9e4336835d08f2 0x19e63886b10496 0xdac38f80331289 0x1c640b380791de2)))))) (q (q (q (q (q (w 0xce01187b71362 0x105c07d8067022d 0x23e450d80ab002e 0x16943db89b10e32) (w 0x8c47480230066 0x26d45a58a308047 0x8e38480228067 0x26d43a6870f1381)) (q (w 0x8c7a9893f137e 0x19e3618ae102a2 0x90c1258e73022d 0x5c3a68a451a7a) (w 0x1d9c0ca856080df 0x1cac09a81bb1136 0x2d6c22787330157 0x90c1f38d270c76))) (q (q (w 0xd5c36382b70e8a 0x31b43d08117152a 0x1f943f38033168e 0x3a9c1df86290fbe) (w 0x28145ed8c231462 0x1dc40378a3b1466 0xd741bf8167047a 0x18ea037c1f9002e)) (q (w 0x31b43d080c50156 0x1f9c3f1809f07ce 0xdbc4dd87df0fca 0xadc12182f306ee) (w 0x12542788357087e 0x19b45a581171172 0x295c1df85db0c52 0x254c4758a391486)))) (q (q (q (w 0x293c4998a4b0ff6 0x17dc2388b0b00de 0x1c4c02c8f530b1a 0x8c0b3823d0e1e) (w 0x100436185750ac6 0xe400b806706ba 0x7e403e84e30442 0x45a033c1510316)) (q (w 0x110c2ef406f857a 0x2d5c08b407d8882 0x12645898ba28157 0x31633f88770d96) (w 0x18c433f8c211e05 0x40e28386f081f7 0x39e409cc987115d 0x3c0a0a4ceab1472))) (q (q (w 0x10434485090926 0x1b2c4ba8b13135a 0x238c16389068083 0x1bc40a4854f004e) (w 0x1b044da8949004f 0x357452883ff080a 0x347451881170aea 0x3aac51c8b1301f6)) (q (w 0x178c7818703140a 0x52636589750082 0xffc36080271369 0x184c4a48abd0c82) (w 0x3c0c3818a050292 0x3ec5188d1d0bc6 0x15d40208975022e 0x2c4c7558a390d96))))) (w 0x19dc0f68c0e804f 0x4f41f38eab1472 0x9c51184051292 0x20c3ff136a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,1135026966690889852),(2,1035947774888738918),(3,1387164214929825837),(4,144294014114227627264418196650797851262980),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,12953264180),(17,16711688345),(19,127008022995040),(21,1004417629560570000),(23,584371778990724007074964283556),(25,4624840030940262693820149789007913),(26,1117023563901665400),(31,125907840344240),(32,8523265061792034586697),(34,262464748901864310168371920935),(35,130868802688602808906743815),(36,118210453495961),(38,104465886683271),(40,122607224676495),(41,113260906135695),(42,7416311780993062305927),(44,122060287959175),(46,12953460776),(50,123622995561076170835623961),(51,534855084593270819324681052292),(52,16711688264),(53,18135842833758628912242693),(55,1044926384022028328),(60,117658012811350),(61,8322211925),(62,65289410611496217176227972),(64,61964864567030738534408327),(65,84121834545192),(68,16711123028),(75,534855084150575985353580265617),(81,16979255381),(83,4612172453921891459101),(84,62871559003799854209179781),(85,106115624075304),(94,10330361345906179227665),(96,3914977999496187675971710406951044),(98,1040457422366900417),(99,8412152194057900466201),(100,62870636594538024132509831),(103,837764099362381959),(104,2072663),(111,8322285620),(113,1035927981531652233),(114,569512871704852527901645709457),(115,26297272838395678129823769),(117,66498041305731363125805204),(122,93393356942914879471820836),(123,1531274456545288211),(124,15975249690491451785235),(129,1071986468518994096),(130,959350843269759072),(131,86321663205428),(132,5030582340612753309935096401281144),(134,16712015912),(136,69521646802552685236494377),(138,31133566511757490439757865),(139,1376296),(141,954848893111279669),(142,7822122130718134927413),(143,13208364209366676987945),(151,31132533327436932286980103),(155,67102135271650004401569934),(156,1697912588547301417),(159,2039860),(160,1387141674136084521),(161,212945636025492529259076435972),(171,999917878961758355),(172,118209782268051),(174,972895730502197383),(178,3800484172986658922518),(186,14429814943),(189,36059163474342033440765002573530923145),(203,12987449133546267705376),(204,8523368657784785150088),(205,8117540287063730528404),(209,120410818732189),(212,999920078253678749),(216,71939794094153510035898512),(217,477897147109524877472645136524),(219,262474421489161483201370275844),(220,139101174227101),(222,11437229052819035906075),(227,75264044950195159594098772),(228,66498041319241612252029068),(229,30527664589261646565023766),(230,1878051627853119541),(232,11437229051169432920091),(233,11437229051169969790983),(235,257522661221262924919569956886),(236,1261060126694170649),(241,15827743316089871400992),(242,1491011),(243,128108607766600),(244,83571205922840),(251,1261055728781877273),(254,136353737015396),(260,711647912404721697),(266,1035948325315731656),(285,66499000721093323551645828),(286,548888),(287,1040449724912705683),(288,15973490847),(291,59490092477078132327647508554412843040),(294,13134536697924534214661),(297,6247229765881876970832994345467908),(298,108202919607636518030991401),(299,95119098552372),(302,125905154768936),(305,1044931881580167208),(306,9150454355903602786424),(307,657599221734547577),(308,774711505958502453),(310,1026913085091250229),(311,1026915284114505781),(315,188186834870795995242748231684),(317,108203325431501441642864647),(320,13909408041459511631908),(321,16948995741288587545664319651470950404),(322,238056951423012),(329,138552827412532),(338,3800484189479467655209),(341,14362001472),(342,89464347903048400192700433),(344,120411020517526),(346,11437445230550093045801),(353,14899576991),(354,257522661737839316826474324009),(355,36573843294902875569987601),(356,1806001728584532012),(359,7674768878700193783944),(361,126034354072506568654004260),(362,626460531142316860569103245448),(363,12483674284),(365,14647043593583743614985),(368,69521167687169556727668870),(369,307041168638452088749129244700),(371,901327947572963502295234478148),(374,5679698654328172285917706078986265),(375,12819341489),(378,106115691372716),(382,138554371768461),(385,1026942767542566966),(386,532378297082370991666768568361),(387,933438225492970897113157656629),(388,4464580493527352549398),(389,1878056573977665577),(390,12282331286),(391,4464612022574645682223),(392,1396146124410445839),(393,1035934029919518903),(394,2231322579063310801896093310566414),(395,1035927981732978822),(396,8597218685024631701641),(397,12953559092),(398,1035932929870848134),(399,1035945575865442438),(400,869298093853868186),(402,7969961827575354613913),(404,84633957858870501090525209),(407,4464580488029794443289),(409,8194885793539350070424046468931616),(410,15504023718),(414,15973490865),(415,106114214764697),(419,13134568225872583925796),(423,567043036956522767729437548684),(433,99135754595081671299113028),(434,3837215523849770311697),(435,17613974854745491238302311272268480516),(436,6896289168210393001981410084438020),(437,75263565325831590744875039),(439,227799103071384261606997467148),(446,103365100077108),(449,1022571721747150195295640870967),(450,2194765593743438132360505616111376328200022880628750090244),(454,1044947826982265005),(459,9298127371192272715900),(461,112162468257888),(462,65894427067769522454855813),(463,120410952876103),(464,886464203882927368394676707396),(470,983009019209995691255138557970),(473,7084410015748688412725),(481,307042075775552169938994429980),(482,103067014016121354456834121),(483,6896281739058409687844818612436996),(484,37782510923167361879416857),(485,1139523418150256797),(487,106115557072948),(488,106115556941876),(489,139101174472756),(491,106115154444448),(493,105015642783903),(494,139100905775156),(495,139100905988253),(496,1387144423049437213),(497,972895730300870809),(498,1135011021691519029),(505,4464607518978239930438),(506,127008962519209),(509,102762605791365006472323078),(516,869299194304897169),(517,8191196629828961018006),(518,824206564859781143),(521,12819202207),(524,15385039467769401614341),(526,68916151127278820704722974),(527,968384431541919879),(528,3991983132392807325053001755908692344842821636),(530,299612623073582792313586130969),(532,106115624304680),(533,9335169497916523413556),(534,122609238007904),(536,963870386418819095),(541,292764215905869849),(542,11400650846885726822460),(545,109411205955716),(548,107599010100150317097787465),(554,11953868503918762827785),(555,76167972019532010070442038),(556,6653432566578965862610439078215684),(563,65894427121817113412665477),(564,3468379739159299039239),(565,7261357684284088551168453196193858),(566,544758907139040309621623595156),(567,1026937276964839556),(569,99135754568063921825587208),(573,139101979730077),(576,1117012568382709880),(578,12027664488512367419398),(579,1744948),(580,1071983719337238694),(581,100616857968793),(582,2535563672762438451610998977085456),(585,127558852731087),(586,1004420924873859218),(589,1035941177416278150),(590,8117436684477735870612),(592,1387137825308483613),(594,139104864895076),(595,11363757328498919055401),(596,108313439338637),(598,6936768491017625411609),(605,14647012049144898576388),(610,53332153114689),(613,7969916788280344584325),(617,307041168638452088749129302044),(618,7181353014),(619,16710926432),(620,126457260597391),(621,15053020595190753755202),(623,112709740839044),(626,113809252466820),(628,1261055727171215367),(629,120406322233476),(630,67401193526243776474415136),(631,123622995624126564679286809),(633,6896712543703496560643748416192537),(635,32946918298147842523758608),(637,15237402456538739040278),(640,15975065032461302022161),(642,19647332212729983858376733),(648,31435797935126603150802949),(651,13023838211936069525533),(653,20771276772418671401920975528800731144),(657,3800421132487614603289),(660,999917328266616985),(662,3468379729264097099801),(663,14698340511),(664,12953321524),(667,126037490032514844821200937),(673,138546787024920),(674,7674624745370176069774),(678,117656133484609),(683,4464580493528963211289),(686,1540282755445891091),(687,886454532439467932373360123908),(690,11437445226701668032534),(694,4464580475936642990109),(700,238048294395957),(702,1540298698364862486),(706,3394583743570578186262),(714,977398225181523992),(719,1135044009858662472),(723,869298094659068061),(728,12545173134338767101957),(729,120410953269398),(730,8194885793539350061414097764057120),(731,12986944727088527310875),(732,999917329072046233),(733,186923151433747),(735,267912981744197853446667490079932874035512915261538308),(736,118761685917903),(742,1135017063770292289),(744,139101174423721),(748,1135023664799686749),(753,15503909071),(757,7674714813513627435144),(762,1135029716476592284),(769,106114683740193),(770,89468960183616749412098086),(773,986407080079646870),(778,1117015316825890936),(779,106114684526745),(780,99135754568056224639950865),(781,12953551031),(782,968391031363395743),(783,125907840344228),(784,309514329408655926586499080214),(789,13208413748962578186278),(791,83571205636120),(794,12953509940),(795,139101174481056),(796,267426484283635819374929559620),(798,106115489956009),(799,139101979811997),(800,12953575596),(802,1035953266741813344),(805,124825465155388385798840342),(806,4464607518978239905862),(811,1076488417469587590),(813,16980295776),(814,7416460400330923974791),(815,7416370328337436999816),(817,1040457420219203752),(832,13134545706772720951337),(833,12617996332615759814681),(834,106115557081140),(837,138555176222820),(838,33249260523575288963399721),(839,31435797993682744155455493),(847,886458763716739102561779728391),(849,3948067158065498464297),(850,9150409306713055330424),(851,2072628),(852,8296352310013454361379438493581316),(853,14698397855),(857,1639370194458083372),(858,1639378441399271468),(859,13909299928128272351273),(865,968391028141875336),(866,36573991008493446672064585),(868,201218077605934),(870,940906369503238031822543355964),(874,32039670540121858879045636),(875,7933054820929518600222),(877,93997819861729392307134505),(880,106115154411670),(882,15637946545),(884,1044961020786090148),(887,1062977070912110768),(891,14362288214),(897,127007351972033),(901,15839396015),(904,1540314091997552691),(906,1876020),(907,9297843639466133823521),(910,8322482228),(913,1387164214124494853),(914,257519336601526065335468851208),(915,67103426741923787264565398),(918,68916594038346598693904425),(920,9335047910077265846336),(926,139103657533623),(933,130869245478019521155612691),(940,1751936540138848260),(941,8412584547317232926736),(942,1769950938648330244),(943,1787965337157812228),(944,886396201694690895436865437737),(945,1135023660840157249),(946,1823994134176776196),(947,1842008532686258180),(948,9924825742699498405954),(949,126034501659974905484714052),(950,36573843430014714292641833),(951,3547445),(952,1035953272043544681),(953,869291495843684413),(954,1751958533056086060),(955,4575283464424686755886),(956,7121298993149788815517),(957,127008492757151),(959,1783485376896278532),(960,16711753881),(961,3481873),(963,1769972931565568044),(964,12953313437),(965,1261048029784514577),(968,196264973246472),(970,3514649),(971,3547417),(974,3416349),(976,3514653),(977,3547421),(978,1135032457134612545),(979,76170738909512337499529257),(980,9298230997419579277477),(981,1261055726500159513),(982,9298194951023394496617),(983,1004424227301474462),(984,8560158540048412770356),(985,999917328065110169),(986,16979361888),(987,1121512867729973332),(988,8486529194685113376822),(989,9334903781686459678748),(990,8560221605833405833312),(992,3481897),(993,657599221734514753),(994,3547433),(995,14352044320389790793794),(996,5679698671254388260722213331869718),(997,1783483730447679532),(998,1540281106178498585),(999,1819512527466643500),(1000,30225949719762040749342724),(1001,981897982156275784),(1005,13208413752811003355174),(1008,30528070408622418444886021),(1009,3449141),(1012,7969898751339229552775),(1017,3547447),(1018,15973408940),(1019,12282331302),(1020,136903559970902),(1022,107598198429891477224464425),(1023,16710942816),(1024,869295344135151761),(1026,3547457),(1027,113945095885364726577160217),(1029,89464975092337560468619289),(1030,119688268305299409180672066),(1031,139100905914525),(1034,136904768676041),(1035,206716307038249),(1036,15200585535083281694728),(1038,3449161),(1039,3481929),(1040,3514697),(1041,8322187316),(1043,99135754568056224505733137),(1044,14610298737421724516418),(1045,9150454358652784410640),(1046,36573843402999162902650905),(1047,106115557081245),(1048,959367336615452819),(1049,36574064795469738422902806),(1050,207996898847158495410928009220),(1051,9298280537014607511576),(1053,3579060210200169848857),(1054,29319919505400513788321814),(1056,107605761626497342771732521),(1058,46528091514915948631836379312331939865),(1061,3579091736499086155801),(1063,1026900988382969956),(1064,9298230997419579539660),(1065,4612122919274128515094),(1066,100616858026134),(1067,900800198816596040),(1068,1261061224729354257),(1070,954843394345042004),(1074,3514721),(1075,864771401797632064),(1077,1134987379439861884),(1078,963850593599782998),(1079,819735405523927094),(1081,3514711),(1082,2535568626940816239306472935686204),(1086,2109625644956453574011460675485704),(1088,4612068869479248314397),(1089,1697907642758299701),(1090,4612077878327770497053),(1094,93997782959226897801060393),(1096,106113543577652),(1098,1035908187637710950),(1100,684627416702812184),(1101,1860053722890649650),(1102,80273342496864),(1103,1139547059529613432),(1104,11363649245956488470569),(1105,6247244621162532862840330510188548),(1108,139101174472878),(1109,3088743),(1112,51177428028172845766521490408034508806),(1113,1117012568181407864),(1114,574469467639090998014450401412),(1116,1117015317564457080),(1117,3416445),(1118,138552828133500),(1120,7933005263191407755399),(1126,711654512695975969),(1127,186923486994517),(1128,2029367048981818032136),(1129,1207024624592855044),(1132,127557242003632),(1133,544992733543440434),(1134,16711753921),(1135,1540284404982276118),(1136,1044961020786090036),(1140,136903425556564),(1143,31433842382078812268707848),(1145,13208413748962577801223),(1146,106114214789172),(1147,9150553418602596302968),(1150,106115489849489),(1151,906280312082334367367880622150),(1158,923324245542609030),(1159,15385039467770274086965),(1163,1697890048424689700),(1164,33249260523579137388331049),(1165,981896881906114695),(1171,37782510923150869070585881),(1175,869283249305419806),(1176,3800484190580992712726),(1179,118211795869897),(1180,99135754568062822179741766),(1183,106115154362518),(1184,711649014467035166),(1185,1116958684795822145),(1187,4706083593995028985776417889378436),(1191,170158797699017585292819413457461854806020),(1192,8560316177031829520541),(1195,29319845709407675457200153),(1196,544994935452770340),(1197,3210116310531607797785),(1198,126039851738175487900819497),(1199,9150553451591300604024),(1200,106115154288793),(1201,37056632180424777868648959363538632844),(1202,1035949974583173320),(1203,1035953266741813289),(1204,99135717629532080812924953),(1205,1261048032200433681),(1207,186922815889437),(1209,13909299928128406593577),(1210,15973703895),(1211,89464348038143194538647559),(1212,1116998822741868646),(1213,69219046926241691201503365),(1214,139101979877533),(1215,37782658488106155097006109),(1216,130857723297981),(1217,12544348980005004935229),(1218,3800484193329771782180),(1219,1950114167680049193),(1220,846825948168123464490605592598),(1221,11437373171306787676191),(1222,4706088545755149238312969694134405),(1223,869299193499607185),(1224,127557309030589),(1225,129757943226544),(1226,7969961814378463568007),(1227,62871559080369843699064974),(1229,13134568225872584286281),(1230,9298113876332685008950),(1231,31133049917338539434254358),(1232,569517707998534876020811677844),(1233,93393320049403090404974596),(1235,15973490860),(1245,106115624304794),(1250,999904682876256414),(1258,13208337187768711503919),(1265,7969961814377993674887),(1266,9298185943824139755625),(1268,487301963811353673864738312059618219671556),(1270,8486529181490973843486),(1272,139101174423712),(1275,9298194966416557285481),(1277,1116972980930379896),(1279,118761685827607),(1286,11363649248705133223965),(1294,127558852403366),(1301,106115489857695),(1307,2213847999418753818632),(1315,2150098843603716459575852614696964),(1316,122057469034655),(1320,14899749036),(1325,12618036870511105556559),(1326,30528070408622419048923161),(1327,1540282755446382614),(1328,12953534641),(1329,3416421),(1330,28412966809682178847457288),(1331,3579060201952221798408),(1332,12618009843414641926169),(1333,169328817659957),(1335,3383639),(1338,3383607),(1339,2547993),(1340,2287643992258695602198),(1341,1071984268622946449),(1343,31133049971391629963239446),(1344,423386195876323347),(1345,1540282755446104086),(1346,1396149973036736534),(1347,11437373172956055117855),(1348,3209972179399069605907),(1349,118761685508249),(1351,28320028682343657189770627135904773739536898375684),(1354,13208364209916567396422),(1359,136902083379264),(1361,7010555477762455625873),(1363,7121159369465303056526),(1364,4706083592785844875715963922743428),(1365,990910679572848773),(1366,977365238222061640),(1368,64987179143083960426365063),(1370,14429986975),(1372,11474329710398745780265),(1373,869295345141801113),(1374,1892542),(1375,15503728823),(1377,31435023117833409923325960),(1379,9298203973619302129836),(1380,12282224790),(1381,3416405),(1383,864738961506115607),(1385,900803498021822473),(1386,2793757),(1387,227806659927749087301925576716),(1388,29319919527918515213860896),(1389,13208332683068834390054),(1390,107605761608481293115760645),(1392,65289927048272686871511094),(1393,16711876809),(1396,7969952819276588228756),(1398,106115489980583),(1399,169328482099236),(1403,139104864895060),(1404,16979525716),(1406,262470492037476332793191841836),(1407,16040542380),(1410,9150233644883486449689),(1413,968384434159108228),(1415,106114684543129),(1416,3088693),(1417,15503728817),(1418,169876224393224),(1419,1139516820409344160),(1422,3416373),(1423,139101979771037),(1424,2793781),(1427,3136315825087154921508),(1428,977365239832690760),(1429,16710983780),(1430,31435797993682746101760036),(1431,124825391327875843876003871),(1432,106115154313373),(1435,3514709),(1436,9297843613625530097688),(1437,1044941227764777096),(1438,725165861937872960),(1439,725163659088871452),(1441,22885113960),(1442,7047444454062500708488),(1443,3383655),(1444,2941285),(1445,255046176163273525740431646761),(1448,999920078253432979),(1449,1400675013140848681),(1454,85838345315539250143535116),(1458,1139516820409262233),(1459,9150553435095270719608),(1460,7969714102104837128325),(1461,8560262140434176311432),(1462,8560262144832491298952),(1463,106115154411686),(1464,711652310518341665),(1465,4464575992129231691817),(1466,2213857015963857395734),(1467,119996218070693340481052697),(1468,981902929958609095),(1469,1387141674270367780),(1470,14899667116),(1471,12581147876616525348872),(1472,1139531116677685405),(1474,122058743996573),(1475,16980123837),(1476,4464575966839457521686),(1477,89464348029142593159110694),(1478,1531277205324840989),(1479,25692699261630871540932613),(1482,8412616123095850721344),(1483,1540282755446382662),(1484,28412966863738020437475350),(1486,8744301683124866555945),(1490,9298203975272059240620),(1491,12544240884268099321929),(1493,186923151433779),(1494,1697907642758242340),(1497,1135043453593067585),(1498,1117019714133884982),(1499,968358042658701408),(1500,2941239),(1503,28412966764657727915679769),(1507,153940822065177),(1508,454910296507981865),(1509,1135012665455452224),(1510,1071986469257322701),(1511,869299193499558033),(1512,2924841),(1513,31133566412661804285370376),(1514,864776896871931929),(1519,250085952787394322802864758806),(1520,12751593567),(1521,3394583760613008416790),(1522,1265559329550417942),(1523,3210116313280386695193),(1525,27808430166941764950343688),(1526,4464580486932766097461),(1529,15973490871),(1532,1022569908321486752808014635049),(1533,36573843389496062548303903),(1534,1396146124611698710),(1537,89464237222577360865640456),(1538,89464237222577361335427080),(1540,89464237222577360865640473),(1541,107598235323386772274356229),(1542,8523260544995784310824),(1544,255046176679795866753950859272),(1545,136904768675993),(1546,11437274089915827929119),(1547,15200585535083281694788),(1549,3210012724991399206937),(1550,15385071003414905135109),(1551,299612018352387029025778114582),(1552,130857454641328),(1556,36574064795469738422878230),(1560,1531292598487629853),(1561,2150128559605231334346751075393563),(1562,27808430103891370167156744),(1563,4464580470437675524121),(1564,423388948346871830),(1571,257515709381291294091886379016),(1572,65289410570969868984828037),(1573,13356163207),(1574,124825428261900238379884582),(1577,3800443658184346378262),(1578,9150485859658302169097),(1580,864796144030818462),(1583,31133566520768538924982345),(1585,130857387212871),(1587,187470759501860),(1588,1950114167545806889),(1590,3481957),(1591,972865490711134341),(1592,3984960646211910934569),(1593,106691540967680800759291942),(1595,12752183319),(1596,1265563178176503830),(1597,250093206342352544623625445398),(1598,855787295844065437),(1599,12953510054),(1601,15237433991081509568534),(1603,1892574),(1604,7449862207),(1607,1556591),(1609,8486204919017993150497),(1610,13208364209916567396390),(1611,12654934852911363571720),(1613,12618036865012607426579),(1614,3394583752916427022358),(1615,12953510038),(1616,3394583752916427022344),(1617,196266852524068),(1618,1818687),(1619,7140022242270630699450970076160032),(1620,12282224793),(1621,9297978755151536250903),(1622,9298185943824139460677),(1624,229254349103172),(1625,1878047778421571637),(1626,2150190453584585897409895756611588),(1627,14647012062339038109700),(1632,4464580473187998277668),(1633,106115154305174),(1634,118210453495967),(1635,9150553440590747844638),(1636,1531277205727518788),(1637,14429962399),(1638,4464580474287509905446),(1640,106115690315806),(1641,1261025489930362899),(1643,1117010918779633784),(1644,4827787959666002072814074915397640),(1645,27808430076882417256488985),(1646,9335169497919006900278),(1648,118761685901513),(1649,981897982156210240),(1652,869298093987987615),(1653,14899601567),(1656,5030552625516973389041000359534712),(1657,586853704731496090487578239174),(1658,824253300950163606),(1659,13893116063),(1660,14899667103),(1662,37480722203628425615786028),(1663,127555160875089),(1664,32038895664264827462058000),(1665,1639378441399271473),(1666,999917329072070806),(1667,1261030437799796741),(1668,1391667815899611209),(1669,3210003715043231006745),(1670,14899749047),(1671,13208337187766832357414),(1672,113945095885364726375833625),(1673,9298127387684947132540),(1677,104465886789671),(1680,999904682673963038),(1681,13208337187768912715823),(1683,13134550211474074664996),(1684,841831266974935055394060419076),(1685,139102986444973),(1688,869298093987979417),(1690,37782068178780599597047837),(1691,106115490046128),(1692,544992731664162824),(1694,544992733207896100),(1696,544992731664162838),(1697,4464580457792821968904),(1698,14429905055),(1699,968379477296332830),(1700,1135029716073283614),(1702,127558852673712),(1703,13134568226422474448964),(1705,24093073512),(1706,19932323944),(1708,12618036865012607639574),(1710,15503966398),(1711,269902968788186869195566759980),(1717,15503909065),(1718,36573843245363280944029721),(1719,1004420926617862174),(1720,8560194582591139094664),(1721,9335128966623616827420),(1723,108312969494662),(1725,99135754568056224505602065),(1728,9335034403677772824780),(1729,89464348029139843910148101),(1730,1040449725718405270),(1732,14647106643980540108804),(1733,31433842382078812738494472),(1734,22079807592),(1735,127558852591782),(1737,968378385771577503),(1738,138551350992993),(1740,1135025316550377502),(1741,4464580466589988864008),(1743,11437229051169768464409),(1744,127007083511974),(1746,1761487),(1748,8486529200182671515712),(1749,136902083248192),(1750,262472306053458110236139733022),(1753,9335169515514481582200),(1754,9150634525732254580777),(1756,106115489857681),(1757,70125667467949770584162437),(1758,8560262140434175893637),(1759,8560329690579020873862),(1761,15201058422391413899296),(1764,7674633752569565028492),(1765,1433759),(1767,53198639737299335484866695),(1769,591805464962424588981524570308),(1771,119860794826885),(1772,11437445232199360462895),(1774,3456759802610970293228846808983953707041439748),(1776,4464580480333280124945),(1777,169337474703413),(1778,120411020517574),(1779,15504023687),(1780,1531279404817883141),(1782,104465885880343),(1786,7969961814378463568020),(1789,1044961021591658672),(1790,12618036865013211799574),(1793,139102986404013),(1796,8486475169636828758150),(1799,105561505865824),(1801,972865490711117959),(1803,4219219100147671792618166002262152),(1804,3468402264857574301727),(1806,1062977069167222960),(1808,4219177001118470015299023543566472),(1809,1531279404817883209),(1811,968374535534575763),(1813,119311441600695),(1814,37480722203628425615786021),(1815,1121523864927010968),(1817,1139528367697477686),(1818,138552692867137),(1820,3800484189481279758372),(1821,106115624304815),(1824,1540353673946374166),(1828,7969961814378463568008),(1829,2213848007115335213078),(1831,1581231),(1832,14899699867),(1834,136903425753172),(1835,1531277205324726301),(1839,14899724463),(1842,8117540287063193264261),(1843,711647912471830561),(1844,118211795476633),(1845,981897982155882520),(1846,869298094659117216),(1847,1261061224058265622),(1850,1139540462862344349),(1851,67103315957841915404238982),(1852,206716306792489),(1853,136347764326487),(1854,1135012122142826652),(1855,1261024940040331286),(1856,12953510023),(1858,13893091487),(1860,15384967400829850394653),(1861,3210102802479961022486),(1862,118761685901462),(1863,4501446951832616607794),(1864,15975272215088604815391),(1865,127008090284239),(1867,14899863742),(1869,933438225492970886117168898080),(1870,1387177409069375541),(1874,972895730300936327),(1875,1387177408398270493),(1876,995412629462950021),(1877,2040039),(1879,1387177408264028189),(1883,206716307021865),(1886,4464580493527218331670),(1887,31133418915280303409061913),(1890,972861642219094025),(1893,16711868617),(1895,107598235323386772274618404),(1896,1387177408263913501),(1897,16979525732),(1898,680110071166009369),(1899,1044947826982125741),(1900,972895730300821651),(1907,29319587400947447055491097),(1909,12130544221903226470881691335905116169),(1913,9150292209824074612856),(1916,9298059812248247607377),(1918,178283314408939000453610389508),(1919,247607956756593339174915981316),(1921,119860593524832),(1922,1139541563179376841),(1924,886422498856947903115492647010),(1925,999917878961954963),(1926,1387164214124494889),(1927,1387164214258737193),(1928,11363649245956354228265),(1930,8744747577974843482260),(1931,3468379745756368855065),(1932,106115489833105),(1935,1387144422915194909),(1937,990909029500002437),(1942,118209782268057),(1943,4464580490782197588004),(1945,130857387474983),(1946,36573843357957120254713887),(1948,118210453299357),(1950,130857454854279),(1953,13134550210374361653293),(1954,2150190453584401461496005454520324),(1961,118761685573767),(1967,12953509911)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755665 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x241c02f81f919b1 0xf9c00b87b111ea 0x3ee1ff89b50c82 0x52651182030a59) (w 0x524483809b1675 0x15fc2388da104e2 0x3ec54287f110e6 0x4f41f38c1f022e)) (q (w 0xffc4da8a231292 0x190436586ed05ee 0x15444718eab1472 0x10142fb86871a9a) (w 0x28145898c87004e 0xfd433140418082 0x100c1ff80411462 0x320a020c6cb0e8a))) (q (q (w 0x5841ca40fb827a 0xdd437f8f428293 0x45a0b0c2e309a6 0x184c3a1417f9792) (w 0x7b61a882fe83d7 0x8c117841f1de5 0x2524102890683f7 0x399c104420596e2)) (q (w 0x232c10e88e28413 0x86410f89068443 0x24cc10889108433 0x26c2cd807c8423) (w 0x87e3438dbe80fb 0x21b42cd817f10ad 0x2ff212fc84f01a2 0x1413c888d13fe)))) (q (q (q (w 0xdfc0bf87d3043e 0x344436825f15c2 0x137c27584e50886 0x2172002c117109e) (w 0x219a002c0050e1e 0x27ec00280170f86 0x92c69e421f8e0a 0x266a12fc679018e)) (q (w 0x1c3c435426b86d2 0x360403e821e84e7 0x139426f84eb04e6 0x45a03ec86b0e1a) (w 0x155c437421f8d36 0x45c55a85d11282 0x2eb43a9824b10ce 0x213c335871b113a))) (q (q (w 0x225403e88990e1a 0x1f4c38289fb1ad6 0x139426f84eb1b02 0xa56139885d10d6) (w 0x17444a08c3710dd 0x1d4c3128867156a 0x137c43584eb1b02 0x257408b827309ca)) (q (w 0x1c6c45382950b92 0x35ac44a889d0cd6 0x213c4fd807d1132 0x36043e9870d0e0a) (w 0x139426f886b09d6 0x5fc427407d84e6 0x16340b1870d0ba2 0x110c3a98867156a))))) (q (q (q (q (w 0x137c43584eb1b02 0x59c2d7885d09ca 0x1c6403e849f04e6 0x18f42f98d2a80fb) (w 0x2e1c3868005067e 0x1f4735875310ce 0x137c43584eb04e6 0x22ca002c89d09ca)) (q (w 0x21ac27580050e0a 0x18ba002c4e509be 0x166c192407d802e 0x86610c822082ff) (w 0x202110c22b0cb9 0x4642334081844a 0x9ce2a782ce8233 0x200214ac4031c75))) (q (q (w 0x118c4bd42bd8462 0xb3e33a8bf88583 0x25a168c6a11abd 0xc8c06040978b36) (w 0xba617483c28183 0x23fa0bdc18102f5 0x175424643238cd6 0x2611e8008864b)) (q (w 0x45a19fc349022d 0xd3408b43438696 0x96612c81168693 0x45a12bc257022d) (w 0x1a5408b434b86aa 0xd563498116869b 0x45a1abc689022d 0xd0408b435986b2)))) (q (q (q (w 0x25604a81168683 0x45a04cc099022d 0x23c08b409b8136 0x22e0458116811f) (w 0x45a03fc07f022d 0xa1c08b4087810e 0xa261448116850f 0x45a145c28b022d)) (q (w 0xa3c08b42918522 0x96e12d8116851f 0x45a130c261022d 0xacc08b40938126) (w 0xabe15781168567 0x45a146c28d022d 0xadc08b42b98572 0xafe15f8116856f))) (q (q (w 0xa7a08bc2bb022d 0xa8c14d429f8546 0xa6615182988537 0x9a214ec2a30539) (w 0xa8c13642698546 0x21ac00286a684db 0x3c0c151c74d000b 0xaee27284eb09be)) (q (w 0x27ea1b4c05d057d 0xdee002874d0e0e 0x22721c4c25b0dd1 0x2646b8437b86f6) (w 0x87c26443a3843e 0x5f413143a98136 0x2b6c5a48ece82fb 0xffc18943c18c52)))))) (q (q (q (q (q (w 0xfd602e86168787 0x11aa1d4c5a10751 0x1d4444e43f79272 0x8c43380050803) (w 0x219a203c2bb13f6 0x107e03484018802 0x1c6c4fd4427800a 0x109e58e88a7084e)) (q (w 0x27ec38d828112b1 0xde41db886700d2 0x19bc1258bc9084e 0xdec4274281800a) (w 0x215a140c281084f 0xa0444a8bc91ad6 0x260c4874281884e 0x298c565844b1336))) (q (q (w 0x266c67f84b2884f 0x10fe1318c6d00be 0x388c40d8243107e 0x19b42258427130a) (w 0x1754433805d00d2 0x225408680050ea2 0xdec427889d1d56 0xa0615d89fb0502)) (q (w 0xa06140870910b9 0x227414082a313f5 0xaec38489fa8503 0x4b466189408547) (w 0x1c1c42789310242 0xa0443684071132 0x3aac44a82a310ba 0x180c073437b80d2)))) (q (q (q (w 0x11e41bd886f17ce 0xa04436805d00d2 0x101c44c82a310ba 0x142008eab112a) (w 0x213c5e4841e81cf 0xaec4fd80e70e0e 0x39e00282a310ba 0x43438f4281827e)) (q (w 0xa0614089fa8547 0x225a002c00504ce 0x11ac191855b0d52 0x29bc64d8479168e) (w 0xaee644838a84cf 0x4cc13c811f084a 0x1c6c45587da823f 0x87c1314323948a))) (q (q (w 0x4b4184437b80ba 0x22f4389864913ee 0x1c4c52243098aea 0xd2412d81168803) (w 0x107e17b8992880f 0xf6479803d02d9 0x12135c47504d5 0x16ec3b24425851a)) (q (w 0xf745358cdc8883 0x181a1eec76f0756 0x2b2c430862703ba 0x3cc3ae8e5710b6) (w 0x6ec00d84f909fe 0xeac26885d3037e 0x1a9a221c03b0146 0x1dbc051814314d6))))) (q (q (q (q (w 0x6ec07981bf0036 0x24cc2eb83ab0f46 0xf740b581710076 0x133c22141438f2e) (w 0x22a421189d68887 0x1f3c052830101b6 0x29600d8a4f0756 0xb9421183790855)) (q (w 0x64c22180a505be 0x1d943be814303b6 0x6ec00d80f30eb2 0x5ac01d85d7037e) (w 0x1e8c1ee893302e2 0xeac40287970ede 0xcec65b87d8814b 0x5c406d8dd90036))) (q (q (w 0x1e3c282835d056a 0xf9c16c8a4b0fda 0xb0c64381cd137e 0x1a9c3098cf91996) (w 0x158c44f89f913ae 0x2b5a06dc9530bae 0x7c00d836f0e02 0x16f40ce401b803a)) (q (w 0x293c03489d2803b 0x50e38289d8803f 0x2c846f4419d80d2 0x2742161c35d0e46) (w 0xb96755890b0046 0xb5a180c34904c5 0x1c9a1b7c3490682 0x13742ba8a0f1652)))) (q (q (q (w 0x16844c643dd89ce 0x11e4341442b8016 0x31fa221ca0f145a 0xbac1644463851e) (w 0x156400e873b0f32 0x30c40dd81bf0df2 0xfa43538a570772 0x16141c383eb07da)) (q (w 0x29d445d879d149e 0x2b2c58e83e10f1a 0x59c108816b0f1e 0x724064401d9266) (w 0x265408080048193 0x8bc0e4cdf518de 0x20c033421182a6 0x52614681488593))) (q (q (w 0x19e44058d831069 0xfa61b083748773 0x1d3c4e6805d07ad 0x11967548e6487d7) (w 0x11946f285e70475 0x24dc781423b926e 0x1044e644678476 0x393c075446b8e9e)) (q (w 0x69c3a789cd167a 0x1d3c59e8e1281d7 0x3c0c2f380eb113a 0x2ba4233865b1476) (w 0x632075c465021e 0x43c04d874f167a 0x2ff20d3c65b1476 0x9e409e87351572))))))) (q (q (q (q (q (q (w 0x252459889b518e2 0x2cf42358a3319ee 0x28c40d3874f139a 0x196c51d8a230e26) (w 0x3ac0878ae908ce 0xe44207829c81d7 0x214002823f02b2 0x54c0c480910136)) (q (w 0x2d605a81b282b3 0x126a0d2c1a501fd 0x3aac0a9858d1896 0x1c1c51c41a79d1a) (w 0x8fe54589488367 0x26d41f682c5027d 0x19bc01189cd02a6 0x28540c48eab1466))) (q (q (w 0x3384048810b08ca 0x103e7628bd28217 0xcdc20781591369 0x123c04b890d11c6) (w 0xac42c68f0308e2 0x28c4670810b176e 0x27347558a330366 0x25e11f8a390046)) (q (w 0x2de4781860f0b1d 0x1c2451c410b8562 0x6ce283873e82b3 0x199211fc09b04c5) (w 0x3a219bc4910522 0x8e41a180b30a9e 0x53c146893e8167 0x8e67a982a0829f)))) (q (q (q (w 0x37721a1c13302c9 0x278c033440f8ab2 0x2c16440678016 0x119636d82b48593) (w 0xafc037833f04dd 0xcfe38980170856 0x119e22e869116d5 0x12361258ca30ff9)) (q (w 0x7be1ed81ef0a89 0x1c24138887d1429 0x23c44e81450726 0x19b423c805f0106) (w 0x1ba1edceab1466 0x135a18bc263062e 0x28cc090848f9262 0x168c50a8a051d56))) (q (q (w 0x4f424744918546 0x28547558a33140a 0x38e2247c2a30b46 0x43418044998486) (w 0x28c41ed84990603 0x123c4da830d0e0e 0x3aac5198a051292 0xa8c2d18a150aaa)) (q (w 0x20c18043db8922 0x123e1658eab0542 0x123c08683490571 0x123e1ed84911592) (w 0x2b6c1db8579110d 0x28cc3838a31027e 0x9c424589b51d56 0x1ec5028023139a))))) (q (q (q (q (w 0xf6c15185a3142a 0x34245184499891e 0x2734037834d1d3a 0x104c0bd406f8046) (w 0x67c08682b90682 0x1bc0418095113a 0x8c4e68d351252 0x28542aa807b140a)) (q (w 0x123c1ed82a30b46 0x26d2037c13f0932 0x123c24c806f19ea 0x3d2037c3db0922) (w 0x28c41b886290cda 0x95c12d83b706ba 0x33c14040f58486 0x7cc0fa819f0342))) (q (q (w 0x29bc5cb85f70826 0xdc44948b3f0fbe 0x1c641db835d1a6a 0x28cc23c8023139a) (w 0x73c03d85551d56 0x2e9c27a8dac819f 0x2e5c39084ab0742 0x2d1c44d8821166e)) (q (w 0x21c443c838114de 0x24c42258ecf0782 0x97451886290cda 0x28d44f380f5019e) (w 0x281423c8023139a 0x1ec2aa8eab1466 0x124415185a3142a 0x1bc12183db039e)))) (q (q (q (w 0x5ee71c8a30819f 0x33c4da848b04b6 0x28cc1ed806f0486 0x28542aa8a051d56) (w 0x5ea037c2a30b46 0x28cc502824304c2 0x168c50a85551d56 0xc32067c06f0546)) (q (w 0x23c248817b8602 0xc5a0d0c0cf00de 0x23c06781a1021a 0x1e04755806f0016) (w 0x33e5e48a1480df 0x1bc3c08a050e12 0x28c2037c4d7027e 0x28543ed81a18e26))) (q (q (w 0x7d60378a390002 0x62410f842b1169 0x53c082809b0b42 0x26d478781a0820b) (w 0x450a8121193e 0x205c457876f0ce6 0x28e40208a33002e 0x323c0fa414f80de)) (q (w 0xffc4528b470ce6 0x1fcc0a78565136a 0x1045198817115e 0x7d60378a39002e) (w 0x7d4130c271071d 0x53c2b289b507fe 0x28e440b88af0fe6 0x104519801700de)))))) (q (q (q (q (q (w 0x26c10f833e829f 0xe0c5f0857e83eb 0x1fcc1ae838707ce 0x1c6c4528a6f115e) (w 0x11e400b806f1472 0x2c3a140c0411466 0x4f44a4830180ba 0x26d40fa8a050502)) (q (w 0x15d40008a1518fe 0x53c020806f1472 0x26c1b441f584e2 0x7d43348671140a) (w 0x28cc0378a3904e2 0x319a0fac14f0082 0x24a41218c31077e 0x285430b82630aaa))) (q (q (w 0x19a4322871300ba 0x1bc51c865b1476 0x26c02080170aea 0x90c48b433f829e) (w 0x98c1ae871b077e 0x17410f89b51252 0x2854556810501d6 0x281404d833f0002)) (q (w 0x28e42ba865b1476 0x53c020801700de 0x2d1c687837081d7 0x1c6c45788a50ede) (w 0x11e40fa82630486 0x10451980eb0ce2 0x53c30b8929077e 0x28e432d8a3b002e)))) (q (q (q (w 0x2b6a082c57500de 0x7d41aa8a311aa6 0x10451980eb0ce2 0x7d60378a39029e) (w 0xa020a2c145193d 0x140a289b5027a 0x7d40828083011e 0x19c40a783011292)) (q (w 0x28e40208a3301d6 0x383c0a7805d00de 0x1bc51c865b1476 0x1fc6e7406f8aea) (w 0x41658a837881d7 0x3a3c1b08f4513d1 0x15a435885cf0e5e 0x2d1c6368b37068e))) (q (q (w 0x114c3ef87e50fce 0x92c596837908a2 0x1ec2aa86290cde 0x120c5f284e8829f) (w 0x93c31d41318262 0x9c51941f58d62 0x1c4c3224027939a 0x1bac4c081b28503)) (q (w 0x1b2c3048f030d7a 0x196c19fc5e3190e 0xd06334846b1476 0xd3625a84bd0b11) (w 0xdc62668581098d 0x1aec323834d0de9 0xd363048a5104b6 0x273402e803f1e06))))) (q (q (q (q (w 0x1c3451d874f0f7a 0x281433986450cd2 0xe061a08a330ce2 0x98c1218b2704b9) (w 0xe0e2aa8445097e 0x26d41c1838914a1 0x29421c1c05d1a1a 0xe0c37a83898d76)) (q (w 0xe0e02e8a23142a 0x28ec23586430c89 0xe0437b43c181a2 0xf0633486f50782) (w 0x1d3c51d83810cb5 0x273402e83c087b7 0xd0451943c187b6 0x16aa228c6730827))) (q (q (w 0xa045118dd300de 0xf0437983410702 0x19a438c845100ba 0x3c5a1e0c3db139a) (w 0x10b448389490406 0x28541c1806f0bee 0xe0432282811446 0xf6c4e686690682)) (q (w 0xf042a888e30a96 0x19c4209420388a2 0x236a101c203140a 0x39fc1f783f102c2) (w 0x1fcc095835d150a 0x298c457876f0f2e 0x28c4353871b114e 0x28d455a89490e1a)))) (q (q (q (w 0x196c39484170406 0xf42e4844082c3 0x2d1c39f85b1192a 0x1af43cb876f1596) (w 0x3c0c45788a7114a 0x18243638a310e36 0x34345f9870d1192 0x279c01387571b4a)) (q (w 0x26d432d8729082e 0x80c0b0870f142a 0x2d9201ec6a7170e 0x1d2c494416180ba) (w 0x1d740b081350ab2 0x1f145a3869f0abe 0x1a3c45788a50fe6 0xf0c4da835d0e36))) (q (q (w 0x25245188a150c52 0x2ad4386870f118a 0x279c01387570082 0x196c39484170406) (w 0x2e1c01e8907002e 0xad40e98008804f 0x1c6c2bc88ae807b 0xa0600b83ab02c3)) (q (w 0xa0614080491369 0x24a41a0ce4f105d 0x57c4a48e7f0703 0x22bc3cb8c9f0242) (w 0xa0614089070e36 0x1dbc18d8ea70701 0xa044da871b115e 0x30dc49742819476)))))))) (q (q (q (q (q (q (q (w 0xf9c02e843303f2 0x24a43f98a851712 0x1c6c457876f1d5e 0x3ce44a4431b86ba) (w 0x3abc494831b0256 0x1dbc1ae80411466 0x34f21c0c71b115e 0xad425380090492)) (q (w 0x22bc3b787f306ba 0xfd409a813b0e36 0x28cc51a8f391292 0xe0e48385750082) (w 0x1dbc1c18ea71251 0x10a21c1c71b115e 0xe0c542856507ce 0x1c6c45787f30702))) (q (q (w 0x25221c0c0411466 0x14c420281f9186e 0x5c483805d085e 0x10cc0fc816a8707) (w 0xe2c36383e7067a 0x22bc3cb87f31066 0x25221c5c2790e36 0xe0c1c5812b156a)) (q (w 0x28cc1c08017120e 0xf0c4da43818082 0x10451d82810702 0xe0602083c28503) (w 0x20cc3f982bb1905 0xe0c45788a504f2 0x26d4099831b0e36 0x241c0208a330702)))) (q (q (q (w 0x2b1c34242bb80de 0x25444948ea7079e 0x28c408f805d043e 0x2d1c23c8a050e26) (w 0x229468887f30ede 0x104519871b115e 0x1bc4838001142a 0x2dba18dca3b0576)) (q (w 0xe061e78685050e 0xfac0fc8f5f1a81 0xc6c4da806f120e 0x80c51d82811446) (w 0xfc5024383804e 0x4846fe8a311e06 0x1c041258cf70a5e 0x3abc7688949193e))) (q (q (w 0xd441ea8929065e 0x29bc457876f0576 0x1045198817114a 0x682197c06f120e) (w 0x17dc7af8a831e22 0x450a832f14a2 0x22bc3b782bb0756 0x28cc40b88a514de)) (q (w 0xe0c31a8a230082 0xa04511831b136a 0x610180271476 0x22bc3b78a0d1461) (w 0x35cc3868a33102e 0x22bc3f982b5136a 0x321c1f38a33102e 0x196c30489750e8e))))) (q (q (q (q (w 0x15b412587b4804f 0x28c44b9871a8083 0x11ec38683ab136a 0x3c0c0208929163e) (w 0x36944e680df004e 0xcfa013ca3b0cb6 0x35cc3a3404186ae 0x11ec781860912ea)) (q (w 0x271206fc9291b4a 0x18242f48b810352 0x3c0c6f18b1e8343 0x24a406f89b50342) (w 0x1c6c457876f1b4a 0x11206fca3b0cb6 0x2a5466582091d36 0x1b1c4c883590fb6))) (q (q (w 0x152c782873f0dea 0x87c4528b470d7a 0x241c2df8422808b 0x1d1c29481ff07ce) (w 0x3c0c1cd86091292 0x73450285c9008a 0x112c1b0835f000e 0x26d42d88e891e3e)) (q (w 0x28c406f83b507c2 0x28546d28a3513ce 0x1dbc3cb88050e1e 0x2d1c4538acb115e) (w 0x104519871b114a 0x273451d865b004e 0x28ec3538a3b0e1a 0x80c00089cd0e9e)))) (q (q (q (w 0x9e44188168003 0x143467185e508dd 0x16bc0a385b28083 0x1932022c2150936) (w 0x2f5476a85b308e2 0x166c0a3858a81bf 0x1b1c02280df11f6 0x1c6430489750bca)) (q (w 0x13320d4c6490e62 0x7fe76c849b0136 0x2e542a084ed0b21 0x7fc2cd89c70936) (w 0x2d1c78441ff828e 0x3fc45289a9074e 0x46c38d8c371daa 0x24f446681ff11f6))) (q (q (w 0xd64363817511ae 0x1bd4375834906de 0x273c314866b0c92 0x2d0c71141ff9392) (w 0x27240ff821f138e 0x1c3c35e86a70a0e 0x19ac31481a919c6 0x1cc42e4870d139e)) (q (w 0x1af45e642039b4a 0x1b2c1ab897519c6 0x3694020820313a2 0x1cfa020c0050e1a) (w 0x25d467186bd1302 0x80e6d286cb06ae 0x140ff844517d9 0x175c1d589cf0cd6)))))) (q (q (q (q (q (w 0x2fb20ffc9c9123e 0x7fc2a58209972a 0x36944c086d3101e 0x1af44e889cf0cd6) (w 0xeac38789c90d4e 0xa062eb8ad883ff 0xeac0ff821f0411 0x1af435389c90e7e)) (q (w 0x80c4e8866b0e1e 0x14a447d41ff939e 0x39440d580df082a 0x171c36386d3008a) (w 0x25d45a887470e1e 0x18a40ff8ce30c12 0x10410189d10cd6 0x273c0028da50e32))) (q (q (w 0x175c79740418e1a 0x247c4e4824b01bf 0x6a45a8870f0d4e 0x182464389d10c52) (w 0x1c344e786791b4a 0x92c33c80de8353 0x22845888eb681bf 0x2c7c23d83ab0f76)) (q (w 0x1a9c4e480df123e 0x1040d48ce30e1e 0x143868da5139e 0x6a63b788a08083) (w 0x205c48e82e912e5 0xa74496885512b2 0xc8455e839901fa 0x92c0f6864105ae)))) (q (q (q (w 0x6ae495800504da 0x332412783a119f9 0xb4c3b58b471042 0x229c45288ad1596) (w 0x1c6c0ffc44b0c52 0x19a410f892d1246 0x17437886f50d96 0x393c49589210356)) (q (w 0x1724353863f09e2 0x1af439f85130a0e 0x25943d985ae8357 0x82621784370e82) (w 0x1bd4365821f0cae 0x20ca15dc05d0de2 0x9241b68c37007a 0x22bc5d689b70fe6))) (q (q (w 0x28f401388170776 0x37c51f894b0402 0x1b1c2e480f10356 0xa7442a89670e8a) (w 0xc8407e8641157a 0x144c353826d03da 0x1472786bd0e7e 0xf418289b0807b)) (q (w 0x2af407e829d10aa 0x9b40f686410642 0x1cfc28385130576 0x1c6438786bd0d4e) (w 0x393c5c380050e1a 0x26c201ec041156a 0x242a078ca191066 0x26da07ec83314f2))))) (q (q (q (q (w 0x3c407e891d01be 0x3fc21b812103f2 0x2ec2a889970236 0xd44136896703da) (w 0xac425b85b281e3 0x51c11a8e6c81fb 0x154405d81ed01fa 0x114078821f0dea)) (q (w 0x1afc2f485e50b86 0x1a9c1fc8d2b06a2 0x294468686c707ce 0x18244ba8747190e) (w 0x2e1c06b803d002a 0x140208ab51c9e 0xf63868da50e32 0x294402e825904c5))) (q (q (w 0x259c0498da90083 0x29d4452871b0cd2 0x4843a383e7150a 0x117c048839c808b) (w 0x161c2c1800f02c6 0x369402286090c26 0x12544dd4045801a 0x2ee3a38b870c7e)) (q (w 0x271c54a827f04d5 0x274c4e789d11392 0x1b1c007870f0176 0xf9c3a387450c12) (w 0x298c5a3838717fa 0x229c45287f31596 0x1143b8871b115e 0xd7400c800d1b4a)))) (q (q (q (w 0x34437b87530242 0x87c0498370808b 0x25342ab890a8177 0x1cfc28382ba81e3) (w 0x46e35e870f170e 0x58e49e855711f5 0x9e44a58d9f1211 0x3c40b1811b0abe)) (q (w 0x22943f987c5168e 0x1c3438c871b115e 0x117c05d40f186ba 0x3c44b387711bae) (w 0x36943048613001e 0x45a078c0190e1a 0x24c528816384b2 0x259c3b88da900ba))) (q (q (w 0x1740b141ab8cd2 0x58e049821f14a2 0x1dbc5778243062d 0x87c049871b115e) (w 0x126c2c8426b8356 0x22bc6348a3c8577 0x9ac666871b04f2 0xf9c18e81ab0576)) (q (w 0x1c346d280f10e8e 0x166c15d40f186ba 0x27220d5cda50b16 0x1b944e789d1058a) (w 0x9ae1f387410de2 0x28f431f80df1259 0x354c12a89d11432 0x11c413587450d8e))))))) (q (q (q (q (q (q (w 0x2ec1ce84cd12ce 0x2442cd8dd708be 0x182400786bd0e1e 0x444504426b9b4a) (w 0x4d400441119432 0x20cc1538043048a 0x1bd4363832b04aa 0x22945a387c50dd6)) (q (w 0x22bc3f982b504f2 0x2e1c0d940438e36 0x28fc4a589cf0086 0x1c646da81110abe) (w 0x22bc3e286bd0e1e 0x1dc438d88a5168e 0x349c1d08e2c8223 0x27440d9c6291336))) (q (q (w 0x27244e38b951992 0x2084088811b139e 0x22b45658a63168e 0x1dc438d88a7114a) (w 0x3c278870f04d6 0x59c0d586090c26 0x369438c804501e2 0x1bdc01e80190e1a)) (q (w 0x43a9874d01a2 0x37c48e404583ca 0x1c3c31f811b1362 0x16e410440f18e32) (w 0x182424d85b31cee 0x37c4d8411192ea 0x4442f2891d02c6 0x294469583510bd2)))) (q (q (q (w 0xa84078800f0c12 0x26a44db8e4f170e 0x1c346d28719008a 0x34437b803d001a) (w 0x3600087530e9a 0x2d1c090839f1529 0x1c6c10388a51a82 0x54c24d85b2808b)) (q (w 0x23ea078c6090a52 0x36a449e80f1008a 0x343418186c713a2 0x369430489750a5e) (w 0x220c38d404586fe 0xd2417f83ab0223 0x1af45be80b704b2 0x11ec48f80df0bae))) (q (q (w 0x235a08dc70f1392 0x2b6429c854101d2 0x98c10f89c7172a 0x2dc12c834901ae) (w 0x54c047830d0596 0x3bf429e8626816f 0x48c56588651a52 0x229c45681ff0252)) (q (w 0x23ec38d8ebd1a72 0x80408d85f7016e 0x247c0e785d701be 0x27446d48d471392) (w 0xdfc00c89c3139e 0x3c23d870f09e2 0x135439e8da5008a 0xf4386800d06fe))))) (q (q (q (q (w 0x1d4c3a680d10dee 0x1982006c6a70002 0x247c06f8357181a 0x1a9c365837f08f6) (w 0x2f3200cc70f1392 0xecc06f873f06ae 0x3ada022c6bd123e 0x2c7c10183ab0d6e)) (q (w 0x26a41ae80450be2 0x273c4e4801918b2 0x1c3c36581eb157a 0x40c39f40198d4e) (w 0x1af400c8b871626 0x1b2c4ba800f0033 0x1c346d2803d001a 0x1d4c3a680d10dee))) (q (q (w 0x64009400d8002 0x666d286cb12ea 0x34f44dc8985135d 0xf469e8302807b) (w 0x28641f98a16807b 0x8243a08471007a 0x1b1c334821f1376 0x9b437886f50786)) (q (w 0xc840f683510486 0x6bc2e485070a26 0x1af4353863f0e7e 0x1c3438c84e10e1e) (w 0x1165c38e4f156a 0x2bbc05bc243056d 0x9c4481876f0106 0x1c6c6668d6d115e)))) (q (q (q (w 0x285c4a2835d0cd6 0x282206bc9b11432 0x11c45858a951c46 0x2d1c1c381210b66) (w 0x229c45287f31596 0x40e1ae871b115e 0x166c4858c9319b5 0x40c3b889ed0cd6)) (q (w 0x34a42ff82468207 0x2b2c5a3886504a2 0x229c45288ad175a 0x46e10086290e36) (w 0x1ee44dc8cd1123a 0x2c008810309aa 0x343455a80190072 0x1a9c1f389750d8e))) (q (q (w 0x17a42e480590e8e 0x48e3048a511a56 0x1dc401e805b016d 0x544041859b0b66) (w 0x24ac1008cdb1212 0x35c091894b0606 0xf9c6868ab50032 0x1d1c353805906a2)) (q (w 0x34ac2f285e90b92 0xc0a01ec60914a2 0x2de4b38a3d0eda 0x35e06f81031239) (w 0x26c450c835d1231 0x179401e80b701ae 0x1a9c69585c90bd2 0x294402c86c707ce)))))) (q (q (q (q (q (w 0x18244ba87471a1a 0x369455a80450026 0x3400c800b0022 0x1d4c06886f70e1a) (w 0x175c088403d8002 0xeac4d483df123e 0x36a439f83ab02c2 0xe9c2e340458032)) (q (w 0x18243a38b7d138a 0x1afc35e81750026 0xc52022cda5008a 0xc3c691827d13aa) (w 0xebc3af87cb0622 0x2b2c0e68b470b76 0x229c452824f0fe6 0x1c6c69e868f115e))) (q (q (w 0x351a05bc62906ba 0x1cc448f80b70236 0x270c01c80450b92 0x644e88da913a6) (w 0x1a9c6d2870d139e 0x3401e870f1392 0x43a980d10dee 0x2934339838a801b)) (q (w 0xf61ff84088033 0x30dc42c89c111da 0x22f479c8955040e 0x21455840458ac6) (w 0x35477c80858536 0x10cc2048627068a 0xad41f381d503be 0x54411789c10aca)))) (q (q (q (w 0x219402289130786 0x22bc45687f30f2e 0x3ce44aa8673102e 0x1165268563117a) (w 0x1e3c06bcb1d15dd 0x5ac1f783f105c6 0x81c0958cdb1c96 0x27041ae86171226)) (q (w 0x294c02283c300ba 0x22f479c8955036a 0xf0c4e040458ac6 0x25544898c370207) (w 0x4462b188bd1e72 0x1d4c02286250c2e 0x2702022c74d1b2a 0x150c7408207186e))) (q (q (w 0x1bc433486cb008a 0x22f479c89550dea 0x46e3a68d950ac6 0x150c74082c71381) (w 0x3ce44aa87ad008a 0x28446ca8563117a 0x22b475b41238e9a 0x32b41ab88271042)) (q (w 0x379c3768a4513ca 0x284447681230d96 0x137408d854b0a9e 0x5442d741298e9a) (w 0x183c2e085470b22 0x25d437880130a4a 0x16bc022801682c3 0x1643658d950f5a))))) (q (q (q (q (w 0x58436880130c12 0x158c45e81290e32 0x116000874d001a 0x2384522825f057d) (w 0x1c5c090805714f2 0x3f426084bd1226 0x2704022859b0aa2 0x294402c8d0d07ce)) (q (w 0x4c37186090e8e 0x4a40b086d10236 0x22f403d8d950e32 0x43a6800d0ac6) (w 0x12c35d8aa8808b 0x4c30485b314a2 0x1b74008800b1616 0x97c04340598dbe))) (q (q (w 0x143c35c84c7148a 0x1ec36e86df00b2 0x158c45e800b1616 0x97c10f40598022) (w 0x4c35c8c21148a 0x22f403d805912ea 0x365408180598ac6 0x25d400940fd8e9a)) (q (w 0x244a08dc6cb0e06 0x365408d80fd0c2e 0x3f63a68563117a 0x36540918f1911d9) (w 0x1b044d341238e9a 0x48c36589750026 0x158c45e8d9501fa 0x22f40228da50e9a)))) (q (q (q (w 0x43a6800d0ac6 0x366c13c89c0808b 0x293433980750786 0xf0c0a8808481fb) (w 0x82c07e8a110222 0x1b4447680d50ce6 0x2c4c19e835b149a 0x114195805d068a)) (q (w 0x158c45e8f3912aa 0x34000874d1b2a 0x29145ce86f0808b 0xfc2a5821f149a) (w 0x25d40098c210236 0x36541a08044810b 0x522022c001001a 0x30dc6cc40d587fe))) (q (q (w 0x22f42a18685095a 0x113477f40fd8ac6 0x7342b785bb0776 0x1c6c69e88a71596) (w 0x1eb472780fd016e 0xe452989fd149a 0x17450889350bb2 0x158c45e80d51382)) (q (w 0xd5c148866081fb 0x150a07ec0fd0d96 0x1ec52280df018e 0x48e33e882c81bf) (w 0x270437e8a470709 0x9241e18b8d0b76 0xebc3f98acb168e 0x22945d683ab0776))))))))) (q (q (q (q (q (q (q (q (w 0x39e401388af114e 0x379c526812300fa 0x284407e867d01be 0x176403d8a5313fa) (w 0x121207ec9350ac6 0x1f444098653099e 0x16ec3ae86fd196a 0x2d1c1248b8d0ade)) (q (w 0x229c4528bad1596 0x9c40b83bb075e 0x181448d40278ce6 0x4ac13c85b312aa) (w 0x35044e08d550242 0x9c2a18e810426 0x18b46f38a4d0ce6 0xe452989fd01be))) (q (q (w 0x2c585849f00f6 0x9e0088563117a 0x9c436389f70645 0x98c15f86ed04ba) (w 0x2704043854300b2 0x236408d8a4d01aa 0x158c45e821f00ba 0x4c02b85b280b3)) (q (w 0x2914121803f022e 0x294c4fe80b71a7a 0x22f40058b0b0072 0x236404380110ac6) (w 0x15c20340b7843e 0x4c30485b314a2 0x16405b89f7007e 0x23644e0811b149a)))) (q (q (q (w 0x17410f808701aa 0x24d407e8b0b004e 0x158c45e80450bb2 0x40068d950e9a) (w 0x224a013c00b0022 0x21436482ab1b12 0x18ac363830f0a42 0xafc138832317fa)) (q (w 0x1fcc3b78b470e46 0xd7438d88af114a 0x87c46c808713fa 0x116522866b00ba) (w 0x21c10f828d06d1 0x16402289c080b3 0x87c3658336808b 0x2c2c2c98ea4810b))) (q (q (w 0x29340228293057e 0x1c4c10f8087010a 0x11602e800b0022 0x165c6a4812b1225) (w 0x16c11c8bfd0b22 0x270413880570512 0x16441638d48810b 0x1fc025891311da)) (q (w 0x21415f8083009e 0x270438d88af0fe6 0x12e338864901aa 0x9c403fc5fd01f5) (w 0x20c58782bf12aa 0x1c6c4528d1103d2 0xa3402682be810b 0x11e404289c107fe))))) (q (q (q (q (w 0x19c4510804b0556 0x114508805d1046 0x1d343a98d951442 0x21633885568097) (w 0x21448985970591 0x21651080d51382 0x13415b82f304dd 0x27041ff83c3051a)) (q (w 0xa4c23c85fd17f6 0x17400580850556 0x11450886710c92 0x3784476404d9442) (w 0x10d448981f90456 0x1344aa8405161e 0x174338804b06aa 0x365451080451422))) (q (q (w 0x45a022c74d0ea6 0x1bb46c782f7009e 0x379c1ab8291174a 0x1740228a4d0d96) (w 0x3cf2022cd950e9a 0x32ac60f404b8d96 0x1361f383ff1382 0x1b2c15585fd0e8a)) (q (w 0x13e0e78de7148a 0x31c103812b17bd 0x3d4c4e085971226 0x15d45228271052e) (w 0x1b2c02784970cce 0x12c3438a111bce 0x12c12089548097 0x150a025ca210d96)))) (q (q (q (w 0x4e43f98b47023e 0x13e75b88af114a 0x13c4e0815b193d 0x25546cc82ab0802) (w 0x1d345108d950ea6 0x10045104085808a 0x270409c8816816f 0x1f4489859700ce)) (q (w 0xee44478d0280cf 0x13f468383e90ece 0x25643cb87c50ede 0x2dcc40b824b115e) (w 0x15d403380c7040e 0x18b4510803913fa 0x270422b8c9e8073 0xaac184804f03d2))) (q (q (w 0x293404280b70072 0x2c01380450096 0x36543a687530022 0x3c42013c001001a) (w 0x22bc3b78c9f0e22 0x100440b88a514de 0x2cbc4e083c30756 0x205c45286490bfa)) (q (w 0x2aec14e893e8073 0x13c20040458296 0xe44aa80451382 0x17dc02640398c92) (w 0xbec3a28c871a62 0x1a1c5228ba50dda 0x11658986cb0e26 0x2702025c98700f9)))))) (q (q (q (q (q (w 0x2914457804b157e 0x11450880c51cf2 0x7a403e8039149a 0x32ac3e440399442) (w 0x1e5c55e83ff080a 0x127c33e871b115e 0x9342398266808b 0x22944568a631042)) (q (w 0x291438d8629114e 0x1c4c03b867d13fa 0x33dc355800309e2 0x148c75f895519a2) (w 0xe45108045149a 0x365401387530556 0x116000874d001a 0x348c3bb835f1e19))) (q (q (w 0x13c44ac83e90772 0x18d4001824b16e6 0x25544e08cf70a5e 0x27f4184804f04f6) (w 0x2d1c457876f0f8a 0x291433c871b114a 0x2702025ca210e26 0x214455f855105da)) (q (w 0x293436587030d0e 0x1c6c45787970096 0x28443898a450cf2 0x1d4c1558039008a) (w 0x3451080271b2a 0xa01cc0010e9a 0x116365870312ea 0x3d0c7868d2306cd)))) (q (q (q (w 0x81c18583b91a0e 0x2d1c4aa897707d2 0x1e5c3e2876f14c6 0x229c45284fd0c3a) (w 0x2dcc4ac89c1115e 0x31c125825f102e 0x15d45108a5313fa 0x291431486791422)) (q (w 0x4e402489c08097 0x12c03e8913102e 0x24dc5228045149a 0x12e5108a110e26) (w 0x38243f981210ac9 0xb842cb88af1382 0x127c03e89131cf2 0x73c422404d949a))) (q (q (w 0x22bc3cb8d99009f 0x13a033c04d093e 0x13e4aa8d9f14ee 0x19e5268067102d) (w 0x3662042cf5f0f91 0x22bc3cb8085039e 0x13403389c1102e 0x2f7a026c49f149a)) (q (w 0x81c6a1406784e2 0x25546a4877a810b 0x19f403b8084816f 0x1c4c4c38a44810b) (w 0x35603e871b115e 0x354042c12b0109 0x13455f89c1016e 0xe4510804b0cfa))))) (q (q (q (q (w 0x40068d950e9a 0x2f245084039804e 0xa6419a8489148a 0x1f43658abd0806) (w 0x158c45e89130092 0x1b9c5c780428097 0x25542198a110dca 0x8bc41786050d72)) (q (w 0x16cc49a80031e72 0x195437e8471171a 0x1b1c36986d10c9e 0xf9c2b281210e8a) (w 0x1f145658b47148a 0x229409c8ccd0fe6 0x205c13c88af114e 0xd740258a4d0ce6))) (q (q (w 0x1f448980491382 0x158c45e807b14a6 0x30a40958d988087 0x1b2c526867304f2) (w 0x19a461b404b8d8e 0x352400182071842 0xcf44ba87490c1e 0x12e2b188bd0096)) (q (w 0x29e43428d6b0031 0x214103812b1422 0xf9c202840312aa 0x662b188bd0096) (w 0xc35d860914a1 0x154401f88d90dea 0x1e5c42c88ed06b6 0x1a445268817115e)))) (q (q (q (w 0xa14457404b957e 0x13632488170222 0x134042cabf1499 0x24d479c8955040e) (w 0x12c52280df0496 0x59c2b188bd0c6a 0x24d479c89548097 0x22f469c8123040e)) (q (w 0x12c50880770ac6 0x12c33980848097 0xe402180191382 0x40068d950e9a) (w 0x16bc2e04019804e 0x25d4610800311b2 0x17436583571a9a 0x17043794039917a))) (q (q (w 0x1b1452240438da2 0x12e50886ad0d72 0xa8432082570571 0x17434283c3085e) (w 0x23b438b8de0809b 0xc02586f50a9e 0x1eb42d782150086 0x293445e805d1422)) (q (w 0x1c640b385630072 0x270468986e08087 0x143c1038c370176 0x5d452886f512aa) (w 0xfc76b854b13ee 0x4ac53c408580ba 0x36644e083e7040e 0x22f43048d0d0e8e))))))) (q (q (q (q (q (q (w 0x21400140b78ac6 0x23642b188bd016e 0x3084001408580ba 0x21402686d312ea) (w 0x22f402e804311b2 0x1c640b385630072 0x30dc34281028087 0x153c4aa86f10da6)) (q (w 0x36346bd88ed1122 0x7e46d280030096 0x2844526805d0a62 0x12e2b188bd042a) (w 0x2fb418383ab0205 0x28442d7804b0e36 0xd5410f8a45195a 0xe452680430cd2))) (q (q (w 0xe60b387190ac6 0x201c37b85571b31 0x1d34508871b1b2a 0x12e63b8ebc8087) (w 0x24d2026c287071d 0x1341e1882f0096 0x293402189c107fe 0x1d343348357043e)) (q (w 0x1c4c4fb40439b2a 0x20bc49a804b010b 0xffc55f83c3009a 0x4ac6cc86f68097) (w 0x2de6ca874d0266 0x10d41d581f916e9 0x107c18e40bb885e 0x5bc02f82bf04c6)))) (q (q (q (w 0x25543f882070f2a 0xf9c3208405150a 0x12c4e0805d0176 0x10c02589c1016e) (w 0x9c00c80391442 0x43a6800d1b2a 0x9c3a680391046 0x40068d950032)) (q (w 0x10e1f282948073 0x87c15986c30361 0x10bc58787410dda 0x12e02e84370466) (w 0x2de2cb83970b15 0xaac54380d70fd9 0x964002804b016e 0x2c3c4aa824305ee))) (q (q (w 0xffc4e0864107ce 0x212025c05d085e 0x27044aa8f35190e 0xadc1ab831c8177) (w 0x1bdc05b808f0082 0x1d3402e8b0f0176 0x2de6ca83ff07ce 0x1b0417f850b0de1)) (q (w 0x1bc410f802a8177 0x8fc4f240d58dda 0x26c01540d78cd2 0x1bda015c2630de6) (w 0x6040bb8f351c12 0xd5c10f831d056e 0x35435d80d70056 0x12c05b87410176))))) (q (q (q (q (w 0xf9c1ff86411382 0x1d4c21b842f0466 0x2c3c4aa807d004e 0x6402e80391226) (w 0x34000874d1b2a 0x165c1cb8e088057 0x208425884790dee 0x25477c871b115a)) (q (w 0x2844526805f011e 0x313460b404b8e9a 0xdc2fe8479088a 0x1477c82ab0226) (w 0xffc0a28bcf05c2 0x12c15b82710542 0xd5c10f8a4d1422 0x2c3c4aa87530cd2))) (q (q (w 0x1d3402e86170086 0x21402540379b2a 0x98c376809b0d96 0x1d3417d82f9006e) (w 0x1205bcd9500ba 0x5f4047817701fe 0x5e418640bb84c6 0xadc08982a10ae6)) (q (w 0x2fc25485130172 0xd5c10f80370096 0xe9411980bb0cd2 0x2dc32082d7086a) (w 0x365402e86170086 0x1fdc66089c0806f 0x2de1218669055e 0x5e40b987af0ae5)))) (q (q (q (w 0x1fd41868d770da2 0x51455f82e114a2 0xafa05cc05d161e 0x10d405c804b0542) (w 0x2af404283ab016e 0x190402e86170086 0x1f4489803705e6 0xac01380190072)) (q (w 0x43a6800d1b2a 0x2db42fa80408097 0x168404d826f1556 0xbcc05b804b0e26) (w 0x9c01583ab006e 0x6402e89130c2e 0x36543a6803900fa 0x119a015c00d0002))) (q (q (w 0x3be44fb809b0b36 0x145c45386270e36 0xeac1198003039a 0x2af42fb86090c1e) (w 0x1904528842f086a 0x24d458789550402 0xa8201bc05d0c2e 0x3b5c15f800301e2)) (q (w 0x87c04d88d9008a 0x90c69e404180ba 0xffc18e89c1056e 0x1d1c2fb8280808b) (w 0x98c77c8355195a 0x10bc21a82f30466 0x2c3c4aa8201008a 0x10c02087ad126a)))))) (q (q (q (q (q (w 0x2912022c05d0c2e 0xae456583551c46 0x34f438d8243114e 0x140a289c10542) (w 0x28443d68045011e 0x17430b80430082 0x25d42f180028083 0x10436583571842)) (q (w 0x288445e85d9006e 0x1f448986170056 0x9c00c805d0072 0x43a6800d1b2a) (w 0xd5c1458a1c8003 0x3610f8e1c8007 0x234a00cce0316f9 0x6fc0ca80210ed2))) (q (q (w 0x1e9c51040218376 0x293429189c0804f 0x4c00780048057 0x23c073400f802a) (w 0xbdc13140138106 0x964212401585e2 0x1bc51140378726 0x10666481b28073)) (q (w 0x116186803704c5 0xffc1e1804d105d 0x1361178b688097 0x36940d0897d001d) (w 0x534158800e80fb 0x62042c59b02fe 0xf7c00786090bd2 0x98a00ccda508f6)))) (q (q (q (w 0x3a047c34b0132 0x17446c803f069a 0x4ac73740b7843e 0x5140a980448173) (w 0x183411a40458136 0x3084379800f0aa2 0x1a1473e86d31cbe 0xf4c00b88d90a62)) (q (w 0xe448340bb87a2 0x2fe3a889b48073 0x1b2c4ba8493001d 0x1b2c1ab8c2101ab) (w 0xffc5e740d780ba 0x35bc5c2891c81bf 0x129a073c9a91276 0x1cc77540f186ba))) (q (q (w 0x3f61ab86ee80e7 0x11b4287870b105d 0x66c087822f0ae6 0x2db207fc5ed021e) (w 0x37ea081c21f0136 0xa3c796411186aa 0x46e1ec84088227 0x4da08fc2871151)) (q (w 0x152406685450c22 0x1442066c22502be 0x31b40d9412388a6 0x32cc3f2881b10fe) (w 0xc525844b06e6 0xd7458f83ab101e 0x26fc52188b3141e 0x1c346d2807d0342))))) (q (q (q (q (w 0x105c38289f90032 0xe2e985cb0e52 0x203c4c086cf1495 0x4a635e8b1f0cda) (w 0x68452188b3141e 0x643868da500fa 0x4a445941378cd2 0x1c346d281a11486)) (q (w 0x105c09b41298cd2 0x1c1457b87050006 0x24cc2eb8af68007 0x2ecc001c7050006) (w 0x42457488b2826f 0x164c4af8ce10476 0xb6c23a88288213 0x206c66981710956))) (q (q (w 0xb6c62341398f1e 0x33f444584750976 0x15ac4cd855905ce 0x2b2c53185b1000e) (w 0x25543118139163a 0x29146568d450cda 0x293452989fd0e0e 0x174c2e58a111d56)) (q (w 0x1e10e87091442 0x1ad429d84750c71 0x1f8465b888b1052 0x27f45228cad0c52) (w 0x5261ae8a1114a6 0x1aec12d802f0c8d 0x329453c402f8692 0xbc522866d0292)))) (q (q (q (w 0x874508810d0756 0xb645108eab149a 0x1cc3b285b4805f 0x200c6ec817100da) (w 0x2c740928a750f2a 0x29ac72587df0fce 0x35240ba82d9005e 0xd74097843b12aa)) (q (w 0x27f410e8007133a 0x28447558a4d14a6 0x1c2451085d30b96 0xa8a003c10d106e) (w 0x2054003402f8b32 0xc09b810d0ea2 0x92c65186808007 0x1d443878a56800f))) (q (q (w 0x283c5e48ed280db 0x1f600c807c80e7 0x295c001841700e6 0x287c2eb89330ea2) (w 0x2be452b407380da 0x16740e441378ea2 0x52e3828a4c8293 0x5220b0ceab0ea2)) (q (w 0x224039414982a6 0x1c1434540898ea2 0x28442cf8ae282c7 0x58c3168705004e) (w 0x6a443d41638ac6 0x1cc0b1808882e7 0x2852001c0030ea2 0x22600180738e12)))))))) (q (q (q (q (w 0x1478581ef1b25 0x36f40408dc9053a 0x334112800f0162 0x3aac0af860b0aa2) (w 0x2f1c26640cd8d2e 0x1a5c2a88795040a 0x281447187e7019a 0xd941bc89b5088a)) (q (w 0x19bc1528007091a 0x28ec1db84d70496 0x3364838eab1466 0x16645028bc909ad) (w 0x4842c840cd819a 0x3d408b805f02da 0x3aac5198a0501ca 0x3a743f38795120e))) (q (q (w 0x39404c865e81cb 0x89405780eb0542 0x26d41a4810d1d56 0x166476b810a8133) (w 0x25ac5ba8a050242 0x1e5404c88e30432 0x35144da8e9d0fce 0x184c0ba8ceb0692)) (q (w 0x2660868907076e 0x14741c982710ca1 0x25ac19285190242 0x1e3c43f813902d6) (w 0x2814213866d0896 0x1c7c51885990c52 0x81421d89b50e0e 0x33408680991292)))) (q (q (w 0x28d451d85dd0b9e 0x241c7558a3313ce 0x26600180890e0a 0x281423887070065) (w 0x88c0a4809707c6 0x16747558a33076e 0x1ff45e882ac8067 0x28c4502824b0cde)) (w 0x8b44718707012e 0x16747558a330292 0x12f 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,121),(1,7932640436982947258421),(2,9798992004),(3,3800484180133954363433),(4,17614015387373118663031096323856187396),(6,1062962225491607592),(7,14631420108),(9,689131016530862120),(10,1067480666646577192),(11,12953264180),(12,139102650818717),(13,227806659116024778670930468869),(14,5030423855269040475974830789959702),(15,65977878904896),(16,25942869597531857995722190438660580717535099592720),(17,16711688345),(19,76170739305850545184874537),(21,623991299749632836744430034969),(23,136903627710504),(25,338956963680933315622581432393446977871913),(26,1117023563901665400),(27,6752287544433007804456),(28,14362083352),(30,869298094457725073),(31,125907840344240),(32,267919926319208948705742412721380656021117110487384130),(33,1135013220714774581),(34,574469165407681146847782707240),(35,130868802688602808906743815),(36,118210453495961),(37,1035934029449502760),(38,7969862720892540354693),(39,41874738740372113024059007991328063513),(40,122607224676495),(41,113260906135695),(42,7416311780993062305927),(44,905329640255578152),(46,12953460776),(50,123622995561076170835623961),(51,413502501191725629286950051862),(52,16711688264),(53,18135842833758628912242693),(54,1117009813630099521),(55,10268442711),(57,16710893652),(60,117658012811350),(61,8322211925),(62,1139528916715176093),(63,15237447501880391680031),(64,7564070381167729320071),(65,84121834545192),(66,968386083560874137),(67,110510113611816),(68,75263564911445449445482549),(69,79723788017704),(71,8560194579840212541480),(73,110510113595432),(74,84122371432488),(75,338956964167711146110036947035005542375465),(76,616559125119885915483003166773),(77,110511187370024),(81,16979255381),(82,71949597335563681151716696958540447769),(83,4612172453921891459101),(84,62871559003799854209179781),(85,106115624075304),(89,4158369390015660284513706621075496),(90,477897147109524877472645136517),(91,1031442525658292264),(92,1261061225668927513),(93,8560194579841890517044),(94,10330361345906179227665),(95,100063947268150),(96,477902587829124472164515381380),(98,1040457422366900417),(99,8412152194057900466201),(100,4462645154196284682130860201312391),(103,7821874403596671819817),(104,2072663),(106,127558852731084),(107,127008022994984),(109,23112760194056318374187030020315855992343041859597),(111,869295345208860817),(113,1035927981531652233),(115,7932919642015284838428),(120,11363757329598632009769),(123,1531274456545288211),(124,15975249690491451785235),(125,15237433991081509568543),(126,1062976519612530728),(127,65289853495513263430148249),(129,7969952819276588195880),(130,2213847999418284032008),(131,86321663205428),(132,74961518351890472397676664),(134,16712015912),(136,1031438677635891240),(137,1040449723704746024),(138,31133566511757490439757865),(139,8560081975006121230376),(140,8043753310768690602117),(141,1139516821348786321),(142,7822122130718134927413),(143,9334921799941246738472),(145,3837377677626752516101),(148,5132063712970205339627079047389257),(151,31132533327436932286980103),(152,3800421137434477273095),(155,1116958684795797569),(159,2039860),(160,1387141674136084521),(161,136902083575872),(162,106115154256019),(165,136904633712742),(167,2150190464163756914855506216394793),(171,999917878961758355),(172,14295171168),(174,972895730502197383),(176,136896043556929),(178,3800484172986658922518),(185,13171430165180024528937),(186,14429814943),(189,9187302797609186426920),(203,12987449133546267705376),(204,8523368657784785150088),(206,136897519747136),(208,9335038907825813635229),(209,120410818732189),(210,842259452048605331),(211,75263602232834391981367446),(219,262474421489161483201370275844),(220,139101174227101),(222,11437229052819035906075),(227,75264044950195159594098772),(229,30527664589261646565023766),(230,1878051627853119541),(232,11437229051169432920091),(233,11437229051169969790983),(235,257522661221262924919569956886),(236,1261060126694170649),(241,15827743316089871400992),(242,1491011),(243,128108607766600),(246,8707732500884695056524),(250,107599010100150317097590829),(251,1261055728781877273),(253,64987179264684999394369656),(254,136353737015396),(258,86871619674145),(264,7969961819877565243545),(271,15638011944),(272,905329638645047431),(284,8486475169635620995239),(285,8080646800016091455645),(286,548888),(294,13134536697924534214661),(297,6247229765881876970832994345467908),(299,95118829191208),(300,95118829854760),(301,125905692565544),(304,12752183335),(305,1044931881580167208),(306,9150454355903602786424),(308,774709854475821097),(311,1026915284114505781),(313,923344037020311688),(315,188186834870795995242748231684),(321,16948995741288587545664319651470950404),(323,100617059360808),(326,100616522227752),(327,127005875298344),(330,12953551023),(335,1035927981061619753),(337,16711876648),(338,3800484189479467655209),(341,14362001472),(344,120411020517526),(346,11437445230550093045801),(347,792724804889280552),(348,1044931881714614312),(350,106115154288785),(351,1044931881714384936),(352,8449590689238487203973),(353,3726656680787983114245),(356,65289927318514504312086568),(359,124825391327875845084078121),(360,32946918338680239438708780),(362,626460531142316860569103245448),(370,136896043286552),(375,12819341489),(378,106115691372716),(382,138554371768461),(384,106113543643176),(389,1878056573977665577),(390,12282331286),(393,1035934029919518903),(396,8597218685024631701641),(399,1035945575865442438),(404,84633957858870501090525209),(409,8194885793539350070424046468931616),(416,12953559197),(417,31133566489222998286213145),(419,13134568225872583925796),(423,567043036956522767729437548684),(426,15638241320),(427,15638257704),(428,11879456808),(433,99135754595081671299113028),(436,1044941227563221032),(437,75263565325831590744875039),(445,905329638980517928),(446,103365100077108),(448,869298644212678696),(452,130307497640129),(454,1044947826982265005),(464,886464203882927368394676707396),(465,905332389907144744),(468,7859218307790176198696),(470,983009019209995691255138557970),(481,126456790745271),(482,103067014016121354456834121),(483,6896281739058409687844818612436996),(484,37782510923167361879416857),(485,1139523418150256797),(487,106115557072948),(491,106115154444448),(494,614085362801569509209841533000),(496,1387144423049437213),(497,972895730300870809),(498,1135011021691519029),(506,106113409425448),(507,32704756599066092315322349122932154342444039192642),(509,102762605791365006472323078),(516,869299194304897169),(517,8191196629828961018006),(518,824206564859781143),(519,28317776302992226065708179424734441930310205775876),(524,15385039467769401614341),(526,68916151127278820704722974),(528,3991983132392807325053001755908692344842821636),(531,126035128844769811512238133),(533,574473699359210129510244614277),(536,963870386418819095),(542,11400650846885726822460),(543,4739354843704339676768975846026646770401443880),(544,122416283436329225825599492),(545,6937198167393267421107041014636569),(548,107599010100150317097787465),(554,11953868503918762827785),(556,6653432566578965862610439078215684),(561,127006546518056),(562,257522661627091298389806456873),(563,1031443075682607240),(564,3468379739159299039239),(566,544758907139040309621623595156),(576,1117012568382709880),(579,1744948),(581,100616857968793),(590,8117436684477735870612),(592,1387137825308483613),(594,139104864895076),(610,53332153114689),(613,7969916788280344584325),(618,7181353014),(619,16710926432),(620,126457260597391),(621,15053020595190753755202),(631,123622995624126564679286809),(633,6896712543703496560643748416192537),(635,32946918298147842523758608),(637,15237402456538739040278),(640,15975065032461302022161),(642,19647332212729983858376733),(651,13023838211936069525533),(653,20771276772418671401920975528800731144),(657,3800421132487614603289),(662,3468379729264097099801),(663,14698340511),(664,12953321524),(667,126037490032514844821200937),(673,138546787024920),(678,117656133484609),(686,1540282755445891091),(690,11437445226701668032534),(702,1540298698364862486),(714,977398225181523992),(723,869298094659068061),(731,12986944727088527310875),(742,1135017063770292289),(748,1135023664799686749),(757,7674714813513627435144),(778,1117015316825890936),(779,106114684526745),(780,99135754568056224639950865),(781,12953551031),(783,125907840344228),(784,309514329408655926586499080214),(795,139101174481056),(799,139101979811997),(800,12953575596),(805,124825465155388385798840342),(832,13134545706772720951337),(834,106115557081140),(838,33249260523575288963399721),(839,31435797993682744155455493),(847,886458763716739102561779728391),(849,3948067158065498464297),(850,9150409306713055330424),(851,2072628),(852,8296352310013454361379438493581316),(853,14698397855),(857,1639370194458083372),(858,1639378441399271468),(870,940906369503238031822543355964),(874,32039670540121858879045636),(875,7933054820929518600222),(882,15637946545),(897,127007351972033),(901,15839396015),(906,1876020),(910,8322482228),(914,257519336601526065335468851208),(918,68916594038346598693904425),(926,139103657533623),(940,1751936540138848260),(941,8412584547317232926736),(943,1787965337157812228),(944,886396201694690895436865437737),(945,1135023660840157249),(946,1823994134176776196),(947,1842008532686258180),(951,3547445),(953,869291495843684413),(954,1751958533056086060),(956,7121298993149788815517),(957,127008492757151),(959,1783485376896278532),(960,16711753881),(961,3481873),(963,1769972931565568044),(964,12953313437),(965,1261048029784514577),(968,196264973246472),(970,3514649),(971,3547417),(974,3416349),(976,3514653),(977,3547421),(978,1135032457134612545),(980,9298230997419579277477),(981,1261055726500159513),(983,1004424227301474462),(985,999917328065110169),(987,1121512867729973332),(992,3481897),(994,3547433),(995,14352044320389790793794),(997,1783483730447679532),(998,1540281106178498585),(999,1819512527466643500),(1008,30528070408622418444886021),(1009,3449141),(1012,7969898751339229552775),(1017,3547447),(1020,136903559970902),(1023,16710942816),(1030,119688268305299409180672066),(1031,139100905914525),(1036,15200585535083281694728),(1038,3449161),(1039,3481929),(1045,9150454358652784410640),(1047,106115557081245),(1048,959367336615452819),(1053,3579060210200169848857),(1054,29319919505400513788321814),(1056,107605761626497342771732521),(1061,3579091736499086155801),(1065,4612122919274128515094),(1068,1261061224729354257),(1074,3514721),(1082,2535568626940816239306472935686204),(1088,4612068869479248314397),(1090,4612077878327770497053),(1094,93997782959226897801060393),(1103,1139547059529613432),(1104,11363649245956488470569),(1105,6247244621162532862840330510188548),(1108,139101174472878),(1112,51177428028172845766521490408034508806),(1113,1117012568181407864),(1116,1117015317564457080),(1117,3416445),(1118,138552828133500),(1120,7933005263191407755399),(1126,711654512695975969),(1127,186923486994517),(1128,2029367048981818032136),(1132,127557242003632),(1134,16711753921),(1135,1540284404982276118),(1140,136903425556564),(1143,31433842382078812268707848),(1147,9150553418602596302968),(1150,106115489849489),(1171,37782510923150869070585881),(1176,3800484190580992712726),(1179,118211795869897),(1183,106115154362518),(1185,1116958684795822145),(1187,4706083593995028985776417889378436),(1191,170158797699017585292819413457461854806020),(1192,8560316177031829520541),(1195,29319845709407675457200153),(1197,3210116310531607797785),(1199,9150553451591300604024),(1200,106115154288793),(1201,37056632180424777868648959363538632844),(1202,1035949974583173320),(1204,99135717629532080812924953),(1205,1261048032200433681),(1207,186922815889437),(1210,15973703895),(1212,1116998822741868646),(1215,37782658488106155097006109),(1218,3800484193329771782180),(1220,846825948168123464490605592598),(1221,11437373171306787676191),(1223,869299193499607185),(1229,13134568225872584286281),(1230,9298113876332685008950),(1231,31133049917338539434254358),(1232,569517707998534876020811677844),(1233,93393320049403090404974596),(1250,999904682876256414),(1272,139101174423712),(1277,1116972980930379896),(1279,118761685827607),(1286,11363649248705133223965),(1301,106115489857695),(1307,2213847999418753818632),(1315,2150098843603716459575852614696964),(1316,122057469034655),(1320,14899749036),(1325,12618036870511105556559),(1326,30528070408622419048923161),(1327,1540282755446382614),(1328,12953534641),(1329,3416421),(1330,28412966809682178847457288),(1331,3579060201952221798408),(1332,12618009843414641926169),(1333,169328817659957),(1335,3383639),(1338,3383607),(1340,2287643992258695602198),(1341,1071984268622946449),(1343,31133049971391629963239446),(1344,423386195876323347),(1345,1540282755446104086),(1348,3209972179399069605907),(1349,118761685508249),(1351,28320028682343657189770627135904773739536898375684),(1359,136902083379264),(1361,7010555477762455625873),(1363,7121159369465303056526),(1370,14429986975),(1372,11474329710398745780265),(1374,1892542),(1375,15503728823),(1377,31435023117833409923325960),(1380,12282224790),(1381,3416405),(1383,864738961506115607),(1385,900803498021822473),(1386,2793757),(1390,107605761608481293115760645),(1398,106115489980583),(1406,262470492037476332793191841836),(1407,16040542380),(1410,9150233644883486449689),(1415,106114684543129),(1417,15503728817),(1419,1139516820409344160),(1422,3416373),(1423,139101979771037),(1429,16710983780),(1431,124825391327875843876003871),(1432,106115154313373),(1435,3514709),(1436,9297843613625530097688),(1442,7047444454062500708488),(1443,3383655),(1445,255046176163273525740431646761),(1449,1400675013140848681),(1454,85838345315539250143535116),(1459,9150553435095270719608),(1466,2213857015963857395734),(1467,119996218070693340481052697),(1469,1387141674270367780),(1470,14899667116),(1471,12581147876616525348872),(1472,1139531116677685405),(1474,122058743996573),(1475,16980123837),(1477,89464348029142593159110694),(1478,1531277205324840989),(1482,8412616123095850721344),(1484,28412966863738020437475350),(1490,9298203975272059240620),(1491,12544240884268099321929),(1493,186923151433779),(1497,1135043453593067585),(1498,1117019714133884982),(1500,2941239),(1503,28412966764657727915679769),(1508,454910296507981865),(1509,1135012665455452224),(1521,3394583760613008416790),(1525,27808430166941764950343688),(1537,89464237222577360865640456),(1538,89464237222577361335427080),(1540,89464237222577360865640473),(1541,107598235323386772274356229),(1544,255046176679795866753950859272),(1545,136904768675993),(1546,11437274089915827929119),(1549,3210012724991399206937),(1550,15385071003414905135109),(1552,130857454641328),(1561,2150128559605231334346751075393563),(1562,27808430103891370167156744),(1564,423388948346871830),(1571,257515709381291294091886379016),(1572,65289410570969868984828037),(1577,3800443658184346378262),(1578,9150485859658302169097),(1583,31133566520768538924982345),(1585,130857387212871),(1590,3481957),(1592,3984960646211910934569),(1593,106691540967680800759291942),(1596,1265563178176503830),(1597,250093206342352544623625445398),(1598,855787295844065437),(1601,15237433991081509568534),(1611,12654934852911363571720),(1613,12618036865012607426579),(1614,3394583752916427022358),(1615,12953510038),(1616,3394583752916427022344),(1619,7140022242270630699450970076160032),(1620,12282224793),(1622,9298185943824139460677),(1624,229254349103172),(1626,2150190453584585897409895756611588),(1627,14647012062339038109700),(1633,106115154305174),(1634,118210453495967),(1635,9150553440590747844638),(1640,106115690315806),(1641,1261025489930362899),(1643,1117010918779633784),(1652,869298093987987615),(1656,5030552625516973389041000359534712),(1657,586853704731496090487578239174),(1659,13893116063),(1662,37480722203628425615786028),(1663,127555160875089),(1664,32038895664264827462058000),(1666,999917329072070806),(1667,1261030437799796741),(1669,3210003715043231006745),(1670,14899749047),(1677,104465886789671),(1680,999904682673963038),(1685,139102986444973),(1691,106115490046128),(1698,14429905055),(1702,127558852673712),(1703,13134568226422474448964),(1708,12618036865012607639574),(1710,15503966398),(1717,15503909065),(1725,99135754568056224505602065),(1730,1040449725718405270),(1733,31433842382078812738494472),(1743,11437229051169768464409),(1744,127007083511974),(1746,1761487),(1749,136902083248192),(1753,9335169515514481582200),(1756,106115489857681),(1757,70125667467949770584162437),(1761,15201058422391413899296),(1765,1433759),(1771,119860794826885),(1772,11437445232199360462895),(1774,3456759802610970293228846808983953707041439748),(1782,104465885880343),(1796,8486475169636828758150),(1803,4219219100147671792618166002262152),(1804,3468402264857574301727),(1808,4219177001118470015299023543566472),(1809,1531279404817883209),(1811,968374535534575763),(1813,119311441600695),(1815,1121523864927010968),(1817,1139528367697477686),(1818,138552692867137),(1824,1540353673946374166),(1828,7969961814378463568008),(1829,2213848007115335213078),(1831,1581231),(1834,136903425753172),(1839,14899724463),(1844,118211795476633),(1850,1139540462862344349),(1853,136347764326487),(1855,1261024940040331286),(1858,13893091487),(1861,3210102802479961022486),(1864,15975272215088604815391),(1865,127008090284239),(1867,14899863742),(1870,1387177409069375541),(1875,1387177408398270493),(1877,2040039),(1879,1387177408264028189),(1887,31133418915280303409061913),(1893,16711868617),(1896,1387177408263913501),(1907,29319587400947447055491097),(1913,9150292209824074612856),(1918,178283314408939000453610389508),(1926,1387164214124494889),(1928,11363649245956354228265),(1930,8744747577974843482260),(1931,3468379745756368855065),(1932,106115489833105),(1937,990909029500002437),(1942,118209782268057),(1945,130857387474983),(1948,118210453299357),(1954,2150190453584401461496005454520324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755665 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9e460a888d09ad 0xcc4a48097136a 0xa8a019ceab1466 0x28ec04c80330b3a) (w 0xce04480030e0a 0x24a42f087051475 0xce019800300e6 0x28e2039c32b0a09)) (q (w 0x2722001c0030066 0x109c3c740339796 0x175450c408982e2 0x2ce44814097949a) (w 0x3361de81408133 0x39634080770f21 0xf0a075c7090065 0x3d62ec8eab0682))) (q (q (w 0x13a085c36b0dad 0x9e479c810b0baa 0x127c07a899d06ba 0x3aac04b85d900d2) (w 0x4ac4aa404f8e12 0x7e40858a790baa 0x10bc21b899d07ce 0x1c1c3c489510786)) (q (w 0x3aac2ec810d00ba 0x13e075804f0e12 0x1c1402787090131 0x224518404f8006) (w 0x2b4c38381f9140a 0x28cc15e8b3111ba 0x135a04bc9071d56 0x28cc04b89b5054a)))) (q (q (q (w 0x25441e140979d56 0x1c1c755810d00ba 0x210c0e880f88133 0x252465b875f00ca) (w 0x203426d86d5078e 0x21fc34f83a1156a 0x109c3f6878f1036 0x2644da835d0246)) (q (w 0x2814314866d0896 0x25c383802f1462 0x17842e785dd1252 0x1c1451d8159142a) (w 0x28d44f389071466 0xc755804f139a 0x18fc45c8a50805f 0x175c499804f9a56))) (q (q (w 0x1724032c70f143e 0xbc00189d71472 0x153c05880c8812f 0x1cdc51b4099844e) (w 0x4ac39b8b748193 0x393c41783c3137e 0x244479c8953040e 0x25c52b85db1266)) (q (w 0xc4eb80d71472 0xfc457e40eb805e 0x4ac5ba8a790762 0x3d41de8b7481eb) (w 0x9cc62a40f58256 0x1c4c50f40f980be 0x92c064410b8baa 0x283c03b810b1486))))) (q (q (q (q (w 0x17242ea8a1f0212 0x275c79c8953040e 0x3ac2ed89330006 0x28e404b8a571222) (w 0x2c4c610402f805e 0x295a04bc6cb01aa 0xc4eb85c900ca 0x51c00940659472)) (q (w 0x326017818d030e 0x31c4340873902e5 0x3c8c47b8d8481d7 0x42c1a0846c8217) (w 0x290c06480eb1496 0x15cc4df8713088a 0x1654087822f0422 0x17542ed8a1f1266))) (q (q (w 0x17242ba8a3900ca 0xc4eb802f02ce 0x1c24382803280cb 0xc01780650046) (w 0x29d42078be28007 0xb0c1f883ef0776 0x287c53c8e4b0f1a 0x1c3c0958e7f1486)) (q (w 0xc55a89530e1a 0x24cc10989f9149e 0x3462a402f86ba 0x22cc0f986c10456) (w 0x33dc0ba86ab031e 0x5c40dd8613080a 0x4ac3ca87a112a6 0x3abc72587e70242)))) (q (q (q (w 0xc0178a57077e 0xd74499821300ba 0xe5408f842e801b 0x153c05680e8805f) (w 0x3434019c8b900a2 0x8d41c88b670116 0x33141eb83ff0086 0x344df873d00ba)) (q (w 0x35c4888a391496 0x335a028c1b9001b 0x4ac1038a7907ce 0x3431f805112a6) (w 0xe4a028c9111472 0x9645b38005051a 0x7140e082ff1c4e 0xbd469586bf0386))) (q (q (w 0x1444df89f1085e 0x146006805d07b2 0x1962f685e7001d 0x189a045cf390019) (w 0x31542a080e103c2 0x2b64758207141e 0x24dc11d85ed001d 0x1102064c5930212)) (q (w 0x17c50f8ca1004a 0x2b410f81170192 0x90c138827f0672 0x1dd41ba8d9f0faa) (w 0x1e0c43484090f9e 0xfc458e8acb14ea 0x1e343c9879707ce 0xeac1d883bd0f1e)))))) (q (q (q (q (q (w 0xc5ba816b14f2 0x17420b89f9149e 0x292c095820706ba 0x2444045895301ae) (w 0x14452b800d1472 0x26fc06b804a80a3 0x275a006c00d00a2 0x36c0df404b80da)) (q (w 0x4ac028c7e70f42 0x1d4400e83e114ae 0x874001804b143e 0x244449989d7076a) (w 0x3b426c858c803b 0x22cc35e854f01fa 0x35146d282b1046e 0x23ac090805f06b2))) (q (q (w 0x1e3c3c5816b02e2 0x16bc3a881cd14ae 0x744df804b143e 0x8740018933076a) (w 0x28e4488800d13ae 0x210c711401d941e 0x1c3458f8a43014a 0x1c3c0d088b3143e)) (q (w 0xdfc3a88a571b4a 0x275c10e89f90006 0x295a025ca0f1472 0x12c4df87510032) (w 0x275c51c8911003a 0x2e4028401d801a 0x8740b583b507c2 0x1f8c451404b93ae)))) (q (q (q (w 0x6ec16c83310f3e 0x7640ee8b7d0846 0x5c401d83b50bee 0x13cc56a81be80a3) (w 0x144313853d01ba 0x35144a98cd31dfa 0xec00d804b137e 0x200c3c7816b02e2)) (q (w 0x1c3c50f8517039a 0xc1da875114ae 0x275c10e89f9149e 0x1f452b401b893e) (w 0x6c499803b8ea2 0x275c51c8911003a 0x2eac786400d801a 0x23aa00dcb1d1596))) (q (q (w 0x2e442c89bf007a 0x287c5e484a4803b 0x11dc3ac403d8e1e 0x3d1444482d10ca6) (w 0x292c35981950cea 0x331455f850312a6 0x92c12489bf0e76 0x6fc37d86ff06c2)) (q (w 0x3abc7688a6b0376 0x128401e8a57077e 0x1e7458e88bb168e 0x1dc0b8878f0f1a) (w 0x27e45278003141e 0x8ac16a40518426 0x231c3aa407d91fa 0x154403e895316ee))))) (q (q (q (q (w 0x21640b888eb00be 0x1c34521801b0f1e 0xc394870f143e 0x275c028821313f2) (w 0x244451c800d1266 0x1a04278845480fb 0x1d9c52588b91022 0x48407981991a0a)) (q (w 0x23ac0b581bb0aa2 0x18c63687950f42 0x1f943f3805f00e2 0x92c7688a3700d6) (w 0x158c38985931486 0xefc24f89f90006 0x29645c83888117 0x2b6348803f0dea))) (q (q (w 0x1abc0df80f704ed 0x10f43d08b370d62 0x290c1258ed10fce 0x18c2a8835b015a) (w 0x5ac42c817111d6 0x287c0e6878f1a0e 0x1f452b83bf0116 0x27e400189d700a2)) (q (w 0x24cc51c8213001a 0x76c19940519222 0x1f9c3d081bb0326 0x1d943868a43141a) (w 0x26fc6a2895319a6 0x5ac0b8804b00c6 0x734401878f1a0e 0x1d4452b870f143e)))) (q (q (q (w 0xc0288417076a 0x84c00689f9149e 0x12e48889331472 0x19ec51b87351081) (w 0x298c3898a430496 0x1dc0b8878f163a 0x254c103800d141e 0x28e4488804b1e72)) (q (w 0x18e3078e9680a3 0x275c387805114ad 0x10242fb8ca680a3 0xeac4df83ff0e8e) (w 0x11340e68869129e 0xca4650878f0f2e 0x295c79c8953040e 0x287c5e48a430e1a))) (q (q (w 0x293c00189d700a2 0x283c03b8a390096 0x295a028c911001a 0x283c0288751007a) (w 0x46a028c00d1472 0x15441ad82311c2e 0x2e4475805f137e 0x6c3c7885902e2)) (q (w 0x1c344a98a43040e 0x287c4eb80030372 0x3402580510192 0x191a03ec9111472) (w 0xdd4121861f014a 0x15a42b78701088a 0x1a440018b1d1596 0x15441ad80ac8117))))))) (q (q (q (q (q (q (w 0x22c3c7885911d6 0x9cc45c8e5e8117 0x23ac02f882f07fe 0x21640b8801d137e) (w 0x6c310878f0256 0x81c0458a430496 0x1f452b8f3912a6 0xc4eb80c9143e)) (q (w 0x12c0068a391222 0x105c01d400d80a2 0x28e40258051001a 0x6e3c48932801b) (w 0x2a2a00ec60f07b9 0xc4060404b8b36 0x10dc0c182b71152 0x8cc04a8b170c6e))) (q (q (w 0xb45a2403180ba 0x10dc47b82b71152 0x2540188b170c6e 0x1b52016c05d0466) (w 0x1bf434f865308ea 0x15bc5c6844d088e 0x1fb443f87e7166e 0xc61ae81cd14d6)) (q (w 0x15045bd81e30fcd 0xcc15b88eb0486 0x51c47b85f70026 0x10c70482a112ca) (w 0x283c001805d0592 0x59c2ca89d7137e 0x1c3c52b83bf0aea 0x3473489530402)))) (q (q (q (w 0x1592019c9331472 0x2d2c5a9847113fe 0xefc01987131486 0x15d42ca870f14ae) (w 0x283c499800d02ce 0x1eca019c9bf1496 0x144c25588b908e2 0x90c41f81ed103e)) (q (w 0x112c3368d2b0d7e 0x19042a089851c46 0x10bc21b88eb1486 0x1745c3802d0e1a) (w 0x98c04182a0805b 0x65c08840518572 0x1f9c2fb88b910ca 0x90c12d837714a2))) (q (q (w 0x34001835500a2 0x14602e89bf06ba 0x4ec23e8061008d 0x843b380c304fa) (w 0x6540c884db1866 0x207c35781bb0742 0x20fc43a87a3168e 0x94412788431072)) (q (w 0x18a4711844b0cda 0xefc0288a43130a 0x8040168a570086 0xc02e8b0f12a6) (w 0x292c00689f9149e 0xb649989d7137e 0xefc023c70d14ad 0x9e433a8a430062))))) (q (q (q (q (w 0xcc50f802d054a 0x24cc52780031496 0xb64df8a39141e 0x283a018c0d713ad) (w 0x27c5234033807a 0xf603a8c030142 0x10dc37882fb0c81 0x23ac119854f086a)) (q (w 0x6ec0c88193007a 0x1f044fc8a4f16ba 0x22843f387a10fca 0x254c0078201077e) (w 0x2c4c7348e9312ea 0x16543898a430d96 0x340b380030aea 0xf652b8a391266))) (q (q (w 0x25fc521867f012d 0xcc52b803d143e 0x24cc4df802d0062 0x32016c9d7141e) (w 0xb64eb802d0092 0x1f9c59b8e230949 0x287c0018a0f07c2 0x2ecc499802d00da)) (q (w 0xc32018ca39005a 0xf60a98e490166 0x14651c806d0059 0x140c67e853b06c5) (w 0x6ec0df8d4f032a 0x20fc3d1881f18da 0x388c225866d1086 0x35144a9870d1486)))) (q (q (q (w 0x28e450789f90e52 0x2ecc0a9830d05b2 0x287c10b8a4b076a 0xc44df8a3900a2) (w 0xc0068933005a 0xf9c0398c208063 0xc43658abd006a 0xb44998a39042e)) (q (w 0x14408989be80a3 0xcc018800d06ae 0xb60168a391766 0xc65c38aed0471) (w 0xa84005895f128d 0x2dc02280310086 0x87c02e809b057e 0x275c006802d0b36))) (q (q (w 0xfbc43f87608063 0xefc35882b50616 0x254c52b8c7116a6 0x1c4c734870f1486) (w 0x9a2019c933001a 0xe3430f84670052 0x48403182b11166 0x29d415a856507ce)) (q (w 0x1c3452b8ea70fbe 0x287c1528a430d22 0xc402489bf0066 0xb42cd893313ae) (w 0xcea014ca4b001a 0x1f2c3eb875f013e 0x9fc21182df0f0e 0x6f41f681930322)))))) (q (q (q (q (q (w 0xc61ae8dd9076a 0x55c2a58dbb13f5 0x166c309815d010a 0x6fa019c09b043e) (w 0x1e8440181bb0062 0x1f7c3f38b1d14ea 0x293c4fc800307c2 0xc64998217076a)) (q (w 0xac4029803d1165 0x26fc0a98f2d003a 0x26c01989530062 0x34016859b093e) (w 0x28e401484171496 0x305454589528063 0x9e41f087df14ea 0x34016859b1266))) (q (q (w 0x1dd41968b8a8067 0x64c0c88889196a 0x6ec0df82eb0d6a 0x1f0463687a1068e) (w 0x1c3f287e708a6 0x290c125866f141a 0x293c4fc87290e1a 0x287c5d984f1076a)) (q (w 0xac44a988b300da 0x26fc0a9804b003a 0xa410b80310066 0x127c49980031496) (w 0x28e4006802d0b36 0x4a003c02d1ad6 0xa60c581870202 0x51c47b80130099)))) (q (q (q (w 0x34003822f0052 0x1c1fa800c8053 0x36cc027402d93ae 0x11d41fd40319b4a) (w 0x2b2c40f84b108fa 0x1d433a87ed0fde 0x92400440338a82 0x1f143b782a901e2)) (q (w 0x77c09a862710d2 0xcc15a856503a6 0x19d403a85410416 0x185a004c35d04f2) (w 0x287c00488eb06b6 0xc2ba85970013 0x3ce44a98167149e 0x341178b31137e))) (q (q (w 0xce003803114ae 0x23dc01ec0b514a1 0x3fc4d088b9028e 0x2479c822f021e) (w 0x26fc0188a570066 0xb479c89531662 0xc2ba89d7045e 0x1c0068167149e)) (q (w 0x22ca004ca0f1496 0x36945c08dcb0796 0x534309840b1766 0x207402040318446) (w 0x218c5658a63168e 0x17dc313886110be 0xf3438589c50a72 0x2c7c35e844b101e))))) (q (q (q (q (w 0x1c344598a4309e2 0x369400c81a10252 0x663a889f914ae 0xc600380310019) (w 0x83400c81370011 0x1c001803112a6 0x2420b8a0f1496 0xa44eb40099472)) (q (w 0x340fd80068033 0x30841c68afe8053 0x27ec0d2831914c2 0x22cc01488c1030a) (w 0x127c00e82b11892 0x275c006822f0b36 0xf200ec009000e 0x223452182c10c12))) (q (q (w 0x23dc2b28ef30122 0x74090814702a2 0x26fc0648f39143e 0x275c00c822f0422) (w 0x242cd8a4b000e 0xec0034019801a 0x6400484171472 0x2c7c1778c208013)) (q (w 0x2ecc3658abd006a 0x28e40168357000e 0x665078bc90012 0x1c0048b130c2d) (w 0x28e2003c9d7001a 0x11a006c00700da 0x287c00c8a430ea2 0x35ac0038a39001a)))) (q (q (q (w 0x2dfc2b740078012 0x112c2ac82528013 0x1e3c64e8be3163a 0x2852006c0b90256) (w 0x1edc4d840199c46 0x252c3c4892a803b 0xb6755814a8053 0x10fa018ccff0c4d)) (q (w 0x261441f8243103e 0x2884336844b1c46 0x1743838705148a 0x6740168143021a) (w 0x112c4ab402d8e12 0xb9451e8a19129a 0x9400640339d56 0x4ac0978621193a))) (q (q (w 0x242450b894b040e 0x361bf81e506ba 0x98a012c36b1289 0x261201ac2b901c6) (w 0x9401dc0350486 0x3aac1bf8033001a 0x1a402e802d0e12 0x43455a8e4f0e0e)) (q (w 0x26dc01d89b0801b 0x393c0068e2b1372 0x17415180690e0e 0x3608687091d56) (w 0x98c29c805f0011 0x235c35683590dea 0x207c6368d7b1336 0x388c4c2883f0486)))))))) (q (q (q (q (q (q (q (w 0x1c1c4e78b950cda 0x271c47d89d11392 0x4343848eab001a 0x19b41e280348013) (w 0x393c71580190c52 0x1c1c5188a33142a 0x3aac02e82a300d2 0x244e6810d0e12)) (q (w 0x2862004c0070006 0x3aac006ca3d1792 0xce3848006805b 0x1e4c7a287c11811) (w 0x5c452e844f05ba 0x92c0728a371b16 0x33c518403b80ee 0x1065e489b6807b))) (q (q (w 0xea022c7090e59 0x10740124047840e 0x9e4468812b156a 0x96034807706ba) (w 0x39c4d8897f136d 0x26c2024c1cf1a8a 0x11c4a2404b8082 0x11e33a89df142e)) (q (w 0x252c3c7820702e1 0x1dc0238bc9039a 0x12402583c30756 0xb4013802509aa) (w 0x1a475585750e0e 0x45448440258e0a 0x9448589030e0e 0x2475580030066)))) (q (q (q (w 0xf2012c00700d2 0x1a401287070e12 0x112012c009000e 0x1c00480250e0e) (w 0x9605f89c08013 0x2a3a016c7511499 0x210c09287f30ede 0x32b471187e1193a)) (q (w 0x4bc3a88a4514a6 0x943b1821d06ba 0x5ea019c5cd03ca 0x3274121805f0242) (w 0x291465689851942 0xb401987630ea2 0x3aac38387050b9a 0x1a019c709043a))) (q (q (w 0x1d4401340458e0a 0xcc38380450b9a 0xc00380090e12 0x81402f8088804f) (w 0x90c1ac8d4504c6 0x3a741bc88e3136a 0x1e3c421876f12d6 0x281451981cd0032)) (q (w 0x28ec1db8a151462 0x1c1c384810d0e0a 0xf450240199d56 0x1c2401387070032) (w 0x6600380090006 0x241c38287511225 0x3b2c00380090032 0x2d4c60a4009800e))))) (q (q (q (q (w 0x1d4413c8955148a 0x272408a89ce8033 0x8c75589c713a2 0x1c1c3848161004f) (w 0x1192019c59d0546 0xf8c3a3847107ce 0x18a433780190c26 0x1c2401387050f4a)) (q (w 0xcc2ce82a30e0e 0x1c1c02089ae8033 0x6400e859d0546 0x54c0d340198e12) (w 0x2ae415a401d8b3a 0x27344da83ed076e 0x252451d8a3309ae 0x3aac0118e690e1e))) (q (q (w 0x9e00e859d0546 0x31b4347824d1401 0xd7445087e51346 0x135c4da866f0c52) (w 0x1ffc3828a3b076e 0x7400c8027139a 0x66011859d0546 0x2400c86971825)) (q (w 0x5a2001c003000e 0x1e4758c55041e 0xc004ce7b1459 0x13ec3b98a6a8033) (w 0x5b43c7878d163a 0x342c1098a38803b 0x24440018a2d077e 0x22cc07c801c804f)))) (q (q (q (w 0x9c49982270346 0x11e4488852300ba 0x33dc5078003145a 0x17ec168873a803b) (w 0x237c4c4857d0142 0x22ec537866d037e 0x1e3c3c68c470f3a 0x23ac62a80070a82)) (q (w 0x283c516847913f2 0x263a003c2130bb6 0x1014001800706b6 0x33dc29788b309e2) (w 0x2c12003c3bf1222 0x17dc4fd8a650132 0x1945c280f90232 0x16b400389331062))) (q (q (w 0x26fc29788b31472 0x1c3c52b8cf7003a 0x275c5168a4b08f2 0x1e4888003141e) (w 0x24444df89270035 0xc51680d114ae 0x1c4eb8abf003b 0xf2451c40079472)) (q (w 0x28b403d8911137e 0x314c4bc40278006 0xc516807b0baa 0x1c50f80271472) (w 0xba003ca0f13ae 0x89c3bc402780ba 0x4cc20689be805f 0xc5168911000e)))))) (q (q (q (q (q (w 0x150410d8ac2800f 0x1dbc45886528067 0x73442186ff10fe 0xefc2f0896f1102) (w 0x28e201ec07b0aaa 0xda200ec9d7003a 0x1a94020c2870126 0x275c1fe80271152)) (q (w 0x5544b14027843e 0x14541868a490986 0x22cc37a838d08b6 0x33dc355831f0902) (w 0x2ac217802707ca 0x17410f83fd0006 0x7400389d700b2 0xbc0208004804f))) (q (q (w 0x87c1fe80271062 0x1c4eb805900ba 0xfc6794027803a 0xc7c24088b30dea) (w 0xc1fe8cf70d56 0x17402c80270b56 0x740038003043e 0x1dfc5ae402793ae)) (q (w 0x1e840388347075a 0x28dc0358c6d0f2a 0x3b441df87e50fce 0xbe12582131512) (w 0xc51689f90032 0x6c0138a4b1222 0x6e4eb87131486 0x140c0dd85b709b5)))) (q (q (q (w 0xefc27781bf09ee 0x175410980a7005e 0x216456588610f46 0x210c3b780cd0f2e) (w 0x20e45378a5b00f6 0x23f2020c555119e 0x67c0f880cb105e 0x24cc0548cf10d4a)) (q (w 0x15441ad822b0082 0x210c3cb885911d6 0x9c00d8a1f119e 0x127c52789f91496) (w 0x275c00e83fd000e 0x2afc0018a2d1222 0x1e51c801d13ae 0x2444103812d02d5))) (q (q (w 0xc516800712a6 0x292c221884d0f2e 0x1c4a985fd1222 0xa0a00dc003145a) (w 0x4b453c852d1502 0x290c3f085fd040e 0x26fc1ae8469018a 0x17f4488820713f2)) (q (w 0x1924507800712a6 0x6c4eb8003145a 0x7600d89d708c6 0x1b2c33380671485) (w 0x1dc5338471018a 0x275c507801b003a 0x254c4888207025a 0x6e0018a2d000e))))) (q (q (q (q (w 0x3d46ee86af1839 0x157413e81f508fe 0x192c4c58a690f9a 0x298c53a8a6f01f6) (w 0x81c096878f0f1a 0x5ac314835d0bfa 0x287c3898a430032 0x4b452789f91076)) (q (w 0x1c4a98911040e 0x760018a2d1496 0xefc2ed80310e75 0xc64a88d36804f) (w 0x15ec37c80271266 0x1e5c45d8a6f10d2 0x81c096878f0f1a 0x87c4a985fd1222))) (q (q (w 0x244eb8a2d00ba 0x1c00d801d137e 0x118413740278006 0x98c11a82f30746) (w 0x5a469b805f07ae 0x254c4888207025a 0x275c02e821f145a 0x6c3898003000e)) (q (w 0x244453484710062 0x28b402e821f12a6 0x1c00e89bf13ae 0x6c38980270006) (w 0xda40298e20808b 0x23641eb809d0a72 0x5a40df862700be 0x4b449983bf0bb6)))) (q (q (q (w 0x254c2fe8911040e 0x275c02e821f145a 0xc003801b0012 0x29bc3d1885f0062) (w 0x1c4c0138045109a 0x26fc4eb805d043e 0x287a00ec01b003a 0x4b4004801d10a6)) (q (w 0x1c4a985fd1222 0x29e200ec003145a 0x4b44df8abd07ce 0x1c4a98911040e) (w 0xc516801d004f 0x764eb801d157e 0x4b463d8c790f55 0x140447540318bfa))) (q (q (w 0xbd41a3811b10f6 0x17bc73a8d2b0d5a 0x29bc5418f0c808b 0x11e3c7878d163a) (w 0x10243788327105d 0x2bc17e82f506b6 0xd6c11880ef01da 0x2f402f88eb0aa2)) (q (w 0x24cc022804702de 0x59412589bf0062 0x3c5c50f87131486 0x81c09689d71496) (w 0x1c4a985fd1222 0x7400d8003145a 0xc5168027000f 0x28e44eb8007157e))))))) (q (q (q (q (q (q (w 0x28e43a88008800f 0xdca003c003000e 0x1e3458e8a6f1ab2 0x75a004c16d0f1e) (w 0x1a00dc35d04f2 0x1ea4131401d8602 0x1741ab86cb018a 0x10d417c8640804f)) (q (w 0x23ac1198db90bd6 0x217c31385390a82 0x9c525898914de 0x1b32013ca0f00ba) (w 0x292c37c83570d96 0x22ec53789890af6 0x1504313886110be 0x804013809511d6))) (q (q (w 0x17439480070bb6 0x744a985fd141e 0x24ca013c003145a 0x9e003802707ea) (w 0x1b2c5d280150dd9 0x15c42e3403180ba 0x16c0d681890752 0x1d04150801100ae)) (q (w 0xbcc376842f07fe 0x10ac13782cd002a 0x1c4c08188b30062 0x98c15f80030b42) (w 0x87c02e88d90136 0x5600383f50086 0x176c00a8c39143d 0x254c2fe83f51266)))) (q (q (q (w 0x28b402e8027161e 0x1ca44eb80070006 0x6c4df40158032 0x10e2fb877a804f) (w 0x320c2bf827118c5 0x290c78887df14de 0x267c52580c50d96 0x283c0018a2d06ba)) (q (w 0x19d46548026808b 0x28b40218a4b08f2 0x2622013c0070006 0x150423c8675192e) (w 0x2c4c4758a4b00ea 0x1c0138b0f06b6 0x9e0018a2d141e 0x23aa023c35b01bd))) (q (q (w 0x26fc40f80470c32 0x19d44c4801b1092 0x28b4507800708f2 0x1145da401b8006) (w 0x254c2fe801b1496 0x9e0018a2d004e 0x2214022c1fd143d 0x26fc195835d0d1a)) (q (w 0x1e246548b0f1266 0x10c3a48a4b0d8e 0x17dc2fe8953080a 0x10e0038003145a) (w 0x101438186151ab9 0x22842aa8044808f 0x2cbc13c87df1732 0x1261ae8003145a))))) (q (q (q (q (w 0x15944428b530089 0x1160018a2d06ba 0xd44022848b137d 0x292c3c48b0f1266) (w 0x1160138007008e 0x1b443d78f2304c9 0xc50f87450e8e 0x176c61c800707fe)) (q (w 0x26fc0018a2d1266 0x1144a98a4b0092 0x26fc4b080270086 0x254c0038a4b0092) (w 0x21a2024c043008a 0x2af431383e71d22 0x154449988cd0bb6 0x353430b89bf0a72))) (q (q (w 0x1240f38b13157e 0x28b4021804512a6 0x9c24f80070006 0x564eb8019002a) (w 0x31ca013c01d13ad 0x150413186270cd2 0x9c447582f30bb6 0xc4c49981f90026)) (q (w 0x51449f830d01be 0x292c1fa83d707fe 0x26fc2fe8121000e 0x1740018a2d027a) (w 0x4c14783928027 0x9c4a9813d137e 0xc5168a0f0032 0x4e00a812113ae)))) (q (q (q (w 0x26fc0a280370619 0x98c00e8953027a 0x4c04d805d043e 0x275c0038003145a) (w 0x2062009c0150242 0x1d423c8675059e 0x7cc2fb801d8a82 0x2c4c47583a51496)) (q (w 0x1014515835b14c2 0x4f44a98229161e 0x28b45078121000e 0x327c4df40278006) (w 0x4844eb8027006f 0x472009c013002a 0x2c3f480550b42 0xe9455380d30022))) (q (q (w 0x28ac1ad8a61068a 0x8a45878cf70f12 0x254c09e80368023 0x5409080130022) (w 0x275c0038003145a 0x17f45c289528023 0x7452540138bee 0x33a447e8b1311d6)) (q (w 0x290c1f381ca802b 0x292c58980c50866 0x544a9813d0036 0x2cc44df835d0026) (w 0xefc499822f07ea 0xc5168a0f0032 0x441d589d7000e 0x1d845dc8564802b)))))) (q (q (q (q (q (w 0x33dc032849c8037 0x19478a401d99d2 0x2c4c5d286ed11b2 0x6c52581e70d96) (w 0x290c00e8953027a 0x127c5168713021e 0x8bc59889bf07ea 0x31f200dc003000e)) (q (w 0x764eb85a7080a 0x175400e8e1912a5 0x2cc44df801b143e 0xef4499822f0026) (w 0x6439483bf0762 0x275c00883ab002a 0x250c0038003145a 0x1e51c8003145a))) (q (q (w 0x273a008c24900d5 0x272200ac9090046 0x241200cc9030046 0x1ec72a401b80f2) (w 0x21c002401d8ff2 0x8c4e340278126 0xb451940239202 0x2b240aa8004805b)) (q (w 0xaaa002cac902b6 0xc3fc854d0006 0x16a41514037800e 0x11638480068087) (w 0x10a024c705000d 0x1c0b3849f008a 0x1a46d540438006 0x10e00380430097)))) (q (q (q (w 0x16a2026c707038d 0xc03482a3093e 0x13e2b1800702ce 0x297c2fb85fd1a41) (w 0x20e44d48a6f159e 0x2f2c4e685691076 0x13c01b85550146 0x117c26340438086)) (q (w 0x2c049800f063e 0x10440028dd71d0a 0x160868eab0a5e 0x1c38287091c69) (w 0x106c685400b8086 0xedc3a889b51836 0x2c01b804300f6 0x177420c81b6809f))) (q (q (w 0x3a2c3c7860106c2 0x7dc5df8e4b17c6 0x28c40028949025a 0xc717802d146a) (w 0x28c08681671d56 0x1ec1db87510aaa 0x1c1c02180370016 0x812005c007009e)) (q (w 0x2c0868e2f000a 0x1c0b38003009e 0x1ffc00340058086 0x10e29189b48017) (w 0x1c2450c400b8016 0x1c75589b91076 0x1c3c00e404f806e 0x247200eceab0056))))) (q (q (q (q (w 0x1c1c4db802f0f12 0x3afc49d801d03ca 0x1c01b80050a46 0x13c29189a90006) (w 0x28cc00ec005006e 0x7402180071d56 0xaa00ec005006e 0x1c75587050ea2)) (q (w 0x2c002801d006e 0x273a005c005006e 0x26a4099870702ca 0x1a401b8eab13a2) (w 0x2e00280070016 0x1c75587050059 0xd0c474401d8016 0x14003803712b6))) (q (q (w 0x76022801d0016 0xc00e8e330049 0x2532005c0450016 0xdc090812d1986) (w 0x760038eab0016 0x1c75587070019 0x92c082400d800a 0x741e18a3d0756)) (q (w 0x2c75589d10e0e 0x760028077000e 0x20443e3855b0d51 0x207c64d84591012) (w 0x1e4c29f853b14de 0x440b88ac30f1a 0x19d403b82130076 0x1c1c3ad401188f2)))) (q (q (q (w 0x30446f68008804b 0x19d403b8033004a 0x3afc668800708f2 0x2c1bf8037000a) (w 0xae3828a44804b 0x334401582611821 0x2c1bf81430e0e 0x1400e8ebf00ee)) (q (w 0x3a015c007006e 0x346c608402d869e 0x153c058802d139e 0x1044742800f00ca) (w 0x24f446b891f0a5e 0xcc0048121004a 0x11e433a80770016 0x2601b80051d7e))) (q (q (w 0x2a7c012c7070051 0xdfc668838e8053 0x1340088008805b 0xc003800b093e) (w 0x2601b8005003a 0x32d2008c029000d 0x49c58e8a6315ba 0x340460288ef0f7e)) (q (w 0x441258c1104ea 0x11e433a80770066 0xdc002801d1d7e 0x241df83b1077a) (w 0x1a8c59540098056 0x1c00e84790012 0x27aa004c005006e 0x1c1c40d83c30a6e))))))))) (q (q (q (q (q (q (w 0x27bc4e189690cea 0x1401b8eab0872 0x146a008c0070016 0xb421a812d03f2) (w 0x38bc51d83ff0dca 0x2c0b380030092 0x3044138849f000e 0x273401b800500ee)) (q (w 0x4400487ff09ae 0x26003804b000e 0x4b401287070e59 0x11e453f8131007a) (w 0x2f240068b2b0cea 0x14003849f0022 0x2401b85550ac6 0x9a404684c6801b))) (q (q (w 0x187c22e8353063e 0x14bc007803f0102 0x3aac00184111d0a 0x1c34b800b000a) (w 0x17f4425400b8aa2 0x3c346058420801f 0x1b1c4e7866f0c52 0x3c49e8a7b0016)) (q (w 0x216406688d70aa2 0x1e5c3b78b4718da 0x247c4218839107e 0x1ec0028041119e) (w 0x1a5c4e1801f0012 0x3403489d1138e 0x273401b80071d56 0x26003800d00d2)))) (q (q (q (w 0x22f2005c707000d 0x114024800d8ea2 0x2852007c0090006 0x28c2007c00f008a) (w 0x28d44f3814f0016 0xedc0028eab1466 0x2401b807b0ea2 0x62002c007001e)) (q (w 0x1c1400640098e12 0x1400480450006 0xc0028039000e 0x2d1c40f83f68013) (w 0x20e441f85f90bf6 0x11e43368ba718be 0x155411e82e5002a 0x1c1c3a8807b0baa))) (q (q (w 0x1400d807b000e 0x1401c80090006 0x131447d400b8006 0x24003800b00d2) (w 0xe400180050036 0x8a006c003000a 0x1c002800b0f02 0x1ec0378751001a)) (q (w 0xc002801b0012 0x4fc001c001001a 0x1e0008910800b 0x1c52004c003090d) (w 0x1ec3fc400b8006 0x3e0008a1e801b 0xdf2008c003079d 0xc35340158006))))) (q (q (q (q (w 0x6e001871c8033 0x31a00ec0030d09 0xc298401f8006 0x9600185428047) (w 0x5a014c003020d 0xc12b40178006 0xb600180ba8057 0x28e2001c0030701)) (q (w 0x148c507402f8002 0x3444f4033945a 0x1d44012400d917a 0xde0008a42804b) (w 0x287c2f0844b1869 0x5c48840399266 0x2c01b403b93ae 0x400c8a56806f))) (q (q (w 0x368201ec02f0ea2 0x1401e403f88e2 0x9e013837a807b 0x10ba020c009001d) (w 0x17420281750022 0xd401586408023 0x87c0168295085e 0x44eb805d01ae)) (q (w 0x206c6bd4035807a 0xd0478c8cb111d6 0x2c521844b1472 0x112439a80208087) (w 0x207c63683a11a9e 0x20e441f87a3168e 0x388c4c280d91086 0x19b40218933046a)))) (q (q (q (w 0x292c4a985d50c52 0x35c0088a5703f2 0x27e452780190046 0xec51c89d702ce) (w 0x4521844b007a 0xd4507800b0082 0xa411a40118002 0xac013808f002a)) (q (w 0xb42178641080a 0x8c01d8167043e 0xf400089d700ba 0x297c0098038802b) (w 0xd5c0188a6f00be 0x24c45d38a4b1072 0x8c0fc8015141e 0xf401d89d71486))) (q (q (w 0x451c85d50aaa 0x4cc00580410ac6 0x44516800d113e 0x44df803d0076) (w 0xf0a008c0410ac6 0x275c00884630006 0xe002803d0002 0x29a4138803f1495)) (q (w 0x29bc2fe807f165e 0x1400740118006 0x64012400f8012 0x1e34799807e8027) (w 0x299c365816f08e2 0xcc4a98a4b040e 0xc2ba8431137e 0x2c00f802e802b)))))) (q (q (q (q (w 0x275c009800b8006 0x275c4a180011472 0x4e00280011472 0x3c09985fd1079) (w 0x1c410d8bea8033 0x3c00181330aaa 0x5e00b8012803f 0x127c034800b000d)) (q (w 0x72010c0170026 0x23f41ad829f1546 0x254c4758221080a 0xdfc2ea8019003e) (w 0x8403d80010c92 0x4c24f8069000e 0x28e400b800f0006 0x4c24f80690002))) (q (q (w 0x342ea8dc28033 0x1bcc2fe82070022 0x254c06a8a390016 0x1c0c58986cb0d0e) (w 0x640008a4b008e 0x3c24f8069000e 0x3600b80130012 0x1e00b8005000d)) (q (w 0xd042a0882b0029 0x155449985d50e4a 0x19ec03b8ee700f6 0x283c51c800b0896) (w 0x1c006837f006e 0xc00780130002 0x400d400b800a 0x430d89be801b)))) (q (q (q (w 0x461a0800b0026 0x132c11a40158026 0x8c45c85830b0e 0x327c5b38cc51a1a) (w 0x5c00a8001137e 0x4516800b0026 0x1dc0088038802f 0x81c0068017141e)) (q (w 0x48401b8a2d198e 0x451c89bf193e 0xc00380090026 0x390468640038016) (w 0xc4b7883914de 0x24cc4df8c9f0242 0x4c0078001002a 0x50016))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  intro h10 h28 h44 h58 h59 h64 h81 h92 h112 h120 h122 h123 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755665 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z781,Z4103,Z781,Z781⟩,Z1587,Z2395⟩,⟨⟨Z174,Z3787,Z174,Z174⟩,Z957,Z1784,Z2676⟩,⟨⟨Z486,Z3928,Z486,Z486⟩,Z1129,(R u37 Z1913 37),(R u57 Z2928 57)⟩,⟨⟨Z609,Z4026,Z609,Z609⟩,Z1355,Z2201,Z3380⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3658,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z801,Z4122,Z801,Z801⟩,(R u64 Z1626 64),(R u64 Z2445 64)⟩,⟨⟨Z261,Z3841,Z261,Z261⟩,(R Z988 u81 81),Z1819,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z512,Z3947,Z512,Z512⟩,(R u85 Z1168 85),(R u37 Z1970 37),(R u57 Z3111 57)⟩,⟨⟨Z647,Z4044,Z647,Z647⟩,(R u21 Z1462 21),Z2264,Z3456⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3713,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4143,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2567 u58 58)⟩,⟨⟨(R Z298 u69 69),Z3879,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1041 u92 92),Z1862,(R u120 Z2795 120)⟩,⟨⟨Z534,Z3968,Z534,Z534⟩,(R u120 Z1215 120),Z2029,(R u127 Z3257 127)⟩,⟨⟨Z701,Z4063,Z701,Z701⟩,Z1520,(R u101 Z2304 101),Z3512⟩⟩,⟨⟨⟨Z148,Z3759,Z148,Z148⟩,Z925,Z1753,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z378,Z3908,Z378,Z378⟩,(R u21 Z1080 21),(R u101 Z1891 101),(R u120 Z2889 120)⟩,⟨⟨Z558,Z3995,Z558,Z558⟩,(R u57 Z1245 57),Z2086,Z3322⟩,⟨⟨Z744,Z4082,Z744,Z744⟩,Z1547,Z2348,Z3564⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3632,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z785,Z4107,Z785,Z785⟩,(R u127 Z1592 127),(R u127 Z2420 127)⟩,⟨⟨Z178,Z3810,Z178,Z178⟩,Z968,Z1796,(R u120 Z2680 120)⟩,⟨⟨Z492,Z3932,Z492,Z492⟩,(R u21 Z1133 21),(R u101 Z1934 101),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R Z615 u92 92),Z4031,(R Z615 u92 92),(R Z615 u92 92)⟩,(R (R Z1365 u28 28) u59 59),(R (R Z2217 u105 105) u123 123),Z3410⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3665,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z809,Z4127,Z809,Z809⟩,Z1640,(R u57 Z2490 57)⟩,⟨⟨Z284,Z3861,Z284,Z284⟩,(R Z1013 u28 28),Z1834,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z517,(R Z3952 u112 112),Z517,Z517⟩,Z1180,(R u101 Z1987 101),Z3158⟩,⟨⟨Z654,Z4050,Z654,Z654⟩,(R (R Z1496 u89 89) u125 125),(R Z2271 u112 112),Z3470⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3721,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z897,Z4149,Z897,Z897⟩,Z1724,Z2594⟩,⟨⟨Z331,Z3891,Z331,Z331⟩,(R u21 (R Z1059 u5 5) 21),Z1868,(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z543,(R Z3972 u112 112),Z543,Z543⟩,Z1219,(R u120 Z2047 120),(R (R u127 (R Z3262 u123 123) 127) u128 128)⟩,⟨⟨Z720,Z4068,Z720,Z720⟩,Z1530,Z2329,Z3519⟩⟩,⟨⟨⟨Z152,Z3764,Z152,Z152⟩,(R Z930 u81 81),Z1758,Z2647⟩,⟨⟨Z402,Z3913,Z402,Z402⟩,(R u21 Z1085 21),(R u101 Z1896 101),(R u120 Z2901 120)⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4003,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,Z1256,(R (R (R Z2140 u10 10) u44 44) u58 58),Z3328⟩,⟨⟨Z757,(R Z4086 u112 112),Z757,Z757⟩,Z1554,Z2365,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z789,Z4112,Z789,Z789⟩,(R u127 Z1598 127),Z2426⟩,⟨⟨Z182,Z3820,Z182,Z182⟩,Z972,Z1801,(R u120 Z2685 120)⟩,⟨⟨Z499,Z3937,Z499,Z499⟩,(R u21 Z1143 21),(R u101 Z1938 101),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z619,Z4036,Z619,Z619⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R Z2222 u105 105) u123 123),Z3434⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3689,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z817,(R Z4133 u112 112),Z817,Z817⟩,(R (R Z1655 u92 92) u128 128),Z2548⟩,⟨⟨Z288,Z3866,Z288,Z288⟩,Z1027,(R Z1843 u44 44),Z2771⟩,⟨⟨Z521,Z3956,Z521,Z521⟩,Z1190,(R u101 Z1997 101),Z3168⟩,⟨⟨(R Z668 u69 69),Z4054,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1507,Z2276,Z3495⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3742,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z903,Z4157,Z903,Z903⟩,Z1729,Z2617⟩,⟨⟨(R Z348 u69 69),Z3900,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1066 85),(R u37 Z1875 37),(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z547,Z3976,Z547,Z547⟩,(R u120 Z1223 120),(R u120 Z2056 120),(R u64 Z3280 64)⟩,⟨⟨Z725,Z4072,Z725,Z725⟩,Z1538,Z2336,Z3525⟩⟩,⟨⟨⟨Z158,Z3775,Z158,Z158⟩,Z936,Z1765,Z2655⟩,⟨⟨Z406,Z3919,Z406,Z406⟩,(R u85 Z1106 85),Z1905,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R (R (R Z591 u10 10) u28 28) u44 44),Z4018,(R (R (R Z591 u10 10) u28 28) u44 44),(R (R (R Z591 u10 10) u28 28) u44 44)⟩,(R (R Z1310 u28 28) u58 58),Z2161,Z3341⟩,⟨⟨Z771,Z4090,Z771,Z771⟩,Z1570,Z2375,Z3578⟩⟩⟩,⟨⟨⟨⟨Z35,Z3652,Z35,Z35⟩,⟨Z794,Z4117,Z794,Z794⟩,Z1609,Z2437⟩,⟨⟨Z186,Z3830,Z186,Z186⟩,(R Z983 u81 81),Z1813,(R u120 Z2691 120)⟩,⟨⟨Z503,Z3943,Z503,Z503⟩,(R u85 Z1157 85),(R u37 Z1959 37),Z3052⟩,⟨⟨Z634,Z4040,Z634,Z634⟩,Z1447,Z2257,Z3446⟩⟩,⟨⟨⟨Z88,Z3707,Z88,Z88⟩,⟨(R Z827 u112 112),(R Z4138 u112 112),(R Z827 u112 112),(R Z827 u112 112)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2562 u58 58)⟩,⟨⟨(R Z294 u69 69),Z3872,(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z1037 u92 92),Z1853,(R u120 Z2791 120)⟩,⟨⟨Z528,Z3964,Z528,Z528⟩,(R Z1204 u56 56),Z2011,Z3178⟩,⟨⟨Z687,Z4058,Z687,Z687⟩,Z1516,(R u37 Z2287 37),Z3505⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3749,(R u65 Z129 65),(R u65 Z129 65)⟩,Z921,Z1737,Z2627⟩,⟨⟨Z353,Z3904,Z353,Z353⟩,Z1076,(R u37 Z1885 37),(R u127 Z2850 127)⟩,⟨⟨Z554,Z3983,Z554,Z554⟩,(R u120 Z1227 120),(R u57 Z2074 57),Z3317⟩,⟨⟨Z734,Z4077,Z734,Z734⟩,Z1542,Z2343,Z3547⟩⟩,⟨⟨⟨Z163,Z3782,Z163,Z163⟩,Z945,Z1773,Z2662⟩,⟨⟨(R Z429 u10 10),Z3924,(R Z429 u10 10),(R Z429 u10 10)⟩,(R u85 Z1110 85),(R u37 Z1909 37),(R u57 Z2924 57)⟩,⟨⟨Z598,Z4022,Z598,Z598⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),(R (R Z2191 u44 44) u59 59),Z3353⟩,⟨⟨Z777,Z4097,Z777,Z777⟩,(R u127 Z1583 127),Z2383,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z782,Z4104,Z782,Z782⟩,(R u127 Z1588 127),Z2400⟩,⟨⟨Z175,Z3789,Z175,Z175⟩,Z959,Z1785,Z2677⟩,⟨⟨Z488,Z3929,Z488,Z488⟩,(R u21 Z1130 21),(R u37 Z1915 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z612 u92 92),Z4027,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1358,Z2203,Z3395⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3660,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z804,(R Z4124 u112 112),Z804,Z804⟩,(R Z1627 u28 28),(R u64 Z2449 64)⟩,⟨⟨Z262,Z3854,Z262,Z262⟩,Z989,Z1822,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z513,Z3949,Z513,Z513⟩,(R u85 Z1169 85),(R u37 Z1972 37),(R u57 Z3112 57)⟩,⟨⟨Z648,Z4045,Z648,Z648⟩,(R u85 Z1475 85),Z2265,Z3458⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3715,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z883,Z4145,Z883,Z883⟩,(R u101 (R u65 Z1698 65) 101),(R u122 Z2584 122)⟩,⟨⟨Z308,Z3881,Z308,Z308⟩,(R u21 Z1044 21),Z1865,Z2799⟩,⟨⟨Z538,Z3969,Z538,Z538⟩,Z1216,(R Z2034 u56 56),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z710,Z4065,Z710,Z710⟩,Z1524,(R u101 Z2311 101),Z3514⟩⟩,⟨⟨⟨Z149,Z3760,Z149,Z149⟩,Z926,Z1754,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z397,(R Z3909 u112 112),Z397,Z397⟩,(R u21 Z1081 21),(R u101 Z1892 101),(R u120 Z2891 120)⟩,⟨⟨Z559,Z3997,Z559,Z559⟩,(R u57 Z1248 57),Z2117,Z3323⟩,⟨⟨Z747,Z4083,Z747,Z747⟩,Z1550,Z2353,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z786,Z4108,Z786,Z786⟩,(R u127 Z1595 127),Z2421⟩,⟨⟨Z179,Z3813,Z179,Z179⟩,Z969,Z1797,Z2682⟩,⟨⟨Z496,Z3933,Z496,Z496⟩,(R u21 Z1140 21),(R u101 Z1935 101),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R Z616 u92 92),Z4032,(R Z616 u92 92),(R Z616 u92 92)⟩,(R (R Z1366 u28 28) u59 59),(R (R Z2219 u105 105) u123 123),Z3427⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3666,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z811,Z4128,Z811,Z811⟩,Z1646,Z2511⟩,⟨⟨Z285,Z3862,Z285,Z285⟩,(R Z1014 u28 28),(R Z1839 u44 44),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z518,Z3953,Z518,Z518⟩,Z1182,(R u101 Z1988 101),(R u64 Z3160 64)⟩,⟨⟨Z657,Z4051,Z657,Z657⟩,Z1500,(R Z2272 u112 112),Z3475⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3722,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z898,Z4151,Z898,Z898⟩,Z1726,Z2604⟩,⟨⟨Z334,Z3895,Z334,Z334⟩,(R u85 Z1060 85),Z1869,(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨Z544,Z3973,Z544,Z544⟩,Z1220,(R u120 Z2049 120),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨Z721,Z4069,Z721,Z721⟩,Z1532,Z2330,Z3521⟩⟩,⟨⟨⟨Z155,Z3765,Z155,Z155⟩,(R Z932 u81 81),Z1760,Z2649⟩,⟨⟨Z403,Z3915,Z403,Z403⟩,(R u21 Z1086 21),(R u101 Z1898 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R (R (R Z588 u10 10) u28 28) u44 44),Z4011,(R (R (R Z588 u10 10) u28 28) u44 44),(R (R (R Z588 u10 10) u28 28) u44 44)⟩,Z1288,(R (R (R Z2141 u10 10) u44 44) u58 58),Z3331⟩,⟨⟨Z767,Z4087,Z767,Z767⟩,Z1558,Z2372,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z790,Z4114,Z790,Z790⟩,(R u127 Z1599 127),(R u127 Z2427 127)⟩,⟨⟨Z183,Z3821,Z183,Z183⟩,Z980,Z1808,(R u120 Z2686 120)⟩,⟨⟨Z500,Z3938,Z500,Z500⟩,(R u21 Z1144 21),(R u101 Z1940 101),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z621,Z4037,Z621,Z621⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2251,Z3436⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3694,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z820,(R Z4134 u112 112),Z820,Z820⟩,(R Z1656 u128 128),Z2551⟩,⟨⟨Z289,Z3868,Z289,Z289⟩,Z1031,(R Z1844 u44 44),(R Z2776 u56 56)⟩,⟨⟨Z522,Z3958,Z522,Z522⟩,Z1193,(R u101 Z1998 101),(R u64 Z3172 64)⟩,⟨⟨(R Z670 u69 69),Z4055,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1511,(R u37 Z2278 37),Z3496⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3745,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z906,Z4158,Z906,Z906⟩,Z1732,(R Z2618 u59 59)⟩,⟨⟨(R Z349 u69 69),Z3901,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1068 85),(R u37 Z1879 37),(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z548,Z3978,Z548,Z548⟩,(R u120 Z1224 120),(R Z2059 u112 112),(R u64 Z3283 64)⟩,⟨⟨Z727,Z4073,Z727,Z727⟩,Z1539,Z2340,Z3539⟩⟩,⟨⟨⟨Z159,Z3776,Z159,Z159⟩,Z941,Z1770,Z2656⟩,⟨⟨(R u1 Z417 1),Z3920,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1107 85),(R u37 Z1906 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z592,Z4019,Z592,Z592⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R Z2165 u105 105),Z3347⟩,⟨⟨Z773,Z4092,Z773,Z773⟩,(R Z1577 u63 63),(R Z2377 u112 112),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3653,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z795,Z4118,Z795,Z795⟩,(R u64 Z1616 64),(R u64 Z2438 64)⟩,⟨⟨Z187,Z3833,Z187,Z187⟩,(R Z984 u81 81),Z1814,(R u120 Z2692 120)⟩,⟨⟨Z508,Z3944,Z508,Z508⟩,(R u85 Z1159 85),(R u37 Z1960 37),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R Z642 u5 5),(R Z4041 u112 112),(R Z642 u5 5),(R Z642 u5 5)⟩,(R u21 Z1449 21),Z2258,Z3449⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3708,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z4139 u112 112),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2563 u58 58)⟩,⟨⟨(R Z295 u69 69),Z3874,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1038,Z1854,(R u120 Z2792 120)⟩,⟨⟨Z529,Z3965,Z529,Z529⟩,(R Z1205 u56 56),Z2016,(R Z3183 u58 58)⟩,⟨⟨(R Z694 u10 10),Z4059,(R Z694 u10 10),(R Z694 u10 10)⟩,Z1517,(R u37 Z2291 37),Z3506⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3752,(R u65 Z130 65),(R u65 Z130 65)⟩,Z922,Z1749,Z2630⟩,⟨⟨Z365,Z3905,Z365,Z365⟩,(R u21 Z1077 21),(R u37 (R Z1888 u5 5) 37),(R u127 Z2852 127)⟩,⟨⟨Z555,Z3985,Z555,Z555⟩,(R u120 Z1228 120),(R u57 Z2076 57),Z3318⟩,⟨⟨Z736,Z4079,Z736,Z736⟩,Z1543,Z2345,Z3559⟩⟩,⟨⟨⟨Z164,Z3783,Z164,Z164⟩,Z946,Z1774,Z2663⟩,⟨⟨(R u65 Z434 65),Z3925,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1111 85),(R u37 Z1910 37),(R u57 Z2925 57)⟩,⟨⟨Z600,Z4023,Z600,Z600⟩,Z1331,(R (R Z2193 u44 44) u59 59),Z3359⟩,⟨⟨Z778,Z4098,Z778,Z778⟩,Z1584,Z2387,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3619,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z783,(R Z4105 u112 112),Z783,Z783⟩,(R u127 Z1589 127),(R Z2406 u63 63)⟩,⟨⟨Z176,Z3791,Z176,Z176⟩,Z962,Z1787,(R u120 Z2678 120)⟩,⟨⟨Z489,Z3930,Z489,Z489⟩,(R u21 Z1131 21),(R u101 Z1932 101),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z613,Z4028,Z613,Z613⟩,(R (R Z1363 u28 28) u59 59),Z2205,Z3399⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3661,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z805,Z4125,Z805,Z805⟩,Z1634,(R u64 Z2451 64)⟩,⟨⟨(R Z270 u5 5),Z3858,(R Z270 u5 5),(R Z270 u5 5)⟩,Z992,Z1825,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z515,Z3950,Z515,Z515⟩,(R u85 Z1170 85),(R u101 Z1985 101),(R u57 Z3124 57)⟩,⟨⟨Z650,Z4047,Z650,Z650⟩,(R u85 Z1481 85),Z2269,Z3460⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z894,Z4146,Z894,Z894⟩,Z1712,Z2586⟩,⟨⟨Z309,Z3888,Z309,Z309⟩,(R u21 Z1046 21),Z1866,Z2804⟩,⟨⟨Z541,Z3970,Z541,Z541⟩,(R u120 Z1217 120),(R Z2035 u56 56),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z712,Z4066,Z712,Z712⟩,Z1527,(R u101 Z2317 101),Z3515⟩⟩,⟨⟨⟨Z150,Z3762,Z150,Z150⟩,Z927,Z1755,(R Z2645 u123 123)⟩,⟨⟨Z400,Z3910,Z400,Z400⟩,(R u21 Z1082 21),(R u101 Z1894 101),(R u120 Z2892 120)⟩,⟨⟨Z560,(R Z3999 u112 112),Z560,Z560⟩,(R u57 Z1251 57),(R (R Z2138 u44 44) u58 58),Z3325⟩,⟨⟨Z749,Z4084,Z749,Z749⟩,Z1551,Z2361,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z787,Z4109,Z787,Z787⟩,Z1596,(R u127 Z2424 127)⟩,⟨⟨Z180,Z3816,Z180,Z180⟩,Z970,Z1799,Z2683⟩,⟨⟨Z497,Z3934,Z497,Z497⟩,(R u21 Z1141 21),(R u101 Z1936 101),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R Z617 u92 92),Z4034,(R Z617 u92 92),(R Z617 u92 92)⟩,(R Z1367 u59 59),(R (R Z2220 u105 105) u123 123),Z3432⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3668,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z814,Z4130,Z814,Z814⟩,(R Z1653 u92 92),Z2541⟩,⟨⟨Z286,Z3863,Z286,Z286⟩,(R Z1015 u28 28),(R Z1840 u44 44),Z2753⟩,⟨⟨Z519,Z3954,Z519,Z519⟩,Z1187,(R u101 Z1995 101),(R u64 Z3161 64)⟩,⟨⟨(R Z665 u69 69),Z4052,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1501,(R Z2274 u112 112),Z3488⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3724,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z899,Z4152,Z899,Z899⟩,Z1727,(R Z2615 u59 59)⟩,⟨⟨Z335,Z3896,Z335,Z335⟩,(R u85 Z1062 85),Z1870,(R u120 Z2838 120)⟩,⟨⟨Z545,Z3974,Z545,Z545⟩,(R u120 Z1221 120),Z2050,(R u64 Z3276 64)⟩,⟨⟨Z723,(R Z4070 u112 112),Z723,Z723⟩,Z1536,Z2332,Z3522⟩⟩,⟨⟨⟨Z156,Z3773,Z156,Z156⟩,(R Z933 u81 81),Z1761,Z2650⟩,⟨⟨Z404,Z3916,Z404,Z404⟩,(R u85 Z1103 85),(R u101 Z1901 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R (R (R Z589 u10 10) u28 28) u44 44),Z4013,(R (R (R Z589 u10 10) u28 28) u44 44),(R (R (R Z589 u10 10) u28 28) u44 44)⟩,Z1293,(R (R Z2142 u10 10) u58 58),Z3337⟩,⟨⟨Z768,Z4088,Z768,Z768⟩,Z1559,Z2373,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3645,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z792,(R Z4115 u112 112),Z792,Z792⟩,Z1600,(R u127 Z2428 127)⟩,⟨⟨Z184,Z3823,Z184,Z184⟩,Z981,Z1810,Z2688⟩,⟨⟨Z501,Z3940,Z501,Z501⟩,Z1154,(R u101 Z1941 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z622,Z4038,Z622,Z622⟩,(R (R Z1392 u92 92) u123 123),Z2252,Z3437⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3696,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z825 u112 112),(R Z4135 u112 112),(R Z825 u112 112),(R Z825 u112 112)⟩,(R (R Z1657 u92 92) u128 128),Z2553⟩,⟨⟨Z290,Z3870,Z290,Z290⟩,Z1034,Z1845,(R Z2777 u56 56)⟩,⟨⟨Z524,Z3959,Z524,Z524⟩,Z1194,(R u101 Z1999 101),(R u64 Z3173 64)⟩,⟨⟨Z671,(R Z4056 u112 112),Z671,Z671⟩,Z1512,(R u37 Z2284 37),Z3500⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3746,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z908,Z4159,Z908,Z908⟩,Z1734,(R Z2619 u59 59)⟩,⟨⟨(R Z350 u69 69),Z3902,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1073 85),(R u37 Z1880 37),(R u120 Z2842 120)⟩,⟨⟨Z550,Z3979,Z550,Z550⟩,Z1225,(R u57 Z2067 57),(R u64 (R (R Z3286 u56 56) u63 63) 64)⟩,⟨⟨Z730,Z4074,Z730,Z730⟩,Z1540,Z2341,Z3545⟩⟩,⟨⟨⟨Z160,Z3778,Z160,Z160⟩,Z943,Z1771,Z2657⟩,⟨⟨(R u1 Z420 1),Z3922,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1108 85),(R u37 Z1907 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z595,Z4020,Z595,Z595⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2170,Z3349⟩,⟨⟨Z775,Z4093,Z775,Z775⟩,Z1580,(R Z2379 u112 112),Z3598⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3654,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z796,Z4119,Z796,Z796⟩,Z1620,Z2439⟩,⟨⟨Z247,Z3835,Z247,Z247⟩,(R Z985 u81 81),Z1817,Z2693⟩,⟨⟨Z510,Z3945,Z510,Z510⟩,(R u85 Z1166 85),(R u37 Z1961 37),(R u122 Z3092 122)⟩,⟨⟨(R Z644 u5 5),Z4042,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u21 Z1456 21),Z2259,Z3452⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3710,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4141,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2565 u58 58)⟩,⟨⟨(R Z296 u69 69),Z3875,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1039 u92 92),Z1855,(R u120 Z2793 120)⟩,⟨⟨Z531,Z3966,Z531,Z531⟩,(R Z1206 u56 56),Z2020,(R u122 Z3201 122)⟩,⟨⟨(R Z696 u10 10),Z4060,(R Z696 u10 10),(R Z696 u10 10)⟩,Z1518,(R u37 Z2294 37),Z3508⟩⟩,⟨⟨⟨Z139,Z3756,Z139,Z139⟩,Z923,Z1750,Z2639⟩,⟨⟨Z366,Z3906,Z366,Z366⟩,(R u21 Z1078 21),(R u101 Z1889 101),(R u120 Z2886 120)⟩,⟨⟨Z556,Z3987,Z556,Z556⟩,(R u57 Z1239 57),(R u57 Z2080 57),Z3319⟩,⟨⟨Z737,Z4080,Z737,Z737⟩,Z1545,Z2346,Z3560⟩⟩,⟨⟨⟨Z172,Z3784,Z172,Z172⟩,Z954,Z1775,Z2667⟩,⟨⟨(R u65 Z443 65),Z3926,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1112 85),(R u37 Z1911 37),(R u57 Z2926 57)⟩,⟨⟨Z602,Z4024,Z602,Z602⟩,(R (R Z1335 u89 89) u92 92),(R (R Z2194 u44 44) u59 59),Z3372⟩,⟨⟨Z779,Z4099,Z779,Z779⟩,Z1585,Z2389,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3620,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z784,Z4106,Z784,Z784⟩,Z1591,(R Z2408 u63 63)⟩,⟨⟨Z177,Z3792,Z177,Z177⟩,Z967,Z1788,(R u120 Z2679 120)⟩,⟨⟨Z491,(R Z3931 u112 112),Z491,Z491⟩,(R u21 Z1132 21),(R u101 Z1933 101),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R Z614 u92 92),Z4029,(R Z614 u92 92),(R Z614 u92 92)⟩,(R (R Z1364 u28 28) u59 59),Z2214,Z3408⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3663,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z806,Z4126,Z806,Z806⟩,Z1635,(R Z2457 u44 44)⟩,⟨⟨(R Z272 u5 5),Z3859,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1011 u28 28),Z1828,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z516,Z3951,Z516,Z516⟩,(R u85 Z1171 85),(R u101 Z1986 101),(R Z3129 u63 63)⟩,⟨⟨Z651,Z4048,Z651,Z651⟩,(R u85 Z1487 85),(R Z2270 u112 112),Z3463⟩⟩,⟨⟨⟨Z113,Z3718,Z113,Z113⟩,⟨Z896,Z4148,Z896,Z896⟩,Z1723,(R Z2590 u113 113)⟩,⟨⟨Z318,Z3889,Z318,Z318⟩,(R u21 Z1057 21),Z1867,Z2806⟩,⟨⟨Z542,Z3971,Z542,Z542⟩,(R u120 Z1218 120),(R u120 Z2043 120),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z718,Z4067,Z718,Z718⟩,Z1529,(R (R Z2325 u105 105) u125 125),Z3517⟩⟩,⟨⟨⟨Z151,Z3763,Z151,Z151⟩,Z929,Z1756,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z401,Z3911,Z401,Z401⟩,(R u21 Z1083 21),(R u101 Z1895 101),(R u120 Z2895 120)⟩,⟨⟨Z565,Z4001,Z565,Z565⟩,(R u57 Z1254 57),(R (R Z2139 u10 10) u44 44),Z3327⟩,⟨⟨Z751,(R Z4085 u112 112),Z751,Z751⟩,Z1553,Z2362,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z788,Z4111,Z788,Z788⟩,(R u127 Z1597 127),(R u127 Z2425 127)⟩,⟨⟨Z181,Z3817,Z181,Z181⟩,Z971,Z1800,(R u120 Z2684 120)⟩,⟨⟨Z498,Z3935,Z498,Z498⟩,(R u21 Z1142 21),(R u101 Z1937 101),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z618,Z4035,Z618,Z618⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R Z2221 u123 123),Z3433⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3670,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z815,Z4131,Z815,Z815⟩,(R (R Z1654 u92 92) u128 128),Z2547⟩,⟨⟨Z287,Z3864,Z287,Z287⟩,Z1019,(R Z1842 u44 44),Z2770⟩,⟨⟨Z520,Z3955,Z520,Z520⟩,Z1188,(R u101 Z1996 101),Z3166⟩,⟨⟨(R Z666 u69 69),Z4053,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1506,(R Z2275 u112 112),Z3491⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3739,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z901,Z4156,Z901,Z901⟩,Z1728,(R Z2616 u59 59)⟩,⟨⟨Z343,Z3897,Z343,Z343⟩,(R u85 Z1064 85),(R u37 Z1873 37),(R u120 Z2839 120)⟩,⟨⟨Z546,Z3975,Z546,Z546⟩,Z1222,(R u120 Z2053 120),(R u64 Z3277 64)⟩,⟨⟨Z724,Z4071,Z724,Z724⟩,Z1537,Z2335,Z3524⟩⟩,⟨⟨⟨Z157,Z3774,Z157,Z157⟩,(R Z934 u81 81),Z1763,Z2651⟩,⟨⟨Z405,Z3918,Z405,Z405⟩,(R u85 Z1104 85),(R u101 (R Z1904 u69 69) 101),(R u120 Z2908 120)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4017,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R (R Z1309 u10 10) u28 28),(R (R (R Z2143 u10 10) u44 44) u58 58),Z3339⟩,⟨⟨Z770,Z4089,Z770,Z770⟩,Z1565,Z2374,Z3577⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3651,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z793,Z4116,Z793,Z793⟩,Z1606,(R Z2430 u112 112)⟩,⟨⟨Z185,Z3825,Z185,Z185⟩,Z982,Z1811,(R u120 Z2690 120)⟩,⟨⟨Z502,Z3941,Z502,Z502⟩,(R u85 Z1156 85),Z1957,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z631,Z4039,Z631,Z631⟩,(R (R Z1393 u89 89) u123 123),Z2253,Z3439⟩⟩,⟨⟨⟨Z87,Z3706,Z87,Z87⟩,⟨(R Z826 u112 112),(R Z4136 u112 112),(R Z826 u112 112),(R Z826 u112 112)⟩,(R (R Z1658 u92 92) u128 128),Z2557⟩,⟨⟨Z292,Z3871,Z292,Z292⟩,(R Z1036 u92 92),Z1849,(R u120 Z2790 120)⟩,⟨⟨Z525,Z3963,Z525,Z525⟩,Z1199,(R u101 Z2000 101),(R u64 Z3174 64)⟩,⟨⟨Z681,Z4057,Z681,Z681⟩,Z1513,(R u37 Z2285 37),Z3501⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3747,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z920,Z4165,Z920,Z920⟩,Z1735,Z2626⟩,⟨⟨(R Z352 u69 69),Z3903,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1882 37),(R u127 Z2849 127)⟩,⟨⟨Z551,Z3981,Z551,Z551⟩,(R u120 Z1226 120),(R u57 Z2070 57),(R u64 (R (R Z3288 u56 56) u63 63) 64)⟩,⟨⟨Z731,Z4076,Z731,Z731⟩,Z1541,Z2342,Z3546⟩⟩,⟨⟨⟨Z161,Z3780,Z161,Z161⟩,Z944,Z1772,Z2661⟩,⟨⟨(R u1 Z421 1),Z3923,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1109 85),(R u37 Z1908 37),(R u57 Z2923 57)⟩,⟨⟨Z596,Z4021,Z596,Z596⟩,(R (R Z1313 u10 10) u58 58),Z2188,Z3351⟩,⟨⟨Z776,Z4094,Z776,Z776⟩,Z1582,Z2382,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3656,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z797,Z4121,Z797,Z797⟩,(R u64 Z1621 64),(R u64 Z2443 64)⟩,⟨⟨Z258,Z3840,Z258,Z258⟩,(R Z986 u81 81),Z1818,Z2697⟩,⟨⟨Z511,Z3946,Z511,Z511⟩,(R u85 Z1167 85),(R u37 Z1969 37),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z645,Z4043,Z645,Z645⟩,(R u21 Z1461 21),Z2263,Z3454⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3712,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4142,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2566 u58 58)⟩,⟨⟨(R Z297 u69 69),Z3876,(R Z297 u69 69),(R Z297 u69 69)⟩,(R Z1040 u92 92),Z1857,(R u120 Z2794 120)⟩,⟨⟨Z532,Z3967,Z532,Z532⟩,Z1213,Z2022,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R Z697 u10 10),Z4062,(R Z697 u10 10),(R Z697 u10 10)⟩,Z1519,Z2299,Z3509⟩⟩,⟨⟨⟨Z141,Z3758,Z141,Z141⟩,Z924,Z1751,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z376,Z3907,Z376,Z376⟩,(R u21 Z1079 21),(R u101 Z1890 101),(R u120 Z2888 120)⟩,⟨⟨Z557,Z3993,Z557,Z557⟩,(R u57 Z1242 57),(R u57 Z2083 57),Z3321⟩,⟨⟨Z743,Z4081,Z743,Z743⟩,Z1546,Z2347,Z3563⟩⟩,⟨⟨⟨Z173,Z3786,Z173,Z173⟩,Z956,Z1782,(R u120 Z2674 120)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z3927,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1128,(R u37 Z1912 37),(R u57 Z2927 57)⟩,⟨⟨Z604,(R Z4025 u112 112),Z604,Z604⟩,Z1341,(R (R Z2195 u44 44) u59 59),Z3375⟩,⟨⟨Z780,Z4100,Z780,Z780⟩,(R u127 Z1586 127),Z2391,Z3612⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
