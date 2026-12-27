import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2693003 : Store4 := (node (node (node (node (node (lf 57349) (lf 30239724216359) (lf 132505178595473) (lf 210014103650366)) (node (lf 87420906365063) (lf 16040452263) (lf 16846119067) (lf 3359031)) (node (lf 47832447000599) (lf 1107986125593821334) (lf 9445746397716005126304) (lf 3219847)) (node (lf 8191210140627843072142) (lf 1613893) (lf 7584194641) (lf 117659019165736))) (node (node (lf 10000343173) (lf 1035923583082487942) (lf 14430134419) (lf 3293443)) (node (lf 14161207443) (lf 106114751783081) (lf 68725718556701) (lf 3227973)) (node (lf 100615985488007) (lf 12550840477) (lf 1892455) (lf 92368640737296)) (node (lf 53328528777233) (lf 117661570228358) (lf 1666398938913718322) (lf 1572928))) (node (node (lf 4765048839) (lf 96768365985928) (lf 1540282755446358038) (lf 3211543)) (node (lf 46731190509573) (lf 8855301943827497320592) (lf 9298167940976811278492) (lf 3391829)) (node (lf 119307817394327) (lf 35738356244511) (lf 7584129065) (lf 117657945423896)) (node (lf 88521223381137) (lf 7315496973) (lf 16577650871) (lf 123159530176596))) (node (node (lf 92918464454791) (lf 1417381) (lf 15101272279) (lf 3359007)) (node (lf 117110136316053) (lf 1387137825643986964) (lf 123710025162911) (lf 3490145)) (node (lf 1286173) (lf 105015642808479) (lf 1957999) (lf 126454307012636)) (node (lf 55528894341157) (lf 7449862223) (lf 2072701) (lf 55528894341157)))) (node (node (node (lf 1204357) (lf 56628540203047) (lf 1080987069898670284) (lf 17249050817)) (node (lf 113811198828687) (lf 1450033) (lf 68725987057755) (lf 3522871)) (node (lf 84022336846697872777953286) (lf 8254873627) (lf 6913040483) (lf 3441021)) (node (lf 18144022470673) (lf 125908377247941) (lf 141303419363565) (lf 105565196386356))) (node (node (lf 13221601413) (lf 22542605918217) (lf 1531274456545771588) (lf 3416479)) (node (lf 29138736029715) (lf 132504104607919) (lf 105181121517887267174711324) (lf 3227975)) (node (lf 7895918115861830975622) (lf 12953493661) (lf 61029808136231) (lf 116557896908816)) (node (lf 53330676293657) (lf 181425459019852) (lf 2023603) (lf 125357211287616))) (node (node (lf 13355786375) (lf 1433773) (lf 119311441748119) (lf 3375385)) (node (lf 83418980732527781374738436) (lf 3557187603) (lf 53332690034719) (lf 3359063)) (node (lf 972861642219094152) (lf 4362592311) (lf 68727060930637) (lf 131951596797976)) (node (lf 123705863938193) (lf 14832738501) (lf 2015448) (lf 138552693194836))) (node (node (lf 92919001325701) (lf 1433647) (lf 14564368537) (lf 3408169)) (node (lf 117110136283269) (lf 99517816152213) (lf 1008928926708973774) (lf 3178861)) (node (lf 14832345229) (lf 1441187619047604256) (lf 7449927759) (lf 105563719991326)) (node (lf 95119098552453) (lf 14966972615) (lf 1711436586065690716) (lf 95119098552453)))) (node (node (node (lf 872488965) (lf 96218610196615) (lf 6107603027) (lf 141303419248833)) (node (lf 7674566190327676371080) (lf 35737416605737) (lf 53332555767885) (lf 3408193)) (node (lf 87421443301511) (lf 2056379) (lf 7315693637) (lf 3383707)) (node (lf 53328528793625) (lf 125358017388676) (lf 1153054011731837136) (lf 105565330604086))) (node (node (lf 1105927) (lf 3288670217) (lf 121510599237829) (lf 3383707)) (node (lf 46732801122323) (lf 132503030833321) (lf 121510733455517) (lf 3244363)) (node (lf 18143619768329) (lf 16980123805) (lf 1108016365720846502) (lf 85772107743256)) (node (lf 106113677910173) (lf 14631420108) (lf 1859763) (lf 1736788))) (node (node (lf 13355901063) (lf 1417261) (lf 118211661586583) (lf 3522841)) (node (lf 99516339626131) (lf 12550840499) (lf 6510338127) (lf 3539287)) (node (lf 10404368998033204142098) (lf 4228309039) (lf 13429734148748914294828) (lf 98966515908636)) (node (lf 123708011454609) (lf 8707854109071898083468) (lf 8389615675) (lf 131955757547606))) (node (node (lf 86321394720901) (lf 4228243495) (lf 6376104027) (lf 3309867)) (node (lf 17044108140563) (lf 1396149973036711958) (lf 1585320401457348640) (lf 3309935)) (node (lf 86441664369572614550798350) (lf 1441187619047604256) (lf 131407143362735) (lf 123155906297886)) (node (lf 125905424130181) (lf 16040714383) (lf 16980599021) (lf 125905424130181)))) (node (node (node (lf 2483200005) (lf 127005875364007) (lf 14430150867) (lf 3195139)) (node (lf 7674638256168252833928) (lf 62126769446953) (lf 53332555702301) (lf 3522881)) (node (lf 118209782161559) (lf 12550824091) (lf 129757741859012) (lf 3539327)) (node (lf 18143888220177) (lf 56630687883271) (lf 1153054011597390000) (lf 125356540198966))) (node (node (lf 1543626759) (lf 792726454291169416) (lf 990909030104334484) (lf 3244301)) (node (lf 29138736029701) (lf 106114751733905) (lf 123709890863261) (lf 3178833)) (node (lf 1261025489527685140) (lf 16979959965) (lf 9076870067985174806694) (lf 100065759117336)) (node (lf 123705863954585) (lf 7315529805) (lf 2023639) (lf 1884262))) (node (node (lf 22541666164741) (lf 7315234829) (lf 9076770979996205891734) (lf 3326235)) (node (lf 99516339658901) (lf 12550824083) (lf 6376054815) (lf 3375457)) (node (lf 102815008792731) (lf 106115691372719) (lf 139104127590605) (lf 116558702215196)) (node (lf 29140078370853) (lf 7449747535) (lf 16980599003) (lf 131956428636256))) (node (node (lf 95118293049477) (lf 11879702695) (lf 14967087323) (lf 3391797)) (node (lf 30238650343447) (lf 100617327796375) (lf 141302345490649) (lf 3359091)) (node (lf 7010483411371519295630) (lf 12953460897) (lf 7584211053) (lf 138549069316126)) (node (lf 810742502202318980) (lf 62128917192781) (lf 8255168575) (lf 810742502202318980))))) (node (node (node (node (lf 155653) (lf 30239321546759) (lf 123709085556881) (lf 1720442135247568958)) (node (lf 96217938927759) (lf 16040583343) (lf 9224371956933029675162) (lf 3408183)) (node (lf 47832446984211) (lf 1107989974220062870) (lf 9445746397715736690848) (lf 3375485)) (node (lf 8191210140077751713934) (lf 55531042086981) (lf 7584194609) (lf 123156577386536))) (node (node (lf 11074084997) (lf 1035927981531652230) (lf 981902380739747986) (lf 3318163)) (node (lf 7748434236364146507923) (lf 97318524493969) (lf 68725718491165) (lf 3260741)) (node (lf 118208171532423) (lf 16980074677) (lf 7449927751) (lf 100065222246416)) (node (lf 53330676293661) (lf 126457663250566) (lf 2056439) (lf 116561118134336))) (node (node (lf 79187223900077411688054791) (lf 385069) (lf 1540278906820018198) (lf 3277079)) (node (lf 46732801187861) (lf 1466419) (lf 1826911) (lf 3424597)) (node (lf 119307280507017) (lf 4362592315) (lf 1941613) (lf 123155503644696)) (node (lf 106113677893785) (lf 14027432133) (lf 17181884632) (lf 125358553464916))) (node (node (lf 92919001325703) (lf 11611185293) (lf 14564384921) (lf 3309861)) (node (lf 99516339626117) (lf 1387137825643986964) (lf 123710025097375) (lf 3514795)) (node (lf 51129237069845) (lf 864796144299327662) (lf 7584211047) (lf 131951865233436)) (node (lf 55528894275589) (lf 14027448519) (lf 1711436586065690716) (lf 55528894275589)))) (node (node (node (lf 1204359) (lf 56628540137479) (lf 1080978823360118928) (lf 17248952545)) (node (lf 1187857) (lf 35737416622121) (lf 53332555816989) (lf 3391803)) (node (lf 84023517546408279781031942) (lf 11585104751532957909018) (lf 15504023779) (lf 3506557)) (node (lf 35736342749213) (lf 125907840311429) (lf 141303419363537) (lf 1474612))) (node (node (lf 11074183301) (lf 26940786663433) (lf 1531274456545771540) (lf 3449251)) (node (lf 46730922074131) (lf 132503030849681) (lf 123709890978005) (lf 3342663)) (node (lf 1253401) (lf 16980123829) (lf 127008828350631) (lf 123154966773776)) (node (lf 53330676293649) (lf 1695949) (lf 2056419) (lf 126456722931776))) (node (node (lf 11208351879) (lf 1532077) (lf 122610110881991) (lf 3408153)) (node (lf 86321931657363) (lf 3959873587) (lf 53332690001999) (lf 3408215)) (node (lf 972865490711134344) (lf 4362592303) (lf 68727060930605) (lf 138548666662936)) (node (lf 123708011454621) (lf 15906480325) (lf 2097368) (lf 123159664394326))) (node (node (lf 92919001391241) (lf 3288719399) (lf 15101272217) (lf 3162411)) (node (lf 6641530511650192507012) (lf 99517749035156) (lf 1843297) (lf 3309933)) (node (lf 8117288054694580748428) (lf 175926223028272) (lf 13503521126143398363182) (lf 1294366)) (node (lf 125905692598437) (lf 16040714439) (lf 208915598770268) (lf 125905692598437)))) (node (node (node (lf 1409359877) (lf 127005338443943) (lf 5704933395) (lf 1157563658807279808)) (node (lf 7674638247921714299016) (lf 35737416605713) (lf 68725987057749) (lf 3440961)) (node (lf 100615985504407) (lf 12819325107) (lf 6778560549) (lf 3408255)) (node (lf 35736342749201) (lf 1630279) (lf 1153054011731837104) (lf 1490998))) (node (node (lf 1543577607) (lf 10920688686960707141640) (lf 990910679573217476) (lf 3408135)) (node (lf 15944596496389) (lf 106114751766673) (lf 139103053766813) (lf 3260747)) (node (lf 18143619751945) (lf 12148121757) (lf 1071983720075411622) (lf 86871619387416)) (node (lf 123705863954589) (lf 1679437) (lf 1728691) (lf 1753174))) (node (node (lf 13356032135) (lf 3288703013) (lf 9076798002144061571270) (lf 3195163)) (node (lf 117108525670547) (lf 12148170899) (lf 6510338079) (lf 3178845)) (node (lf 10404369013426366930962) (lf 4228309023) (lf 139104396091621) (lf 100066027552796)) (node (lf 8265006124671624773784) (lf 1695823) (lf 1007707) (lf 138552827412566))) (node (node (lf 95117487743109) (lf 7449468967) (lf 6376087635) (lf 3326251)) (node (lf 30238247673875) (lf 1396146124410372118) (lf 12986944728738600452128) (lf 3342703)) (node (lf 86441664369572614550765582) (lf 175926222913568) (lf 131957436039342) (lf 125354929586206)) (node (lf 125906229502117) (lf 8781650092566125265038) (lf 141304224653533) (lf 125906229502117)))) (node (node (node (lf 4630683653) (lf 127005338427527) (lf 14698586323) (lf 3227907)) (node (lf 1543675923) (lf 62125695639569) (lf 68725987057693) (lf 3547567)) (node (lf 100615985488019) (lf 12953542837) (lf 129757741858980) (lf 83572547584016)) (node (lf 35736342732825) (lf 1468229558850871302) (lf 1007699) (lf 126456051843126))) (node (node (lf 2617368583) (lf 96768366002340) (lf 990910679573102740) (lf 3211535)) (node (lf 46730922074117) (lf 132504104607913) (lf 139103053717709) (lf 3244369)) (node (lf 1261021641035644936) (lf 1135012671697289372) (lf 7584145509) (lf 105563317338136)) (node (lf 106113677910161) (lf 6241755205) (lf 2023607) (lf 1966192))) (node (node (lf 22541666230281) (lf 11879686309) (lf 9076798001593970114710) (lf 3391773)) (node (lf 117108525703317) (lf 1482805) (lf 123710025195735) (lf 3408225)) (node (lf 120407194837147) (lf 106115691372703) (lf 139104127590573) (lf 117658213859356)) (node (lf 29139809902597) (lf 5436465167) (lf 16980598971) (lf 138553498501216))) (node (node (lf 918828892453707908) (lf 12819243183) (lf 16846135515) (lf 3424565)) (node (lf 47830836387863) (lf 855784546461073558) (lf 141302345474265) (lf 3252619)) (node (lf 8191075032088930599054) (lf 17248559281) (lf 62129856946257) (lf 100066832859176)) (node (lf 1026915284316102788) (lf 62128917192721) (lf 210014909087838) (lf 1026915284316102788))))) (node (node (node (node (lf 141838207991812) (lf 56628540153895) (lf 132505178579089) (lf 17249050865)) (node (lf 113810124972175) (lf 16040452239) (lf 1810525) (lf 3424567)) (node (lf 47832447049751) (lf 9076653868811560468630) (lf 9445746396616225063072) (lf 3391869)) (node (lf 1318945) (lf 55531042021381) (lf 7583965233) (lf 125355600674856))) (node (node (lf 13221568645) (lf 1384489) (lf 1744981) (lf 3326211)) (node (lf 1220629) (lf 132503030849705) (lf 105180088500219139439820828) (lf 3342661)) (node (lf 118209782210711) (lf 16980074653) (lf 7449927719) (lf 105562780467216)) (node (lf 35736342700049) (lf 647245) (lf 2023651) (lf 117660629778496))) (node (node (lf 10134560903) (lf 483375) (lf 1540282755446259734) (lf 3293463)) (node (lf 46732801122309) (lf 3691421747) (lf 53332690034775) (lf 3490133)) (node (lf 720660063086346376) (lf 35738356211759) (lf 68727060930661) (lf 125354526933016)) (node (lf 123705863938201) (lf 14832771277) (lf 2097398) (lf 126458065109076))) (node (node (lf 84122371432581) (lf 15906218149) (lf 15101272277) (lf 3211559)) (node (lf 117108525670533) (lf 169328347742228) (lf 122610245099679) (lf 3539297)) (node (lf 10478164982626875818004) (lf 864796144299262110) (lf 7584211023) (lf 138548935098396)) (node (lf 10773348923201055662084) (lf 14966989007) (lf 208915598884972) (lf 10773348923201055662084)))) (node (node (node (lf 9798992004) (lf 10847144907794660253702) (lf 1728595) (lf 17248952513)) (node (lf 44533509398541) (lf 35737416622097) (lf 68725718605909) (lf 3350935)) (node (lf 87421443301523) (lf 1564859) (lf 15436906723) (lf 3539325)) (node (lf 53328528793629) (lf 125908377182341) (lf 141303419363505) (lf 116560312827956))) (node (node (lf 13221666949) (lf 3288670247) (lf 1531270608053633044) (lf 3514795)) (node (lf 29139004465171) (lf 106114751766697) (lf 123709890977949) (lf 3162443)) (node (lf 18143619768341) (lf 12953428125) (lf 131407143297191) (lf 126453501706256)) (node (lf 88521357631641) (lf 1794253) (lf 2056371) (lf 131954281152576))) (node (node (lf 13355835527) (lf 1532079) (lf 122610110881943) (lf 3424537)) (node (lf 99516071190675) (lf 3691405331) (lf 6510338135) (lf 3424599)) (node (lf 972865490711117960) (lf 4362592287) (lf 68726792429645) (lf 86871887822876)) (node (lf 106113677861009) (lf 13758931085) (lf 1024123) (lf 125358687682646))) (node (node (lf 684626317392527492) (lf 4228259887) (lf 1008925627905638552) (lf 3195179)) (node (lf 7822122132367603810436) (lf 1499191) (lf 53332690051105) (lf 3211631)) (node (lf 1302559) (lf 175926223028256) (lf 132507192058063) (lf 116558836432926)) (node (lf 99517145063557) (lf 13893165199) (lf 141304224768237) (lf 99517145063557)))) (node (node (node (lf 2483101701) (lf 100616656707719) (lf 6107619411) (lf 3162371)) (node (lf 7674638256168252850316) (lf 62126769446957) (lf 53332555767837) (lf 3473729)) (node (lf 118208171548823) (lf 12819325083) (lf 13134568224772871192612) (lf 3441023)) (node (lf 53328528793617) (lf 56630687948871) (lf 1085498367919390896) (lf 116560447045686))) (node (node (lf 2617319431) (lf 92919941079177) (lf 990910679573217428) (lf 3293449)) (node (lf 29139004497941) (lf 132504104607917) (lf 123709890928845) (lf 3293515)) (node (lf 10330320810210796666888) (lf 16980025517) (lf 1108012517094375590) (lf 92369177608216)) (node (lf 88521357598865) (lf 5436448837) (lf 1126035161941164210) (lf 1835104))) (node (node (lf 1122313) (lf 7315267629) (lf 8191327264458147414166) (lf 3244315)) (node (lf 117110136283283) (lf 12550856883) (lf 6376087639) (lf 3277149)) (node (lf 10404369013426501148690) (lf 106115691405495) (lf 132507057823949) (lf 105563585773596)) (node (lf 8265006124671490523280) (lf 5436465223) (lf 1007675) (lf 125359358771296))) (node (node (lf 95118293082253) (lf 4228243471) (lf 6107586587) (lf 3211569)) (node (lf 47830433718291) (lf 1396149973036613654) (lf 1585320401457250336) (lf 3457393)) (node (lf 122608365609119) (lf 12953575601) (lf 131407076245678) (lf 126454441230366)) (node (lf 125905692565637) (lf 1712209) (lf 17249050861) (lf 125905692565637)))) (node (node (node (lf 4630814725) (lf 127005875298439) (lf 14295916691) (lf 3252619)) (node (lf 5570224147) (lf 62126769446929) (lf 68725718556749) (lf 3178821)) (node (lf 118208171532435) (lf 12953542813) (lf 125909249589412) (lf 85771570872336)) (node (lf 53328528777241) (lf 127008023109831) (lf 1007667) (lf 131953610063926))) (node (node (lf 2617434119) (lf 92919873962120) (lf 1761367) (lf 3293455)) (node (lf 46732801155093) (lf 132503030800529) (lf 139103053717661) (lf 3293521)) (node (lf 1261025489527685128) (lf 1564735) (lf 6913040425) (lf 1245208)) (node (lf 123705863954577) (lf 7315497029) (lf 16577781975) (lf 2064508))) (node (node (lf 9740061023700435124228) (lf 1450157) (lf 14564384981) (lf 3490077)) (node (lf 99516071190661) (lf 169328347856932) (lf 123710025195679) (lf 3440993)) (node (lf 981886983818403986) (lf 106115691307167) (lf 1135039063399170220) (lf 123155772080156)) (node (lf 55528894308389) (lf 6375989319) (lf 16846119099) (lf 138553901154406))) (node (node (lf 9961593105863934074886) (lf 12819226791) (lf 16846151899) (lf 3506485)) (node (lf 30238247673863) (lf 1107989974220161190) (lf 141302345441441) (lf 3449251)) (node (lf 8191210140627843104918) (lf 17248559265) (lf 62129856946225) (lf 1376296)) (node (lf 1026919682631049348) (lf 12396716465226540220432) (lf 210014909087806) (lf 1026919682631049348))))) (node (node (node (node (lf 1106053) (lf 30239724199943) (lf 132506252353681) (lf 17249050849)) (node (lf 96217938911367) (lf 8781505959783715618958) (lf 53332555817045) (lf 3506487)) (node (lf 47832446984199) (lf 4228341787) (lf 1859683) (lf 3416479)) (node (lf 18144022470681) (lf 1459221259950268420) (lf 13577312605488510795824) (lf 100067638165556))) (node (node (lf 11074117765) (lf 26940786663461) (lf 51132995510293) (lf 3350935)) (node (lf 15944596496403) (lf 106114751783057) (lf 105181121531399715726917660) (lf 3211591)) (node (lf 118209782145159) (lf 12953493677) (lf 6912794663) (lf 1179664)) (node (lf 53328528744465) (lf 745549) (lf 2023635) (lf 123158187999296))) (node (node (lf 11208302727) (lf 163831125229612) (lf 119311441748167) (lf 3326231)) (node (lf 83417800140907063963435012) (lf 3959857203) (lf 6510338139) (lf 3539285)) (node (lf 972865490711134356) (lf 35738356211743) (lf 62129722662989) (lf 126454038577176)) (node (lf 106113677893777) (lf 15906513101) (lf 17181884632) (lf 131955623329876))) (node (node (lf 92918464454789) (lf 1941677) (lf 123709622493337) (lf 3309863)) (node (lf 117110136348821) (lf 12148170917) (lf 122609976598687) (lf 3391845)) (node (lf 10478164982626875768844) (lf 1581121) (lf 7584210991) (lf 100066161770526)) (node (lf 99517413531813) (lf 16040730831) (lf 208915598884956) (lf 99517413531813)))) (node (node (node (lf 1089541) (lf 100617059377319) (lf 5839167571) (lf 17248821441)) (node (lf 6493974569610265067656) (lf 62126769446959) (lf 68725718605853) (lf 3375425)) (node (lf 100615582834835) (lf 1532059) (lf 1876069) (lf 3359103)) (node (lf 35736342749209) (lf 116561924366468) (lf 141303419347121) (lf 123157382692916))) (node (node (lf 13221798021) (lf 2751782921) (lf 1531274456545656852) (lf 3547567)) (node (lf 46731190509587) (lf 97318390276241) (lf 139103053766869) (lf 3195211)) (node (lf 13745439023113) (lf 16980123821) (lf 1108016365720846534) (lf 131951059927056)) (node (lf 88521357631633) (lf 1794255) (lf 1859795) (lf 138551351017536))) (node (node (lf 11208417415) (lf 12483674284) (lf 119311441649815) (lf 3490073)) (node (lf 117108257235091) (lf 12282405043) (lf 53332690001951) (lf 3490135)) (node (lf 1269787) (lf 4228341815) (lf 68726792429613) (lf 92369446043676)) (node (lf 123708011454617) (lf 15906480269) (lf 8389615707) (lf 126458199326806))) (node (node (lf 9887797121270329483268) (lf 7449485359) (lf 1794139) (lf 3244331)) (node (lf 1237015) (lf 1396149973036711974) (lf 1585320401457348688) (lf 3285391)) (node (lf 86441664369572614550798358) (lf 1441187619047604256) (lf 132507192058031) (lf 117658348077086)) (node (lf 125906229469349) (lf 16040845519) (lf 17249050875) (lf 125906229469349)))) (node (node (node (lf 4630585349) (lf 127005875314855) (lf 5839151123) (lf 3187075)) (node (lf 7674638256168252850312) (lf 35737416572945) (lf 68725987057741) (lf 3506497)) (node (lf 100615582834823) (lf 16845889723) (lf 130307497435301) (lf 3506559)) (node (lf 53330676293663) (lf 47834057990151) (lf 1153054011731607728) (lf 123157516910646))) (node (node (lf 4764803079) (lf 97318121808009) (lf 972894631594852500) (lf 3326217)) (node (lf 46731190542357) (lf 132503030833297) (lf 123709890928797) (lf 3342667)) (node (lf 10330320810210796666888) (lf 16980025501) (lf 1108016365720617126) (lf 98966247473176)) (node (lf 106113677910169) (lf 6241787981) (lf 2023655) (lf 1867876))) (node (node (lf 22541666164743) (lf 7315234853) (lf 9076798002144061571222) (lf 3277083)) (node (lf 86321931657349) (lf 12282388627) (lf 6376054863) (lf 3318163)) (node (lf 87421711769747) (lf 106115691405471) (lf 132507057823917) (lf 1277980)) (node (lf 1351717) (lf 6376005711) (lf 8255135803) (lf 126458870415456))) (node (node (lf 112710479126669) (lf 7449600047) (lf 8255135771) (lf 3375413)) (node (lf 17044108140551) (lf 105015642841255) (lf 1585320401323032608) (lf 3482023)) (node (lf 122608365592719) (lf 141300197744801) (lf 1974385) (lf 131951999451166)) (node (lf 125906229436549) (lf 62128917192783) (lf 1153060609606910172) (lf 125906229436549)))) (node (node (node (lf 9463472261) (lf 819750800968704134) (lf 14698602707) (lf 3260675)) (node (lf 10134659219) (lf 91882494582086001678942224) (lf 51132995575837) (lf 3195205)) (node (lf 118209782145171) (lf 16980123835) (lf 129757741613220) (lf 86871082516496)) (node (lf 35736342732817) (lf 127008023044231) (lf 679987) (lf 138550679928886))) (node (node (lf 4764917767) (lf 96768366002312) (lf 1540282755446358086) (lf 3178773)) (node (lf 29139004465157) (lf 8855301943827497320616) (lf 9298167940976811344028) (lf 3375445)) (node (lf 1261025489527668744) (lf 35738356244535) (lf 7584145449) (lf 116558433779736)) (node (lf 123708011454623) (lf 7315628109) (lf 16577781943) (lf 117661971955796))) (node (node (lf 84122371432583) (lf 15906250925) (lf 119311441764505) (lf 3522845)) (node (lf 117108257235077) (lf 169328347856916) (lf 123710025162959) (lf 3473761)) (node (lf 981886983952621714) (lf 105015911309471) (lf 1135037413527748780) (lf 125354795368476)) (node (lf 29140078338053) (lf 7449731143) (lf 138555311210682) (lf 138554572243056))) (node (node (lf 9961593105864873607183) (lf 11745419407) (lf 14967070875) (lf 3522869)) (node (lf 47830433718279) (lf 1107989974220161174) (lf 9445746397716005191840) (lf 3187075)) (node (lf 8191210140627843104910) (lf 1153027620231053472) (lf 62129856716849) (lf 116559507521576)) (node (lf 1368103) (lf 123709085573265) (lf 210014908956734) (lf 1368103))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f861ca84cb087d 0xbee17d85a90605 0x17fa181c2cf05fd 0x1f961a987e38b9a) (w 0x10a23f3c40f0881 0x17fa3f4c5e30b36 0x1c1c37347eb8b36 0x18c436484448dcf)) (q (w 0x1fb6267813d0c92 0xb7a3f7c4cf0889 0x1fce16287f1817a 0x1a023fac7110d91) (w 0x1fe632487f78e22 0x1c123fdc4d30fc9 0x1ffe36d87fd8e0e 0x125c400c4f10bc6))) (q (q (w 0x16400248038a9a 0x16c4298480580ae 0x40409c48078b52 0x202e2b185fc9013) (w 0x57e0b5830f02bd 0x1104187c7f50c91 0x17fc2ce82f0901b 0x18ac31687150d0e)) (q (w 0x1102407c6cd0d9e 0x34c00648118b3e 0x10cc21a802d1027 0x205e207842a902b) (w 0x206606680dd0019 0x115422b85bd0745 0x206e388870e88ab 0x179c2ff881d8e06)))) (q (q (q (w 0x20862e684d9103f 0x208e08681110019 0x41426c880f0881 0x2dc09a4825881e) (w 0x2d416f41358336 0x1fbe07d87ee904f 0x20a6318870f0c01 0x20ae30486070f4d)) (q (w 0x20ac3ed860f0f5d 0x20b62d185f69057 0x93a417c1b90295 0x1ec21aec35706ba) (w 0x20ce39e883188d2 0x1cf441ac46b0f69 0x196e383865a906f 0xda61b488290d1d))) (q (q (w 0x20a636487110d7d 0x1aba41cc7070d21 0x6dc3b8483b8e02 0x20fe0a5883d839e) (w 0x1c3c420c7110db1 0x1682422c4f51087 0x17fa2d0c6310df2 0x1be634786310e1e)) (q (w 0x1e9a423c6fd0cf5 0x6e43b4483f907e 0x20fe0a5883f039e 0x1b02424c7f70ced) (w 0x213636d884b8e0e 0x10fc420c8410d91 0x214637186e0909f 0x215627a88538d2e))))) (q (q (q (q (w 0x55242bc8390cf1 0x17ea184c4770612 0x1bf436144778b9a 0x18b433e82e090b3) (w 0x138422b485b8d8a 0x217e2cd85fa90bb 0x13da430c62d0e2d 0x218e36086290db6)) (q (w 0x17fa432c69106e5 0x21a62e688678692 0x194a435c7110d1d 0x1a3c1b846538e02) (w 0x17f4436c70f0c62 0x21c60e1874c90df 0x1a3a320c6410211 0xdc417788738fee))) (q (q (w 0x21de0f3824e90eb 0x21e63a880e10eb1 0xdc243dc2ad049d 0x6b40bd487d8692) (w 0x220616282e090ff 0x1ec4441c0e10f15 0x221e2dd85c8910b 0x1972311c6230c89)) (q (w 0x1b5c35a46458c5a 0x197612383a90ce2 0x1ecc444c5b90b8d 0x22362dd85c69117) (w 0x19ca447c0d50019 0x10fa339c2470c4e 0x36c3c648918fd6 0x180243cc87901b2)))) (q (q (q (w 0x12f421a48938ac6 0x191e3138646912b 0x19e244bc25b049d 0x1b8c33e48998e0e) (w 0x216c216489b8d8a 0x118c3d9485b858a 0x85c2df8536913b 0x228610782fa913f)) (q (w 0xdca435c86b0e1d 0x218c21748a390ae 0xab40f3824090c7 0x229e37186c4914b) (w 0x17fa454c6070b95 0x16742ff48ab8ba6 0x22be2cf842c915b 0x1802338c671048d))) (q (q (w 0x167417048b18ac2 0x18a438786790bfe 0x22ce34786910c62 0x8fa45ac7eb0881) (w 0x126c0b348b78542 0x22ee2e083009173 0x45c45ec10f0019 0x23061ce87b2917f)) (q (w 0x1c22461c87306d9 0x179c16f8847908e 0x223a462c0b50936 0x228c172488f81d2) (w 0xdb2463c1dd0532 0x18a434888c98692 0x232e16282df0cf2 0xb7a466c49b0bcd)))))) (q (q (q (q (q (w 0x17342f348cf90ae 0x234e0d084f291a3 0x2356126847d0bbd 0x165246bc81d0bc9) (w 0x1fdc38148d98abe 0xd242f382ef11b7 0x130c43348dd8b9a 0xbbc077859d08aa)) (q (w 0x18c4340870f05ea 0x11561a483710d1e 0xbba40fc5cd103d 0x18c434088df8692) (w 0xbba471c67711c3 0x1c12461c3491186 0x23961b688399072 0x13a2473c3cb0ab9))) (q (q (w 0x5e41f4847f88fe 0x238434744e98302 0xdca474c87d11c3 0x17742da48cf919e) (w 0x23ae317870c8bbb 0x1b24476c4cd087d 0x167c16f48ef8c62 0x23ce04f800c91e3)) (q (w 0x10cc21a8457005a 0x11ee20c847b08fa 0x1bb223ec1970e65 0x20ee2b583a91076) (w 0x18b438a86cf1121 0xbbc34286870c56 0x1b32448c349099a 0x23d638a86cd8dfa)))) (q (q (q (w 0x167c43388f7887e 0x224626688910b3a 0x179247cc5b70b91 0x1a12475c68911d6) (w 0xbbc342c7150dfa 0x1bec30d48fb8bfe 0x1474132855c91fb 0x99412048ff8a32)) (q (w 0x93a480c55d04be 0x240e1918335866a 0xea400288fd0d61 0x17ec1a5856a91fb) (w 0x177a482c5cd0fc6 0xb5c2da82ff062e 0x18a438285e6920f 0x242e3ff85e69213))) (q (q (w 0x21dc175490d89ee 0x243e1c688fe90ef 0x1ac2488c2c505b9 0xb3c17549138df6) (w 0x23be47786be922b 0x12ce0ad84b30905 0x146a48bc2d1049d 0x176c2da45598ab2)) (q (w 0x246e16282ee9233 0xc961928339049d 0x210c2ff491d84fe 0x5ec18a8362923f) (w 0x189c31243158302 0x97c2c788e686c7 0x7bc28d82410a3a 0x189e18885b48c4b))))) (q (q (q (q (w 0x239e214859f05dd 0xbac1af8261049d 0x184a490c2cf0606 0x1722491c4eb06ce) (w 0x21442774925889e 0x1b8c36749278e2e 0x1d12495c6871253 0xb54127492d8a82)) (q (w 0x24c638185e6925f 0x103c21f86c90c62 0x178a499c4930b9a 0xd2448d49358b9a) (w 0x1254061842a926f 0x134c1a988fa9273 0x1ffc27b493b8b9a 0x24f62db85c48fff))) (q (q (w 0x214e278885306d9 0x1e72427c84f09e1 0x179a49fc7990a8a 0x215c1b648e591ca) (w 0x13c24a1c2df1283 0x210427849459216 0x170a4a3c1910fde 0xa641b8494988ba)) (q (w 0x253641c85e49297 0x11144a7c92b05e5 0x13344a8c101058a 0x25562a585e492a7) (w 0x1e223f6c0fb0fd9 0x19424abc79112a2 0xcb41ae46518c5e 0x13d24acc1b106fe)))) (q (q (q (w 0x2dc3a8495b87f6 0x257642c87088ea3 0x150c1c085e3085e 0x10aa4afc51b0a3a) (w 0x1b144b0c5e70b36 0x19f4315862d0e12 0x19bc12346c58cf6 0x1430d861d12c7)) (q (w 0x1b0c478842a92cb 0x2f4384862b0cf6 0x187430d800491e3 0x18ac361842a92cf) (w 0x179c16f87090b3e 0x23bc21549698d8a 0x167c21548ef881e 0x25ae33c86c105c2))) (q (q (w 0x157a4b6c5410f6d 0xf1e2c98597078e 0x178a0bec15902f9 0x1eea288c4290a22) (w 0x252a4b7c7b70a8a 0x1e4c3dd81a90692 0x4f24a5c77d0f42 0x134c3b7497180b6)) (q (w 0x1b0c4734973899a 0x1c24318862b0d02 0x107c2ee48e78e06 0x25d605e89688bbb) (w 0x1652379c6730de5 0x178c4bbc3f50a86 0xef42f1497989ee 0xdc4484869092f7))))))) (q (q (q (q (q (q (w 0x25f624985cd1213 0x18b438286e112f1 0x124c34886970c52 0x6a44be828906da) (w 0x13ac2f083670c26 0x24bc17f49798b9a 0xc0a4bfc21912fb 0xd243c58793124a)) (q (w 0x16dc4ba8979067a 0x249624985cd0a5a 0x25e63c982170ef9 0x341c783ad120d) (w 0x241e28c851b005e 0x16d24c0c0bd0f15 0x93c4bf82d5062e 0x18bc34449838432))) (q (q (w 0x2616109824e8d13 0x249649e89250e79 0x18ac3618981085d 0x1e824c3c5e30e12) (w 0x15143dd89898c1a 0x257a4c3c9870f6e 0x241c4c182651302 0x10344c385c9089e)) (q (w 0x178429580530b6e 0x241a4c5c4250b9a 0x241e2e4844f088e 0x1c242f18543130e) (w 0x262c21486c30c56 0x178429580530b6e 0x1eda4c3c4250b9a 0x10ac2cf82e103ba)))) (q (q (q (w 0x1c24315867b0d86 0x1e84306896f0bc6 0x17343c58979017a 0x111c4c1498b8926) (w 0x14742e48265089e 0x261c1c0898b0a32 0x124c29585b705da 0x220605e8880930f)) (q (w 0x18ac33d87930f16 0x150c0eb85e30e12 0x124c2e685190a3a 0x18be317867e8cf7) (w 0x10bc0eb86c71102 0x17343c580bd12be 0x1e4c33d83810926 0x19fe1c287b68cf7))) (q (q (w 0x1eec2a288f10bc5 0x124c30685cd0f6e 0x261c33d878b0f42 0x249449e873d0a56) (w 0x23c61e5838e8cf7 0x189428d851d004a 0x241c10f495f83de 0xeb42da85df049a)) (q (w 0x341c7842105a6 0x14c28c851b005e 0x1da408e8182920f 0x23fc30687910ff6) (w 0x23542ef83ad0902 0x87c126827f04fa 0x47c4c144818bc2 0x108416985b50902))))) (q (q (q (q (w 0x14740f981f7001a 0x26242ae44818b6e 0x29448a821f0492 0xe0428b83cb085e) (w 0x18ac38786c30902 0x178c38187090c62 0x14ac029854312be 0x24f424985e1084a)) (q (w 0x120633d89250b9a 0x120428d81ef120d 0x109429585b70cf6 0x2f44b544818bc2) (w 0x75c1c0851c8a2f 0x2f43608517085e 0x1b1636282de8a2f 0x25d405e87fb8b3a))) (q (q (w 0x178c4ae842a91ab 0x257e2ce859f120f 0x18ac384896f0bc5 0x1ac41d4496b8d86) (w 0x1edc2a087ba92eb 0x93a4c5c77d130f 0x154452898d8636 0x186c00280fd026e)) (q (w 0x104c1d486b10c3a 0x13c421583f7098e 0x192c36d86c309ee 0x1c1438486290c56) (w 0x25bc0ce83830bc6 0x19fc3ab87b70f76 0x184c19485cd0926 0x10ba315c4eb0bc2)))) (q (q (q (w 0x84c3c9862b12d6 0x19ec4c4898b042e 0x124c39e85cd124a 0x1daa240c481127a) (w 0x1d5a315c7931276 0x13ac309867f8652 0xc8412746c38bc2 0x262436143218666)) (q (w 0x2dc49e89250cf6 0x17aa240c73d0902 0xc4443b467b9072 0x166c2f346c38b5a) (w 0x18a436087050852 0x1bd637b86f490ef 0x1bde33c87070c95 0x1eec3c9829908a9))) (q (q (w 0x2dc3ab44558efa 0x1e4c470894a914b 0x7d44c548e18f42 0x23844c182d7001a) (w 0x16d2492c1ff0586 0x16dc49285ef8bde 0x113c22386050c12 0x1cf449e85b70b92)) (q (w 0x93a492c0530a56 0x24660f382d31232 0x1e2c16288e31101 0x238e0ff87a10f26) (w 0x14c2db800d1232 0x84c10b81d70a56 0x24640f688e29233 0x17242238925042e)))))) (q (q (q (q (q (w 0x16dc0eb893d0c12 0x2f417048e38e7a 0x249630285c49233 0x1eea49dc6090b89) (w 0x252e2db85c50c0a 0xcd62f782d10669 0x1d543b4891d0629 0x6140d4819d0322)) (q (w 0x1e4c49b878a8bdf 0x25ae32486310d02 0x4fa3a8c0bd0ea1 0x60a3a8c75112d6) (w 0x176c2da83190626 0x15419287508627 0x21d218cc2af0482 0x1e4c12083490512))) (q (q (w 0xb0c16c800d00ce 0xc6412785db0b6a 0x84c10b852b03fe 0x17bc3d0872700a6) (w 0x14ac10b8213066a 0x23a4162878a85b3 0x1e8416c829d0f26 0x113c22383350bde)) (q (w 0x14ac0ff85c90896 0x16dc49d8213042e 0xc662ce886685b3 0xcd6340870f11be) (w 0x6a427a86d90c62 0x176e1fd87268897 0x1cf44a588e305b1 0xdc216cc5b70b8a)))) (q (q (q (w 0x15644c545ef8d26 0x15dc20f86818762 0xec42ac896c8ea3 0x238416185b50bb2) (w 0x146a2acc77d0aee 0x93c4c588678ab6 0xc4c2ac821910eb 0x1d442bb81ff0b6e)) (q (w 0x24ec471839d0a56 0xc4e2db873d05b2 0x1edc34887070a2d 0x1d5c24a88c706e6) (w 0xc0c3c580bd123a 0x14c189827f043e 0x1e8414c81a90a56 0x1df42db873d1276))) (q (q (w 0x49422a431385b2 0x14c0ff844f08a2 0x87c1af887488a3 0x1a0222ac05304fa) (w 0x114422a831309ca 0x15dc471839d0a56 0x1cf449d87a10352 0x10b2189c2d90b6e)) (q (w 0x262c05e851d0702 0x3e417a44518f16 0x1d5c19b845088ab 0x1b843f584f1092a) (w 0x18a4316870f0d82 0x1a3c34886970c62 0x1dac1a684d306e2 0x1e840d482990626))))) (q (q (q (q (w 0x16dc2bb877d1276 0xb64471873d0a56 0x6a40ce875485b3 0x114645688de8627) (w 0x145e17a87f90279 0x192a16cc2d91295 0x185400245599096 0xd4c22a46158c2e)) (q (w 0x120416c87bc88ab 0x120624a88ee85b3 0x404404830f0885 0x21842fd4617881e) (w 0x103c476462d8d9e 0x16dc23685c88d03 0x1094367c4eb0d83 0x125427842d985b2))) (q (q (w 0x1d460ce84f08dc3 0x24ca430c94f0885 0x3bc2224875899a 0x3bc19e8302918f) (w 0x238e267894691c3 0x247621585590271 0x2342499c2190641 0x1a444a3c6290e0a)) (q (w 0x3f409e496b9192 0x262e0ad83b092db 0x1a4c326c6fd0c99 0x213a4c7c1390dfb) (w 0xd0c379484f899a 0x17ec2ff82770ad6 0x264e14c83729323 0x1bdc17049958efa)))) (q (q (q (w 0x201405c81db027e 0x19bc30e861b000a 0x19be0d4878b048e 0x1faa16cc2d90f61) (w 0x1c3c476844511c2 0x1eca470c4cd0d92 0x121421a4997899a 0x12bc1d84999814a)) (q (w 0x10dc21a83c9095f 0x10cc25d84ae9337 0x266c04f800d005a 0xe7422e841908ae) (w 0x130c4cb80530b6e 0x12ee22e87b2895f 0x167c1a1834b0cdd 0x1b2438788ed0fd6))) (q (q (w 0x2652337c0ff01ea 0x9444c149958d1e 0x23b4222840d0cde 0xe4c4ca86310d92) (w 0x85c3be81a90a56 0x18c434783728cdf 0x19bc07784450d92 0xe4c0d4877d0532)) (q (w 0x18243d0466f842e 0x260c33787ba9307 0x18142db845d0f66 0x1cf449e82d9095e) (w 0x13d2337c5b70b92 0x1a3c1b649958afe 0x1e4c1a483350c62 0x7fc30484af0626)))))))) (q (q (q (q (q (q (q (w 0x1eca19ac6090f42 0xcd425e88150832 0x22443c9433580a6 0xe4c19a8957102b) (w 0x19bc16c84af03fe 0xcd639e893d0c12 0xe4c3c988910f65 0x1e244a987a4895f)) (q (w 0xcd422e84af0f22 0x1cf40ff83930cde 0xcd616c893d0c12 0xe8422e84191335) (w 0x86440a87a08cdf 0x19bc1ce87b31206 0x223c30481ff0726 0x24f416c833500a6))) (q (q (w 0x19be012800c866b 0x9042d982d30872 0x223c0f3825d05d6 0x266e20e800c92af) (w 0x223c17585b503da 0xc842608957122e 0x11741d083ab075e 0x16dc10985c90d86)) (q (w 0x1306029888f0a56 0x1ef2361c38d0a39 0xdf40ae817f0c56 0x157c2ca86130652) (w 0xb0c169800d0d86 0xeac44784eb05d6 0xe841f483e3075e 0xd4c410462b8b8a)))) (q (q (q (w 0x1d5c3b5849b122f 0x5740bf87bd1182 0x1654309832906fa 0x107400681f70abe) (w 0xf8c1d783ab0b6a 0xb9c2e283a107d2 0x9f413c82190c56 0x13ac124824d04fe)) (q (w 0x14c296852b066a 0xcd42ef85b703fe 0x14c1d083af049a 0x1722173c2190f26) (w 0x16dc173862b88ba 0x255e2db862a85cf 0x18c434783730f41 0x165414487b311c2))) (q (q (w 0x107400681f70abe 0xc4418985b50c26 0xf8c499824f0636 0x98422e83a10756) (w 0xb3c48a85c50b92 0x223c26082e7043e 0x14c27585b70726 0xcd439e852b0a5a)) (q (w 0x130626684f085cf 0x25da173c2e705b1 0xdcc27a85e50512 0x14ae34786d90e06) (w 0xe822afc95705b1 0x157c4a988c100a6 0x1e4c1c981ff0e7a 0x238603a80948abf))))) (q (q (q (q (w 0xb7c499c59d0bcd 0x18a631486790e0a 0x25233cc69106d9 0x3412780790566) (w 0x13a40bf811b02b2 0x1d5c3b5872706b6 0xe841f483e307da 0xd6c274407980a6)) (q (w 0x6440d380788e0b 0x254e2758185033a 0x2106222884109e9 0x230403c83fb099a) (w 0x3bc0b682190726 0x14c1d083ed0e0a 0x196c325407989d6 0x2d424d813902ca))) (q (q (w 0x53c07787bb00f2 0x13ac1ad817f0e0a 0x14c1d083e907da 0x2304471876a80f3) (w 0x2a409c414f8726 0x18c430d8649100a 0x1fb435886c90c3a 0x23043b583a90fde)) (q (w 0x53c24b84890efa 0x1daa0a7c3d30726 0x53e0a788c101f6 0x213c2cf88c50ead) (w 0x126c3ab416d8b9a 0x1e40d888c102da 0x11741d08953029e 0x16dc1c9860d0b92)))) (q (q (q (w 0x85c16c873d00a6 0x1ef43d0855f0432 0xcd43de4079866a 0x5b626688c0829f) (w 0x1cf40d486db09e2 0x16d22afc14f128e 0x241230dc41d05ae 0x1c0438886ed0e1e)) (q (w 0xea42e686af0a56 0x15dc1e9852102da 0x157c24b84891246 0x6a419a852d029e) (w 0x17344a2414f8e7a 0x28a19ac4cd02db 0x34e06983d382ae 0xb9c0a780790f15))) (q (q (w 0xe8203cc5b70b8a 0x14c16c80790c56 0x1b6426040798b6e 0xb660ce849b029f) (w 0x16dc173c4690b91 0x1e8440a889c8983 0x7fc30489030432 0x1e42db85c90726)) (q (w 0x16dc2e2878b0f7a 0x120606184808a57 0x16dc2afc4630b91 0x194048461d80f2) (w 0xc9424087568c63 0xe4c3de85c9113a 0x16dc295821900f2 0x16dc03c85c91062)))))) (q (q (q (q (q (w 0x12040ff84ae8903 0xd4c41244818c3a 0x14ae4c185c4895f 0x12063de85b70902) (w 0xb7230ec0c30d89 0x15142f1465b9282 0x1ac6379856a8d5f 0x1ec2362c41908ad)) (q (w 0xb9c240839310ea 0x157c3d980790b6e 0xdca03cc0790b6e 0x24ac2214481852e) (w 0x1bb6193898c8d93 0xbd2379c84905bd 0x146a382c37110e6 0x263c1b9470f8796))) (q (q (w 0x1876250861c8fdb 0x1fbe26c834d0bfd 0x25a2402c11305fd 0x25742f348158942) (w 0xdfc15386ec904b 0x2dc25088169183 0x22262308888902f 0x173425088250855)) (q (w 0x2416041809691c7 0x10aa491c5630bf5 0x11942e3492b8942 0x251e30585c49283) (w 0x92c1b249538b6e 0x142c29a49778492 0x1c09449838b6e 0x183c444498d8012)))) (q (q (q (w 0x263e26f84529113 0x238a4cec11f0019 0x20a4215499f816e 0x16c39348298fce) (w 0xc74196824e9343 0x1a7e380869e863b 0x268e02880530601 0x14c24d2c3eb0ae5)) (q (w 0x11c0a549a78a16 0x53401182ea9353 0x13643f249ab81ba 0xdfc1ac831c935b) (w 0x26c6154831c935f 0x138428149b3935e 0x9e408b8220936b 0x17924dbc2fd05fe))) (q (q (w 0x182c2e549b98a8a 0xd7413c837e9377 0xa1a4dec3270dda 0x26f41ae82a70106) (w 0xbf2143c3270dda 0x23d43f349bd8432 0x225e13d8896937f 0x41426c89bf1359)) (q (w 0x26fe0248534935b 0x178a482c37b1209 0x270e21489c192ba 0x124e2c5b105d5) (w 0x128448b436386c6 0x272615486ec938f 0x1bb24e5c21d0601 0xd924e6c37f06b2))))) (q (q (q (q (w 0xd344104365861a 0xcee126833a939f 0xbf24e8c1f705d5 0x9f418049d38502) (w 0xda24eac2cf0606 0x16fc4de49d78ac6 0x276e2df830293b3 0xd9618189d506c9)) (q (w 0x273a4eec26105d5 0x1a6c34c49cf8942 0x1fbc47a84408d33 0x277e2e688f589b2) (w 0xd924f0c25b057d 0x1d224f1c9d51242 0x223214dc71b0536 0x12c04749e58c1e))) (q (q (w 0x103c47149e7808e 0xdfa4f5c0b713d3 0x3b24f6c1bf06ba 0xbf24f7c00b000e) (w 0x30c49549f1809e 0x20a620788289257 0x37c0a68025086d 0x235c3f149f38b4e)) (q (w 0x27d62e687ee91af 0xe1c1d489130d41 0x27d41a6886c9227 0x27364e489cc90db) (w 0x27de013826303f5 0x2522181c5bb0605 0x16ec2e249498b72 0x18ae2dc862a93f3)))) (q (q (q (w 0x25fa402c5bb1009 0x30c40a497f8b7e 0xa1e0dd8286902b 0x12490c9d51241) (w 0x186400246218c42 0x1630f80048c33 0x91a021c6330085 0x19b4123461f8cd6)) (q (w 0xc2e345830a848f 0xea2319c6ad0751 0x1ad41d4466b8d66 0xea635b83a88cdb) (w 0xc2a330c7110cc1 0x1b8c327430b8e0e 0x197e34d865e8c9f 0x18ca30fc6ff0c3d))) (q (q (w 0x1c0430c46338dfe 0x91e38082468c33 0x1aa2345c6fb0d41 0x1bbc351469b8df6) (w 0x1637780048d43 0x18d2335c6ef0cd5 0x1b5c31e46358dae 0x1a8e36b86bc8c7b)) (q (w 0x19b2310c6d70c41 0x1a3432c466d8dae 0x18de34686368cb3 0x11ea346c97f05f5) (w 0xb1c4b2447b8b46 0xb9416f81db0592 0x277401181fa8d53 0x41417846ad85d6))))))) (q (q (q (q (q (q (w 0x16fc29a46b3868e 0xbc235bc2170d6b 0x1b5e38c86bd8d12 0xbaa160c27b0581) (w 0x1bbe16786e383da 0xd1e3b583470f25 0x14c237dc80f0fcd 0x279c18046ff842e)) (q (w 0x23f2380c5c1024e 0x10ba383c4130822 0x2dc388c13f0ab2 0x22bc16f497f892a) (w 0x25a2457c8991096 0xa9c12747fb8ff6 0x3cc4b342b38566 0x22ae26388aa92d3))) (q (q (w 0x279e1fb83f90751 0x4fa4fdc22b05e9 0x132427849fd8166 0x139420f84b28993) (w 0x47405144b38bb2 0x3440ab82d30842 0x42c00286428147 0x2ac07e8362823b)) (q (w 0x190e09f813d0176 0x27fe07980ab0271 0x190c02c805706c5 0x13441d4464393fe) (w 0x279c27b84f50922 0x210c27849ff8c86 0x121c26388ab1403 0x281616682f09407)))) (q (q (q (w 0xd6c17f4a0781e6 0x28262e082cf024a 0x13c2505c4870851 0x1322506c487098e) (w 0x3c409c44c9890e 0x1fac21540f18156 0x1b6c36c884b1036 0x167c1784a0f89e2)) (q (w 0xd4c26986009423 0x285607384349427 0xbca50bc0a70c41 0x1d40474a198406) (w 0x282650487929437 0x4f250ec3f909ed 0x25a207bc05701ee 0x3e4178496981fa))) (q (q (w 0x288624984f6943f 0x1f0c511c5cd1371 0x17442f34a258f92 0xff431986b8944f) (w 0x9b413582f48d73 0x16405d813e84d7 0x10bc1c187069453 0x29c2544a2b8856)) (q (w 0x19ac4b386d50156 0x17542ff4a2d92ea 0xf642fd4a2f8686 0xdb2518c4d109ea) (w 0xf6c27a4a338686 0x28d6017800c87b7 0x25b21a0c34106d9 0x274215496d80ae))))) (q (q (q (q (w 0x9542f5409d8156 0x28e63278138946f 0x1daa35dc6bb07f9 0x17542fe4a099412) (w 0x15b41ce83f29477 0xfce27380850802 0x28f61da83b90fd1 0x28fe33686eb0aa1)) (q (w 0x28a407b80f112c9 0xa2c34c86510682 0xf5c32e49658522 0x13c42648a27147a) (w 0x1b1c372870d09ee 0x124c148828b12ca 0x1b9434c83728993 0x2906249896589e2))) (q (q (w 0x290e14582910ce1 0x29162b782190a61 0xd0651388390681 0xdb2523c69906d9) (w 0x28bc32e46f98df2 0x1934349836c945f 0x292e3108a429493 0x15c5158a470d8d)) (q (w 0xbc2526c0b700b2 0xc663fb881b0632 0x15aa527c3710d1e 0x1f4301863d0de2) (w 0xec10282010b3a 0x206c0b9845505e2 0x4f432486610fee 0x290201dc35301f2)))) (q (q (q (w 0x806269807d8992 0x150c2c584bf07a1 0x38c01683b100e6 0x107c00689070a5e) (w 0x116c20685af0842 0x29403c821d049e 0x2754490830106be 0x1dac09283f30606)) (q (w 0x1ef42e684930402 0x27e431586050f62 0xb3c4d085b909d6 0x11ec18885de80e7) (w 0x181422b85b5024e 0x16e44a4841908ba 0x193409c4311859e 0x1d5c0778693016e))) (q (q (w 0xd3419b836506da 0x1e843b582010f7a 0x6bc03a870087a3 0x2c00382b701da) (w 0xc041af8221049e 0x49418189d51242 0x143418887b107a2 0x16e4112812b00e6)) (q (w 0x1ce16787a11342 0x171c22689d51205 0x1dac03e87bd0c0a 0x1ec426187a10b72) (w 0x1d5a03ec0730c56 0xadc24a808f00ea 0x5dc052824f141e 0x248419e835f02ea)))))) (q (q (q (q (q (w 0x1f4092830313aa 0x1cc261862b0f62 0x1ce4d080550b72 0x10d421b83c90721) (w 0x1f600480d500eb 0x25220bac48512d5 0x5d40bbc7bd0c0a 0x1f400680e9086a)) (q (w 0x117422b845300a2 0x5d63c985b90832 0x1a241b8822b08a9 0xf6435c422b8d32) (w 0x13c427a8a130922 0x280c11586e50e32 0x15dc3b5834709a6 0x1442115c79300b6))) (q (q (w 0x1a442cf884b0ffa 0x8c4117837111d2 0x1f8a117c5cd0692 0x124c11742319402) (w 0x190c3fc8a06845f 0xade4ba83a912ce 0x1ee2188c4b30761 0xc441f983478a7a)) (q (w 0xecc2488a4d0eae 0x16426884c7056e 0xc461a489a100ae 0x12541d9c3370ead) (w 0x1a244fd837087a3 0x13c409786e50d32 0xc44097c3d1141e 0x8ac11787bd0692)))) (q (q (q (w 0x1e4c3db81750f62 0xdc45038a4a82eb 0x1c6434c86891466 0x5dc115c3490fc6) (w 0x1ec20bbc05900ae 0x8ac3de8177025e 0x1e4c0ba84c30692 0x1e8402b805900e6)) (q (w 0x1a4c326813480e7 0xd941b6875701de 0xd3410087bd066e 0x1ec43d085b90ed6) (w 0x292409f412f8c56 0xc0c490833d014a 0x1e4c09785b9024a 0x134c3bc412f8f42))) (q (q (w 0x5d62b78536826b 0x3dc0788a2912cd 0x10dc1e483b081e3 0x1cc09740f7886a) (w 0xbd41168370825f 0x1a4c32487f70692 0x115c077813d0c9a 0x5de20c85b908ba)) (q (w 0xdb2100c49b11c9 0x131c336422f929a 0x131c4ba431189a2 0x5dc3d8436589a2) (w 0x5de09780730f42 0xfce1c28383056d 0x178c05d854d056d 0x124c2e6871111ce))))) (q (q (q (q (w 0x280c28b80fd07e6 0x10de1d987bc856f 0x280c1f982b712fe 0x1c6215bc51701fa) (w 0xf64300844d948e 0xd2415b84d10896 0x283c05d822a856f 0xfcc4bf83b28457)) (q (w 0xf6c0b943f389a2 0x192432686610dba 0x283a0b9c0f9027a 0x17ba1edc495016e) (w 0x4f401d864d052e 0xeca01dc0f902e6 0xd2450183f307b6 0x1734116890882e7))) (q (q (w 0x80c0b987bd0926 0x282a0b9c349056e 0x5cc3db422d8822 0x4bc03981770f42) (w 0x1fdc40d845082e7 0x106422e843482ef 0x1d5c2e68200856f 0x3dc30280e70f7a)) (q (w 0x1dac27284e71292 0xec3d8845d0832 0x1e842bb84c30692 0xee0b9812f00e6) (w 0x13c405b8493086d 0x5dc32486d9027e 0x8aa07bc4c30692 0xd241ed84370926)))) (q (q (q (w 0x1e8407b82030986 0x1cc09781730076 0xa0c376403b930e 0x6ec14388c100e7) (w 0x4be24984f081ef 0x5ce15a82a9049d 0xec0bbc60d0b89 0x134c50442018b72)) (q (w 0x214450684f113fe 0x178c386870b0ca2 0x1ef42e6896f0926 0x1e7a115c7bb0f62) (w 0x18ac11542878926 0x1714100803b0c12 0x6a43d0403b8b72 0x80430689868403))) (q (q (w 0x3dc394403b8076 0xec2e242018eda 0xaac04a403b8b72 0x1a3c3fb82f08457) (w 0x152c33d8372856b 0x10de41c837287e7 0x87a18cc3490631 0x112e29a852f0502)) (q (w 0x1eaa228c349149d 0xda222ac7a90a7a 0x10aa23dc34d09a6 0x12fe27884b3909a) (w 0x132627888430bf5 0x145e15580830129 0x1eca2b5c3611379 0xf9c2b9403b8076))))))))) (q (q (q (q (q (q (q (q (w 0x15341c187e88b17 0xbca2f7c7fd1096 0x7c04a46038416 0x83c17e463d812e) (w 0xe1405d842e8c87 0x12d425583b08cf7 0x16e423185c68957 0x67424d88008dbb)) (q (w 0x1c0630685ca8de3 0x25404b801f00f5 0x1ee0d186e0803f 0x20a2370c6070b85) (w 0x16ec370471189b2 0x154c2fb477988d6 0x1fa62df89ca8f53 0x20e649487170bf9))) (q (q (w 0x1102426c047137d 0x1102472c6d90fea 0x239427848e78b36 0xa04296822091cb) (w 0x1940a648e980a6 0x171e30285c69213 0x253622b83e90745 0x17c0da81110295)) (q (w 0x51c022814c92ff 0x185434e83869343 0x1ffe3ff85ea8d3b 0x26f617589dd03f5) (w 0x26fe2ab81f30a35 0x272e29780790a61 0x14624fdc50b0a35 0x28062a189ff8a16)))) (q (q (q (w 0x28260418279011d 0x324e9c28313a5 0x28ce08d8a0b8242 0x260a22cc41908b1) (w 0x27c41814a41843a 0x13c24f8c2cf0b76 0x142c4e5491f923e 0x20b44924a478b6e)) (q (w 0x38c4e8482d8aa6 0x131420a88e49493 0x28dc1b94a4d8912 0x11c4239842a946f) (w 0x293e080844288e7 0xb7a528c50b0b69 0xd241784a53858a 0x28e651c867c94ab))) (q (q (w 0xb421a4a5785be 0x2d409c4a598866 0x29760d4813894b7 0x10ba30bc0b70c2d) (w 0x203a52fc0b7092a 0x1ea530c4cd0692 0x226c16f407b899a 0x133c0c688e494c7)) (q (w 0x68c4644a65820a 0x299e06182de9193 0x10e2534c1b7028d 0x1af43684a6b871a) (w 0x29b61ff85028d7b 0x115a537c4690b95 0xb7a538c5b908ba 0x29d62d08a738cee))))) (q (q (q (q (w 0x287a42ec46110b9 0x1ac0a24a1f858a 0x16dc2e14a77836a 0x1a444258a5e94f3) (w 0x29f62d382e694f7 0xdb253fc5a70b91 0xa5c1b84a81856a 0x2a1630785ca9507)) (q (w 0xd4c50f4a8788d6 0x114c0288456943f 0x2a2e2dc85c49513 0x16e420c845d1511) (w 0x118430585c29513 0x154c28d45c38b72 0x22461028890951b 0x8fa547c4cd10d1))) (q (q (w 0x69c4ad4a9180c6 0x225606d88949527 0xdb254ac19109e1 0x63c1b64a978336) (w 0x2a6e285851c9533 0x295254eca630859 0x2a7e0808a55858a 0x2052550c2670ab9)) (q (w 0x1bd42c348158b9a 0x7bc2fa851a9547 0x2a9e4228600954b 0x26620280770131) (w 0xdb2554c1d70a3d 0x107c22b4aab8346 0x2ab610b823c88af 0xbaa557c2170601)))) (q (q (q (w 0x16ec1734ab181c2 0x1b162e086c49567 0xbca55ac26303f1 0x17042af4ab79022) (w 0x237427688fa9573 0x13b61a485cd1186 0x21ea55dc3950d01 0xa9411f487b8542)) (q (w 0x16fc17e4abd8426 0xd3c1a8865c957f 0x124c2e688009583 0x2b0e01781f89003) (w 0x98628d851904c2 0x18142a985f70b56 0x2b1628586b68bef 0x2b1e16780e705d5))) (q (q (w 0x2b260d581970e3d 0xd8a23ec1a908f9 0x21da565c0b1018a 0xc341274acd8926) (w 0x2b460c38a5a959f 0xe6a466c5cd1199 0x133445a4ad387aa 0x24a43f34ad58692)) (q (w 0xf0c2ca4ad78d0e 0x126c4a24ad98722 0x2b7606e89d095b7 0x190a56fc40f13bd) (w 0x3a4371464386b2 0x7b4010823c8dc7 0x2b8e1ac88a095c3 0x11024d3c219134d)))))) (q (q (q (q (q (w 0x16c09f485f90be 0x253e4a7844095cb 0x17f2573c3f10ae5 0x1722574c3490d0a) (w 0x11942e54aeb88c2 0xb9c2d48ab095db 0x173426685fa95df 0x5d6109817495e3)) (q (w 0xe820ccc199027d 0x2bd62988af387d6 0x172a576c60f15d9 0x124450e4af788d6) (w 0x2be626684ee943b 0x27fa57dc46d110d 0xedc2544afd8862 0xf542cd88ec95ff))) (q (q (w 0x16fc4d34b019462 0x2c0e034814c934f 0x29c2582c02f071d 0x16dc4e54a718832) (w 0x15ae2df856a9397 0x294242ec5b910b9 0x18144164a518b6e 0x17be24e85ee905b)) (q (w 0xfca23dc19708f5 0x6741ed43f3852a 0x14cc2d2853687b7 0x1f620e807c8a67) (w 0x28f229bc4651151 0x12441d448a9893a 0x2cc50b4a3d890e 0x226e44d82e48167)))) (q (q (q (w 0x285e3fb87f5156d 0x146c1e4c3c91609 0x2ade2a9882d0a32 0xc3e09c830f0fcd) (w 0x1102582c4cd0881 0x85411e4b0781ea 0x6b40ae4b0980c6 0x10a20aec1810306)) (q (w 0xd8c34e83a9091a 0x40c16682f28307 0x12744bd84289617 0x31a4bdc7fd1096) (w 0x2422063c6150c7e 0xde4120490981ba 0xdfa586c1ed00d2 0xdec1204b0f90f6))) (q (q (w 0x902588c1ed161e 0xb44588437586ea 0x2c340f686e306ea 0xe4421c42d180d2) (w 0x1b8e548800c86eb 0x3211cc2110471 0xb443714a91821a 0xde411b814c8dc7)) (q (w 0x7bc03e86e2846f 0x8de0708469046e 0x18c43d8239049d 0xc9c18d82d3001a) (w 0x8e616880e105d6 0x7bc168807d0019 0x8e411a8149009e 0x8e411b846901c2))))) (q (q (q (q (w 0x1c7c0d0874c80fb 0x6340ca871c8293 0xfec3dd41498292 0x8de16284ec846b) (w 0x4040818107018d 0x8e64228922818f 0xd2416282b506d5 0xd4c08282f4856b)) (q (w 0x174c26a85fa85a3 0x13b6355839a86f3 0x1b8e26a84d70cb9 0xec23f8c2c70fe1) (w 0x10e2422c40307fe 0xedc2784b0d8b5e 0x16e42e343b789ea 0x2a661a68a988b8f))) (q (q (w 0x1f1a588c97703f9 0x1f1a589c7c90c0a 0x250a58ac74908d2 0xd3426988ad032e) (w 0x1884333820c962f 0x2c6633586d48ccf 0x5bc0b8803906c5 0x2fe05f8163015a)) (q (w 0x54c0b7803902e1 0x2fc57f80b11596 0xea431986590da6 0x13c427a83b707b2) (w 0x1a5c428868f0cc2 0x1f8c300819706da 0x134c2ff85d51156 0x197201ccb17069a)))) (q (q (q (w 0x249205fc6b90526 0x1ce43a581538b76 0x5be403830082c7 0x1bfa0b8c0bd1285) (w 0x15d42ca42938a16 0xd34226803887b3 0x18843314039832e 0x118437041e583ca)) (q (w 0x1756080830e8b2b 0x8ea32cc1dd05c1 0x14ca330c23f0046 0x4643624663930a) (w 0x18cc36984a48d8b 0xb7c00c81e4894b 0x186432041e585ba 0xbfc107892e8c67))) (q (q (w 0x2aba320c5bb05f6 0x40417846d38b7e 0x16fc14946ff858a 0x12602483a09157) (w 0x24be4ba869b0735 0x202a4c2c2051235 0x194409d480b8b9a 0x2bfe2a5865c955f)) (q (w 0x1112568c64f15a1 0xd8c2764b178202 0xc141c988c689db 0x2c6e016838e918f) (w 0x2c76179859f149d 0x2b0e28d8ac30a31 0x110206bc0d70289 0x13c4d44b1f8206))))))) (q (q (q (q (q (q (w 0x6a408084509353 0x29842224451899a 0x11841d04b21899a 0xd340c783709647) (w 0x215e42b836a964b 0xdc2593c49311a9 0x12342f14b298352 0x14c1d14b2b8b9e)) (q (w 0x204436b86008747 0x1334080834914c2 0x2cbe14a865c965b 0x79211bc205046d) (w 0x261416f82f10136 0x25544dc820b058a 0x18bc34485cd126e 0x202c38987fd0e32))) (q (q (w 0x14a447d41e58692 0x13345308b211022 0x23ee0808349165a 0x1b5a4dcc0db028d) (w 0x2c8640786d79022 0x2cc61a4810110d2 0xb7247bc8f71245 0x1a144054b3383ba)) (q (w 0x202c435836a966b 0x2c5e2668b16966f 0x17ea59cc2c705b9 0x1ba259dc4d10ad2) (w 0x46c069461f8c3e 0xea2069c41d05ae 0xd0c51d46e989ae 0x47604e811c967b)))) (q (q (q (w 0x13c427a848913cd 0x3d407f8362967f 0x2d0e2e885e49683 0x248a5a2c3f70cb9) (w 0x279c27a4b478b9a 0x2d2e0d4836c9693 0x2c723a8c49b0ea1 0xd60808037006a)) (q (w 0x2c761a583430ce1 0x35a4bdc40f12f5 0x41c4b340d780d2 0x246c11382dc969b) (w 0x1a64344862f06d6 0x2d3e012838e844f 0x2a0a4dcc1c31371 0x3144b34a838356))) (q (q (w 0x15c07f813a96a3 0xd8c1cc844296a7 0xf7c23b4b559682 0x1725abc4d7087e) (w 0x1b542534b59834a 0x2b4c21f4b5b8cd6 0x153e2a785e495a7 0x12b425cc4b90761)) (q (w 0x2d7e1a485fc96bb 0x4ec1ee80171225 0x5640bc4b618886 0x1f9c2398b6096c7) (w 0x103c215842d0776 0x2d860f082e488e7 0x4225acc03716b1 0x28f448986470006))))) (q (q (q (q (w 0x14d2084c4870776 0xd641274647843a 0x2d9e17f8b6586aa 0xea25b4c1d905c9) (w 0x18042ff83df0ba6 0x1b54350838687bf 0x25d2253c3bb094e 0x16822ffc49d091a)) (q (w 0x1a722ebc9630bae 0x1a76215842d0776 0x1682350c0271569 0x40c50245a18bf2) (w 0x7e22d0c2cd0b42 0x26c31945f98ab6 0x1d0c0df87328137 0x48417d46d5907a))) (q (q (w 0x28161a28670907b 0x184415d832713d9 0x7ac2ab851a956b 0x2db6077814696d7) (w 0x110a438c1b710e1 0x167416e4b6f806e 0x2dce035872696e3 0x1c725b8cb710bcd)) (q (w 0x1c7a5bac1ad036a 0x2dd65ba874d0382 0x23a5bbc1ef1535 0x5641274b798106) (w 0xd841af824e82b3 0x1c8a5bdc33306bf 0x38c006472387f6 0x2dfe3988b7d81a2)))) (q (q (q (w 0xb725c0c01d0d39 0xb5c36941e183c2 0x9a613483249707 0x20f25c2c217157d) (w 0x4440a24b87842a 0x21ec4f64b8980c6 0x8325c5c32f063e 0x159c2fe420d84e6)) (q (w 0x159e034800c84e7 0x2d6a450c3611141 0x174e1ca89230ba6 0x16fc56289a50525) (w 0x95e12b82dc8527 0x5f61af817d049d 0x1e843de83310ead 0x246c1068600971b))) (q (q (w 0x44c0dc8146841b 0x2bd657a8534971f 0x51a5c8c9a50a61 0x1d0a5c9c1c508d6) (w 0x278a5cac75d016e 0x2d9e16789dd16ce 0x277a321c6430dd9 0xeec5ad4b9781f6)) (q (w 0x1ec24a84b29733 0x182c4fc44b3881e 0x1c08b80ec9737 0xb3c3214b9d813e) (w 0xac4024823e8c87 0xa0c4d283eb049e 0x16c417d88070d6e 0x2e7e2dd830105aa)))))) (q (q (q (q (q (w 0x14c25d0c1eb10cd 0x15644044ba38ade 0x23922acc40f085a 0x2e9608284cf032e) (w 0x2d6a5d3c4070a09 0x29843f34ba98706 0x2eb60808bab899a 0x212c327892908e5)) (q (w 0x20ba5d7c6830d0e 0x146a417c0630222 0x11ac3704bb191e2 0x84c151823a8dc3) (w 0x2ed60d287269767 0x293a5dbc68305e1 0x24a409c813b16b2 0x1b425acc1010c9e))) (q (q (w 0x18142e54aaf955e 0x2dc0cd85589773 0x2eee05b83b28ab3 0x99c1e589470ab9) (w 0xbac28e851b0b52 0x23c24a3c1ef138a 0x23c628e851b005a 0x2ef62d285a905d6)) (q (w 0xd8c5ac8687140d 0xfdc1ca8840977f 0x152457f4bc18996 0x10434382f495ff) (w 0x66c30b8b59177e 0x109c1d48b5b0c6e 0x4042078383070a 0x2d6601a813a8c6f)))) (q (q (q (w 0x26ea5adc38f11fd 0x11ac4f24bbf88d6 0x1c4607d87109787 0x2f160f78bbd0b89) (w 0x216a31bc4d50c6d 0xdc4974bc783c6 0x4ec3f3844309ae 0xde207864b0d96)) (q (w 0xdc3f38b550dd1 0x212437f4037881e 0x14ca221c3490fe6 0x85c5cf46e98ac2) (w 0x2e7e2be85e49093 0x2f260808baf0dfd 0x1fd432788a708e5 0x1fcc239c6770cfa))) (q (q (w 0x2f3610b8af49797 0x2f2a320c35f0c81 0x169428e4bcb8202 0x2f464d1800c979f) (w 0xb7a5e9c0c30965 0x9e4111447388e6 0x187e30f855097ab 0x241a5b9cb730289)) (q (w 0x103c2e68af10af6 0x206c36d84ef0926 0x103c21586bf1096 0xe04500457b8926) (w 0x15ee266857a920f 0x28060d383fb09ed 0x2076468881d151d 0x2f32569cad309dd))))) (q (q (q (q (w 0x56c0b54bcd8b76 0x2f2e05e8bca97af 0x2bd25ecc66103f9 0x20dc2e54af58b6e) (w 0xe641ca88fc97b7 0x1ba61c986e897bb 0xb8434e801d0859 0x1aca5efc8991096)) (q (w 0xdc2359c4cf15ae 0x1aca56bc1ab053a 0x226416f46b3820a 0x2ea42154be1858a) (w 0x22644258a67085a 0x10ac00e84a69753 0x212c53382e1085a 0x103c17886831132))) (q (q (w 0xe145e344a7858a 0xabc151824e94cf 0xabe35e87e68547 0x1af60d5885515ad) (w 0x2b4c28482090bad 0x1fd436d82ef03c2 0x1afc42586890c5e 0x1af20f0c2c50d8e)) (q (w 0x14a4106420987f6 0x1fd440d86810c02 0x1a2430c89370cca 0x216c36386bf03c6) (w 0x41c1a4840f085a 0x10aa0f1cbab0206 0x2dbc09d41e183c2 0x83607f864b0d96)))) (q (q (q (w 0xbbe2168b990855 0x13541a48ba9176d 0x175e162840f09ae 0x82e105839910c1) (w 0x281229cc3a10a71 0xd745874665867e 0xc7e0db832f063e 0xcbe26a8349094d)) (q (w 0xb92253c29d13ad 0x226442588af1702 0x216e1b986910d7b 0x1b44430c62f0fe5) (w 0xcba49bc1010fce 0x6ac4ad45d78bae 0x291c38988b092b7 0x2952458c74517be))) (q (q (w 0x7841d449d78d12 0x259c1c186a7147a 0x299c0f1861906c6 0x41c1a484cd081e) (w 0x23a0f0cbab0206 0x24e45c64619835e 0x133c22086cb1096 0x1e8418f876b020a)) (q (w 0x1b1a18fc5e1081e 0x133e05e842b10c2 0x1fdc3fa85a1006d 0x19dc44c8509070a) (w 0x127c3f98bcb153a 0x2f4207875d099e 0xde26a8101058a 0xda1c2cb8b0ed5)))))))) (q (q (q (q (q (q (q (w 0xde26c83850662 0x1f5a105c1070415 0xfc418a4385927a 0x260a18ac57107de) (w 0xa04141828509d2 0x16ec3c9449f8ae6 0x1cda284c5c5099f 0xc5424f45a18656)) (q (w 0x127e579844a862b 0x156c4338a350a31 0xfbc43f817d02ae 0x44c285857107e2) (w 0xe84140898282af 0x26920abc1570ae6 0x87452082fb06c2 0x25c20abc11302ae))) (q (q (w 0x2abc3f3417d834e 0xe4c0ff89828d4f 0x13640c3830e8e6f 0xd4c157430f81f6) (w 0x2da435442af89b2 0x15c1fb8a2c90c3 0x239427a8a1d141a 0x194405d840f027a)) (q (w 0x1f9c3fa86d90da2 0x144c216487f899a 0x1b2c317884b1102 0x103c08087e70da2) (w 0x14f43be4971817a 0x28b62db87b8940b 0x10f4212831f08d9 0x172c3be879309d6)))) (q (q (q (w 0x16ec3048a2d0a7a 0xcac3c54a3d8a56 0x2f6c51eca3d155f 0x2adc3db4ad38c12) (w 0x2b5e2d2853f0f76 0x6841bf82b90e35 0x24e42d041a1830a 0x68427886db1096)) (q (w 0x1254532873306ba 0x13345d083310e62 0x169420787390e8a 0x1e2a0d0c6090b76) (w 0x1edc5e28793063e 0x28b456b877d0342 0x182429585bb084a 0x6863048bdb15a6))) (q (q (w 0x25c218fca2d0a55 0x2abc3048a05006e 0x16ec18f8a3d0f26 0x1e4a01bc1a10a56) (w 0x68401b85bb1796 0xde3d08aaf0a56 0x253a0d0c105055d 0x682157c1070406)) (q (w 0x17e428e431f858a 0xb5455f45a18a32 0x21ee43d823e8bf3 0xb9249ccb910a69) (w 0x142c13049718dee 0xf7e1ef88ec945b 0xf7a0b7c5bf02dd 0xd8c33b87f51036))))) (q (q (q (q (w 0xb142078a6705c2 0x13341a486fb0206 0x28f6302893c87bf 0x29963a3853d0e89) (w 0x299e3ea853d0fad 0x28f4569c3470f6d 0x2bce43588ac95af 0x9862a985a504c1)) (q (w 0x2492587c19b0eb9 0x146a130cad704c2 0x1ba212dcac304b6 0x9843be46e983fe) (w 0x103c44d842a84c3 0x2dbe130898695af 0x76401f862f0d51 0x2b5c47788290d8e))) (q (q (w 0x20a6266840f0856 0x1a32477cb6f0ef9 0x44c0a54ad786be 0x2e06348836a96df) (w 0xe961d2851307bd 0x1fb407f80f510b5 0xb1446743df881e 0x40c5ef8b808a27)) (q (w 0x2eac42dc1070fdb 0xdc20782c50692 0x1df43dd82990a12 0x1a9a467c50f006e) (w 0x11ca353c0ff00ae 0x1aa2239c2c901ea 0x8341b58b690696 0x1b1c42586990c5e)))) (q (q (q (w 0x8361ef819b05de 0x174c2d0850b0f71 0x1a741c083bb001e 0x19f4453842b085a) (w 0xdac21f834b10c2 0x1af434886cb0e26 0xa6428785e1081e 0xf7c0cd8473006e)) (q (w 0xdc28782990d4e 0x135c26a820c85df 0x103c3dd829905de 0x233c28780370bc2) (w 0x1bec15787ec841b 0xdc1a482c5081e 0xbbc42d832e85df 0x1de43c982c50692))) (q (q (w 0x1eec3da873d0532 0xdc2f0840f041a 0x98447788cf0a1e 0x15941cd420d8efa) (w 0x206c4c288ed0c02 0x1a3c35587f70fea 0xd24157836b1596 0xa644fc8793058a)) (q (w 0xdc266840f0f76 0x1a1444942af8efa 0x14fc3dc42ef930a 0x1df4239c7bb065f) (w 0xabc41b8a790ba7 0x836130820d017a 0xabe14c81a907bd 0x2d2218ac315148d)))))) (q (q (q (q (q (w 0x11ec3b543df8ce6 0x704523856102ae 0x82429f87270f72 0x1eec14c84cd087a) (w 0x55c52346a7806e 0xfc0848abb0f72 0x19dc3fa88ed0fce 0xb0c54e82df1052)) (q (w 0xd2c3b581ad100a 0xbb4353833d069a 0x1d5c266840f087a 0x1eec157873d17a6) (w 0x1ee2084c0370a1e 0xbbc0778185062a 0xd245d585130ed6 0x4243c982c50d66))) (q (q (w 0x13343be87bb0532 0x181c01b8367087a 0x26a084c6070f6a 0x1fd447687e7007e) (w 0x103c01c836b0d1e 0xa6426680c5017a 0x94011851c8137 0x16c416b8047001a)) (q (w 0x6b4402814505f6 0xcf41a6876b0226 0xbb43ab873d0136 0x30c05e80a5006e) (w 0x1ee40d683148137 0x2eac177876b01de 0x1e4c16286b30692 0x10f404d87570e7a)))) (q (q (q (w 0x2f4303803706ce 0x1eec3be84cd0186 0x83430387b50212 0x4f204dc26111de) (w 0x26c3c5410980ae 0x55e003849e8137 0xb72106c38f0b41 0x2bcc4a1426183b2)) (q (w 0x226445682de855f 0xdac34786911036 0xd2442b82de85df 0xa1429c4513858a) (w 0x1652043c089010e 0x117c36240898b72 0x117e1678adc850b 0x21a29cc5bf1489))) (q (q (w 0x1c1c0c1408784fe 0xc3e05b830e8307 0x2ada2cac33d1651 0x1cc2353c9250b4a) (w 0x12cc3ab46a9866e 0x1aae01b84b3866e 0x27e4359c6070f69 0x27e235ec09b0d56)) (q (w 0x20dc44346c58c0e 0x1fb629e87d48ef3 0x81410183bb125d 0x1fdc17a8559123a) (w 0x17541ee864909aa 0xecc0cd86171012 0x1e4c1a4840f0202 0x1a9c56943b3806e))))) (q (q (q (q (w 0x1ed21ddc425147a 0xdc2db86e10966 0x1eec1d9873d065e 0x1df404d86bd0776) (w 0x1af6303893c8767 0x10f42128afb0f25 0x1422414c12b0dc3 0x20a6414885b8c0e)) (q (w 0x1904430c2490649 0xe43b546418226 0x1d5c320c641115b 0xdc5e988290e7a) (w 0x1de43cb48cf8f26 0x23bc467878a91df 0x233e1d9885b1052 0x4045d585d7126d))) (q (q (w 0x175e01b85e10f16 0x13340f083a503c5 0x1d1a0f0cbab020e 0x22c448d88ed0a4e) (w 0x7845f086830d96 0xb141a48225081e 0x2eac0818107099a 0x1eec44987b883c7)) (q (w 0x2f8435383150e26 0x1dac0d681e10f6e 0x2f4c07781e30eae 0x109427584cd1756) (w 0xd241128367087a 0xdc16281a105da 0x20dc35985ca83c3 0x233c2eb81e103c7)))) (q (q (q (w 0x23ba0f0c78b0766 0xdc42d88290966 0xf7431b43a583c2 0x156430b85d5123a) (w 0x1edc19b87570336 0x2eac3da8607178a 0x103c21285e10202 0x12ce01b8349044a)) (q (w 0x24943dc853b0f75 0x12cc35581e28ab3 0x7861d981e1074a 0x78e2b2856309d9) (w 0xdb21d2c19b0271 0x21fc3a742af855e 0xcdc2f080b70ec6 0x133424a88e48767))) (q (q (w 0xcdc20783b30e62 0x68c0d487308767 0x3bc5ca83b30967 0x1d4c0638baa8767) (w 0x1cd2063c0b70176 0x278a2eac749125a 0x223430283370766 0xdc1b380a50b76)) (q (w 0xb6c19b80c68767 0x11b41d9873d006e 0x26c3da843d084a 0x1ec3ab40c783c2) (w 0x25cc22087f50db2 0x3bc19b840f087a 0xdc1b389e30226 0x1ed41d9c0a50b76))))))) (q (q (q (q (q (q (w 0x175e06381e10136 0x261c1ddc3bb0ef9 0xc5419746178efa 0x1eec1048727036a) (w 0x3bc1a483670ed6 0x1e4c1a486fb095e 0x1df401b84cd087a 0x175c3da83bb0c2e)) (q (w 0x229439e40c7818e 0x6ce0d98500862b 0xc521ddc3ff0a01 0x26c0f084af866e) (w 0x26e063860715ee 0x31e3ab80c30f15 0x4f2280c0fb11e9 0x1fdc3fa864d006a))) (q (q (w 0x1cf201ac68f0d26 0x29e22ebc1e11302 0xe6431946178c0a 0x8fc16a82a28c67) (w 0xf4c00642a385fa 0x169c2d480d71712 0x2eac2e281ad01de 0x2943da80c70ed6)) (q (w 0x175c0f08509063e 0x1e4a06bc0370136 0x26c3da80c70c82 0xf4e0f080370bae) (w 0x8240d680ef16e5 0x1eec3b584cd1756 0xd2405287b5018e 0x35c30283d3063e)))) (q (q (q (w 0xdc2eb809b03c2 0x181c57b409b8f16 0x180204dc5d70136 0x213c40d810703c6) (w 0x68c24a86d911ca 0x2eb43da40d780f6 0x82601b86e10e7a 0x213c40d85230c01)) (q (w 0x1d5c03d81a30db2 0x28f43dc833707a2 0x1ee2668037081e 0x1d5c06080af01ad) (w 0xd2403d87bb066e 0x1ed41d984cd0f26 0xdc04d81e1081e 0x2bdc39e40378412))) (q (q (w 0x181c04d81e11776 0xa3c3394037806e 0x16c417f407b852a 0xcf4300409b8b4a) (w 0x14cc2d88561060a 0x11041c980ef0a6a 0x16fc3fa881b11da 0x12433140af899a)) (q (w 0x306126856f157a 0x1ed206bc2830525 0x4e20f0c7b11282 0x22cc5944209901a) (w 0x3d451c82e08527 0x28c44c843b38592 0x2da4170859d07a7 0x194444c881b0dca))))) (q (q (q (q (w 0x175e0ee864b0c92 0xd0c44c8a4310c9 0x16431082af05ca 0x13342eb813f16a6) (w 0x15040d481dd0766 0x2c744518b688baf 0x6a41d982930c42 0xa4e02c8057099a)) (q (w 0x18de20b80f50411 0x7643108b1d05dd 0xa6402b80590526 0xa4e0d484cd0c6e) (w 0x14843be85d70f6d 0x181c4a042ef8f16 0x198e3e387d90c83 0x7863da860703c1))) (q (q (w 0x1aae3e186410fa9 0x16fc35585410cc5 0x19043c14663806e 0xdc17786630efe) (w 0x28f42ea85bf147a 0x14dc2eb879685df 0x1e643c387390f2a 0x148401b82ef0ef6)) (q (w 0x2da41bc83de85df 0x194444c881b0dca 0xd0c1a5864b0c92 0x13341498369027e) (w 0x17dc57e846c8527 0xa4a1efc6170aa6 0xf7c3dd82990352 0x10f42758a470ac2)))) (q (q (q (w 0xbbc2db803703c2 0xa4e39e878b0efa 0x1e84177c6091279 0x24f2149c29307bf) (w 0x1f1a2eac5e11056 0xac21d45d78a6e 0x2b5a015c38d0d86 0x2c0427a438d90c2)) (q (w 0x6041f280968bef 0x136447343e5810a 0x14435b46638fde 0x18b421f46ab979a) (w 0x9ee13d824e8c5b 0x9742d88abf061a 0x85c424823b0d56 0xa4c21e82e503ae))) (q (q (w 0x13343f580ae8d67 0x1aac2d882fd067a 0x85c2df843d1092 0x1acc33b86e19036) (w 0x16fc01b81e10526 0x1902149c7930f16 0x18244fc46b38b6e 0x1d3e14a8b1c8df7)) (q (w 0x15842998807118d 0x166c3f585fb067a 0x1fd42df84cd015e 0x7a455640af9036) (w 0x48408d800d06be 0x35e06b88aa8ef7 0x1d3e1b6874f06e5 0x1d3a1c8c3c30721)))))) (q (q (q (q (q (w 0x1ba442f47838c42 0x1e8a374cb17142e 0x94c1b947878d66 0x16dc0f0425385ca) (w 0x40452e81e1806e 0x1fdc52a47eb8526 0xa4c08087eb0c92 0x1fd440d86e88fd7)) (q (w 0x29cc374c4cd0202 0xdc3f587870f4e 0x5fa3c3c293058a 0x1ba4324415982b2) (w 0x1e1e177878682ff 0x1e243c7817f14b9 0x1e342db82ef0c82 0xdc14981010f0e))) (q (q (w 0xe241d8417f8e7a 0x4cc02b87828527 0x1e0a099c0a90172 0x2a405c80ff025a) (w 0x1e0e02882fa8c83 0x2b52084c0ff0211 0x1b843ae47878202 0x943bd47898ea6)) (q (w 0x2bd42d88b0d157e 0x85c3b88a330242 0x17543cb86631092 0x206c3fa86b3087a) (w 0x15844bc85328bab 0x1334222885f0726 0x206c3fa82250baa 0x3bc42487928a67)))) (q (q (q (w 0x14ce052843d0a66 0x2c422eac6b30f69 0x2afc3bd8aad131a 0x4f42d8850b00aa) (w 0x85c42481a90d56 0x3bc177843d0f42 0x19242ea87931092 0x14ce0bf843d0a66)) (q (w 0x1d741898789029d 0x1acc2998485097a 0x53e177817f016a 0x8fc15182890b29) (w 0x4f44ad80550e52 0x6a434786490db2 0x1f0405780ef099a 0x1b1410b88491626))) (q (q (w 0x53c3ca87a313f2 0x16dc01b85e1087a 0x11943da414f85de 0x86419287568547) (w 0x1df2057c0b5015e 0x6a409e87bb0266 0x2bc3d086490d1e 0x1d8c1c687768267)) (q (w 0xe3432087a0871b 0x1a3c09980ef01f6 0x5fc3c980b5015e 0xbbc51e81e1029e) (w 0x298434288b4815f 0x4ce266834914aa 0x2bc2ea810107be 0xdc35e87c0829f))))) (q (q (q (q (w 0x24ec3d1417f829e 0x4042db817f0266 0x1e2c01b814f015e 0x53e20a8440815f) (w 0x3220bfc0af0e79 0x2c7a064c6150c7e 0xa7439041e1882e 0x43c5c1429d8532)) (q (w 0xb064bb82c0871b 0x14ce3fa881105bd 0x2cca083c1071431 0x33c006459590ae) (w 0x67405a8a568bab 0x14ca30ac2c50202 0x4e432586491132 0x16cc17e4533816a))) (q (q (w 0x2b44343463f8b4e 0x602320c1050dfe 0x20c1f2817908fe 0xf961a9864082f3) (w 0x4fa23fc59f11d9 0x10c428c464192e2 0x2ee2331c553105a 0x17643d446b388d2)) (q (w 0x27fc2b684310526 0x10c630b8553148e 0x61e26c81870411 0x1bfa104c09f01d5) (w 0x11a444645d98de6 0x16841d5838e8c2f 0x1af614583708b43 0x41440786d71169)))) (q (q (q (w 0xd2c35e46c586a6 0x1b5e08087928d7b 0x1b1211ac2350e5d 0xa5433246c589b2) (w 0x12a2379c37306da 0x17c0a244a99632 0x1bfe02c89fc80bf 0x17de40d87f50bed)) (q (w 0xf5438a86cd11d9 0x1c8626684f51462 0x5e23bdc29106e5 0x103453541798556) (w 0x175606f85d48557 0x2d323c4c0190191 0x40452d478d8206 0x21ec1aa85f88f1f))) (q (q (w 0x18843c6860286ab 0x17e619f866512c6 0x1d5a20bc417160d 0xd1c3be4603952e) (w 0x23ec53088e6868f 0x1e4c3c6c4cd0202 0x1fbe0328a908fd7 0x25fc2ea814d028e)) (q (w 0x2684337480d836a 0x3a44e8466f829a 0x10c63028430901f 0x25aa408c0bd0271) (w 0x1792414c1a30936 0x123c064482b8a86 0x3264b389750bfe 0x206c3868b9f0bf9)))))))))) (q (q (q (q (w 0xb7c28986770c5e 0x1ba247c5cd058a 0x268c1d0406f8782 0x14d4180856d089e) (w 0x14c10f43c18a62 0x17a2029c5310a5e 0x30c25082df108e 0xc9c4e489ec843f)) (q (w 0x30c531892a8a27 0x17a601b87b28187 0x1f1207dc0fb030d 0x1b411f41878a7e) (w 0x137c536484f8cc2 0x13442b2860089bf 0x4f400981388c03 0x1fdc3268a0706c6))) (q (q (w 0x1c9a009c68f0d26 0x51c4d0876b0fde 0x2714361413d829a 0xa3c35c436383ee) (w 0x18344e6428d851a 0x1a34141816e8fdf 0x26ca42bc2490432 0x2cda42dc1c30c1a)) (q (w 0x27c09448618532 0x12060d2848090cb 0x147a43fc0251201 0xb7c0eb859d1056) (w 0xf0c1ec482b85ca 0xb142ec43c38756 0x8f4584856687b3 0x29e22b3c38d042e)))) (q (q (w 0x154c4fd45d98c16 0x12961df84a49127 0x29ba451c0b116a1 0xebc2ef48a58c12) (w 0x22c61a78a3a9157 0x10ea459c33d1695 0xf1427f443b896e 0x13fe0d28ae4878b)) (q (w 0x2a0245ac48d0bcd 0xa042b948c7858a 0x10e2140c5350a5e 0x10ea21cc485111e) (w 0x64c436443b88ce 0x1ff44998b3290db 0x1ff45b848cf9132 0x8e79132)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(9,1012731970720109119572107509766),(15,515044718053547161499015979150),(21,8449626720235536687237),(26,97019507005258390101475335),(27,16979255381),(28,53330676457503),(29,8412530502476195242009),(33,125730867955240634914242567),(36,117661570228361),(41,74357719596934550942761128),(47,5903647236803349586055),(55,9887945740058032709636),(57,131404593094837),(58,8412688192243149996164),(60,127006949040225),(61,1842034374364053553),(62,959372835650085017),(67,74357461319992923332534415),(68,16980386007),(76,72845344589573134576918664),(77,124807321936022),(78,12544200348019135275027),(81,968373436358566035),(87,9335092931777203462169),(89,1823973793681547270),(95,2271852729299684337512623165022254),(96,72846303991427043289301161),(97,4612068869479248314397),(99,98966516178965),(100,2535531480880623379406947543465988),(105,959367336615452819),(107,8855477612801408032937),(120,119996218156261733401092121),(123,1153027619626934417),(125,3210102781039282954260),(131,11437373169107428777991),(132,10330568516987066195975),(142,56494056015493838975226503056536420356),(151,12987070831177568526368),(153,3579060199205053571094),(154,1134993975838253151),(158,7969714099905477459984),(164,711654512695975969),(167,1540282755714834454),(169,16980517047),(171,609138741169542762573115752581),(172,549702807839382181699443204238),(174,4503234731298638596562915014361230),(175,544759509646406076895413289100),(177,1085451081401942040),(182,563003286044246048),(183,1071983717189468310),(184,25692072022792769515028505),(185,132504104681649),(186,9076883578782177681577),(187,16510755009),(188,40047537162667575893057693577821429896),(190,10330613552982870114321),(191,1139537711398584407),(193,6896328780477671077391603794493444),(195,1035944470111748137),(204,10330307299411780313096),(208,391859900516810783),(217,77379554490089513994674333),(240,1540282755446136851),(241,4169464099250867585028),(242,4612194981814492127285),(256,77379074744117759553290256),(260,6641530511650326749316),(261,3800421137435417001991),(262,626466879220458553219195666564),(271,37783433354946639397535773),(275,130868618329266607427567657),(277,72845455265533976401526924),(278,1531277205727518788),(279,4612235516959917588512),(280,4612122919274463871008),(282,1080943082923106385),(283,37782732329121247551463465),(284,36876406926330942429200416),(291,216057927548972),(297,96725429056282854917668884),(299,1387168612171005997),(301,8707894651362471190696),(304,1387137825644060713),(308,16979828783),(309,1396146124343336982),(313,1720442135448633391),(317,105015844151468),(320,9076879075184429613254),(322,999917329071923353),(323,9297978721614351212598),(326,27203819665191654117482543),(329,1031444175731146949),(333,8855121781692070961176),(334,756683909819277361),(337,14564368480),(341,8449599694784917708883),(343,3468280653921592279060),(345,106115355779217),(346,292764215906009110),(347,120960709206164),(352,8855301951524279926928),(360,1396163716931960863),(364,15200680120022244499481),(371,16510525593),(375,16980435137),(381,104465886920854),(385,104465887043734),(388,1270082716897075218),(389,15385134030717125541914),(391,391859898906026009),(392,222657614962764),(393,864776896871931929),(394,85772108210197),(396,1860038327513047062),(398,12953436317),(399,391859900516835359),(400,12148129949),(402,16979968157),(407,15435964457),(410,563003285909987360),(413,1135012670959091868),(416,4612100385331193577503),(419,15436415077),(426,8523265057398552051848),(430,106115691282591),(431,105015642783903),(433,1031441424804118661),(434,217709812637772),(436,4058707070319363227680),(442,68916889244808478203216004),(444,210014103625815),(450,140752521576544),(454,1040432130579177619),(456,125358352932996),(465,126457663250599),(466,10330469431197724491796),(468,224306412503116),(473,26296092093637178211598355),(475,1585320401457225760),(477,77379554490089513927573649),(480,609139345632452571537037738150),(481,72846488530924826143359150),(482,77379554490087315038904480),(483,77380550699847784177467564),(484,121510263562405),(488,1139510218037370965),(489,63477776509001441591300705135129624608),(492,3210012722242485690388),(493,3579091735398031007769),(495,16980435008),(498,3209981195944106106905),(505,4612194975767178092576),(523,1540282755445891091),(536,9335137995816192090209),(539,209461327560736),(540,7859258839086304116829),(541,8301994207652605010068),(545,3210116310531607797785),(549,74357461319984127709347974),(550,210560839303200),(552,3579060199205053530137),(554,1035953271506206761),(555,9076798003793396162710),(556,9076770979996407218326),(559,1031424932129742981),(569,16108011561),(571,210015110414430),(573,495449289687171103),(574,711652310518341665),(575,1540284404713701427),(576,1441187617638129681),(583,37783101119885884399198228),(591,609138741169542762573115752582),(594,32946770778245046251143196),(595,34155954856766561614823441),(596,37480131907821365579317276),(597,123709890928846),(599,1139510221728292885),(601,702645111263600673),(604,1013431426824650909),(605,14564368470),(607,29319919527918515347783700),(608,15503892633),(612,4501501003276764282912),(615,2023478),(623,77379554463065167384281233),(628,554661822473859659052858130574),(630,3763487110841554223108),(639,10330469437794794242065),(640,4501397412237050896409),(644,2097206),(648,940937193163791765516623454290),(649,9445818456957498335391),(651,72845455265533977341075596),(661,16980557888),(665,28412966733120985450618902),(667,16980386005),(668,1085494518957400239),(679,1711436586065633325),(684,139104731578469),(687,16510541977),(691,1040432130579267737),(693,1040432131183337631),(701,4612194978517433884692),(709,131957436063918),(714,30527775301251286213984297),(720,626466879220458554868463108228),(737,16175079639),(739,139104395919575),(745,16108011688),(746,117108257235078),(747,1139542662220480596),(748,132506655138008),(749,79172421296209),(750,9076816018191838306482),(756,16980295765),(759,1878069770868924493),(763,124834577819939200553312288),(764,421967250557140012251861602034232080875524),(767,1783494178157273166),(768,1720437186572705854),(769,1441237647028109337),(778,3579060193707361017881),(779,140751784042649),(780,53198602834803988945272968),(781,9224480046622218576019),(782,562996686222671901),(783,33853944789819433645621292),(784,222652312633348),(785,3318039),(786,77682782100701645718757512),(787,1108009767241474226),(788,1878069770264682516),(789,1761493),(790,4501501001627026997318),(791,3547445),(792,62870046267194771252543621),(793,2089303612203383391475212316983300),(794,3318025),(795,3468379716618840866835),(798,7674638256168252850309),(799,116011228913830),(800,1955517018993661739016),(801,1107991623487627433),(802,3514653),(803,9076838540037124972679),(806,3449113),(807,3514649),(808,3547417),(809,3219739),(812,11363649242107862130708),(813,2398355981899552555040),(814,3320765255823988736044),(815,3547421),(816,96768366002309),(817,9335137994716479168725),(818,1819489987813892140),(819,30829305680793252013326340),(821,220458121805900),(822,222657145061452),(823,7969880736940317376658),(824,222105241501740),(825,224854020571180),(828,228702781161504),(829,12544240884268098854917),(831,12953493532),(832,1540284404713824326),(834,3137847),(836,3547447),(837,3252549),(838,1040435979809554582),(844,3547457),(845,3252551),(846,841829452995864751357164568580),(847,3219781),(848,98967322140813),(849,3318097),(851,139104396026068),(852,1139510221727825944),(853,8523413693229625057431),(854,8412530547011919970441),(855,14020088513050473963612),(856,33854018585804027250196524),(857,139104395894937),(858,1040455772025577638),(859,1040455772025577641),(860,4132476041012858945552),(861,14610325754071686414352),(862,1441187618040913952),(864,1040454673587929240),(865,1031448573777313925),(866,5838921759),(868,1400667318371532822),(870,3449175),(871,1040449175895081057),(873,1040432131183288470),(874,869283245211238424),(875,100061396803607),(878,17181630617),(880,15238051037014668353623),(881,3505273228957730586668),(883,3416421),(884,15238050989730165088281),(886,12953493678),(887,824258248953725061),(888,37783433354953239218593817),(889,14906410425564845760544),(890,3481969),(891,2531609),(892,549490835948290080),(893,16980123831),(894,2629913),(895,10330361346456203501573),(896,16175005889),(898,19647332212727234408218646),(899,3136320334185749331972),(903,1031448573240713380),(904,3394592769461463490580),(912,106389973568538350619058208),(913,6715263423305535332406),(923,127008961519655),(935,1819630178901958688),(936,12987070831177568067609),(956,12281708568),(957,1441187617906696224),(961,896320791733649543),(963,115465033783040500491018265),(964,25388807397082652290990086),(966,3800466176181140906009),(967,84628017354219986402648089),(980,9445872513900143747292),(1008,12618036870511105556559),(1009,210015110283326),(1010,1720443783440949279),(1011,1540282755446382614),(1012,1040432131183132807),(1013,6715078766924048900121),(1014,1026943867255783465),(1015,1085473625350774944),(1016,1387155418434150425),(1017,1387155418165714969),(1018,3383639),(1019,3383607),(1020,2547993),(1021,563000536660877332),(1022,3416445),(1023,4612172460519632535584),(1024,4612172460519766794272),(1025,37783433323428041827393568),(1026,855784546461016217),(1027,130857387319462),(1028,10330568524683647590420),(1029,1720443784716410942),(1030,972894628171948177),(1031,1031441424804364421),(1032,10330559516384881221654),(1033,959353042293014660),(1034,68725181423645),(1035,12544348967910376710169),(1036,99516071190662),(1037,3383679),(1038,4612122918174616723511),(1039,68725785722942),(1040,563000536795168799),(1041,87421443301508),(1042,187475122143324),(1043,1387137825643929625),(1044,563003284097785885),(1045,114859317089171251877290004),(1046,139104396026076),(1047,8302007703608214364295),(1048,14563876948),(1049,14563311640),(1050,14563876960),(1051,14563409944),(1052,188574432346174),(1053,33854018585810625662386222),(1054,855784545655709831),(1055,65287639638491247896166430),(1056,29319919505397767626555414),(1057,3137889),(1058,123709689569425),(1059,3121461),(1060,1040449173949063318),(1061,3416405),(1062,1108012517093875847),(1063,6494015113552454615174),(1064,3514721),(1065,3579091739246523301920),(1066,1445708813008764960),(1067,127005875363990),(1068,3449173),(1069,1085473625350578329),(1070,1013428127752511638),(1071,14094852763866106617878),(1072,4612194981814492184617),(1073,29319845709414273399390228),(1074,7895918115861831000198),(1075,1139536614974136484),(1076,1720443783441031223),(1077,3137857),(1078,4612077867332318519313),(1079,4501500985682430394400),(1080,869283249036443676),(1081,2629943),(1082,563003285574426694),(1083,1878069770264944708),(1084,689132662241525788),(1085,869296994006646920),(1086,1441187618577842208),(1087,76171182140342293685936261),(1088,11363577185613537116185),(1089,117108257234996),(1090,84122639433780),(1091,1769655),(1092,15101255873),(1093,17181638742),(1094,17181638839),(1095,117110136283270),(1096,31133418915278655752429609),(1097,1139543212379906212),(1098,9335025395928627650713),(1099,105015844151461),(1100,3416373),(1101,187470289600532),(1102,14563876950),(1103,1071983718196240553),(1104,824254950418931862),(1105,1787975784867209222),(1106,139102516682905),(1107,3514709),(1108,14021056788617746849869),(1109,138555311120570),(1110,86867928686645),(1111,1878047778421514260),(1112,210014103363639),(1113,1441256890629103641),(1114,1711436586065551445),(1115,869290946692694152),(1116,85838345315523856779345932),(1117,968374537145335958),(1118,824242854582861956),(1119,100615582834820),(1120,9445602264933125587089),(1121,292764215704600608),(1122,37783433305389451108917273),(1123,2398355982999265476630),(1124,1441205211435032605),(1125,292764215905878036),(1126,208915598680093),(1127,15385147562958699012137),(1128,25502392412),(1129,106389051217826614903808017),(1130,563000536660877337),(1131,563017030879133758),(1132,623994626362140554120622637228),(1133,3121463),(1134,4612100385330925289510),(1135,1396151622304153638),(1136,62870636653085369849487502),(1137,562996688168656916),(1138,29319919527919614859411478),(1139,1878069770264682532),(1140,131404995559591),(1141,170982447726700),(1144,1031448573710205077),(1145,83023128215684),(1147,36876406926329292692013126),(1148,1892568),(1150,3320765255821304053764),(1151,9298240002969432588484),(1153,16980025518),(1154,636364051456536852373513052296),(1155,127008961830981),(1156,7969808679346279424133),(1157,194072191909980),(1158,4612235510914415722528),(1159,76171182104325592368906373),(1160,169328482099236),(1161,3689754181594427990020),(1162,100617461989524),(1163,563000536795111455),(1164,11363577184513824161817),(1165,1396149973036736550),(1167,4501442454832206561312),(1168,9076622342513382047892),(1169,1720442135448969310),(1170,16980558065),(1171,1724931989905834064),(1172,3514711),(1175,3763541157889266212870),(1176,226507784929372),(1178,208915598770268),(1180,9076879075184429351078),(1182,2097383),(1183,8855464076159572877366),(1184,140753998979285),(1185,2398355981899552522260),(1186,4612235510914550038560),(1187,9298190461171488071828),(1188,17181630677),(1189,16980435056),(1190,609136020532996765652402487430),(1191,28412966863738020437475350),(1192,28412966809694825110355993),(1193,16175128801),(1194,1711436586065731629),(1195,15503909077),(1196,1153027619291390109),(1198,3121493),(1199,4612172457770383466516),(1200,14021056788618216644628),(1201,217707194990636),(1202,3579091739246523187232),(1203,218254266122244),(1204,1787959290313760772),(1205,563000535318716448),(1206,10330424401798990340103),(1207,131956697178221),(1209,117658348167263),(1210,217709342736460),(1211,105565935476894),(1213,15385147574503235821645),(1214,9076653868811292082326),(1217,127008962560166),(1219,16107995177),(1220,17248952384),(1221,927853684095951003),(1222,963857191877664901),(1223,74357239914028594649227462),(1224,945823066384058867567972327468),(1225,1441214007527940128),(1226,106389641590200916993515552),(1227,14362091615),(1228,972894631594008597),(1229,117112149426308),(1230,968374535333134468),(1231,562996688168656921),(1232,972865490711117959),(1233,1107994922022486151),(1234,131957435981998),(1235,1071983720276615343),(1236,972869339471618183),(1237,7969808689242353901701),(1238,562997787881824287),(1239,9445602261084499345565),(1240,132504104607901),(1242,77379554463065167451390111),(1243,609136019573621941037767655577),(1244,7969952812676565639318),(1245,16175079640),(1246,8412530547011919970436),(1247,1085493419445756077),(1248,1535796200598241372),(1249,37783433354950489835978820),(1250,124806717800596),(1251,4612077878327904559133),(1252,132504104640689),(1253,130857387704417),(1254,9445818439364641202336),(1255,4612077878328575647773),(1256,1031423832416747653),(1257,1108016912255041711),(1258,1107986125795221654),(1259,1950094376470749206),(1260,1040435979809603759),(1261,1040435979809628310),(1262,99517749108884),(1263,4612077876679308206102),(1264,8855301943827497287845),(1265,9076662876011016405140),(1266,123709555220663),(1267,1837530776884428881),(1268,562997787881611284),(1269,562997787881611289),(1271,954848893111279751),(1272,104465887043719),(1273,9113664467040757555333),(1274,1720443782971269151),(1275,125355601207437),(1276,2097335),(1279,129757876101316),(1280,12987016787981905371153),(1281,436899197338763296),(1282,11275133029),(1283,1396149973036507155),(1284,52896666541324006669254792),(1285,824246153117843588),(1286,1585320401255964704),(1287,29319919527918514005606420),(1288,1396161518378606614),(1289,1720435537305067551),(1290,8117540287063797440669),(1291,15237433991081509568534),(1293,53199119357155448965939336),(1294,12987016787981436035104),(1295,1396146124611641369),(1296,12987070831176964505632),(1297,208915598811237),(1298,14020660528483910164564),(1299,208915598639163),(1300,10330559509787811454981),(1301,841829755485587614731245502468),(1302,1062976521021849768),(1303,945814603091556729632995000364),(1305,100615985488004),(1306,108312969494662),(1307,114859759342597481028755488),(1311,33853944789827131569438764),(1312,1040457421293019271),(1313,1819489987478298665),(1315,130857387728993),(1316,1031423832416821381),(1317,19647184611749197334495236),(1318,4612122917624860639254),(1319,12617964804669589348377),(1320,1126026915805282482),(1321,169328482099220),(1322,1396151622304178198),(1324,990910679573217413),(1327,12544222866020157857817),(1330,1035953268821663768),(1331,1035953273653952553),(1332,7969862721992052097172),(1335,17181614233),(1336,122060220833942),(1338,4501446951832146821140),(1339,6235715653377287422097),(1340,17181761752),(1341,11843246591219194896409),(1342,14295916697),(1343,1769683),(1344,2398355982999064150038),(1345,11806353092076256960529),(1346,15101264065),(1347,15101075609),(1348,122060220833927),(1349,2097367),(1350,1139543212245663908),(1351,14093875475599671697463),(1352,716156463525970052),(1353,12987016787982039588881),(1354,12986944728738600050713),(1355,1441187619047448601),(1356,175926222774297),(1357,127008962543780),(1359,11437373174605322559513),(1360,138554573168844),(1361,15680241429891399680048),(1362,9482765990501683732649),(1363,4058720597062372016160),(1364,129757741613093),(1365,1441205211435089949),(1367,16980123700),(1368,959366238378950809),(1369,14295687321),(1370,8892344059559182409887),(1372,14429905049),(1375,1040435979809603750),(1376,3320765255824324354092),(1377,8707894651362471149736),(1378,1040457421293019305),(1379,959367338091905181),(1380,711647912471830561),(1381,1842018980395655174),(1382,1878069770600489028),(1383,12819218604),(1385,15436906537),(1387,1040432130780553366),(1388,72846562344935363129507972),(1389,4612235510914549547037),(1391,4612077878328575647766),(1392,815244452427899013),(1393,869295345141883030),(1395,131957435777167),(1396,1400686561704026167),(1397,16510623959),(1398,15101239489),(1399,117110136406169),(1400,1720443784515035223),(1404,1585320401323090000),(1405,1008923978503741592),(1407,37783101318059662709833774),(1409,7969754636150751002757),(1410,1540284404713799702),(1413,1396163716931960851),(1415,8264843959344669401113),(1418,1080983215097413656),(1419,12618009843414642122777),(1421,116561924366485),(1422,222105711403052),(1424,14130629346659406372886),(1425,1013429226996031622),(1426,1441187618107940889),(1427,563003285439946777),(1428,11806353092076257017881),(1429,1711436585126027349),(1430,4058720593213074628633),(1431,279801652587471656092023791662),(1432,4612109404625479065625),(1433,1387164214124494889),(1434,1400688211173105726),(1435,4612194981814492184624),(1436,169328750534692),(1437,1720442134777831503),(1438,210014103412795),(1439,123323420671532149682978848),(1440,1842020078028251140),(1441,208915598770235),(1442,279803768650400363507559546924),(1443,1720443784716410974),(1445,1441205211435089945),(1447,116561924366473),(1449,10330568516986596392967),(1450,1012738319093439253095324467204),(1451,14094852772111974023247),(1452,6937351691901245574964989965533191),(1453,76171182104325592301797508),(1454,123709890871453),(1455,1720442135247331383),(1456,1387164214124453908),(1457,57430876234641815261855886),(1458,106115691372716),(1459,1107986125795016852),(1461,1085493419445690537),(1462,972865490711117847),(1463,7969817686545936883848),(1466,725163654659670032),(1467,1040457421158785193),(1468,53199193144132843315757192),(1469,860288146289713309),(1470,99516339626118),(1471,6678405983748827086872),(1474,1040435979809603753),(1475,855784545857036423),(1476,6235720160275651002503),(1479,8302007711304795758740),(1481,1013396238090027156),(1483,4612077876679308206105),(1485,16175079607),(1486,7822243731756700311687),(1489,9076883578784056729766),(1490,29319845718422571964620831),(1491,77380144799410672119316625),(1495,93997672215712058747043860),(1496,8449626715836214706308),(1497,1040427732532756625),(1498,79169199546393),(1500,16980517080),(1502,1112515016270454948),(1503,16175079577),(1504,34155954870289456265691158),(1505,123708011634841),(1506,1153047412916789417),(1508,247614305129878419112022188052),(1511,135805055565988),(1512,9076694401208206639236),(1514,1035927981732978822),(1515,66499000473372251483439244),(1516,68915413338628502156787877),(1518,31133160660864922755940356)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693003,get4 s2693003 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693003 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xece05481dd0765 0x5da476c49709ed 0x155428c48ef8b76 0xa9e153831c91eb) (w 0x16f429783ef08a5 0x16f41ce898e88a7 0x23ee1ee892e8b7b 0x13dc27883d707f9)) (q (w 0xff626d845687af 0x250a21dc0db0875 0x115e162819b016a 0x32443483e10bf9) (w 0x64056803d1036 0x250c54084a30d1e 0x230c4b5836d0cb6 0xd2422b85cd058a))) (q (q (w 0x10d4012899a8033 0x12dc21d89a1029a 0x16141b4403d838a 0x12445b40ad954e) (w 0xa04309857300f2 0x10d203cc3ef0b6e 0x1094242849b10f2 0x7161a48b368193)) (q (w 0x5ba1b6c283049d 0x10ee2278857134a 0xdb2075c00701d5 0xc342cc859704ce) (w 0x14741e5887e86db 0x12fa0f8c1f10a36 0x13ba22bc493081e 0x1f8a251c4931216)))) (q (q (q (w 0x26c44ac44bf9642 0x133408084be8b0b 0x4942e0845a8b2f 0x196e3f0865c8b33) (w 0x244a1fdc3fb11a5 0x64427a48798036 0xbe422d487f89a6 0x2141d8445b8b66)) (q (w 0x16ce458865c810b 0x170416b811f0601 0x2a244798a70916f 0x234e2698a949187) (w 0x2f5a075c00b01d5 0x230c15b44b18962 0x23ce20c845d14b2 0x2b6a480c3491505))) (q (q (w 0xa0c2b9491d8b9a 0xa41e6838e9257 0x1d5c06c873c925b 0xefc33649338f16) (w 0x17942f384d7163a 0x1c341bc84770bfa 0x173433b862f1036 0x17de26685f6926f)) (q (w 0x976186825d04f5 0x7b410b8ae11229 0xacc1ab8b6284f7 0x68c56d42b3835e) (w 0xeac1f188d886af 0xc8415281750182 0x1442060c5b70c56 0x1734419840f0926))))) (q (q (q (q (w 0x5d638987fd1096 0xc12288c1250da5 0x16fc10c89a70506 0xc3405089da91b3) (w 0x24ee08f83a08143 0x142c2df80a10c4d 0x99c28d40a1859e 0x93c0f9c1f304cf)) (q (w 0x189e050850b0432 0x7cc127893b11b1 0x189c35a853107d6 0x142c2df800b0142) (w 0x23c44e840a1859e 0x273c3ab462783ee 0x7ca478c7a10ed6 0x268c35a41f38a16))) (q (q (w 0xb3c28585bf043a 0x142c31380a1001a 0x23d41d84627859e 0xc5c2da841b0526) (w 0x14b41d08051060a 0x14e44df824f059e 0x15b42df86270a16 0xc5e0fb800c860b)) (q (w 0x1b0c006441b843a 0x106e10e841b0a5b 0x142c05083050a6a 0x14b2182c5bf0c4e) (w 0x14c2296c00d03ee 0x189c050850b0836 0x23644d2441b8b7e 0x14b410e86b500a2)))) (q (q (q (w 0x189c05082cf0a16 0xc1620d83050836 0x106e2df839f0c8d 0xec4191856d0ab9) (w 0x3451a838b0a36 0xc5c28e43238a16 0x7cc12785dd0646 0x16fc29a852f0432)) (q (w 0xc1420d80a1059e 0x17c42ae43178a16 0x93c2da82191746 0xe2c1d885dd083e) (w 0x340fb851d0a36 0x28416785bf03e6 0xc5c1ce850b0836 0xebc2b940a1860a))) (q (q (w 0x49c3f441f38bbe 0x1cfc01b8740860b 0x1dfc01b8780862f 0x1cac0c987708647) (w 0x1ef430e8756883f 0x103c061451d8f62 0x1f1c3ef87630fa2 0xf3c1e689fe8a5b)) (q (w 0x269412685de879b 0x1b4434c836a879f 0x177616a88968adb 0x6620e8c1d109bd) (w 0x4244b34199816a 0xf2444945f18dfe 0x4f21e4c55313fe 0x44402f413d9066)))))) (q (q (q (q (q (w 0xdac12a85e480bf 0x1f8c13b847684ab 0x6e42358b6e84ef 0x11de44d842c8373) (w 0x103c08086c905e9 0x189e30486dc8c3b 0x157a037c25900dd 0x6dc5c442598b72)) (q (w 0xd8e07483628abf 0xdb21cec39d08a5 0x1844289436d84ba 0xf0e1e583c288a7) (w 0xf0209ec12b0279 0xa3405f43c18b7e 0x239c2a18aa8817f 0x1ff41c084270bd6))) (q (q (w 0x109e5b28b84851b 0x10aa289c01d070d 0x6ca2dfc42910f2 0x1e2a0d9c4ad09ba) (w 0x7bc5d846118642 0x1ef2323c50b16ee 0x2843c546b5806e 0xcee124833a8d87)) (q (w 0x1b264fa886b1531 0x110236ec60b174d 0x132438a812d0d9a 0x132626685631246) (w 0x2c0a3bfcb6505f9 0x7bc5de40dd81ba 0x1eec29d85c90f6e 0x1e2c47c87b90c16)))) (q (q (q (w 0x14ec3db478188d6 0x1ee43c080e1128e 0x182c3dd846b11f2 0x32070c78b0c0e) (w 0x1e064d0814d0046 0xc0c3b5845f1045 0xcf41a687930f6e 0x1ee459b81c50a76)) (q (w 0x3843be829911f2 0x182c3d087bd0f76 0x1e2c235860f0c0e 0x2d7a070c46b0b96) (w 0x1fa60cd8349089a 0x1274246820511f5 0x41c1798a4f0882 0x212c3fb87f50856))) (q (q (w 0x404207864b0c92 0x28aa083c0bd058a 0x1a6c3db88a70bfe 0x22041cd89830cfa) (w 0x8a41c983dd0f72 0x293c22081ff040a 0x103c3fb87f505e6 0x4ec02c8b53058a)) (q (w 0x40401b87bd020e 0x2ebc585439b817a 0x220432c869d0452 0x1641cd86770d7e) (w 0x2f40838b530276 0x1ef4080840f058a 0x23ec2204107806e 0x24f2114c101149e))))) (q (q (q (q (w 0xbc41a487a10c1e 0x40417982050f72 0x4ac21e84250d82 0x40417982050f72) (w 0x11b447c87b88737 0xf76212812b087a 0x1e840d48a370bf1 0x2f418a878b0652)) (q (w 0x1ff421580bb0156 0x1b4436586991096 0x124c138812b081e 0x40417882f307ba) (w 0x2c143da80370f7a 0x9c608087b5081e 0xa8418e899f0ead 0x6843b581bf06fe))) (q (q (w 0x9c41a487a10c1e 0xbc419e839b0efa 0x40401b87bd081e 0x1d5c18a80fa8343) (w 0x1eec55a83290ed6 0x2f143dc87b70a76 0x103c212860f127a 0x20e452740fb8256)) (q (w 0x2cba138c5270a4a 0x1b2c2b6897b04d6 0x135426b83490202 0x2ec4af426b9662) (w 0x24bc2768549093a 0x1eec1358a4f0082 0x135413887b912a6 0xd2459882f509ae)))) (q (q (q (w 0x1ef420780fb0f42 0xb2c2ce8101006e 0x684162878b059a 0x114c49e85d28083) (w 0x1df4083878b0c1e 0x1b143b540fb8f42 0x26d207dc0fb0343 0x8aa135c4e1078a)) (q (w 0x2dac127422b880e 0xc82166c5b105aa 0xb3c5de82fd041e 0x16e4575439b83de) (w 0x14c42b08b5e878b 0x114e1d0828087bb 0x120e0ad84ad0905 0xf02256c6991201))) (q (q (w 0x10ec02443c1842e 0x221c35b887b07d6 0x85c2d882d5100e 0x194437285f68093) (w 0x14427444ed8c92 0xfac04382830742 0x1c5ad4087934a 0x142c140844b0756)) (q (w 0x14961ad880489d3 0x191a293c12b08d9 0x17a0f8c50b03e2 0xb3c45d405f836a) (w 0xd5610b83548adb 0x13141d489e711d9 0xe1a265cb3f0996 0x133413b45f98d5e))))))) (q (q (q (q (q (q (w 0x19660d48a2084ef 0x132a34dc4cd1661 0x81c009c8510026 0xa3c59487050d2e) (w 0x1a5a103c1a90202 0xd2009c1010026 0x1c645af40358202 0xbd430e86890a46)) (q (w 0xd24080840f04e2 0x148e2dc85c884e3 0xd340cb84d3123d 0x12b625687188d3b) (w 0x28ba357c5cd0d39 0x206c35e854f16ae 0x1b6434c87fd0fea 0x1afe2e686e50db6))) (q (q (w 0x10de14884370a9d 0x9de35e886b04ed 0x1a3c34b88510bed 0x124c20784288bef) (w 0x12b62568a8e8d83 0x125c27783b90bc5 0x88e02382228773 0xdfa382c9050dd9)) (q (w 0x1e2a402c60d1392 0xc6c3c546ed8dda 0x208e24a87c88637 0xa9e18e82a716f1) (w 0x9c241cc0d31415 0x15f451f48798b9a 0x17f41b585e507c2 0x206c348870d0fc6)))) (q (q (q (w 0xdae33b88990c5e 0x35e10b80d7157d 0x31a43dc2cf1561 0xdfc40282a9063a) (w 0x2d9a154c60d036e 0x29406389cd0282 0x216c2dd860d1062 0x229c38588cc818f)) (q (w 0x216c3ab80c70856 0x1ef424987bb081e 0x20c441a889d006e 0xdb4154842a818f) (w 0x128c38483f510b2 0x17344d6876b0bce 0x1eec306840f099a 0x227401b87bd0926))) (q (q (w 0x1e4a154c831106a 0x1eec38082a9018e 0xaa61be888c818f 0x5da1b6c7ef0f75) (w 0xf1a3f7c46d0b72 0x3ec15d8bc500e6 0x1fbc44487b3006e 0x183419383670f62)) (q (w 0x19fa039c73d100a 0x6442e6891f0936 0xcac3da89730f7a 0xcf4039846508ba) (w 0xc9c402835d0ed6 0x18343c985cb0e7a 0x3ee2948b1680e7 0x1e2c1b680730f75))))) (q (q (q (q (w 0x19ec5154073818e 0x124c215436d8926 0x14a60728812878f 0x28fa402c5cd11ad) (w 0x10542f282610772 0x1c0c33b86d9072a 0x40450b8951129e 0x1ec44a487b3099a)) (q (w 0x8142e682c5164e 0x1e4c30687b90a7a 0x1df403987bb11de 0x10562cb87b284c3) (w 0x1eec306893d04c1 0x209c37b819884c3 0xcf42dc84148333 0x98415d837f0b8a))) (q (q (w 0x1eec47787930c1a 0x1ecc30a875684c3 0x105649285b90662 0x1ef230ac96906c9) (w 0x23bc3c98261082a 0x31c39e80730f76 0x1dac2c2875684c3 0x103c18f87bd0186)) (q (w 0x11843d887b3006e 0x26ec162860d08ca 0x1cc3dd82610f6a 0x1cc477879280e7) (w 0x294c28440738f76 0x1eca130c0b50c1a 0x24943c985b90f1e 0x23343da431f82a6)))) (q (q (q (w 0x1c343c787b30b86 0x193c18f87bd0c5e 0x61413085090cfa 0x134c50742618c1a) (w 0x172c545846c863f 0xd4c25f44158c1a 0x1ecc4b987930202 0x1ef420a894913f2)) (q (w 0x6c43da876b0662 0x183413087570396 0x287a130c0c700e6 0x1e4a20ac6490fee) (w 0x133422b415382a6 0x1616249833488af 0x98606382610e79 0x1334472859b123d))) (q (q (w 0x6860d881a08def 0x17340d08adb0ead 0x13340c2832b0f7a 0x183428484650f6a) (w 0x1dac25087108343 0x72c0df8757062a 0x1ec423680370f7a 0x10f439e87010342)) (q (w 0x31c03982610f16 0x22244a487ee80e7 0x1cc30687b31116 0x6863dd8073818e) (w 0x1f920d8c4dd0905 0x28420dfca1f0d0a 0x20543e342618d12 0x140c23c85048657)))))) (q (q (q (q (q (w 0x11c02282fa88f3 0x1376194878a8907 0x169c20e812916cd 0x124c24d87588253) (w 0x140e3068572883b 0x2a6c28d83890ab9 0x2382342c1f90a16 0x9242c5857307e2)) (q (w 0xf261e4882c8e03 0xe3c28d81f71585 0xe841d588ff0aba 0x14c429782490436) (w 0xb7210dc50b00a6 0x1c5431786cd08fe 0xf2216ecaf10e32 0xb341e043c98862))) (q (q (w 0x2902166c50b0a72 0x28b21e0c21d0f06 0x142c4e582cd0b12 0x10c6443893d0142) (w 0x13ac23fc6131279 0x2122218c43106ce 0x7cc30d45398d56 0x92c124850b0b6e)) (q (w 0x2b0a2c4c0a10d0a 0x239c36d455d8aba 0x2b9c4e546ab89e2 0xf9c20447118a16) (w 0xf9c388809287cf 0xf9e275850b1396 0x221c562843b0a71 0x10ea204c50b042e)))) (q (q (q (w 0x176c2c3471191d2 0xcf41b886950dea 0xa7456b868d08fa 0xa7652883e70892) (w 0x219c2a185ed057e 0x28d401280290a36 0x24f41b389cb0ac2 0x13ac47c846d0836)) (q (w 0x1024050820d0012 0xa72014c50b0862 0x17b4350802313c2 0x27fc54d85430ab6) (w 0xfbc106845b0052 0x14d414082190756 0x23e449e846d0e22 0x272c2b084eb0b6e))) (q (q (w 0x102421883670a16 0xa63c987bb0142 0x219c2b981f50b41 0x1dbc0898ad710ae) (w 0xdc3e8829908f6 0x118c3d884090646 0x15840508029110e 0x1e4c218850b1396)) (q (w 0x186c015800c8053 0x92456185ed0be6 0x106c20c839d0ae6 0x284204845d1292) (w 0x1eca015c5b70a16 0x284218817f82fe 0x272c0148ab30056 0xf243c984310a16))))) (q (q (q (q (w 0x2942014c7930862 0x106c51a82d70842 0xb34443402b8a16 0xa601487a083eb) (w 0x32106c79311de 0xeac520890f0b12 0x18242858503134a 0xf041d0429d927a)) (q (w 0x8642b882831306 0xa7647c845d053a 0x260c1e0843b0741 0x23e410c85710506) (w 0x1b3a15fc50b1396 0xac13342cd8256 0x23fc12581f3059a 0xafc28183ab0aba))) (q (q (w 0x142c4e580a1053a 0x1e4c49e8609041a 0x12406b402b8052 0x35e55c873c8093) (w 0x35c211800916b5 0x157412581f30b6a 0x274c28183ab075e 0x12414e80a10b6e)) (q (w 0x24f4304850b1396 0xeac003845281af 0x2a6c47f826503f2 0x99628585b713fe) (w 0x5740c289731001 0x14d417c82f7028a 0x26941d783ef07e2 0x146c12485430a06)))) (q (q (q (w 0xbc01680250aba 0x272c05085b70716 0x12449e86090a16 0x15ca0a2c2d505ae) (w 0x2d6c45f83ab10ae 0x2842368265028a 0x12414e88f909d6 0x18243de850b1396)) (q (w 0x116a0a2c0d7127a 0x1c4429a828107de 0xac06b87b1028a 0xa447c8049053a) (w 0x142c2db89cb041a 0x183c3da40298f26 0x11843da402b927a 0xb9442385e48093))) (q (q (w 0x35e3d880bd0b9a 0xa40a2c04911f1 0x8362ce85e482bb 0x1c2c28d82df0a86) (w 0x1b1c45381d70c5e 0x2f4207842d08ee 0xa6c436873284cf 0x1db214dc7350e36)) (q (w 0x1d5414d82670d92 0x1ec40c0815f102a 0xbdc49e84fd09f6 0x97c2da809305f2) (w 0x92c211851b0bbe 0x1574004802f004a 0xe041c78b1b125a 0xebc1f183ed07d2)))))))) (q (q (q (q (q (q (q (w 0x119459182650756 0x87429780a10f16 0x24e28585b70a62 0x24c10ec6130709) (w 0x24e01588f90a42 0x23c214dc3eb1645 0x13ec3d8818102be 0xbe417b893d09fa)) (q (w 0x240f9842314a2 0x15745ad8b1b0496 0xeac1d783ef07e2 0x16dc29a82810432) (w 0x284132892d0a16 0xf2c2ae400988ca 0x244d282491586 0x874050850b04ca))) (q (q (w 0x1ef447c85210126 0x1e4c014815d0056 0x11fa004c15d0f66 0x23e4015800908d6) (w 0xdc3e540098052 0x5fc2358ab30f62 0x2840ae88f90012 0x1d52004c7930052)) (q (w 0x1e8c3b487a5061e 0x254c3da40938e76 0x1022004c0290012 0x263c9800903ea) (w 0x16c435b844f0a71 0x85c2db82fd05f6 0x28612e8029910e 0x25dc13183770129)))) (q (q (q (w 0x3408d8acf02bb 0x8ec11f804500da 0x27e410b80a10cc2 0x1b4c49583f10b16) (w 0xa0c4d286b70b62 0x9c318406d8052 0xd5411f800d0582 0x44c0a08143022e)) (q (w 0x1b4c0368567071a 0x162c1f886b70b62 0x85c141892b134a 0xb02036c029110e) (w 0xd5411f80270122 0x44c0a0814317a2 0x7ce10b8567071a 0x1dac3d88adf0f65))) (q (q (w 0x5a43de83750f42 0x7e00f8095066e 0x74c04ac3370c25 0x109c0fe801f09fa) (w 0x3408d809f02ba 0x284330823b109e 0x27e410b85b703e6 0xeac07785af0052)) (q (w 0x113c1d083ed07c6 0x5bc4038051110e 0x85c036889f0a62 0x2eca00fc0090b6e) (w 0xcb418e821317b2 0x1e4a036c6130572 0x105c2f8401f803e 0x2862a0877c813f))))) (q (q (q (q (w 0x261c3c2415d803e 0x7e00f800902ba 0x18bc385820d05bd 0x27920aec6c7114e) (w 0x20343bb416988ca 0x7c3dd416f8e5e 0x7ce1ac89d8803f 0x78a0fac03b0f15)) (q (w 0x1a0457887e7007e 0xd6c41e403f899a 0x7f64a9801e83c7 0x1ed2106c9250f79) (w 0x12e428241fd83fa 0x1afc390421988f2 0x3062b780c0843b 0x1ef2039c57700e5))) (q (q (w 0x1c4c1e9417f82fe 0xe5c310424b8db6 0xb94338865d0172 0x122412588991672) (w 0x251421b82771006 0x13342e681a90766 0x872131c78b03ba 0x2ce459986b10b3e)) (q (w 0x10dc401824b1132 0x9dc0ee826305ba 0x17340d489450912 0x263210ec4cd0f16) (w 0xc844f189bd0ad6 0x32125c2cf01ce 0x272c20d858d0cc2 0x22dc49e81fd003e)))) (q (q (q (w 0x262449e42638f26 0x2ae43c94265803e 0x2c9c0fa42778f66 0x9ec182800c853b) (w 0x1e4c10b88b7059e 0x14442d8826284f7 0x1e2c01c8b270e66 0x1e4c0fe821704f6)) (q (w 0xa743be421784ca 0x9dc3d982170e7a 0x1ec210bc1fd0012 0x85c3d982638c56) (w 0x9de30287bc842f 0x85c13dc01f127a 0xa434788b2842f 0x9943c981fd0dc2))) (q (q (w 0x1c4c4c84029842e 0x1df412888cf07aa 0x2b5c24988750946 0x130408987b11092) (w 0x1e4c2bb85210e7a 0x7c10b843d099a 0x1dac00487b70b9a 0x7f413d82650072)) (q (w 0xa410e877c853b 0x148416d87b7053a 0x7c0fe85770012 0xa613d821704ca) (w 0x2b1c19081e70181 0x13ac004846d0496 0x24f4306860503fa 0x7c2db87930b92)))))) (q (q (q (q (q (w 0x1a74089876a8013 0x20c406c849313c6 0x18341ab87570012 0x133421e8265127a) (w 0x9ec2e6821703fa 0xa43c587930b92 0x1d62004c01f0b6e 0x21ac3f1401f96fa)) (q (w 0x2d6411440299696 0x12343fb87f50c9e 0x235433b867d093a 0x103c08080bd0fe6) (w 0x5da060c0370f7a 0x9431241778b6e 0x17143238b77154a 0x53a012c50b0b6e))) (q (q (w 0xa8411d414f898a 0x117421941fd8426 0xe2455042178832 0x876285851b1536) (w 0x132c3398345040d 0x4c428833f0352 0x4e0d48697006a 0x784214801b007d)) (q (w 0x1c243fa881b10b2 0x206c1ee401b8e06 0x234446e870303fe 0xb9c39e40358b9a) (w 0x6a01fc7b10b6e 0x13342bd840f0926 0x2be44218af08037 0x6c2f185810af2)))) (q (q (q (w 0xfc24980090b9a 0x68417787bd0f66 0x81e54387b483c3 0x23e20f0c1e10e7a) (w 0xd242474229906e 0x996249881c8497 0x8a401f827b8012 0x23e444e81e10f42)) (q (w 0x1ef401b889c853b 0xa7601f88f9053a 0x1d040f0827b0e75 0x109414e83170e96) (w 0x1cf201fc229007e 0xfe01f81e184b2 0x24d2114c8890f69 0x9ee3fe8877120e))) (q (q (w 0x1542113c2c5044d 0x1bac121828b0b2a 0xefc1f0866d1076 0x179443485fd08e2) (w 0x89c386871911a2 0x1d8a113c2c50b9a 0x63448f424391c6 0x96a14ec4d306a6)) (q (w 0xd24113425b84be 0x97e3878a9a844f 0x1aba15fc1d71221 0x17a43de42c18926) (w 0x6a41a486f6859b 0x25bc378875685af 0x1d6c3f487a485ef 0x40416b42f98b9a))))) (q (q (q (q (w 0x86c0ab8b5a85af 0x93402941578a16 0xeb452883cf0bbe 0x142c0068b5b05a6) (w 0x16dc00482ed09d2 0x5ac038840a80a7 0x287447e416b9316 0x13445038a2912da)) (q (w 0xda43fb864d10a2 0x158434786930d2e 0xa645238a031652 0x1ec43da83490352) (w 0xfc3d0877d0f76 0x1cdc527424d8012 0x1c5434486cd05ea 0x4041a48b5f0e32))) (q (q (w 0x1c62182c009007e 0xd245af830504c2 0x986004803f0202 0xfc095895308d9) (w 0x142c12f430591f2 0xbe4130809284bf 0x108c52882e902be 0x97c0058181079e)) (q (w 0x158449583ad079a 0xa6c02883eb009a 0x1734274821b02ae 0x13ec27c87bd03e2) (w 0xc1449e860709fa 0x2417685b708da 0x23e43c5803f0256 0xbc2005c8f90092)))) (q (q (q (w 0xd242cf859b15d2 0x23e4293803e809b 0x153c32e4051828a 0x135c26a8b4304e6) (w 0x17bc38c85cd0692 0x10434186890ffa 0x1eec4b785410efa 0x254c004803f1662)) (q (w 0x1712049c7b30f42 0x16dc04987bd0c0e 0x51400580510f6e 0x2e47c82a30f62) (w 0x14629a80870a61 0x7dc12f8aa10a35 0x13a4223839f00a6 0x2e015800a80a7))) (q (q (w 0xbb42db805308d9 0x23e401f812b0012 0x142c0bb800b09d6 0xae3c5893d0c12) (w 0x1e2c0f7821d03e1 0x1ef434d87b280a7 0x23e401f800908ba 0x16dc49287b10016)) (q (w 0x24e0d087a10f76 0x1e2c01f803b0ef9 0x124c4b5403b8016 0xfc0d48009028b) (w 0x2c049894b0f7a 0x1e82049c1a10f42 0x1b643a8878b0cfe 0x2c266869b0dd2))))))) (q (q (q (q (q (q (w 0x1c120abc009007e 0xfd409b81bb00aa 0x280427b80fd0e4e 0x194442c885106da) (w 0x1dac38687090e16 0xa742f184d1016e 0x1edc17b87b1033a 0x2420e875712de)) (q (w 0x184c2e68053007e 0x13ac2db878b0b8a 0x178404985770016 0x14c194861280a7) (w 0x55c25d800b09d6 0x16dc3c585c511f2 0x14e04985770bc2 0x16fc4b68a290e0d))) (q (q (w 0x199459486930c9a 0x1b7a02ac1a90cda 0x28741fc85491546 0x1b1c34c8b28826f) (w 0x4dc33680550cca 0x1e840d4829907e6 0x12ec049877d0056 0x15842878009007e)) (q (w 0x2c029803b148e 0x270a02ac8f902ae 0x8cc34f8583070e 0x97c03f81d70c76) (w 0xfac02183b104ea 0x112c17a81910726 0x3f402b820312da 0xbb42db80310002)))) (q (q (q (w 0x291c285850f0012 0x55c029877d0076 0x173c208846f074e 0x19a4325868300aa) (w 0x24c01f86db1402 0x2ec0c140018016 0x20941e380318156 0xec287803f0002)) (q (w 0xe9c0ab80530016 0x602a85cf0822 0x1ff411689071655 0x2c02a80011096) (w 0x60ab80530076 0x55c029827b0075 0x1b6c26884ee8087 0x24c00083f70086))) (q (q (w 0x12ec3d840018016 0x10c24980008087 0x600588f902ae 0xa54147857f0b65) (w 0x287427b887d0c02 0x1a440d48349141a 0x16dc29587130db6 0x24c005803f0012)) (q (w 0x932029c0010f7a 0x2c275803b0056 0x1ef401b80930aee 0x132015c001084a) (w 0x10ac50783830c2a 0x158404a8315085e 0x15dc275812b1396 0x6a42db85c50126))))) (q (q (q (q (w 0xbbc3d083490016 0xfc33d878b0012 0x43de80531096 0x2940eb89c48077) (w 0x151c1c188630a2a 0x2a02026c50707f2 0x283c2cf836512d2 0xec02684af0856)) (q (w 0x1edc0d483490cf6 0xac17780250f42 0x24029884b0dce 0x2c3c5803f0256) (w 0x421287bd0126 0x1ef416b83de804b 0xfc00480250086 0x96000800b11f2))) (q (q (w 0x2652015cb2d0f41 0xc640d484510db2 0x404266802b0f42 0x2c1e880428057) (w 0xac3c588f9004a 0x2c01f800905de 0x600087bd0126 0x6a4005c34902e1)) (q (w 0x2bc02182c50f42 0xfc095800105b6 0xbbc23087b50012 0x416d85e102fe) (w 0x287a012c03f0256 0x23e2015c7190d12 0x66c00c4025804a 0x17345748a548077)))) (q (q (q (w 0x14e1a48a80809b 0x231202ac1a10f41 0x4400286570612 0x59407c80f301fa) (w 0x191409f81391172 0x209c24d867d0c9e 0x405a8009058a 0x1ef2002c03f033a)) (q (w 0x143de4011804a 0x7441d84057804a 0x11841fe860f04d6 0x1f043df876d0e52) (w 0x21743b5407f8f46 0x30c20687b30f6a 0x3e40c2819b00fe 0x66409d813f01de))) (q (q (w 0x19f432780b50b6e 0x9402b87bd104e 0xfc0048001058a 0x16c333891a80ff) (w 0x5540378245060e 0x5940b386390caa 0x3e407e813112d2 0x191433b87f7016a)) (q (w 0x16e16288270cfa 0x1e843db85450341 0x150c4ff805b074a 0x104c1c08017043e) (w 0x30c217859b0822 0x193c05a85210942 0xb14413867d114e 0x16e01f80090002)))))) (q (q (q (q (q (w 0x1efc444803b0f45 0x1ef403f805b0f82 0x24000802500ae 0x12ac4794057807e) (w 0x1dca02dc4190b7a 0x10cc3bb83891446 0x136c1d884b5143e 0x10642de805b09c2)) (q (w 0x1764000803f0012 0x183c01d87a480df 0x18bc386806f14f2 0xb1441386770fee) (w 0x15c000803f0012 0xee01287bd0f6a 0xec232845d0f95 0x143e9403b80ae))) (q (q (w 0x15c4ab803b004a 0x15e20a81388077 0x1be0008b27007d 0x84c1508bd903f9) (w 0x1bc3d8407f8492 0x1762037c01112ae 0x123c3dd409388c2 0x275a04ac349017a)) (q (w 0x2894117870d025a 0x1f0c3e38545091e 0x24c3d08349012a 0x1ef401f80090b9a) (w 0x24e1148001004a 0x6fc3b4824b0eed 0xadc26184e1014a 0x24c25b805b0bb2)))) (q (q (q (w 0x2400084610eae 0x8a401287bd007e 0x1c3412a405b8f6a 0x2264317836b0d22) (w 0x17343f9849d091a 0x18ac3e040938692 0x16dc3d380350126 0x1ef401f8009058a)) (q (w 0x143c1148001004a 0x23e201ac05b0a16 0xec037803508c2 0x14c3d040358f66) (w 0x41628465150a 0x2401f80350202 0x20243fc80408077 0x401d87b1017a))) (q (q (w 0xee01a803f0012 0x2a4c49e806d0e4d 0x9416d80050eae 0x1ba436c84cd0aee) (w 0x1ed40048001006a 0x143c01d8053807e 0x119447c405b8142 0x4e009899280db)) (q (w 0x1c34282491271 0x127c00082db004a 0x16dc2858035087a 0x286a037c00905da) (w 0x193c0be8727038e 0x7fc02582f30d0e 0x96c00987a100de 0x1c426868504a2))))) (q (q (q (q (w 0x145238757093e 0x41c3d8806d0f6a 0xb6c17685b7044a 0x10f40128001058a) (w 0x2401f80350202 0x16c3db850b0aee 0x13d44aa8b44800b 0xd3c38186d9076e)) (q (w 0x1ba4266859706a2 0xec3da8a4d0b9a 0xd408080050efa 0x1712002c009007e) (w 0x1fc18e40138c1e 0x23aa01dc00105b6 0xad454f804d0afa 0x4025c5cd0202))) (q (q (w 0x16e01f80350012 0x13c34282b31435 0x1bc003884d0102 0x1e843b58727093e) (w 0x6440d38a470eae 0x1b43da819d0352 0x1ec42a087b70a16 0xbb42db8225020e)) (q (w 0xfc004800105b6 0x15dc01a843d004a 0x562003c005030a 0x1e4380821307e2) (w 0x1440438281067a 0x1c9c2cb85c50572 0x291c3ab87a10ed6 0x6740d48191034e)))) (q (q (q (w 0xfc00485b709d6 0x61401a843d004a 0x12c3d0404f8a16 0x16dc02787b50026) (w 0xd4000803f0012 0x1c3be80050aee 0x250401d851c800b 0x16dc02d87a10c1e)) (q (w 0x240128001058a 0x14c00280070efa 0x1ef4003877d000a 0x1e840d08005804a) (w 0xfc00880350d36 0x95c2f240078012 0x4e34d87a08023 0x182c4a080c10f61))) (q (q (w 0x148400387bb0f6a 0x401f80090b6e 0x1ec2000c005006a 0x1630785cb08ca) (w 0x2852003c8870f25 0x2623284b714fe 0x14dc04485e90f61 0x27e41388792804b)) (q (w 0x15dc30581a10f42 0x13ac41b80010f72 0x1ecc01b87bd0b9a 0xd623287b108c2) (w 0x1ff445783811055 0xee38c87130c5e 0x152c489815d0859 0x46c00686e3001e))))))))) (q (q (q (q (q (q (q (q (w 0x141c53a82c70136 0xfe26b85cd081e 0x1a2c133851301ad 0x25d401f8b3d15fe) (w 0xd2c5c38b4709ae 0x127401d880b067a 0x158c05e88d5091a 0x1edc2078b970ed6)) (q (w 0x173413887930a76 0x2dec1cd403b8f62 0xfc01d878a807f 0x1d5c3db82710f26) (w 0x2e5c4f5853b0ed6 0x1ec420780010f72 0x2ebc020403b8b9a 0x1e4c3c58101017a))) (q (q (w 0x183c3db89f9178a 0xd43dd803b0f42 0x1ecc3d880370f7a 0x1194275883708c2) (w 0x1ee401a87bb0a76 0x7943de40358002 0x2a1c01287bb0f42 0x43dc80e1177e)) (q (w 0xfe01a88870f26 0x183c3d9803b0f41 0x172c3dd87bd0b72 0xd44dd80250b92) (w 0x180a012c03f0e7a 0xd2438c86990012 0x26ec3dd856316be 0x173400087b9006a)))) (q (q (q (w 0x1c01285370f7a 0x7940034009806a 0x43dc80090f16 0x1ef401a89bb0f76) (w 0x1e82004c0250a6e 0x2601a8009150a 0x26004803f0e79 0x9650f83531669)) (q (w 0x231a01ac53b0fa1 0x654279403b8692 0x103c264857a807f 0x10ca020c5cd0926) (w 0x249c5a3404b8722 0xae0158a12809f 0x1e2a028c4390f15 0x9b432d405381ce))) (q (q (w 0x2d2c1b9859f058e 0x1a5c16f82530912 0x193c44c86290fea 0x16e0d4864b0c92) (w 0x1e2a036c28d1599 0xc0c3c5406f81b2 0x16c24b862880f3 0x15243ff405b8c96)) (q (w 0xb4c3c5407f87f2 0x173c2448944810f 0x24e30589408113 0x256363870d12c1) (w 0x128404a865f02cd 0x2ae199878a8143 0x1e2a057c1e70f15 0xc9c3c540c185d6))))) (q (q (q (q (w 0x35e071878a8187 0x1e2a068c0d10f15 0x3543c540cd819a 0x366074878a81ab) (w 0x1e2a071c1ed0f15 0x7bc3c540e7859e 0x3ce16d81f881d3 0x1e2a07ec3370f15)) (q (w 0x24543c541079242 0x4c64ee878a825b 0x1e2a09bc9030f15 0x27543c5415793c6) (w 0x5764d5878a82b3 0x1e2a0afc9d10f15 0x28c3c541679182 0x5c6356878a8147))) (q (q (w 0x1e2a0bbc88f0f15 0x3dc3c5417f8402 0x6064f8878a81ef 0x1e2a0c1ca490f15) (w 0x2b1c3c541959032 0x6fe577878a8333 0x1e2a03ec07d0f15 0x117c3c541c79212)) (q (w 0x79e5b3878a83a3 0x1e2a0f6c6430f15 0x2ef43c541ef96fe 0x7de354878a83e3) (w 0x8220fcc3630f15 0x2df43c541fd85b6 0x3ae16d80ea8403 0x1e2a101c80f0f15)))) (q (q (q (w 0x15b43c540dd81ba 0x84e377878a8413 0x1e2a10dc87b0f15 0x4a43c5401f803e) (w 0x87650a878a8253 0x54216859f1231 0x43e24017802e 0xf6233803c843f)) (q (w 0x27a03fc49700fd 0x1a3c34987f50c9a 0x2aac3bd8b1c813f 0x68c3368975013e) (w 0x27e24c848b099a 0x4244b380b30c6d 0x1bfc1a18b1d12c6 0x13b4555877b0d7a))) (q (q (w 0x13340d1809f0bee 0x29e0538636813f 0x302059c59b06ad 0x1b43fd41098b52) (w 0x206c42f406d8926 0x158c42f42298fea 0x8b63fa881b099a 0x206c3fa84cd10bd)) (q (w 0x1c5c1bc84a8845f 0x239436c8929076e 0x13342b182290882 0x1c344aa42299782) (w 0x8ce2e6862f126e 0x62c4fa834d0899 0x15dc29085d2848b 0x9364f586b48497)))))) (q (q (q (q (q (w 0x244a129ca7b1191 0x10a421583b50176 0x95e13286b484ab 0xd1a12dc4e30775) (w 0x87a12fc0010012 0x3e402b42618a7a 0x228430840578322 0x28cc06b821281f3)) (q (w 0x18400640f981f2 0x179a0c8c77d00ce 0x173c45a42659332 0x118426f821884cf) (w 0x8660e4860b080e 0x208424288370db9 0x1d0c0e482190e82 0x86614387948393))) (q (q (w 0x9ae20e88230ec9 0x16605c80590c81 0x1e4006811b10c9 0xb1400542718302) (w 0x9043be400b8352 0x9d60b9837e84e7 0x302074c0e90ef9 0x8d2066c0cd010e)) (q (w 0xa743bb42358bb6 0x1d5a13dc79d0ec6 0x1ee2140c7b1092a 0x1edc00082878a76) (w 0xa3e12c87b2851b 0x9ea14ac6c10d69 0x1f643b185cd0936 0xa6600087b884f7)))) (q (q (q (w 0x12fa14dc00108e5 0x25cc3c9876b020a 0x1dc43628796820b 0x25cc135891e8547) (w 0xa8c14742b38b9a 0x1d740c4872a8547 0xfea0a4c1490ee2 0x10742e684cd1216)) (q (w 0xa3c53787590e52 0x62655787bd09ba 0x6260c48a6f0f81 0x179c251801b0e45) (w 0x81c24985cd099a 0x2abc3de828f0312 0x25cc40f4189950e 0x1dc2103c43d0926))) (q (q (w 0x81c3cb875d138e 0x45378186840f 0x63415941878efa 0x61c03e875902fe) (w 0x59c19e82070546 0x62404581cd01ee 0x1ef426e828f087a 0x412045ca87155e)) (q (w 0x3dc0b382a3067a 0x2abc3de828f087a 0x9d207bc1cd150e 0xc6c06187bb06ba) (w 0x2012082c1b70116 0x164c2a187b512e6 0x5cc1bf833d0506 0x41413d831b0dda))))) (q (q (q (q (w 0x10f4543808b09ba 0x22e55787bd051e 0x126c43886c50ea5 0x2abc3de84dd066a) (w 0x52404582a3051e 0x137454380f7020a 0x3de54382a28117 0x15dc000807d0ba5)) (q (w 0x1db42e6829c820b 0x59e20e87590f2a 0x6c40d89230f35 0x59c2e685e70e06) (w 0x13740008105083a 0x3dc4b98aaf0f7a 0x9ea00dc28f087a 0x1ef426e801b0c1a))) (q (q (w 0x6e0458a87155e 0x1df4045860d0535 0x29a406e8a9081ef 0x6c2af808b06fa) (w 0x34071824081bb 0x1ec2082c10d0286 0x41453b82350946 0x3dc03e855f01ba)) (q (w 0xa3c2e684cd0c1a 0x22c1bd8aaf0f7a 0x6e54387b50036 0x1df400681d10fd9) (w 0x1e40c081ed021e 0x2d940f987d70b76 0x6c07380c30dda 0x22e0a082a880fb)))) (q (q (q (w 0x22c04781490669 0x1dfc4db89f704fe 0x16ec096807902e2 0x2d9426e841d0a4a) (w 0x39c37681f30186 0xa3c55787bd0036 0x60445e407d80fa 0x2d9403e81d100f2)) (q (w 0x22fa03ec01b0186 0x1bb403e8ae30426 0x43c3c0407d8036 0x29bc03c846906fa) (w 0x30c03e8b650436 0x6e00d8bc30036 0x15ec3da407d910a 0x2a1c00d80a50d6a))) (q (q (w 0x6e063828f00fa 0x1b0203ec0630ef9 0x212c3fe86a50bf2 0xe6438983f91596) (w 0x103c47b8923009e 0x31426685cd0926 0x31c00d82990af6 0x13e1478a870f6a)) (q (w 0x1ad43d986270f79 0x22943de404f809e 0x1ec2045c04f0f62 0x8d401f404f809e) (w 0x1214035876b0e4e 0x19bc21a814d021a 0x1d5c0e189b901b6 0x16942d388cd0a32))))))) (q (q (q (q (q (q (w 0x1c5c2e487fd10a2 0x133457887b70e26 0x158c2bb804f08d2 0xa3c04585450a86) (w 0x12140258504807f 0x344178773122e 0x169c49f8075019e 0x183c4a0816913e6)) (q (w 0x13c23487d5039e 0x151412c87b30aee 0x135c560404b8116 0x206c4058b4706f2) (w 0x2664171408f8ac6 0x23c38186770bce 0x1e5c28d82c503ae 0x172430785a50b4e))) (q (q (w 0x1ecc02588870b96 0x15242a5803f04b2 0x13c234801b0a86 0x179200dc08b0b9a) (w 0x1dc201fc08b0e06 0x2bc441f8111150e 0x230c00687b300c6 0x22c1b380cf01be)) (q (w 0x1dc2025c04f08d2 0x51c006810d150a 0x4ac36a8b031342 0xa3a031c04f08d2) (w 0x130c0258063099a 0x6c01f881b168e 0x12e04585cd0ac6 0x1ecc44482850f2d)))) (q (q (q (w 0x12c26984d906a6 0x206c4058b470986 0x1734027801b007e 0x994529401b8116) (w 0x92a01fc8990ffa 0x6e06382990036 0x1df201ec0db0079 0x674486404b847a)) (q (w 0x43e7404f8936 0x1dc40c7874280c7 0x2c3c3a1408b88fa 0x19438f408f8966) (w 0x31e3a6800d033e 0x64c00680650e39 0x53408780c70316 0x1960c281471342))) (q (q (w 0x26a4063c5bb0601 0x1944418195173a 0x1960c280e708d6 0x44c0738047018d) (w 0x31e03281b900ca 0x6545c784eb1069 0x2e4a032c065018e 0x32063c06500de)) (q (w 0x43c0a180e702ba 0x31e0c280c7022e 0x1bc063846b0299 0x1f02032c18500ca) (w 0x1ef423489df081e 0x62c0cb875d01fa 0x44c077876b00ca 0x107a037c1190f66))))) (q (q (q (q (w 0x1bc0e340c79592 0x45c087800d018e 0x1be03281850226 0x1ed2063c5bb03cd) (w 0x4ac499406580ca 0x1bc03280c70346 0x1be0ac861080cb 0x33e38d81a90e55)) (q (w 0x3760d281ab0e85 0xbf2037c5bb00dd 0xd7c30880231412 0x35c09880c100e2) (w 0x33c0378a330b76 0x614073808b01ba 0x2d740b5406f80ca 0x18f411583ff0806))) (q (q (w 0x3404180d700e2 0x37e08d812104f2 0x57c03881710121 0x28cc42280f901ae) (w 0xbf431f85a30362 0x39c1b0808301be 0x63c3b540838c22 0x2460c2806f0106)) (q (w 0x1ef443081c90e91 0x1d1c275816103ee 0x1ccc3be834d0002 0x19403780830122) (w 0x260378009030a 0x57c1098a050e89 0x48408d81ef001a 0x40c987470e66)))) (q (q (q (w 0x58403280e70e36 0x260048bb50012 0x400682150ba5 0xc045cd80d101ae) (w 0x1bc07385bb018e 0x66c3ab40098012 0x26032873d0012 0x7a032c5750b21)) (q (w 0x205c35a401f82ee 0x20e06e80ce80df 0x1ad2048c8750d69 0x6f412d40c788ae) (w 0x35e09786b4819f 0x1dfa06ec97b0d69 0x161435a40df81ce 0x3e60dd82a681ef))) (q (q (w 0x4a2082c0bd1791 0x2ec00b410f8832 0x2ee156877c802f 0x1df2088c2b10ef9) (w 0x2bc3be411783d2 0x46e150877c815f 0x1df2094c2bb0ef9 0xa943be412f857a)) (q (w 0x1ae035877c8283 0x1df2034c0690ef9 0x1843be406780ce 0x38e071877c80c3) (w 0x1df20a1c20f0ef9 0x7ac3be41498422 0x57e10a877c82bb 0x1df20b3c23b0ef9)))))) (q (q (q (q (q (w 0x894110416b847e 0x5ce11281fa82e3 0x8a2079c22501e5 0x5417041778d6a) (w 0x3200ac0b90276 0xbec30d813b82be 0x5520bfc5bb0136 0x6c3d5415588ea)) (q (w 0x17aa0c0c0010e8e 0x4bc13941878926 0x62e4a684588313 0x62a0c6c0e9037d) (w 0x2f54025418b8832 0x17740b5418f84e6 0x93a0c9c2fb0602 0x158c11941b18286))) (q (q (w 0x6f6074812c836f 0x70e17e825d02cd 0x37a0c4c0670311 0x30e06186ed0286) (w 0x11c12780af04e5 0xbc07940af8292 0x37e074851e805f 0x146a057c0af02cd)) (q (w 0x32079c55b02ba 0x4ea034c07d00d2 0x82203ec193022e 0xea208bc15f024e) (w 0x2439c407b80f6 0xb2c18541278352 0x194c12381510ba2 0x59a09dc29f0cea)))) (q (q (q (w 0x152449a414983fe 0x5462ff826712ea 0xdfc0c9c11b0639 0x43403441c78396) (w 0xef430f410d829a 0x124c0c38acd144e 0x21404b414d8ffa 0xec2042c1af0132)) (q (w 0x4bc04c80850802 0x25e0928732810b 0x1d5a04cc3310f79 0xb1c4a141c9833a) (w 0x94416a81b0839b 0x25a0d8c2ff05f6 0x50c19240978232 0x1dac092833d05f6))) (q (q (w 0x118c08a814a8233 0x244a08ac1ad00d6 0x4543b5401d803a 0x21208ac73d0e4e) (w 0x2d8400e4085835e 0x7644c88af05ca 0x1244243865d0cf2 0x2c0f041cd839a)) (q (w 0x9a40e641cf8f26 0x4620e6c2af09a2 0x1cf405e81cd069a 0x45208cc1cf1572) (w 0x4640d581a9032e 0x466140811584c6 0xb9c0fe80eb0315 0x106422e82b714b2))))) (q (q (q (q (w 0x45400085b90232 0xfc38940eb890a 0xcf40d88b1c822b 0x62e24982628233) (w 0x1ef20cbc35f12f9 0x3ae075818b8316 0x139c272829315a5 0x1ec400088f3042e)) (q (w 0x12140758493115a 0x423980ea8363 0x2a340178518839b 0xbe2a987a90b56) (w 0x73e075853d0531 0x171c22e86a70f85 0x73c0d881cd0f7a 0xbe302802e839f))) (q (q (w 0x121419282490f6e 0x1094140853d0f7a 0x6c414c81cd039e 0x170c3e040eb81d6) (w 0x3ae07587b48363 0x73627f86fd0901 0x1dc2aa851700c9 0x3aa032c1af080a)) (q (w 0x50c0cb4077878a 0x26e04d82fb01e6 0x1e8c3d384930f5d 0x1e843048a8a81d7) (w 0x1ed20e7c07701e7 0x3e20c5c1cf0316 0x2d9207cc07100ce 0x62a05dc9af0176)))) (q (q (q (w 0x1de03b87a11112 0x87c3e380250f29 0x62e00d87a0804b 0x1d3c50e831109e1) (w 0x193c32886970dca 0x212c36d8a00839f 0x42c001809d00ba 0xe01986350c46)) (q (w 0x226442580170239 0xcc001874f0d22 0x6a40e7813f1022 0xd3418f4003817a) (w 0xe05e81a90006 0x52c0a380cb00d1 0xce22e87b0802f 0x10f439e800b0005))) (q (q (w 0x1ed403b80330f76 0x1ef2001c0f308c2 0x1dc3d8873d11aa 0xe14d800308ba) (w 0x2e0e580bb038d 0xe12c80030a45 0x9cc28f83c3169d 0x924088855702ba)) (q (w 0x17603987a08067 0x1a60b3822304e5 0x16e43d88b270419 0x2c9c3de40738c56) (w 0x1242e3409d8f62 0x23540d8404980e6 0x1cc31580490f7a 0xe03b80030e7a)))))))) (q (q (q (q (q (q (w 0x1f72024c0930f69 0x9640014073844e 0xe5426b88f68007 0x77c3658b5480ef) (w 0xb2459b8b1d003a 0x1fc416f82e500f6 0x19b420780bd036e 0x16c09c401d8752)) (q (w 0x1ee0d4853280b7 0xea02dc1a900b5 0x4409d40938202 0x9bc44c87fd0152) (w 0xad4026868307b2 0xb140808a9f0692 0x12942f240118b9a 0x292a026c5cd11a2))) (q (q (w 0x1bf40be40bb8686 0x64c4ac40cb8902 0x68c42a88c881e7 0x4461b081788217) (w 0x9b414881dd0299 0x214c4b286ab0db6 0x35e35a849301ae 0x243200cc19f0031)) (q (w 0x133411c411d8936 0x4743ad87630ec2 0xc11a87bd0b9a 0x1e3c3cd411d8002) (w 0x1e7209cc0010302 0x1cf209dc7490f1e 0x4ec09fc22d0dae 0x1b9436c86510272)))) (q (q (q (w 0x8d43ab84cd09ea 0x61400187b30f6a 0x47209cc1d506ce 0x4e43da81850df6) (w 0x2d402b411d83aa 0x40c0879b0eea 0x1e741f2877680af 0x1e4c015876a8273)) (q (w 0x15c39e81390ac6 0xc3d987b50eae 0x15e48e87568057 0x4741b381bb0055) (w 0x2d446587928057 0xac3ab87a10e7a 0x26c3db402b830a 0x14fc056853b067a))) (q (q (w 0x3bc3dc87bb0ac6 0x13342dd800100f6 0x74c08ec7a10e7a 0xac0c287570df6) (w 0xae3da80030f66 0xc3de899700ad 0x1ed4015818500af 0x4e655987928057)) (q (w 0x1ec40da82350216 0x13343d080390ed6 0xdc3da87570036 0x15c001802b0f66) (w 0x1e3a015c1850f6a 0x67409f87930c92 0x1eec37d810b8e7a 0x1daa09dc0010f72))))) (q (q (q (q (w 0x4ec3d08039023a 0x1eec39e819d0216 0xc3d987570f72 0x42e02b87b50002) (w 0x1d5c085819d0e79 0x129c09e410b8f6a 0x68c4658349014a 0xe400187b3099a)) (q (w 0x1ee43dd87b10272 0x1d5c00d87a1006e 0x15c00080030f66 0x1ed43ab87a10346) (w 0xae015810b0036 0x16201bc6170f61 0x3fc05d405783b6 0x1e8a02cc85312ca))) (q (q (w 0x1eca05dc73f0036 0x143d0410b8006 0x294c33e88a700de 0x9343ca4005816a) (w 0x42c002879115da 0x9343d840058056 0x1408587a102d2 0x6c39e40058056)) (q (w 0x1e4a002c7a1000a 0x42c0cd801b8126 0x14dc3d8406f800a 0x221a05ac7bd0d6a) (w 0x9343d8811d88ca 0x1be015806f0216 0x1ee43c981e50169 0x1ecc002802b0002)))) (q (q (q (w 0x13ac3bc413b8006 0x51e1618942827f 0x1bc015813f0275 0x1ef435a85d68277) (w 0x64122816e827f 0x178423582c50a5a 0x1ecc09d8749027e 0xac002800300de)) (q (w 0xcf40a383008033 0x17540cf8483008e 0x20345c7872f014a 0x9143bb81b90226) (w 0x1e7419585bb08d6 0x4ec3a4813f0032 0xc002806f0f66 0x1e82002c7570056))) (q (q (w 0x3200cc0050132 0x4840bb85290556 0x1dac069809b01de 0x584056833d069a) (w 0x13340d48563097a 0x14ec3db878d0f26 0x1ed43c687930b76 0x1ecc00280190532)) (q (w 0x225200cc7bd0006 0x1ad4419873d14fa 0xc00c80050f66 0x6b408680168033) (w 0x6600c87bc802f 0x64015c53f0531 0x11e35a87b08033 0x64001806f8f66)))))) (q (q (q (q (q (w 0x14dc3de40198f76 0x1ad43d880190133 0x78a00cc0030f66 0x26e069800d02be) (w 0x2c5c00a814f17b9 0x133420b82c50202 0x26e07c809a802b 0x1dac43f85810bc9)) (q (w 0x1c9c00a87930136 0x1b3442883b91526 0x1c5c328862f0ffa 0x2bc438c87130e2a) (w 0x158c2e684cd0f42 0x42c00282990f6a 0x133408540158032 0x2b630985088137))) (q (q (w 0x3e61b385e103ca 0x1eec00a80190532 0x36c00b40158536 0x36e0c5873c802f) (w 0x406d80f90f71 0x563dd80150032 0x1e8207cc60f038d 0x1f3a086c01515da)) (q (w 0x64000800303ca 0x2a7c46d804c8227 0x58459884d509ae 0x54089842509d6) (w 0x1c00c810d000a 0x1d1a003c01508ca 0x1ce2026c00103ca 0x1c01e804d023a)))) (q (q (q (w 0x5400c8005021a 0x13657687ac800f 0xec26a81a50021 0x4608086c91662) (w 0x13401e874902c2 0xec443879c8077 0x1c00187d108ca 0x11cc00c8005002a)) (q (w 0x1043d840078002 0x408587b90f6a 0x36c00ac0070032 0xf604e87b48077) (w 0x17c31782bf031d 0x544393870d00d6 0x188437987e10356 0x31445186910d96))) (q (q (w 0x1b43b580a50162 0xb145d2820b0ff6 0x2b4249840f05da 0x43d887b70e7a) (w 0xec1b380070bc2 0x543d987b50032 0xa6429d82990006 0x10fa00ac00108e6)) (q (w 0x1eea01dc4410c66 0x943b64015802a 0x6400280f30016 0x14fc00a860f000e) (w 0x43e280bb0f46 0x183c0054025800e 0x1e4c12f81048017 0x1e8407c800b067a))))) (q (q (q (w 0x54002810b01b6 0x1ec2002c29b004a 0x127400e4007800e 0x173403b88d5091a) (w 0x140038299081e 0x1e4a003c10b0032 0xa6427581e50ef2 0x6400a8005000e)) (q (w 0x12c404240058f76 0x285a003c06700e2 0x13343fa822f01f6 0x5602e80048017) (w 0x9cc088807d032d 0x1ed200cc191025e 0x1a2449487190f0e 0x42c00a8a9f0d0e))) (q (q (w 0xfc341401d8f26 0x962d38a9f0b9a 0x7600e80990f61 0xfe00a80930215) (w 0x7401f819b0021 0x42c00a80050aee 0x1e4a00ec9f90f26 0x7400a810b0886)) (q (w 0x6c085401d93f2 0x443cb401b802a 0x1ef400d81a90336 0x182c30280150aee) (w 0x460858005003a 0x6e00282770039 0x18842d6800f02fd 0x7c11905fe))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,231),(1,1761333),(2,1966133),(3,4888588125299687700515516302008360),(4,100609676443681),(5,124825391341386642757984278),(7,40878081494104269716600232340499873798),(8,100059115225113),(9,7084112727590042001433),(10,524341),(11,7969952793984867967016),(12,334877896587366113507680080250077701087272),(13,68173278019609),(14,140741045452825),(15,671110017394835484),(18,5010290026578845851340063830876185),(20,4612122919272651931673),(21,925737),(23,76473450452714095794102313),(24,6896328780477671077391604264378374),(25,8892366597350608969768),(26,1080981565226131542),(27,140749770530900),(28,53330676457503),(29,56826586140753354236428767221982052356),(30,1135030265627189273),(33,14563328084),(35,14228095063),(36,135256105197664),(37,91270472073256),(39,4612235510913609998361),(40,7859258839083149664308),(41,117108525670452),(42,917568),(43,238713322386694149),(44,132045178660471701334642648468165713084420),(45,2535556245424212743216733094068244),(46,1974336),(48,79723788034088),(49,14362132566),(50,5192893615155447346304168079106193),(52,8486322025807276703784),(54,15385615950514420883509),(55,14363033724),(57,623991297166989575137454891049),(58,8412688192243149996164),(60,104465886789684),(61,240188780588150949056281255958),(63,563012082338471968),(65,1008889889078911009),(66,72845824128356207287140392),(67,12013690932),(68,563003286044237856),(69,1008893188150665249),(71,1008892088639037473),(72,53332153114694),(74,1945623764675502100),(75,968374535332282392),(77,6510338101),(79,29319882611901371924062233),(80,4612068841989846761484),(81,968361341596360756),(83,3468379716619109343251),(85,11611119668),(87,6862981519123384008744),(89,4612122919273859915805),(90,15100510295),(95,277325772619590373231521382449),(96,97867541938228),(97,1107991623486570536),(99,436896998315261972),(100,534854480019500388186961190964),(101,3578961106817098366993),(102,90170222338100),(103,9445746396615620681873),(104,86321663205428),(105,959367336615452819),(106,117107988783156),(107,2271870064389575328509739653210144),(108,117107988668468),(109,524312),(110,1878068120661958733),(111,1062975419294580776),(112,15100747828),(113,90718635196456),(115,12282388532),(116,125905154768936),(117,9298167936027263213632),(120,119996218156261733401092121),(123,53332153114656),(126,16979828788),(131,9076622330418150146100),(132,135800693096500),(133,704565),(135,527426234324776652087630020660),(138,948327359946119280597844549685),(139,968374534258720808),(141,106114751782952),(147,5608247083309310836769),(148,132504104607784),(150,100616321007668),(152,97868145918004),(153,3579060199205053571094),(154,1134993975838253151),(155,16979968052),(156,14295441462),(158,5903647235699542048784),(160,132503030849576),(161,100617059360808),(162,4612122914324849549344),(164,96768029425703),(169,16980516918),(170,10404337488229109555218),(171,9076662876008936013876),(172,1107986125392363572),(175,100616522227752),(177,1085451081401942040),(179,96768164659240),(181,96768164429864),(182,563003286044246048),(184,1035923583015108649),(185,1026915284114505769),(186,115762653678034218692304920),(193,1031422181739896884),(195,1711436585126076501),(196,1085457679881642024),(198,1031441422924283944),(202,84122639843380),(203,9076622338665963839638),(204,959367336950997044),(208,1581168),(217,9445746396065931976861),(222,1031424929914322984),(223,117108995465268),(225,9076622340864584482856),(226,4612194981814492127280),(228,85768416796697),(230,292756517445337105),(232,1031424930250530868),(240,1761304),(243,1107986123714625588),(247,5608481308422950846488),(248,1112515016270315572),(250,8412152194057900466201),(252,125908376657972),(256,86321663098932),(257,1031441424602669108),(260,968374536339898420),(262,16510754940),(268,9298113876332685008950),(270,8117540287063797243956),(280,4612122919274463871008),(283,37782732329121247551463465),(289,72541305124040279639867412),(294,47834460299289),(297,29319587378427800590721049),(298,6896266881058039668117837739311129),(299,436896998315532343),(300,1761433),(302,1564849),(304,116555011227689),(309,1135023664799686749),(312,64684541936372975169208372),(313,96768030212136),(323,15435964517),(326,1867889),(330,1531277205459083332),(332,102),(333,1966121),(352,563003285440045087),(358,14362312789),(360,1396163716931960863),(364,15200680120022244499481),(366,37782990583550375119724580),(371,16510525593),(393,864776896871931929),(394,85772108210197),(397,12953542708),(407,15435964457),(410,563003285909987360),(413,138551351435420),(416,4612100385331193577503),(427,4612235510914549817373),(431,105015642783903),(465,126457663250599),(468,224306412503116),(482,1843415),(491,871611341558262914637088686096),(493,3579091735398031007769),(526,954848891298914397),(545,3210116310531607797785),(554,1035953271506206761),(569,16108011561),(577,104465886683271),(593,4612235510914549981264),(598,37782510923156366763040785),(607,4612109404625277739030),(615,2023478),(622,12953296948),(640,4501397412237050896409),(667,16980386005),(684,139104731578469),(715,4612122915424159850521),(716,8191322758108935544991),(737,16175079639),(767,1783494178157273166),(776,11678228532),(780,53198602834803988945272968),(782,26297272838396777641328665),(784,222652312633348),(789,1761493),(790,4501501001627026997318),(806,3449113),(808,3547417),(812,106390084249001693230407705),(815,3547421),(817,9335137994716479168725),(821,220458121805900),(824,222105241501740),(836,3547447),(844,3547457),(845,4612122915424361177113),(849,3318097),(851,139104396026068),(855,563003285909807135),(857,139104395894937),(858,8322211925),(860,4132476041012858945552),(861,14610325754071686414352),(865,127008962437172),(868,562997786539450393),(886,12953436212),(892,549490835948290080),(964,25388807397082652290990086),(966,3800466176181140906009),(1013,6715078766924048900121),(1019,3383607),(1021,563000536660877332),(1022,3416445),(1026,68726725263422),(1037,3383679),(1038,4612122918174616723511),(1044,563003284097785885),(1049,14563311640),(1052,7859137221553789526148),(1056,29319919505397767626555414),(1061,3416405),(1064,3514721),(1068,3449173),(1076,1720443783441031223),(1079,4501500985682430394400),(1081,2629943),(1084,37782732284096247065141273),(1089,117108257234996),(1091,1769655),(1096,31133418915278655752429609),(1100,3416373),(1105,1787975784867209222),(1108,14021056788617746849869),(1109,138555311120570),(1112,210014103363639),(1124,1441205211435032605),(1129,1585320401322631193),(1135,1396151622304153638),(1137,562996688168656916),(1138,29319919527919614859411478),(1143,16174817463),(1158,4612235510914415722528),(1160,169328482099236),(1170,16980558065),(1172,3514711),(1176,226507784929372),(1184,140753998979285),(1198,3121493),(1201,217707194990636),(1205,563000535318716448),(1222,963857191877664901),(1230,968374535333134468),(1245,16175079640),(1248,1535796200598241372),(1257,1108016912255041711),(1268,562997787881611284),(1271,954848893111279751),(1276,2097335),(1289,1720435537305067551),(1305,100615985488004),(1313,1819489987478298665),(1327,12544222866020157857817),(1330,1035953268821663768),(1331,1035953273653952553),(1335,17181614233),(1349,2097367),(1350,1139543212245663908),(1351,14093875475599671697463),(1355,1441187619047448601),(1360,138554573168844),(1367,16980123700),(1369,14295687321),(1372,14429905049),(1388,72846562344935363129507972),(1405,1008923978503741592),(1418,1080983215097413656),(1426,1441187618107940889),(1427,563003285439946777),(1437,1720442134777831503),(1440,1842020078028251140),(1443,1720443784716410974),(1462,972865490711117847),(1466,725163654659670032),(1495,93997672215712058747043860),(1500,16980517080),(1503,16175079577),(1511,135805055565988),(1518,31133160660864922755940356)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693003 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1c5c1b98b3b017d 0x111436889290d32 0x2e40548bdd1082 0x125c04485cd00b6) (w 0x13340148343066a 0x3d407f800e807f 0x16ec2bb803f01de 0xcf400280110532)) (q (w 0x5400d84cd0052 0x6c59387b10216 0x1400e860b0f6a 0x28cc0728006801f) (w 0x20c01e80d30032 0x3c0c2808f0116 0x181400a812b0006 0x16ec002801d0c16))) (q (q (w 0x1fac08540078022 0x1ed2007c0150532 0x1ad43de87b10a6e 0x250401287928023) (w 0x443da860b08ca 0x140858015001e 0x1e4c22187b0801f 0x3e0858015001e)) (q (w 0x1425e8339005d 0x27c02b80588023 0x13340d4807b014e 0x1edc00887568033) (w 0x15a416e4011800e 0x19c45ee83a903b2 0xd0c24b8b410c42 0x15c07a80ff0696)))) (q (q (q (w 0xfc01483350112 0x6e26681a90f7a 0x6414c853d0021 0x6c0858007002a) (w 0xa6400380050aee 0x1402480150216 0x1ad2007c00f0b76 0x42c00787a3164e)) (q (w 0x4600285770342 0x35c007c00f0f61 0x133400285770352 0x460858011000e) (w 0x101c03281b30761 0x1c9c3db860b019e 0x43da87570ed6 0x15a41ca862c8033))) (q (q (w 0x14f400c401b89ae 0x14044718011000a 0x2f43fd8485039a 0x173400a8299000e) (w 0x42c007840f0d6a 0x169433185ca800f 0x1e24488400f8b8a 0x1d4a008c2c505be)) (q (w 0x173408a4017802e 0x2ee43de401990d2 0x169c00c401d800a 0x26c00e80150b92) (w 0x5a00cc0071066 0x1734559876706ae 0x7400c873d0072 0x1c41980150136))))) (q (q (q (q (w 0x1c39e40178f62 0x1a3c46480108033 0x40c34187f71132 0x224409988df0732) (w 0xc00387b3058a 0x5414c8017040a 0x181401b87928023 0x7600280110032)) (q (w 0x4400e8ab30f3d 0x403940118032 0x5411b80050aee 0x4e400c401d8bc2) (w 0x1ec400b8011003a 0x1ed45df873c8023 0x460088005000e 0x153414a895d030d))) (q (q (w 0xea00bc6b50706 0x95c01c84cd0d96 0xa6420787b700da 0x124c3fd80c50162) (w 0xc00387b30d6a 0x1e3da80150022 0x1fec0d588a30d75 0x6c07b83990946)) (q (w 0x15dc2e68091099a 0x5c35a8493081e 0x1c00287b5002a 0xa6400187b30022) (w 0x145df80188007 0x13442fd40038006 0xc0c640058aca 0x1c359829a800f)))) (q (q (q (w 0x5639e80118f7a 0x2aba00bcaaf0f41 0x181400740198006 0x4dc13e81c2801f) (w 0x16ec07381bd04e2 0x5a00ec00301d2 0x1ee43da87930f1a 0x7e400e80030002)) (q (w 0x18ac3d980150022 0x4600187bd0a6e 0x563dc87eb0f69 0x1ef4008800f0535) (w 0x21c06a80c0801f 0x97424140118006 0x5e0af81670096 0x3a40088203001a))) (q (q (w 0x1a200ec00301ce 0xe2419d8aa10b1e 0x4245e7851b00a6 0x3a42e485cb0b4a) (w 0xc000800f0bc2 0xa631587b2804b 0x172c1bd831b015d 0x46c057402f8006)) (q (w 0x1cf201bc31b0dda 0x400a4007800e 0x9423280070052 0x2dd409e400786ce) (w 0xe610282d10e7a 0x1cb40e08b6d097d 0x58402980390e8e 0x12b41a48001084a)))))) (q (q (q (q (q (w 0x2a3c38c8689099a 0x20a43ab40398006 0x87201cc0390077 0x1ed201ec003096e) (w 0xf201fc0391376 0x400a80490b4e 0x3c003803f0b2e 0x2a5a01ec3490052)) (q (w 0x8143ab82f510e6 0xfc01e87b90202 0x3c00380010052 0x54419403d8692) (w 0x4212803d08ca 0xa6c003403d8052 0x36c003c793007a 0x1d5c00582d8807b))) (q (q (w 0x1c00787a109ba 0xc014803d0202 0x3401780248053 0xc0fc80e90022) (w 0x401487b8804b 0x3401b87a68053 0x9400881f908ca 0x174239800301d2)) (q (w 0x1e4c00380010052 0x1c559873c800f 0x1b2441c876a8023 0x96001805302ae) (w 0xcf447280ef00f1 0x1d5c37c849b0166 0x242e684cd004a 0x23bc31580110f66)))) (q (q (q (w 0x1c2dd80e70406 0x15dc02a8003001e 0x1c00e800108e6 0x1c2dd8048801f) (w 0x1c00e829b001e 0x25aa007c7b1000f 0x163c13940118352 0x9612b80da803b)) (q (w 0x1e4c12c87b3001e 0x1a9c3de40298e7a 0x124c008402f800e 0x173400589308023) (w 0x6a419a400b8202 0x154008800e806f 0x1eec3c98029005e 0xe0412987568023))) (q (q (w 0x184c2fa80fd0a3e 0xc1b3857709d6 0x3a40f885c5001e 0xc00380290022) (w 0x1e4c14c80110a7e 0x137407e8612805f 0x104c0aa403d8006 0x19ac12a81650cae)) (q (w 0x1fc4868757062a 0x2164386865f0256 0x7242e685e70e12 0x284c4588005098e) (w 0x179c381881b168e 0x6413587bd0b9a 0x143c2b1803d0f42 0x1714007857709d6))))) (q (q (q (q (w 0xc00380e903e2 0x4401780010f72 0x1e4c008802b0052 0x4600180c0800b) (w 0x14a00cc0030155 0xc06c40298006 0xbe00180e68057 0x41a01ec00300f1)) (q (w 0xc308403f8006 0x126001812c8083 0x4c2025c0030dd9 0xc09b404d8006) (w 0x15e001815880a7 0x7d202cc0030145 0xc0c1405b8006 0x17e001819880bb))) (q (q (w 0x742032c003037d 0xc0f340678006 0x1ae00181ee80d3 0x322036c00303e1) (w 0xc02840718006 0x1ce001815680a3 0x38203bc0030d85 0xc10440798006)) (q (w 0x7e001801e80f7 0x34203ec003021d 0xc0ca407f8006 0x21e00188828107) (w 0x3a2044c0030401 0xc071408b8006 0x260018008811f 0x6f2048c0030199)))) (q (q (q (w 0xc06f40938006 0x26e00180c28133 0x49a04ec003022d 0x2efc3da40038006) (w 0x171204fc73d000a 0x1ed2051c60b00da 0x27c3dd4005800a 0x29e2e18004813f)) (q (w 0xc2037c00700dd 0x1a0c5d7884b01ba 0x40430e82f50732 0x22c00380a28063) (w 0xc2054c0050147 0x1ecc207801b040a 0x27c003850f0f62 0x43dc85cd0692))) (q (q (w 0x154053806f0152 0x1722037c7930f76 0x22c003846d00da 0x29e1e28004813f) (w 0x1403cc0790e79 0xc414481488153 0x183c3d08349038a 0x1b4207801b0b8a)) (q (w 0x173400087b30f72 0x22c00780a9059a 0x1403780070a1e 0x1bc2bb829b014e) (w 0x5c04140058f26 0x24c04580070e7e 0x17040e1401b800a 0x50c00d86b50f66))))))) (q (q (q (q (q (q (w 0x22c01787bd00a6 0x50c0e14031800a 0x1f2454680530b4a 0x22c01780070f8e) (w 0xd341ed406d800a 0xf4092876b026a 0x1d94019824f061a 0x14c02087df0fb6)) (q (w 0x17041e281c30286 0x22c03b802f000e 0xb340368031000a 0x244006403180da) (w 0x19e002808b00ce 0x1b6002809d0e7a 0x5c03388e300d5 0x6c03687b3081e))) (q (q (w 0x1404980a50116 0x4940cb401b8062 0xcc20e86af0eda 0x1c2e083c50f82) (w 0x7c0b0833b00ee 0x14049808b002e 0xf2036c5e106ce 0x2cc19e88e501de)) (q (w 0x1f0420e84cd0462 0x58403687bf0146 0x1c3e38017003e 0x1400480930116) (w 0x7404c401f8062 0x47c076802d0042 0xcc127830d007a 0x70c0a1804113f2)))) (q (q (q (w 0x22c03b802f000e 0x170400d812b0126 0x184c4fc401d800a 0x17841b3801d0043) (w 0x761e280050062 0x6c00e812b013d 0x17403f800c8037 0xb60028093005e)) (q (w 0x1f44044840f0485 0x7400d80a3002e 0x2940458031003e 0x59a00dc0050126) (w 0x76094804b0286 0x22c00387c70f46 0x1e8200fc01b000a 0xc600285c10136))) (q (q (w 0xc4c06340338036 0x743d287a70e76 0x22c00b8067005a 0x6c0028093014a) (w 0x28c3dd8033003e 0x1eb42dd809a803b 0x6e002801b003a 0x70c0a180530c25)) (q (w 0x15dc045802f13f2 0x142e083670036 0x3c166801b878a 0x1ecc4f4806a803b) (w 0x3c00d8093014a 0x22c00b8067003a 0x9343ab401d800a 0x5c016801d0f66))))) (q (q (q (q (w 0x14045801b001e 0x1d5200ec0310037 0x19c016873b049a 0x16ec04d80170f4a) (w 0x22c00d801d001e 0x11844434017800a 0x196445483d68037 0x194442587fd0dca)) (q (w 0x258c35180f10c96 0xa4414584931486 0x762498341052e 0x17044928ab90e91) (w 0xb043a1401f800a 0x1ef4002800f1572 0x641af401f803e 0x14003873313de))) (q (q (w 0x1ec02b81711572 0x7c04b803d00e6 0x17041b3801700ee 0x1704106401f800a) (w 0x1ed2016c7bb000a 0x7c0078009003a 0x7600b8005005a 0x1f5c2b485cd10dd)) (q (w 0x1ed2018c4930bfe 0x2144078803111a6 0x2c9434986970c9a 0x2403b801d069a) (w 0x5c00f800f000a 0x644f7401d805a 0x1ec02b835f02e2 0x1c092803f007a)))) (q (q (q (w 0x142e0801700ee 0x7c095801d0ed6 0x5c19780050036 0x1e3d9800500ee) (w 0x1ed200cc493006d 0x242e2860b01ee 0x1c00780050b76 0x1400b807708e6)) (q (w 0x3e03b8472800f 0x5a003c0070f41 0x1400388ef001e 0x5ec0ad8084800b) (w 0x6bc091808100c2 0xac0478010800f 0x4600287b6801f 0x1a200bc4930461))) (q (q (w 0x297a00dc0a501de 0x126c1c1854d1382 0x340478188803b 0xd2400b4007800e) (w 0x15dc02180550f7a 0x340d48054801b 0x7842dc85c90aee 0x1a4047899c801b)) (q (w 0x16e404e80890092 0x5c0068792802f 0x1540a287bc801b 0x16e42e480430aee) (w 0x1c9402c8006803f 0x1e0d481a70ed2 0x134c003801f0f25 0x78400b800d0986)))))) (q (q (q (q (q (w 0xec02a40078f66 0x3600385770f7a 0x1ec18688ab0745 0x4942cc85b5007a) (w 0x238c2618773081a 0x2dc01783570d5e 0x14343e187990ebe 0x173413585b90002)) (q (w 0xd5c3ab4017800a 0xcf4046836e803f 0x7401e86b90d32 0x49402780a1012a) (w 0x1dac3c983150eae 0x131c26880430006 0x1cf400b801f09a6 0x1ef402a85cd04d6))) (q (q (w 0x18ac12c85c9001a 0x1ecc00385770b72 0x18c01a87cc8007 0x1400186131516) (w 0x16e42ac40038f6a 0xc3d980110002 0x1e14387b68007 0x684006c0050519)) (q (w 0x1400340038006 0x16c0008a64800f 0x299c00282590006 0x1ecc00280030002) (w 0x1eec4198bb88007 0xc21e82cd0f7a 0x400a87a08023 0x46008800305da)))) (q (q (q (w 0x1ef43028a6f02c5 0x1e7458a8886802f 0x5200bc7b1002e 0x1ef449287a10b76) (w 0x5c3dd80030002 0xc21e82cd0022 0x3c01480748023 0x1c43984017800a)) (q (w 0x2074001401d8936 0x169c2d48017003a 0x5d43a240178b92 0x1334434801708d2) (w 0x1d200bc0050006 0xb9c03285a7011e 0x1cec00ec469010e 0x4c0088005002e))) (q (q (w 0x1ec2009c0110006 0x2a00bc003004a 0xc34d87ab01d6 0x400980170bc2) (w 0x1400e400b8022 0x150c56c40138e7a 0x114402807d00a2 0xbf40b5833d06c2)) (q (w 0x1e4c034814313a6 0x3c0208141066a 0x1426680290256 0x3c0178792801f) (w 0x133400f81a9099e 0xc3d080130b9a 0x3c010879c801f 0x3e00580110bc2))))) (q (q (q (q (w 0x13343c9800902d9 0x4e3d880098926 0x86401b401781b6 0x643e1401d8bc2) (w 0x6c4724019800a 0x13342078493018e 0x4e00980028037 0x4ac0098afb0f21)) (q (w 0x3c001843d002e 0x1cf2005c0110016 0x3e3de87bb0d66 0x4600182ed0029) (w 0x443de81530f75 0x3e3d08001001e 0x109400188330071 0x4409c873c8023))) (q (q (w 0x1e4a008c00f0016 0x133400f40138d36 0x186439340158b9a 0xcf417e827904fe) (w 0x263401380230196 0x1a40b980ef0df2 0xa402f8041009a 0x4c01785bb002a)) (q (w 0x10f4008812b0352 0x17340058003099a 0x2c22a8005001e 0x982002c0050002) (w 0x7400c85bb0036 0x3e001869b0352 0x3c3d880250011 0x140058003008e)))) (q (q (w 0x1ed400681a100aa 0x163d985c30007 0xc00283c50fa1 0xa004c879000b) (w 0x243dc400b80f2 0x11943d880010f26 0x2c30589f90b96 0x1540018005016a)) (w 0x80070f76 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h36 h44 h52 h58 h59 h60 h63 h64 h92 h94 h100 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u124 := (R (R (R Z4111 u36 36) u60 60) u100 100)
  have good : Claims4 f s2693003 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z941,Z2047,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z331,(R u85 Z1168 85),(R u101 Z2322 101),Z3572⟩,⟨Z522,(R Z1391 u92 92),Z2485,Z3868⟩,⟨Z775,Z1712,(R u52 Z2871 52),Z4024⟩⟩,⟨⟨(R u65 Z63 65),(R Z985 u81 81),(R u121 Z2106 121),Z3325⟩,⟨(R u65 Z447 65),Z1213,Z2348,Z3635⟩,⟨Z555,(R u94 Z1532 94),Z2594,Z3900⟩,⟨Z792,(R (R Z1813 u97 97) u100 100),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z4067 u36 36) u100 100)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1041 u92 92) u116 116),(R (R Z2193 u44 44) u59 59),Z3424⟩,⟨Z477,Z1232,Z2379,Z3708⟩,⟨Z598,Z1556,(R u52 Z2660 52),Z3930⟩,⟨Z814,(R u37 Z1915 37),(R u121 Z3041 121),Z4115⟩⟩,⟨⟨Z173,(R u94 (R u85 Z1107 85) 94),(R u124 Z2255 124),Z3460⟩,⟨Z501,(R (R Z1312 u28 28) u58 58),Z2415,Z3762⟩,⟨Z671,Z1596,Z2806,Z3954⟩,⟨Z901,(R u37 Z1972 37),Z3158,Z901⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z954,(R Z2058 u100 100),(R u124 Z3303 124)⟩,⟨Z346,Z1182,Z2332,Z3579⟩,⟨Z533,(R u21 Z1467 21),(R u57 Z2490 57),Z3876⟩,⟨Z779,Z1755,Z2887,Z4035⟩⟩,⟨⟨(R u65 Z68 65),Z992,(R (R Z2138 u44 44) u58 58),Z3331⟩,⟨Z462,Z1217,Z2354,Z3645⟩,⟨Z560,(R u94 Z1538 94),Z2613,Z3907⟩,⟨Z796,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2938 121),Z4071⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1060 85),Z2200,Z3432⟩,⟨Z481,(R u57 Z1245 57),Z2386,Z3716⟩,⟨(R Z615 u92 92),(R u63 Z1560 63),Z2767,Z3936⟩,⟨Z818,(R u101 Z1936 101),(R u124 (R (R (R Z3102 u92 92) u116 116) u122 122) 124),Z4122⟩⟩,⟨⟨Z181,Z1129,(R u124 Z2265 124),Z3509⟩,⟨Z505,Z1322,(R Z2429 u127 127),Z3810⟩,⟨(R u94 Z717 94),(R (R Z1627 u28 28) u30 30),(R u63 Z2823 63),Z3966⟩,⟨Z921,(R u101 Z1995 101),(R (R Z3183 u30 30) u58 58),Z921⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z968,(R u57 Z2070 57),Z3310⟩,⟨Z401,Z1193,Z2340,Z3615⟩,⟨Z543,(R u94 (R u85 Z1482 85) 94),(R u52 Z2553 52),Z3881⟩,⟨Z784,(R (R Z1761 u97 97) u100 100),(R Z2906 u116 116),Z4050⟩⟩,⟨⟨Z88,(R u52 Z1008 52),Z2154,Z3341⟩,⟨Z469,Z1221,Z2362,Z3665⟩,⟨Z570,(R u94 Z1542 94),(R Z2642 u116 116),Z3918⟩,⟨Z806,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2943 121),(R (R Z4103 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z129 65),Z1076,Z2211,Z3439⟩,⟨Z491,(R u121 Z1268 121),(R u63 Z2390 63),Z3724⟩,⟨(R Z640 u5 5),(R u63 Z1571 63),(R Z2776 u53 53),Z3944⟩,⟨Z823,Z1957,(R u57 Z3112 57),Z4129⟩⟩,⟨⟨Z284,(R u21 Z1140 21),(R u37 Z2278 37),Z3524⟩,⟨Z513,(R (R Z1364 u28 28) u59 59),(R (R Z2458 u44 44) u64 64),Z3824⟩,⟨Z748,(R (R Z1631 u28 28) u64 64),Z2851,Z3972⟩,⟨Z925,(R u101 Z2000 101),(R u94 Z3193 94),Z925⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z980,(R u121 Z2093 121),Z3319⟩,⟨Z405,Z1200,Z2344,Z3619⟩,⟨Z548,(R u85 Z1490 85),(R (R Z2588 u116 116) u122 122),Z3886⟩,⟨Z788,Z1785,(R Z2911 u116 116),Z4057⟩⟩,⟨⟨(R u1 Z99 1),(R Z1036 u92 92),(R Z2168 u122 122),Z3375⟩,⟨Z473,Z1225,Z2370,Z3689⟩,⟨(R (R Z588 u28 28) u44 44),(R u94 Z1546 94),Z2646,Z3924⟩,⟨Z810,(R u37 Z1908 37),(R u124 (R u121 Z3028 121) 124),(R (R Z4107 u36 36) u100 100)⟩⟩,⟨⟨Z155,(R u21 Z1086 21),Z2220,Z3449⟩,⟨Z497,(R u121 Z1280 121),(R u63 Z2401 63),Z3758⟩,⟨Z647,Z1584,Z2796,Z3950⟩,⟨Z894,(R u37 Z1961 37),(R u121 Z3137 121),Z4137⟩⟩,⟨⟨Z290,(R u85 Z1156 85),(R u101 Z2304 101),Z3564⟩,⟨Z518,Z1381,Z2467,Z3833⟩,⟨Z771,(R u94 Z1646 94),(R u52 Z2860 52),Z3979⟩,⟨(R Z930 u81 81),Z2025,(R u63 Z3227 63),(R Z930 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z944,Z2052,(R u63 (R Z3237 u59 59) 63)⟩,⟨Z334,(R u85 Z1170 85),Z2325,Z3574⟩,⟨Z528,(R Z1392 u92 92),Z2486,Z3873⟩,⟨Z776,Z1729,(R u52 Z2872 52),Z4025⟩⟩,⟨⟨(R u65 Z64 65),(R Z988 u81 81),(R Z2112 u97 97),Z3326⟩,⟨Z455,Z1214,Z2349,Z3637⟩,⟨Z556,(R u94 Z1533 94),(R u52 Z2600 52),Z3902⟩,⟨Z793,(R (R Z1814 u97 97) u100 100),(R u121 Z2935 121),Z4068⟩⟩,⟨⟨Z113,(R u21 Z1044 21),(R (R Z2194 u44 44) u59 59),Z3427⟩,⟨Z478,Z1235,Z2382,Z3710⟩,⟨Z600,(R u63 Z1557 63),Z2753,Z3931⟩,⟨Z815,(R u101 Z1932 101),(R u124 (R (R Z3099 u116 116) u122 122) 124),Z4116⟩⟩,⟨⟨Z175,(R u85 Z1108 85),(R u124 Z2259 124),Z3495⟩,⟨Z502,(R (R Z1313 u30 30) u58 58),Z2417,Z3763⟩,⟨Z678,(R Z1601 u127 127),(R u63 Z2811 63),Z3957⟩,⟨Z903,(R u101 Z1985 101),(R (R Z3179 u58 58) u64 64),Z903⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z956,(R Z2060 u100 100),(R u124 Z3307 124)⟩,⟨Z353,Z1187,Z2333,Z3591⟩,⟨Z538,(R Z1470 u30 30),(R u121 Z2516 121),Z3878⟩,⟨Z780,Z1757,Z2893,(R (R Z4038 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z69 65),Z995,(R (R Z2140 u44 44) u58 58),Z3333⟩,⟨Z463,Z1218,Z2356,Z3651⟩,⟨Z565,(R u94 Z1539 94),Z2636,Z3909⟩,⟨Z797,(R u101 Z1889 101),(R u121 Z2939 121),Z4072⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1062 85),Z2201,Z3433⟩,⟨Z486,(R u57 Z1248 57),Z2387,Z3718⟩,⟨(R Z616 u92 92),(R u63 Z1562 63),Z2768,Z3938⟩,⟨Z819,(R u101 Z1937 101),(R u124 (R (R (R Z3104 u92 92) u116 116) u122 122) 124),Z4124⟩⟩,⟨⟨Z184,(R u21 Z1130 21),(R u124 Z2268 124),Z3517⟩,⟨Z506,(R (R Z1338 u92 92) u122 122),Z2435,Z3816⟩,⟨Z719,(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2829 u53 53),(R (R Z3969 u36 36) u100 100)⟩,⟨Z922,(R u101 Z1996 101),(R (R (R Z3184 u30 30) u58 58) u64 64),Z922⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z969,(R u57 Z2074 57),(R Z3314 u127 127)⟩,⟨Z402,Z1196,Z2341,Z3616⟩,⟨Z544,(R u85 Z1484 85),(R u52 Z2557 52),Z3882⟩,⟨Z785,Z1765,(R Z2907 u116 116),(R (R Z4053 u36 36) u100 100)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1010 u28 28),(R Z2164 u122 122),Z3342⟩,⟨Z470,Z1222,Z2365,Z3666⟩,⟨Z576,(R u94 Z1543 94),(R Z2643 u116 116),Z3919⟩,⟨Z807,Z1905,(R u121 Z2944 121),(R (R Z4104 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1077 21),Z2217,Z3443⟩,⟨Z492,(R u121 Z1271 121),(R u63 Z2392 63),Z3742⟩,⟨(R Z643 u5 5),(R u63 Z1572 63),Z2790,Z3945⟩,⟨Z826,Z1958,(R u63 (R u57 Z3117 57) 63),Z4131⟩⟩,⟨⟨Z285,(R u21 Z1142 21),(R u37 Z2287 37),Z3525⟩,⟨Z515,(R (R Z1365 u28 28) u59 59),(R Z2459 u64 64),Z3825⟩,⟨Z749,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z2856 u117 117) u127 127),Z3973⟩,⟨Z927,Z2009,Z3198,Z927⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z981,(R u121 Z2096 121),Z3321⟩,⟨(R u1 Z408 1),Z1201,Z2345,Z3620⟩,⟨Z550,(R u94 Z1527 94),(R (R Z2589 u116 116) u122 122),Z3895⟩,⟨Z789,(R (R Z1788 u33 33) u36 36),(R u57 Z2924 57),Z4058⟩⟩,⟨⟨(R u1 Z100 1),(R (R Z1037 u92 92) u116 116),(R Z2169 u122 122),Z3384⟩,⟨Z474,Z1226,Z2372,Z3691⟩,⟨(R (R Z589 u28 28) u44 44),(R u94 Z1550 94),(R u52 Z2648 52),Z3925⟩,⟨Z811,(R u37 Z1910 37),(R u124 (R u121 Z3029 121) 124),(R (R Z4110 u36 36) u100 100)⟩⟩,⟨⟨Z158,(R u85 Z1103 85),Z2222,Z3452⟩,⟨Z498,Z1288,Z2409,Z3759⟩,⟨Z648,Z1585,Z2797,Z3951⟩,⟨Z897,(R u37 Z1962 37),(R u121 Z3138 121),Z4139⟩⟩,⟨⟨(R Z298 u69 69),(R u85 Z1157 85),(R u101 Z2310 101),Z3566⟩,⟨Z519,(R Z1388 u92 92),Z2473,Z3854⟩,⟨Z772,(R u94 Z1647 94),Z2862,Z4018⟩,⟨(R Z932 u81 81),Z2031,(R (R u63 (R Z3232 u59 59) 63) u64 64),(R Z932 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z945,Z2053,(R u124 Z3301 124)⟩,⟨Z335,(R u85 Z1171 85),Z2329,Z3575⟩,⟨Z531,Z1393,Z2487,Z3874⟩,⟨Z777,Z1732,(R u52 Z2878 52),Z4026⟩⟩,⟨⟨(R u65 Z65 65),Z989,Z2117,Z3327⟩,⟨Z459,Z1215,Z2351,Z3641⟩,⟨Z557,(R u94 Z1536 94),(R u52 Z2601 52),Z3903⟩,⟨Z794,(R u37 Z1873 37),(R u121 Z2936 121),Z4069⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1050 21),(R (R Z2195 u44 44) u59 59),Z3428⟩,⟨Z479,(R u57 Z1239 57),Z2383,Z3713⟩,⟨(R Z612 u92 92),Z1558,Z2764,Z3932⟩,⟨Z816,(R u101 Z1933 101),(R u124 (R (R (R Z3100 u92 92) u116 116) u122 122) 124),Z4117⟩⟩,⟨⟨Z178,(R u85 Z1109 85),(R u124 Z2261 124),Z3500⟩,⟨Z503,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2421,Z3764⟩,⟨(R Z694 u30 30),(R Z1603 u127 127),(R u63 Z2814 63),Z3959⟩,⟨(R Z906 u17 17),(R u101 Z1986 101),(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z906 u17 17)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z959 u17 17),Z2064,(R u124 Z3308 124)⟩,⟨Z369,Z1190,Z2335,Z3613⟩,⟨Z539,(R u94 (R u85 Z1475 85) 94),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3879⟩,⟨Z781,Z1758,Z2894,Z4039⟩⟩,⟨⟨(R u65 Z70 65),(R u52 Z996 52),(R (R Z2141 u44 44) u58 58),Z3337⟩,⟨Z465,Z1219,Z2359,Z3661⟩,⟨Z566,(R u94 Z1540 94),Z2639,Z3911⟩,⟨Z804,(R u101 Z1891 101),(R u121 Z2941 121),Z4075⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1066 85),Z2203,Z3434⟩,⟨Z488,(R u57 Z1251 57),(R u63 Z2388 63),Z3719⟩,⟨(R Z617 u92 92),(R u63 Z1563 63),Z2770,Z3940⟩,⟨Z820,(R u101 Z1938 101),(R u63 (R u57 Z3106 57) 63),Z4125⟩⟩,⟨⟨(R Z189 u100 100),(R u21 Z1131 21),(R Z2271 u100 100),Z3519⟩,⟨Z507,Z1341,Z2439,Z3820⟩,⟨Z724,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2838,Z3970⟩,⟨Z923,(R u101 Z1997 101),Z3186,Z923⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z970,(R u57 Z2076 57),Z3317⟩,⟨Z403,Z1197,Z2342,Z3617⟩,⟨Z545,(R u85 Z1487 85),(R Z2566 u58 58),Z3883⟩,⟨Z786,Z1782,(R Z2908 u116 116),Z4054⟩⟩,⟨⟨(R u1 Z91 1),Z1018,(R Z2166 u122 122),Z3357⟩,⟨Z471,Z1223,Z2366,Z3668⟩,⟨(R Z586 u28 28),(R u94 Z1544 94),(R Z2644 u116 116),Z3922⟩,⟨Z808,(R u37 Z1906 37),(R (R u121 Z2945 121) u122 122),(R (R Z4105 u36 36) u100 100)⟩⟩,⟨⟨Z141,(R u21 Z1080 21),Z2218,Z3445⟩,⟨Z495,(R u121 Z1274 121),(R u63 Z2394 63),Z3746⟩,⟨(R Z644 u5 5),Z1580,Z2791,Z3946⟩,⟨Z829,(R u37 Z1959 37),(R u63 (R u57 Z3118 57) 63),Z4133⟩⟩,⟨⟨Z287,(R u21 Z1143 21),(R u37 Z2294 37),Z3546⟩,⟨Z516,(R (R Z1366 u28 28) u59 59),(R (R Z2460 u44 44) u64 64),Z3829⟩,⟨Z760,(R u94 Z1634 94),(R (R Z2858 u117 117) u127 127),Z3974⟩,⟨Z928,Z2011,(R u94 Z3199 94),Z928⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z982,(R u121 Z2100 121),Z3322⟩,⟨(R u1 Z421 1),Z1202,Z2346,Z3632⟩,⟨Z551,(R u94 Z1529 94),(R (R Z2591 u116 116) u122 122),Z3896⟩,⟨Z790,Z1808,(R u57 Z2925 57),Z4061⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1039 u92 92) u116 116),Z2170,Z3388⟩,⟨Z475,Z1227,Z2374,Z3694⟩,⟨(R (R Z590 u28 28) u44 44),Z1553,(R u52 Z2651 52),(R (R Z3928 u36 36) u100 100)⟩,⟨Z812,(R u37 Z1911 37),(R u121 Z3039 121),(R (R Z4112 u36 36) u100 100)⟩⟩,⟨⟨(R Z164 u36 36),(R u94 (R u85 Z1104 85) 94),(R u124 Z2252 124),Z3456⟩,⟨Z499,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2412,Z3760⟩,⟨(R Z669 u69 69),Z1587,(R Z2803 u117 117),Z3952⟩,⟨Z898,(R u37 Z1969 37),(R u121 Z3150 121),Z4152⟩⟩,⟨⟨(R Z323 u5 5),(R u85 Z1166 85),(R u101 Z2316 101),Z3569⟩,⟨Z520,(R Z1389 u92 92),Z2480,Z3861⟩,⟨Z773,(R u94 Z1648 94),Z2863,(R (R Z4022 u36 36) u100 100)⟩,⟨(R Z934 u81 81),(R Z2034 u36 36),(R (R u63 (R Z3233 u59 59) 63) u64 64),(R Z934 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z953,Z2057,(R u124 Z3302 124)⟩,⟨Z343,Z1180,Z2330,Z3578⟩,⟨Z532,(R u21 Z1461 21),Z2488,Z3875⟩,⟨Z778,(R (R Z1735 u33 33) u36 36),(R Z2883 u64 64),Z4034⟩⟩,⟨⟨(R u65 Z67 65),Z990,Z2135,Z3328⟩,⟨Z460,Z1216,Z2353,Z3644⟩,⟨Z558,(R u94 Z1537 94),(R u52 Z2604 52),(R (R Z3906 u36 36) u100 100)⟩,⟨Z795,(R u37 Z1875 37),(R u121 Z2937 121),Z4070⟩⟩,⟨⟨(R u65 Z117 65),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2198,Z3430⟩,⟨Z480,(R u57 Z1242 57),(R u63 Z2385 63),Z3715⟩,⟨(R Z614 u92 92),Z1559,Z2765,Z3933⟩,⟨Z817,(R u101 Z1934 101),(R u124 (R (R Z3101 u92 92) u122 122) 124),Z4120⟩⟩,⟨⟨Z179,(R u94 (R u85 Z1111 85) 94),Z2262,Z3505⟩,⟨Z504,(R u94 Z1319 94),Z2426,Z3776⟩,⟨(R Z697 u30 30),Z1606,(R u63 Z2815 63),Z3965⟩,⟨Z920,(R u101 Z1987 101),(R (R (R Z3181 u30 30) u58 58) u64 64),Z920⟩⟩⟩,⟨⟨⟨Z35,Z967,(R u57 Z2067 57),(R u124 Z3309 124)⟩,⟨Z400,Z1191,Z2339,Z3614⟩,⟨Z541,(R u94 (R u85 Z1481 85) 94),Z2541,Z3880⟩,⟨Z783,(R (R Z1760 u97 97) u100 100),Z2900,Z4041⟩⟩,⟨⟨(R u65 Z71 65),(R u52 Z999 52),(R (R Z2143 u44 44) u58 58),Z3339⟩,⟨Z466,Z1220,Z2361,Z3663⟩,⟨Z567,(R u94 Z1541 94),(R Z2641 u116 116),Z3914⟩,⟨Z805,(R u101 Z1895 101),(R u121 Z2942 121),Z4077⟩⟩,⟨⟨(R u65 Z128 65),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2205,Z3437⟩,⟨Z489,(R u121 Z1265 121),Z2389,Z3722⟩,⟨Z618,(R u63 Z1566 63),Z2771,Z3943⟩,⟨Z822,(R u101 Z1941 101),(R u57 Z3111 57),Z4126⟩⟩,⟨⟨(R Z270 u5 5),(R u21 Z1133 21),Z2276,Z3521⟩,⟨Z512,(R (R Z1363 u28 28) u59 59),(R (R Z2456 u44 44) u64 64),Z3823⟩,⟨Z747,(R (R Z1630 u30 30) u64 64),Z2839,Z3971⟩,⟨Z924,(R u101 Z1998 101),(R u94 Z3188 94),Z924⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z971,(R u57 Z2080 57),Z3318⟩,⟨Z404,Z1199,Z2343,Z3618⟩,⟨Z546,(R u85 Z1488 85),Z2586,Z3885⟩,⟨Z787,Z1783,(R Z2910 u116 116),Z4056⟩⟩,⟨⟨(R u1 Z92 1),Z1027,(R Z2167 u122 122),Z3359⟩,⟨Z472,Z1224,Z2368,Z3670⟩,⟨(R Z587 u44 44),(R u94 Z1545 94),(R Z2645 u116 116),Z3923⟩,⟨Z809,(R u37 Z1907 37),(R u124 (R u121 Z3027 121) 124),(R (R Z4106 u36 36) u100 100)⟩⟩,⟨⟨Z149,(R u21 Z1083 21),Z2219,Z3446⟩,⟨Z496,(R u121 Z1277 121),(R u63 Z2399 63),Z3756⟩,⟨Z645,Z1582,Z2792,(R (R Z3949 u36 36) u100 100)⟩,⟨Z883,(R u37 Z1960 37),(R u57 Z3124 57),Z4134⟩⟩,⟨⟨Z288,(R u21 Z1144 21),(R u37 Z2296 37),Z3563⟩,⟨Z517,Z1378,(R (R Z2461 u44 44) u64 64),Z3830⟩,⟨Z770,Z1642,Z2859,Z3977⟩,⟨Z929,Z2019,(R Z3205 u122 122),Z929⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z983 u81 81),(R u121 Z2102 121),Z3323⟩,⟨(R u65 Z434 65),Z1205,Z2347,Z3633⟩,⟨Z554,(R u94 Z1530 94),(R (R Z2593 u116 116) u122 122),Z3897⟩,⟨Z791,Z1811,(R u57 Z2928 57),Z4063⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1040 u92 92) u116 116),(R (R Z2191 u44 44) u59 59),Z3412⟩,⟨Z476,Z1230,Z2378,Z3707⟩,⟨(R (R Z591 u28 28) u44 44),Z1554,(R u52 Z2654 52),Z3929⟩,⟨Z813,(R u37 Z1913 37),(R u121 Z3040 121),Z4114⟩⟩,⟨⟨Z172,(R u85 Z1106 85),Z2253,Z3458⟩,⟨Z500,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2413,Z3761⟩,⟨(R Z670 u69 69),Z1591,(R Z2804 u117 117),Z3953⟩,⟨Z900,(R u37 Z1970 37),(R (R Z3155 u117 117) u127 127),Z4163⟩⟩,⟨⟨(R Z324 u5 5),(R u85 Z1167 85),(R u101 Z2317 101),Z3570⟩,⟨Z521,(R Z1390 u92 92),Z2484,Z3866⟩,⟨Z774,(R Z1657 u92 92),Z2869,Z4023⟩,⟨Z936,Z2046,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z936⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
