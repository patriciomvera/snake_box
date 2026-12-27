import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2755963 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 57349) (lf 57349)) (node (lf 2214846481) (lf 876611) (lf 2214846481) (lf 2214846481)) (lf 1859779) (lf 761937)) (node (node (lf 110512261111943) (lf 3195235) (lf 110512261111943) (lf 110512261111943)) (lf 127005338427527) (lf 128107668906181) (lf 16712016101)) (node (node (lf 7748434236364146507923) (lf 85772107743256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040468655) (lf 5436448785) (lf 2056403)) (node (node (lf 88520954929289) (lf 16912449571) (lf 88520954929289) (lf 88520954929289)) (lf 1107989974220161174) (lf 1117012018962530456) (lf 3375365))) (node (node (node (lf 4630814725) (lf 3195205) (lf 4630814725) (lf 4630814725)) (node (lf 725166411895472272) (lf 117661971955796) (lf 725166411895472272) (lf 725166411895472272)) (lf 117111478853765) (lf 13134550210374361710628)) (node (node (lf 24740957888517) (lf 3195245) (lf 24740957888517) (lf 24740957888517)) (lf 10920940892388331913224) (lf 745539) (lf 1958123)) (node (node (lf 83417800140907063963435012) (lf 136349643374616) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12953460911) (lf 102157552558725185994768402) (lf 136905708339416)) (node (node (lf 10404369013426366930962) (lf 100067638165556) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 35738222026805) (lf 1810525) (lf 3391763))) (node (node (node (lf 4764852231) (lf 3260747) (lf 4764852231) (lf 4764852231)) (node (lf 95119098552453) (lf 15301697636) (lf 95119098552453) (lf 95119098552453)) (lf 98530627489893313900199942) (lf 13208364209916567371814)) (node (node (lf 96216999387271) (lf 3449251) (lf 96216999387271) (lf 96216999387271)) (lf 876603) (lf 7315628109) (lf 69826438291503)) (node (node (lf 117110136348821) (lf 10469859356) (lf 117110136348821) (lf 117110136348821)) (lf 3959873587) (lf 119311307415701) (lf 139105067180253)) (node (node (lf 85837127663781805736280084) (lf 109963377180726) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 69823216705567) (lf 121510330736797) (lf 3522847))) (node (node (node (lf 13745036271621) (lf 3424599) (lf 13745036271621) (lf 13745036271621)) (node (lf 30239321546759) (lf 138555109113976) (lf 30239321546759) (lf 30239321546759)) (lf 1646665) (lf 66527500754985)) (node (node (lf 6493974569610265067656) (lf 86871082516496) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11611185293) (lf 5302181903) (lf 1071986469257216176)) (node (node (lf 118208171532423) (lf 15771877406) (lf 118208171532423) (lf 118208171532423)) (lf 12148162724) (lf 9076798002144061571222) (lf 8523849793)) (node (node (lf 10551960982613844549646) (lf 126456722931776) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 35738356260897) (lf 69825364451415) (lf 3195179)))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 1204357) (lf 1204357)) (node (lf 2214830097) (lf 16913031292) (lf 2214830097) (lf 2214830097)) (lf 55531042054213) (lf 1585318752055590944)) (node (node (lf 110511187370117) (lf 3391845) (lf 110511187370117) (lf 110511187370117)) (lf 1035923583082487942) (lf 7969930299079227113608) (lf 136904835899561)) (node (node (lf 46730922074131) (lf 98966247473176) (lf 46730922074131) (lf 46730922074131)) (lf 16040583343) (lf 14027448465) (lf 1728691)) (node (node (lf 119307817394313) (lf 105564391079976) (lf 119307817394313) (lf 119307817394313)) (lf 1531963) (lf 6241869851) (lf 3482023))) (node (node (node (lf 13221568645) (lf 3211591) (lf 13221568645) (lf 13221568645)) (node (lf 811043) (lf 15772319828) (lf 811043) (lf 811043)) (lf 125908377182341) (lf 128108474179749)) (node (node (lf 95118293082253) (lf 3211631) (lf 95118293082253) (lf 95118293082253)) (lf 128104447385737) (lf 1679555) (lf 68726792429645)) (node (node (lf 117108257235091) (lf 10469269532) (lf 117108257235091) (lf 117108257235091)) (lf 11879686313) (lf 14698602707) (lf 16712007896)) (node (node (lf 120407194837147) (lf 109963242962996) (lf 120407194837147) (lf 120407194837147)) (lf 35738221977629) (lf 68725718605909) (lf 3408153))) (node (node (node (lf 13355786375) (lf 3211601) (lf 13355786375) (lf 13355786375)) (node (lf 125905424130181) (lf 15301853284) (lf 125905424130181) (lf 125905424130181)) (lf 127007486189767) (lf 131407143297191)) (node (node (lf 113811198713999) (lf 3187075) (lf 113811198713999) (lf 113811198713999)) (lf 1532079) (lf 14832738501) (lf 16040911023)) (node (node (lf 7822230220957683957892) (lf 10470015004) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12282405043) (lf 972894631594852500) (lf 139105000063196)) (node (node (lf 121506572230797) (lf 126456051843126) (lf 121506572230797) (lf 121506572230797)) (lf 96114251527134608856891438) (lf 995415378645057692) (lf 3260709))) (node (node (node (lf 40133852209157) (lf 3359067) (lf 40133852209157) (lf 40133852209157)) (lf 56628540137479) (lf 57729796874311) (lf 57731139051561)) (node (node (lf 7674638256168252833928) (lf 105562780467216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1433647) (lf 14966989007) (lf 1007715)) (node (node (lf 7895918115861830975622) (lf 11274616867) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12148048020) (lf 119311441764553) (lf 1024121)) (node (node (lf 122606352326799) (lf 138551351017536) (lf 122606352326799) (lf 122606352326799)) (lf 12953567408) (lf 105785658223678075989245982) (lf 3326251)))) (node (node (node (node (lf 1597587) (lf 3162431) (lf 1597587) (lf 1597587)) (node (lf 88521357631633) (lf 117661166649416) (lf 88521357631633) (lf 88521357631633)) (lf 46734412128261) (lf 15504023779)) (node (node (lf 110512261243017) (lf 3539301) (lf 110512261243017) (lf 110512261243017)) (lf 22542605918217) (lf 8560262142083443753096) (lf 15638012073)) (node (node (lf 46731190542357) (lf 13087473688) (lf 46731190542357) (lf 46731190542357)) (lf 35737416622121) (lf 941365585509941392) (lf 16712130743)) (node (node (lf 972865490711134344) (lf 116559507521576) (lf 972865490711134344) (lf 972865490711134344)) (lf 4228341787) (lf 14967087323) (lf 3178761))) (node (node (node (lf 11074183301) (lf 3408201) (lf 11074183301) (lf 11074183301)) (node (lf 29139809902597) (lf 125358687682646) (lf 29139809902597) (lf 29139809902597)) (lf 1630279) (lf 1044961022799544484)) (node (node (lf 918828891648401540) (lf 3482023) (lf 918828891648401540) (lf 918828891648401540)) (lf 1044928033423917192) (lf 1794243) (lf 15906676909)) (node (node (lf 86321931657349) (lf 105563585773596) (lf 86321931657349) (lf 86321931657349)) (lf 106114751733905) (lf 51132995510293) (lf 8389615675)) (node (node (lf 981886983818403986) (lf 126455917625396) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723570810909) (lf 6241755165) (lf 3522841))) (node (node (node (lf 13355901063) (lf 3375445) (lf 13355901063) (lf 13355901063)) (node (lf 810742502202318980) (lf 138553901154406) (lf 810742502202318980) (lf 810742502202318980)) (lf 127007083520135) (lf 9076843046387410583718)) (node (node (lf 927837191354310790) (lf 3359103) (lf 927837191354310790) (lf 927837191354310790)) (lf 4094042157) (lf 14832738445) (lf 16040960209)) (node (node (lf 118208171548823) (lf 100066161770526) (lf 118208171548823) (lf 118208171548823)) (lf 12282388627) (lf 1540282755446358086) (lf 8523735135)) (node (node (lf 990879889489084564) (lf 138550679928886) (lf 990879889489084564) (lf 990879889489084564)) (lf 106115691372719) (lf 8523604059) (lf 3227943))) (node (node (node (lf 40134926082057) (lf 3318163) (lf 40134926082057) (lf 40134926082057)) (lf 100617059377319) (lf 57729259970569) (lf 128108608659657)) (node (node (lf 5570207763) (lf 117657408552976) (lf 5570207763) (lf 5570207763)) (lf 7449485359) (lf 16040845519) (lf 811059)) (node (node (lf 1253401) (lf 1597475) (lf 1253401) (lf 1253401)) (lf 170428463505458) (lf 119311441666201) (lf 3187075)) (node (node (lf 8191075032088930599054) (lf 14227767363) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 12953452704) (lf 122610177917086) (lf 3260721)))) (node (node (node (node (lf 2483101701) (lf 3326271) (lf 2483101701) (lf 2483101701)) (node (lf 88521223381137) (lf 15772221512) (lf 88521223381137) (lf 88521223381137)) (lf 97926681079912863791333380) (lf 57731139018789)) (node (node (lf 15944059559941) (lf 3457383) (lf 15944059559941) (lf 15944059559941)) (lf 10920688686960707141640) (lf 876621) (lf 909419)) (node (node (lf 29139004465157) (lf 125354526933016) (lf 29139004465157) (lf 29139004465157)) (lf 11215908654132681342992) (lf 5704933395) (lf 1117028512710705334)) (node (node (lf 32437673631771) (lf 11275165736) (lf 32437673631771) (lf 32437673631771)) (lf 12819325083) (lf 14967070875) (lf 3293455))) (node (node (node (lf 1006706695) (lf 3539273) (lf 1006706695) (lf 1006706695)) (node (lf 55528894275589) (lf 136353804124246) (lf 55528894275589) (lf 55528894275589)) (lf 47833655336967) (lf 57731273482279)) (node (node (lf 43432789811215) (lf 3539315) (lf 43432789811215) (lf 43432789811215)) (lf 876589) (lf 7315529805) (lf 139104127590573)) (node (node (lf 117108257235077) (lf 116558702215196) (lf 117108257235077) (lf 117108257235077)) (lf 1466419) (lf 1531270608053633044) (lf 16980598971)) (node (node (lf 51129237069845) (lf 12080627764) (lf 51129237069845) (lf 51129237069845)) (lf 35738356211759) (lf 139103053766869) (lf 3522845))) (node (node (node (lf 22541129293831) (lf 3490133) (lf 22541129293831) (lf 22541129293831)) (node (lf 1026919682631049348) (lf 16912449643) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 8486466157489772093634) (lf 66527500755045)) (node (node (lf 82209907356971112272592904) (lf 3506559) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 7315365933) (lf 7449747535) (lf 15906709681)) (node (node (lf 100615985488019) (lf 116558836432926) (lf 100615985488019) (lf 100615985488019)) (lf 1387141674136125476) (lf 119311441649815) (lf 69826438225983)) (node (node (lf 52231030448159) (lf 109964048269376) (lf 52231030448159) (lf 52231030448159)) (lf 105015642808479) (lf 6376054815) (lf 3424553))) (node (node (node (lf 92918464454791) (lf 3473761) (lf 92918464454791) (lf 92918464454791)) (lf 127005875314855) (lf 12101532530700077023240) (lf 15638257833)) (node (node (lf 10403094675) (lf 15771762704) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 1712209) (lf 2023651)) (node (node (lf 153933305774088) (lf 15301640227) (lf 153933305774088) (lf 153933305774088)) (lf 105015642841255) (lf 136903762026649) (lf 3260675)) (node (node (lf 18144022470673) (lf 15301640259) (lf 18144022470673) (lf 18144022470673)) (lf 811075) (lf 6376103969) (lf 3391797))))) (node (node (node (node (node (lf 155655) (lf 3408183) (lf 155655) (lf 155655)) (node (lf 18143888220177) (lf 16643981379) (lf 18143888220177) (lf 18143888220177)) (lf 1613893) (lf 6241787937)) (node (node (lf 92918464454789) (lf 3309923) (lf 92918464454789) (lf 92918464454789)) (lf 127005875298439) (lf 119310502109321) (lf 15638241481)) (node (node (lf 1220629) (lf 86871619387416) (lf 1220629) (lf 1220629)) (lf 12819226791) (lf 5436416017) (lf 2056371)) (node (node (lf 119307817394327) (lf 1032227) (lf 119307817394327) (lf 119307817394327)) (lf 1107986125593821334) (lf 1117012018962432152) (lf 3416479))) (node (node (node (lf 78582687194285503361908741) (lf 3227973) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 303139) (lf 125358553464916) (lf 303139) (lf 303139)) (lf 125907571875973) (lf 13134568226422339960868)) (node (node (lf 9887797121270329483268) (lf 3244397) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 92919941079177) (lf 876635) (lf 1925347)) (node (node (lf 83418980840616371454885892) (lf 138548666662936) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11879702673) (lf 14430150867) (lf 16712122600)) (node (node (lf 10404369013426501148690) (lf 105565196386356) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 33539064504349) (lf 6241869909) (lf 3178773))) (node (node (node (lf 4765048839) (lf 3293515) (lf 4765048839) (lf 4765048839)) (node (lf 125905692598437) (lf 15772450916) (lf 125905692598437) (lf 125905692598437)) (lf 98531217785703672605851654) (lf 13208337187768711561254)) (node (node (lf 113809185431687) (lf 3473785) (lf 113809185431687) (lf 113809185431687)) (lf 10994736881380318609442) (lf 14027432133) (lf 13503516619794991923246)) (node (node (lf 117110136283269) (lf 15771861020) (lf 117110136283269) (lf 117110136283269)) (lf 3691405331) (lf 121510330671253) (lf 139105000063196)) (node (node (lf 85837127663781805736280076) (lf 116560447045686) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 34638307647519) (lf 139103053717661) (lf 3178789))) (node (node (node (lf 22541129293829) (lf 3473751) (lf 22541129293829) (lf 22541129293829)) (node (lf 56628540153895) (lf 16644030584) (lf 56628540153895) (lf 56628540153895)) (lf 44535120453701) (lf 57731273269289)) (node (node (lf 7674638247921714299016) (lf 92368640737296) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 15906218149) (lf 7449862223) (lf 130857723101360)) (node (node (lf 118209782210711) (lf 136350046027806) (lf 118209782210711) (lf 118209782210711)) (lf 12148162708) (lf 9076770979996205891734) (lf 1040505)) (node (node (lf 88521357615255) (lf 12885778496) (lf 88521357615255) (lf 88521357615255)) (lf 4362592317) (lf 52232909938719) (lf 3244331)))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 1597573) (lf 1597573)) (node (lf 4362346525) (lf 1032259) (lf 4362346525) (lf 4362346525)) (lf 46734143692805) (lf 1859683)) (node (node (lf 110512261111941) (lf 3424613) (lf 110512261111941) (lf 110512261111941)) (lf 1035927981531652230) (lf 8560226109437932765320) (lf 128108474212521)) (node (node (lf 29139004465171) (lf 100065759117336) (lf 29139004465171) (lf 29139004465171)) (lf 16040452239) (lf 14027432137) (lf 1126035161941164210)) (node (node (lf 7969714099905612644488) (lf 11274838056) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4228358203) (lf 6376087635) (lf 3514795))) (node (node (node (lf 10000375941) (lf 3227975) (lf 10000375941) (lf 10000375941)) (node (lf 1351717) (lf 136353669906516) (lf 1351717) (lf 1351717)) (lf 7822338331541218279556) (lf 130307497435301)) (node (node (lf 112710479126669) (lf 3285391) (lf 112710479126669) (lf 112710479126669)) (lf 792726454291169416) (lf 1794253) (lf 13429788191944845393964)) (node (node (lf 99516339626131) (lf 92369446043676) (lf 99516339626131) (lf 99516339626131)) (lf 106114751766673) (lf 14430134419) (lf 2056315)) (node (node (lf 120409073885339) (lf 116560312827956) (lf 120409073885339) (lf 120409073885339)) (lf 68723839311925) (lf 6241820749) (lf 3424537))) (node (node (node (lf 11208351879) (lf 3244369) (lf 11208351879) (lf 11208351879)) (node (lf 125906229502117) (lf 15435915366) (lf 125906229502117) (lf 125906229502117)) (lf 113812943986823) (lf 9076870068535266394310)) (node (node (lf 113810124955783) (lf 3219847) (lf 113810124955783) (lf 113810124955783)) (lf 128655344124076) (lf 15906480325) (lf 16040714415)) (node (node (lf 100615582834835) (lf 10603487262) (lf 100615582834835) (lf 100615582834835)) (lf 12550840499) (lf 990909030104334484) (lf 16980476124)) (node (node (lf 121506840682645) (lf 12214689846) (lf 121506840682645) (lf 121506840682645)) (lf 96114251527134608856825886) (lf 1135028616763637916) (lf 3309861))) (node (node (node (lf 22541666230281) (lf 3277149) (lf 22541666230281) (lf 22541666230281)) (lf 88858040197222780681601030) (lf 44535120453641) (lf 66527500509225)) (node (node (lf 1204243) (lf 9664225296) (lf 1204243) (lf 1204243)) (lf 3288719399) (lf 16040730831) (lf 1007699)) (node (node (lf 7896026205551489900690) (lf 12080021539) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1499191) (lf 136903762043093) (lf 1024065)) (node (node (lf 87421577519247) (lf 12885934144) (lf 87421577519247) (lf 87421577519247)) (lf 12953567392) (lf 122610245099679) (lf 3178801)))) (node (node (node (node (lf 106662426886276) (lf 3211583) (lf 106662426886276) (lf 106662426886276)) (node (lf 106113677910173) (lf 125357748158536) (lf 106113677910173) (lf 106113677910173)) (lf 55530505150469) (lf 1053968771944571074)) (node (node (lf 6198790635083801870468) (lf 3359079) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 57727112241189) (lf 647245) (lf 136904835670185)) (node (node (lf 29138736029701) (lf 109961363914776) (lf 29138736029701) (lf 29138736029701)) (lf 26941189333009) (lf 1728595) (lf 16577781975)) (node (node (lf 972865490711117960) (lf 117659019165736) (lf 972865490711117960) (lf 972865490711117960)) (lf 8254906427) (lf 14832853147) (lf 3178765))) (node (node (node (lf 13221666949) (lf 3424585) (lf 13221666949) (lf 13221666949)) (node (lf 55528894308389) (lf 126458199326806) (lf 55528894308389) (lf 55528894308389)) (lf 47834058006599) (lf 1062975421309026468)) (node (node (lf 918828892453707908) (lf 3359091) (lf 918828892453707908) (lf 918828892453707908)) (lf 1044931881915957384) (lf 1053962173398220994) (lf 16980484301)) (node (node (lf 99516339658901) (lf 10469531676) (lf 99516339658901) (lf 99516339658901)) (lf 12953460905) (lf 1531274456545771588) (lf 8255135803)) (node (node (lf 981886983952621714) (lf 12080472116) (lf 981886983952621714) (lf 981886983952621714)) (lf 95509714830349899919622172) (lf 8389369885) (lf 3244315))) (node (node (node (lf 13356032135) (lf 3391829) (lf 13356032135) (lf 13356032135)) (node (lf 1026919682631073957) (lf 15436071014) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 127008023109831) (lf 9076870068535266164902)) (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (lf 7315267629) (lf 15906480269) (lf 16040960177)) (node (node (lf 100615582834823) (lf 105563719991326) (lf 100615582834823) (lf 100615582834823)) (lf 1482805) (lf 188022797295698) (lf 8523735103)) (node (node (lf 990878240020267148) (lf 12214845494) (lf 990878240020267148) (lf 990878240020267148)) (lf 106115691372703) (lf 6376087583) (lf 3309863))) (node (node (node (lf 79791760533807327459983364) (lf 3375457) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 96218610196615) (lf 12101532530700077023300) (lf 128108608659625)) (node (node (lf 5570256915) (lf 125353990062096) (lf 5570256915) (lf 5570256915)) (lf 4228243495) (lf 14966972559) (lf 679987)) (node (node (lf 18143619751945) (lf 13422362659) (lf 18143619751945) (lf 18143619751945)) (lf 170427993702438) (lf 136903762043033) (lf 3195139)) (node (node (lf 8191210140627843072142) (lf 14228676692) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 565315) (lf 122609909481630) (lf 3326257)))) (node (node (node (node (lf 4630585349) (lf 3350935) (lf 4630585349) (lf 4630585349)) (node (lf 106113677893785) (lf 136352864600136) (lf 106113677893785) (lf 106113677893785)) (lf 117111747322053) (lf 59930162274341)) (node (node (lf 24740152582149) (lf 3506535) (lf 24740152582149) (lf 24740152582149)) (lf 10920940892388331929636) (lf 647235) (lf 876643)) (node (node (lf 46731190509573) (lf 126454038577176) (lf 46731190509573) (lf 46731190509573)) (lf 106114751783081) (lf 6107619411) (lf 2039929)) (node (node (lf 50029859676187) (lf 136350717116456) (lf 50029859676187) (lf 50029859676187)) (lf 16845889723) (lf 14698569883) (lf 3326223))) (node (node (node (lf 2617319431) (lf 3162443) (lf 2617319431) (lf 2617319431)) (node (lf 88255274378863047984037892) (lf 138552827412566) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 56629748359175) (lf 61029942616103)) (node (node (lf 9961593105863934074886) (lf 3252619) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 385059) (lf 6241755205) (lf 9298226494919463764140)) (node (node (lf 117110136316053) (lf 117658213859356) (lf 117110136316053) (lf 117110136316053)) (lf 3691421747) (lf 1531274456545656852) (lf 16846119099)) (node (node (lf 51131384569883) (lf 105565330604086) (lf 51131384569883) (lf 51131384569883)) (lf 69823350956087) (lf 121510733455517) (lf 3359007))) (node (node (node (lf 22541666164743) (lf 3539285) (lf 22541666164743) (lf 22541666164743)) (node (lf 1368103) (lf 16913358972) (lf 1368103) (lf 1368103)) (lf 7896134315035445444742) (lf 57731273498697)) (node (node (lf 82209907429036952849072140) (lf 3539327) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 7315234829) (lf 5436465167) (lf 15906513073)) (node (node (lf 118208171532435) (lf 117658348077086) (lf 118208171532435) (lf 118208171532435)) (lf 1387141674136125460) (lf 135804250415255) (lf 14093884496544365527102)) (node (node (lf 10551960966121102983182) (lf 116561118134336) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 864796144299262110) (lf 8523604047) (lf 3457321))) (node (node (node (lf 110510650499207) (lf 3490145) (lf 110510650499207) (lf 110510650499207)) (lf 127004935774343) (lf 12101532530700077006856) (lf 136904835915977)) (node (node (lf 12013707411) (lf 136349106503696) (lf 12013707411) (lf 12013707411)) (lf 7449468943) (lf 5436465225) (lf 2023635)) (node (node (lf 153933775577096) (lf 15435874339) (lf 153933775577096) (lf 153933775577096)) (lf 105015642742935) (lf 136903761928345) (lf 3293443)) (node (node (lf 2214846493) (lf 15302418532) (lf 2214846493) (lf 2214846493)) (lf 1614019) (lf 778321) (lf 3473717))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473719) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 35736342732825) (lf 16644595832) (lf 35736342732825) (lf 35736342732825)) (lf 46734412161093) (lf 761889)) (node (node (lf 110510650499205) (lf 3342691) (lf 110510650499205) (lf 110510650499205)) (lf 819750800968704134) (lf 119311039013001) (lf 15638241449)) (node (node (lf 15944596496403) (lf 10200834072) (lf 15944596496403) (lf 15944596496403)) (lf 16040452263) (lf 12396576851988690042896) (lf 1859795)) (node (node (lf 88520954912905) (lf 98967321215016) (lf 88520954912905) (lf 88520954912905)) (lf 1107989974220062870) (lf 1117012018828214424) (lf 3449251))) (node (node (node (lf 10000343173) (lf 3293509) (lf 10000343173) (lf 10000343173)) (node (lf 319523) (lf 126458065109076) (lf 319523) (lf 319523)) (lf 125908377247941) (lf 130307766132933)) (node (node (lf 86321394720901) (lf 3309933) (lf 86321394720901) (lf 86321394720901)) (lf 128104447402149) (lf 12175328519692063703106) (lf 2056427)) (node (node (lf 86321931657363) (lf 10201579544) (lf 86321931657363) (lf 86321931657363)) (lf 106114751766697) (lf 14698586323) (lf 16712122584)) (node (node (lf 87421711769747) (lf 12080144436) (lf 87421711769747) (lf 87421711769747)) (lf 68723570860085) (lf 8389369947) (lf 3277077))) (node (node (node (lf 10134560903) (lf 3342667) (lf 10134560903) (lf 10134560903)) (node (lf 99517145063557) (lf 136354743648356) (lf 99517145063557) (lf 99517145063557)) (lf 98531217821735768159698950) (lf 13208364209916567142438)) (node (node (lf 96217938927759) (lf 3506553) (lf 96217938927759) (lf 96217938927759)) (lf 1433773) (lf 14832771277) (lf 13503584176538449985582)) (node (node (lf 6641530511650192507012) (lf 136349911810076) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959840787) (lf 990910679573217476) (lf 16980590828)) (node (node (lf 85837127663781805736230924) (lf 117659958689846) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 69823216672815) (lf 139103053652125) (lf 3195173))) (node (node (node (lf 40133315338245) (lf 3490135) (lf 40133315338245) (lf 40133315338245)) (node (lf 56627600613383) (lf 16912466044) (lf 56627600613383) (lf 56627600613383)) (lf 57729259987013) (lf 66527500738633)) (node (node (lf 7674638256168252850316) (lf 98965710602256) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 15906218125) (lf 7449731087) (lf 130857454665904)) (node (node (lf 118209782145159) (lf 138549069316126) (lf 118209782145159) (lf 118209782145159)) (lf 99517749035156) (lf 9076798002144061472918) (lf 8523817025)) (node (node (lf 88521357582479) (lf 15772155968) (lf 88521357582479) (lf 88521357582479)) (lf 106115691323553) (lf 69825364418639) (lf 3260715)))) (node (node (node (node (lf 1204359) (lf 3178813) (lf 1204359) (lf 1204359)) (node (lf 2214797329) (lf 1597566) (lf 2214797329) (lf 2214797329)) (lf 55530236715013) (lf 6913040483)) (node (node (lf 92919001391241) (lf 3457381) (lf 92919001391241) (lf 92919001391241)) (lf 1384489) (lf 8560262138234951729288) (lf 16712016073)) (node (node (lf 46732801122323) (lf 105563317338136) (lf 46732801122323) (lf 46732801122323)) (lf 8781505959783715618958) (lf 14027432081) (lf 16712130791)) (node (node (lf 972865490711134356) (lf 13087604776) (lf 972865490711134356) (lf 972865490711134356)) (lf 4094124083) (lf 6376087579) (lf 3547567))) (node (node (node (lf 11074117765) (lf 3342663) (lf 11074117765) (lf 11074117765)) (node (lf 29140078370853) (lf 138552693194836) (lf 29140078370853) (lf 29140078370853)) (lf 8412634141899923931268) (lf 1062977070778040516)) (node (node (lf 112711552868493) (lf 3309935) (lf 112711552868493) (lf 112711552868493)) (lf 1044931881915957412) (lf 1695939) (lf 16980484325)) (node (node (lf 117108525670547) (lf 98966515908636) (lf 117108525670547) (lf 117108525670547)) (lf 12953460909) (lf 14698569875) (lf 8523849851)) (node (node (lf 981871590655615122) (lf 117659824472116) (lf 981871590655615122) (lf 981871590655615122)) (lf 33538661785629) (lf 8389369941) (lf 3473689))) (node (node (node (lf 13355835527) (lf 3342673) (lf 13355835527) (lf 13355835527)) (node (lf 125905692565637) (lf 15772467302) (lf 125905692565637) (lf 125905692565637)) (lf 127008023060679) (lf 9076870068535266394278)) (node (node (lf 113811198697607) (lf 3309947) (lf 113811198697607) (lf 113811198697607)) (lf 1417261) (lf 13758931085) (lf 131407143362735)) (node (node (lf 118207768879251) (lf 92369580261406) (lf 118207768879251) (lf 118207768879251)) (lf 12148170899) (lf 990910679573102740) (lf 8523833455)) (node (node (lf 121506840682637) (lf 15772074038) (lf 121506840682637) (lf 121506840682637)) (lf 106115691405495) (lf 1826911) (lf 3326245))) (node (node (node (lf 40133852274697) (lf 3211615) (lf 40133852274697) (lf 40133852274697)) (lf 88859811084653856798556166) (lf 57729259986953) (lf 15638257893)) (node (node (lf 1812111379) (lf 109960827043856) (lf 1812111379) (lf 1812111379)) (lf 4228259887) (lf 14966972615) (lf 1007667)) (node (node (lf 7896026205551489900678) (lf 12214255651) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 34638307680295) (lf 119311441764505) (lf 991297)) (node (node (lf 122606218076303) (lf 13422362691) (lf 122606218076303) (lf 122606218076303)) (lf 106115624206496) (lf 122609976598687) (lf 3211569)))) (node (node (node (node (lf 1089541) (lf 3244351) (lf 1089541) (lf 1089541)) (node (lf 106113677910169) (lf 126457259802696) (lf 106113677910169) (lf 106113677910169)) (lf 55531042021381) (lf 1876069)) (node (node (lf 7379454313395251101828) (lf 3408231) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 26940786663433) (lf 630851) (lf 9150634525732254580904)) (node (node (lf 46730922074117) (lf 116558433779736) (lf 46730922074117) (lf 46730922074117)) (lf 35737416605737) (lf 5839167571) (lf 16577781943)) (node (node (lf 1269787) (lf 125355600674856) (lf 1269787) (lf 1269787)) (lf 94905178124558541550665754) (lf 14967070931) (lf 3326221))) (node (node (node (lf 13221798021) (lf 3457353) (lf 13221798021) (lf 13221798021)) (node (lf 55528088969221) (lf 14362173526) (lf 55528088969221) (lf 55528088969221)) (lf 56630151028807) (lf 1062977070777794724)) (node (node (lf 17043571204103) (lf 3391859) (lf 17043571204103) (lf 17043571204103)) (lf 1044931881915941000) (lf 5436448837) (lf 16980484269)) (node (node (lf 117108525703317) (lf 13087506460) (lf 117108525703317) (lf 117108525703317)) (lf 11879653521) (lf 12544200348022960848916) (lf 114248139091603012690067514)) (node (node (lf 1286173) (lf 136351522422836) (lf 1286173) (lf 1286173)) (lf 1564735) (lf 68725718556701) (lf 3391773))) (node (node (node (lf 7305658333200028598407) (lf 3424597) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1026915284316102788) (lf 16643981419) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 118211393151111) (lf 9076870067985174806694)) (node (node (lf 26940249612297) (lf 3408255) (lf 26940249612297) (lf 26940249612297)) (lf 4094009381) (lf 1695823) (lf 16040730801)) (node (node (lf 118207768879239) (lf 13087522846) (lf 118207768879239) (lf 118207768879239)) (lf 29140480991253) (lf 188022327492678) (lf 8523604031)) (node (node (lf 990879889489035404) (lf 12885450816) (lf 990879889489035404) (lf 990879889489035404)) (lf 106115691307167) (lf 6376054863) (lf 3375401))) (node (node (node (lf 79791760605864921497911300) (lf 3408225) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127005338443943) (lf 12101424440460528091144) (lf 16712016103)) (node (node (lf 10109185075051814354963) (lf 126453501706256) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 7449468967) (lf 16040714383) (lf 1666398938913718322)) (node (node (lf 1261025489527668744) (lf 14227767331) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 170428463505446) (lf 136903762026697) (lf 3227907)) (node (node (lf 1318945) (lf 14362001475) (lf 1318945) (lf 1318945)) (lf 581699) (lf 6376104017) (lf 3277107)))) (node (node (node (node (lf 2483200005) (lf 3547567) (lf 2483200005) (lf 2483200005)) (node (lf 106113677893777) (lf 138551887888456) (lf 106113677893777) (lf 106113677893777)) (lf 125907840344261) (lf 13134568226422340206660)) (node (node (lf 24740957921293) (lf 3539303) (lf 24740957921293) (lf 24740957921293)) (lf 10920940888539839889416) (lf 745551) (lf 1007723)) (node (node (lf 46732801187861) (lf 10201423896) (lf 46732801187861) (lf 46732801187861)) (lf 11879702697) (lf 5839151123) (lf 25233924200)) (node (node (lf 50029725442067) (lf 138549740404776) (lf 50029725442067) (lf 50029725442067)) (lf 16845856923) (lf 16846119067) (lf 3457297))) (node (node (node (lf 4764803079) (lf 3195211) (lf 4764803079) (lf 4764803079)) (node (lf 88255274414894044026257412) (lf 14362329174) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 56630687948871) (lf 57731273252903)) (node (node (lf 9961593105864873598982) (lf 3375481) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 483375) (lf 7315497029) (lf 1957999)) (node (node (lf 99516339626117) (lf 125354795368476) (lf 99516339626117) (lf 99516339626117)) (lf 3959857203) (lf 121510599237829) (lf 2072701)) (node (node (lf 51131384602653) (lf 12214362166) (lf 51131384602653) (lf 51131384602653)) (lf 34638576148511) (lf 139103053766813) (lf 3440927))) (node (node (node (lf 40133852209159) (lf 3359063) (lf 40133852209159) (lf 40133852209159)) (node (lf 30239724216359) (lf 1032299) (lf 30239724216359) (lf 30239724216359)) (lf 8486430125394151096454) (lf 57731273498665)) (node (node (lf 82209907429036952849072136) (lf 83572547584016) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11879686309) (lf 6375989319) (lf 130857723298000)) (node (node (lf 118209782145171) (lf 125354929586206) (lf 118209782145171) (lf 118209782145171)) (lf 1387137825643986964) (lf 9076798002144061571270) (lf 8523849849)) (node (node (lf 10551960982613844549658) (lf 117660629778496) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 860289795624386718) (lf 6375989279) (lf 3522857))) (node (node (node (lf 92919001325703) (lf 3514795) (lf 92919001325703) (lf 92919001325703)) (lf 100617059360903) (lf 114912455614601) (lf 136904835915945)) (node (node (lf 14161191059) (lf 138548129792016) (lf 14161191059) (lf 14161191059)) (lf 11879702695) (lf 5436465169) (lf 2023603)) (node (node (lf 1261025489527668744) (lf 1925155) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 855784546461073558) (lf 1117012018962530504) (lf 3326211)) (node (node (lf 18144022437905) (lf 15435874371) (lf 18144022437905) (lf 18144022437905)) (lf 1630403) (lf 6376005665) (lf 3506485))))) (node (node (node (node (node (lf 1106053) (lf 3506487) (lf 1106053) (lf 1106053)) (node (lf 2214830105) (lf 16912449603) (lf 2214830105) (lf 2214830105)) (lf 55530505183301) (lf 663585)) (node (node (lf 92919001325701) (lf 3375461) (lf 92919001325701) (lf 92919001325701)) (lf 1035927981531660455) (lf 8560262142083443769540) (lf 136904835899593)) (node (node (lf 29138736029715) (lf 92369177608216) (lf 29138736029715) (lf 29138736029715)) (lf 12819226767) (lf 14027448521) (lf 1859763)) (node (node (lf 119307817394325) (lf 100066832859176) (lf 119307817394325) (lf 119307817394325)) (lf 9076653868811560468630) (lf 6376104027) (lf 3457285))) (node (node (node (lf 11074084997) (lf 3342661) (lf 11074084997) (lf 11074084997)) (node (lf 417827) (lf 14227955796) (lf 417827) (lf 417827)) (lf 125907840311429) (lf 130307766132901)) (node (node (lf 95117487743109) (lf 3342701) (lf 95117487743109) (lf 95117487743109)) (lf 128104984289445) (lf 1695949) (lf 1941613)) (node (node (lf 99516071190675) (lf 86871887822876) (lf 99516071190675) (lf 99516071190675)) (lf 97318390276241) (lf 14295916691) (lf 136905708339416)) (node (node (lf 102815008792731) (lf 13087703092) (lf 102815008792731) (lf 102815008792731)) (lf 35738221977645) (lf 6241869853) (lf 3375385))) (node (node (node (lf 11208302727) (lf 3178833) (lf 11208302727) (lf 11208302727)) (node (lf 125906229469349) (lf 138553766936676) (lf 125906229469349) (lf 125906229469349)) (lf 118211393167559) (lf 128108608413863)) (node (node (lf 113810124972175) (lf 3539321) (lf 113810124972175) (lf 113810124972175)) (lf 1532077) (lf 15906513101) (lf 16040911055)) (node (node (lf 7822122132367603810436) (lf 138548935098396) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 92484965266054652776169490) (lf 990910679573217428) (lf 16980590812)) (node (node (lf 121506840682651) (lf 125356540198966) (lf 121506840682651) (lf 121506840682651)) (lf 69823216672799) (lf 1135028616763703500) (lf 3227941))) (node (node (node (lf 22541666164741) (lf 3539287) (lf 22541666164741) (lf 22541666164741)) (lf 56628540203047) (lf 40136939708425) (lf 66527500738601)) (node (node (lf 7674638256168252850312) (lf 100065222246416) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1062946280693858444) (lf 14027448519) (lf 129757943038128)) (node (node (lf 6715326495144419672198) (lf 10604232734) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 99517749035156) (lf 9076798001593970114710) (lf 1040449)) (node (node (lf 122606352326807) (lf 136352327729216) (lf 122606352326807) (lf 122606352326807)) (lf 106115624206496) (lf 69825364418591) (lf 3309867)))) (node (node (node (node (lf 1597575) (lf 3277117) (lf 1597575) (lf 1597575)) (node (lf 4362346521) (lf 116561655005256) (lf 4362346521) (lf 4362346521)) (lf 55531042086981) (lf 106993846205060452603936802)) (node (node (lf 110512261177481) (lf 3506533) (lf 110512261177481) (lf 110512261177481)) (lf 26940786663461) (lf 8560262142083443769480) (lf 16712016041)) (node (node (lf 29139004497941) (lf 10201096216) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 14027399313) (lf 16712130775)) (node (node (lf 972861642219094152) (lf 109962437656616) (lf 972861642219094152) (lf 972861642219094152)) (lf 8254890043) (lf 104576584825608357357961242) (lf 3383707))) (node (node (node (lf 13221601413) (lf 3375433) (lf 13221601413) (lf 13221601413)) (node (lf 55528357437477) (lf 14228111444) (lf 55528357437477) (lf 55528357437477)) (lf 8412670172895966150788) (lf 1062977070778040484)) (node (node (lf 918820095555379332) (lf 3342703) (lf 918820095555379332) (lf 918820095555379332)) (lf 8560081976655523119240) (lf 1794255) (lf 15906676941)) (node (node (lf 117110136283283) (lf 100066027552796) (lf 117110136283283) (lf 117110136283283)) (lf 11879686289) (lf 1744981) (lf 8389615707)) (node (node (lf 981886983952629915) (lf 125356405981236) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723570810925) (lf 6241820701) (lf 3490073))) (node (node (node (lf 11208417415) (lf 3277139) (lf 11208417415) (lf 11208417415)) (node (lf 125906229436549) (lf 136354877866086) (lf 125906229436549) (lf 125906229436549)) (lf 118210990497927) (lf 8781695141208057757862)) (node (node (lf 113811198828687) (lf 3416479) (lf 113811198828687) (lf 113811198828687)) (lf 3288703013) (lf 15906611405) (lf 1076488969238724782)) (node (node (lf 87421443301511) (lf 98966650126366) (lf 87421443301511) (lf 87421443301511)) (lf 12550856883) (lf 1761367) (lf 8523833439)) (node (node (lf 720662262378037388) (lf 136351656640566) (lf 720662262378037388) (lf 720662262378037388)) (lf 106115691405471) (lf 6376087639) (lf 3211559))) (node (node (node (lf 40134926016521) (lf 3277151) (lf 40134926016521) (lf 40134926016521)) (lf 88859811120685952352403462) (lf 57729796874309) (lf 136904835916005)) (node (node (lf 3422724115) (lf 116557896908816) (lf 3422724115) (lf 3422724115)) (lf 3288719375) (lf 16040714439) (lf 811091)) (node (node (lf 7896026205551422750854) (lf 12885426211) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1396149973036711974) (lf 136903762043081) (lf 3162371)) (node (node (lf 7010483411371519295630) (lf 13423370312) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 106115624206496) (lf 122610177982622) (lf 3244337)))) (node (node (node (node (lf 1409359877) (lf 3277119) (lf 1409359877) (lf 1409359877)) (node (lf 106113677910161) (lf 13422649416) (lf 106113677910161) (lf 106113677910161)) (lf 97926090784102505085681668) (lf 55531981545509)) (node (node (lf 7379454317793297612932) (lf 3424615) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 26940786647049) (lf 745549) (lf 893035)) (node (node (lf 46732801155093) (lf 117657945423896) (lf 46732801155093) (lf 46732801155093)) (lf 26941055115281) (lf 6107603027) (lf 16577650871)) (node (node (lf 17044376608787) (lf 126455112319016) (lf 17044376608787) (lf 17044376608787)) (lf 12819325107) (lf 16846151899) (lf 3211535))) (node (node (node (lf 1105927) (lf 3490121) (lf 1105927) (lf 1105927)) (node (lf 55528894341157) (lf 15772336214) (lf 55528894341157) (lf 55528894341157)) (lf 56630687899719) (lf 1892455)) (node (node (lf 25840603766799) (lf 3506547) (lf 25840603766799) (lf 25840603766799)) (lf 483373) (lf 6241787981) (lf 15906480301)) (node (node (lf 99516071190661) (lf 109961632350236) (lf 99516071190661) (lf 99516071190661)) (lf 12953460881) (lf 1531274456545771540) (lf 16980599003)) (node (node (lf 33537051025429) (lf 138550545711156) (lf 33537051025429) (lf 33537051025429)) (lf 35738356244535) (lf 105181121517887267174711324) (lf 3440925))) (node (node (node (lf 1122313) (lf 3473749) (lf 1122313) (lf 1122313)) (node (lf 1026919682362613892) (lf 16644923512) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 127008023044231) (lf 1908841)) (node (node (lf 82208726765350394861289480) (lf 3441023) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 7315234853) (lf 5436465223) (lf 15906709713)) (node (node (lf 118209782161559) (lf 109961766567966) (lf 118209782161559) (lf 118209782161559)) (lf 33538661720085) (lf 188022797295686) (lf 69827243532351)) (node (node (lf 1302559) (lf 13087801408) (lf 1302559) (lf 1302559)) (lf 105015911309471) (lf 8523604055) (lf 3408169))) (node (node (node (lf 84122371432583) (lf 3440993) (lf 84122371432583) (lf 84122371432583)) (lf 100616656707719) (lf 12101532526851584983048) (lf 15638257865)) (node (node (lf 10134659219) (lf 9664552976) (lf 10134659219) (lf 10134659219)) (lf 4228243471) (lf 8781650092566125265038) (lf 2056439)) (node (node (lf 153933775577108) (lf 14362001443) (lf 153933775577108) (lf 153933775577108)) (lf 1396149973036711974) (lf 119311307448473) (lf 3252619)) (node (node (lf 18144022470681) (lf 14362894422) (lf 18144022470681) (lf 18144022470681)) (lf 680003) (lf 778333) (lf 3375413)))) (node (node (node (node (lf 4630683653) (lf 3178821) (lf 4630683653) (lf 4630683653)) (node (lf 106113677861009) (lf 13422805064) (lf 106113677861009) (lf 106113677861009)) (lf 125908377215173) (lf 13134568226422340206628)) (node (node (lf 42333143965709) (lf 3178861) (lf 42333143965709) (lf 42333143965709)) (lf 10920940892388331929608) (lf 876623) (lf 1941739)) (node (node (lf 46732801122309) (lf 15771828248) (lf 46732801122309) (lf 46732801122309)) (lf 106114751783057) (lf 6107586579) (lf 136905775456473)) (node (node (lf 32437673615379) (lf 11275321384) (lf 32437673615379) (lf 32437673615379)) (lf 1126004372998078618) (lf 9224371956933029675162) (lf 3522833))) (node (node (node (lf 2617368583) (lf 3244363) (lf 2617368583) (lf 2617368583)) (node (lf 99517413531813) (lf 126459138850916) (lf 99517413531813) (lf 99517413531813)) (lf 56630687883271) (lf 13208364209916567371846)) (node (node (lf 87420906365063) (lf 3408249) (lf 87420906365063) (lf 87420906365063)) (lf 876591) (lf 5167947789) (lf 69826438291535)) (node (node (lf 117108525670533) (lf 126454307012636) (lf 117108525670533) (lf 117108525670533)) (lf 3557187603) (lf 121510599237781) (lf 8389501021)) (node (node (lf 85837127537679366701088780) (lf 13087719478) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 69823216705591) (lf 139103053717709) (lf 3490079))) (node (node (node (lf 40134925950983) (lf 3408215) (lf 40134925950983) (lf 40134925950983)) (node (lf 56628003282983) (lf 1925246) (lf 56628003282983) (lf 56628003282983)) (lf 8486466157489704943750) (lf 66527500755017)) (node (node (lf 114909770817673) (lf 85771570872336) (lf 114909770817673) (lf 114909770817673)) (lf 15906250925) (lf 7449731143) (lf 130857723297968)) (node (node (lf 100615985488007) (lf 126454441230366) (lf 100615985488007) (lf 100615985488007)) (lf 1387141674136010772) (lf 8191327264458147414166) (lf 1040509)) (node (node (lf 86441664369572614550798350) (lf 125357211287616) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1581121) (lf 8523603999) (lf 3162411))) (node (node (node (lf 110511187370119) (lf 3539297) (lf 110511187370119) (lf 110511187370119)) (lf 127005875364007) (lf 119311039013061) (lf 128108608430249)) (node (node (lf 10403111059) (lf 9664708624) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 5436448841) (lf 2056419)) (node (node (lf 88520954929301) (lf 16643981347) (lf 88520954929301) (lf 88520954929301)) (lf 1107989974220161190) (lf 977398781112287384) (lf 3350935)) (node (node (lf 2214846489) (lf 15436636262) (lf 2214846489) (lf 2214846489)) (lf 1728707) (lf 778273) (lf 3522869))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x154239ac69d0e69 0x17542a84a67886e 0x1bf41c24a69887a 0x230443b437d86fa) (w 0x29ae1a48380870b 0x4f4536c24506d1 0x29c628a855294df 0x2222539c2e1039d)) (q (w 0x21742ab4a75919e 0x29e63d38a778f1e 0x29f62ec8a7b82f6 0x155a53fc4cd0161) (w 0x45c1ad4a818bb2 0x2172542c33b1507 0x2a264178a8791a6 0x198c23b8a8b8aae))) (q (q (w 0x1bc41b94a8d886e 0x22644038643151f 0x218c43287890f16 0x10dc33182630aae) (w 0x1e2e46988008f13 0x5dc1b88a918f4e 0x2a5608b8a938676 0xb0c1e2825d06dd)) (q (w 0x1ddc3e187e30476 0x143b787750ee2 0x1bf4383864c8477 0x2cc06180e2952f) (w 0xcc2164a998966 0x1d0c2a285470d5a 0x1e9a54dc5250e6e 0x2a7e2a98a9d950e)))) (q (q (q (w 0x154a550c06d02f6 0x1c042a34aa38de6 0xcec1b84aa58e86 0x2aa628a8536954f) (w 0x1552468c8d311a1 0x1bec2b24aab8a2a 0x10842a4455f8abe 0x43c1ad45658286)) (q (w 0x26dc35689ae955b 0x2ac63a28a2c955f 0xb2a559c6f70e85 0x64255ac3cf07aa) (w 0x183431f4ab7842a 0x27642ba89da9573 0x15ec5074abb93ce 0x15dc5154abd8af2))) (q (q (w 0x245255fcabd1436 0x2afc49089130aea 0x1ed646787b49583 0x2b0e42e88d310a1) (w 0x1bdc562c74514c9 0x1a3450f4ac78e4a 0x20f2565c7291593 0x234c4394acd9196)) (q (w 0x2b465618538959f 0x1bd2569c5150aa2 0x152459c78f1166 0x22c44314ad5889e) (w 0x1fda56cc89915af 0x2b761b78adb8f16 0x188256fc6930e51 0x233c4294ae18dde))))) (q (q (q (q (w 0x18b2572c87515c7 0x1a2c3164ae78d5a 0x2b3e567885c95d3 0x21f443d4aeb8c12) (w 0x2bb6226856290f7 0x1822577c8c110a9 0x106c2a24ae595ca 0x14d628a853495e3)) (q (w 0x249a579c44f0abd 0x1a343944af58436 0x2be637e836295ef 0x26d257dc3250595) (w 0x153257ec9a90af6 0xccc1f84aff8836 0x2c0e400836e9603 0x1d22582c33b06b9))) (q (q (w 0x28f2583c5a10d4e 0x4ec5154b098e1e 0x1ab43a54b0b936a 0x2c3e3818744961b) (w 0x2c464dc813b145d 0x12943f388711085 0x1c3c3924b138586 0x2c5e50d8a11162b)) (q (w 0x1c9258cc2770705 0xd341b14b1b8e22 0xfa258fc12f163b 0x113c0094b218666) (w 0x2c9611f83689647 0x1edc3c288550a75 0x1fa20dfc5af037e 0x2c123c2c2c30efe)))) (q (q (q (w 0xdf23dbc33b15ba 0x18823f4c3d304ee 0x1ce416548558de2 0x2c9e2e1854695bb) (w 0x2ca624684c3091d 0x1fe2595c2dd0595 0x28140094b2d919e 0x1714359874a940b)) (q (w 0x216443e87fc965f 0x14e4599c35d1663 0x15c42bd8a38966b 0x286c2b98a10966f) (w 0x22c442b4b37966e 0x188429c8b39911a 0x2cf6138837c9677 0x248a59fc87d10b1))) (q (q (w 0xff45914b418b5a 0x2d0e19982b49647 0x22fa5a2c6a70e95 0xb7c1654b4795c6) (w 0x224a5a4c3d5079e 0x2d364438b4b91a6 0xe0a5a7c6ad0db9 0x1d1a5a8c6fb0e12)) (q (w 0x1bcc29c4b538b42 0x1f9e3f382c296ab 0xad25abc4ef0d9d 0x1b9a5acc325047e) (w 0x200a5adc6b50652 0x2d763fc83710f06 0x4a5afcb050676 0x1c5c1c1495592aa)))))) (q (q (q (q (q (w 0x2d8e1a4836296c3 0x2d9634883330565 0x2bfa5b3c21b07e1 0x233c3eb4aff8b82) (w 0x2dae098819296d3 0x1c2a5b6c41f0c61 0x15d43934b6f8e76 0x2dce379835a96e3)) (q (w 0x21dc419c8c11065 0x23725bbc47916eb 0x22ec3ba4b7980de 0x2df600287e316f7) (w 0x12940028b7b107d 0x2dfe010829c96f7 0x20fa5c0c33b06b1 0xd241b24b839176))) (q (q (w 0x2e1e3868722970b 0x175c2a846478c8e 0x214c46788309713 0x6a42de859e9717) (w 0x2e3e19d836e971b 0x1df25c8c2330c41 0x232441d477d8efe 0x18723bfc4a50f26)) (q (w 0x222429987938dde 0x21923c1c78310a6 0x2e4e403888990fa 0xa6a58ec12b1639) (w 0xd3c1654b958466 0x2e6609e8b62972f 0x2e6e2d7811d0a6d 0x1b925cec7671219)))) (q (q (q (w 0x8ac1ae4b9f89f2 0x2e8e1e683ea9743 0x2e964ef840913b1 0x15425d3c6af0c59) (w 0x15ac3904ba98a2a 0x2eb65c985569757 0xdca5d7c75f1479 0xcec2ab8bb19726)) (q (w 0x20de43e88369767 0x1d7c5dac76b13d5 0x1ec63c687b0976f 0x1d7c5174bb982fa) (w 0x2ef610983f09777 0x24b25dfc4090a65 0x1d7c4e94bc18222 0x1ddc3ba80049787))) (q (q (w 0x1dde3c78b028eeb 0x2e22581c7a902f9 0x2f1628a85371586 0x14ec14e8b6910a5) (w 0xfa25b4c4090cd2 0x14da5e3c30305fa 0x2f2e1ae8bc98de6 0x11da5e6c4f90db9)) (q (w 0x131c35d4bcf9716 0x11da35dc6df0dca 0x1ac0bd4bd18cd2 0x2f562948b6e97a7) (w 0x26ba5e8c07117a1 0xe025ebc9a90812 0xd825ecc27f172e 0xe143ec4bdb8692))))) (q (q (q (q (w 0x1f663c687dc870b 0x2c123eec78d1011 0x1e343ff4809822e 0x10542058a128f1b) (w 0x2df65be82c28fff 0xb0a5eec24b17b5 0x20fc25247e38fc6 0x6a60d4859e907f)) (q (w 0x1ea25efc6ad0c5d 0x20c23fcc7f9119e 0x29d43eb4be194ea 0x2f96018836297c7) (w 0x2a525f3c11706b9 0x1d9c4d14be9878e 0x20d6458883497d7 0x45c5e04bed8f5a))) (q (q (w 0x2fbe5f6817c9783 0x2fa25f8cb8b0a71 0x2940ea4bf383fe 0x2fde19c836697eb) (w 0x2fe6038806d11c5 0x26225fdc6b90c5d 0x81c4984bfd8ece 0x2a440bd4bff841e)) (q (w 0x300e57187a89803 0x1dbe3b8876f0009 0xdd23b8c3371779 0x22c43ed4c05878e) (w 0x1552603c7ad0fb7 0x302628a8177153a 0xcec605cbb10aa9 0x303e1e983ea981b)))) (q (q (q (w 0x2994608c76713d1 0x30563c68be69827 0x14dc60bcc0302ed 0x306e60185369833) (w 0x3076111822717cd 0x29f260fc21707cd 0x23043d54a7d83fe 0x30861a7839e8f57)) (q (w 0x2e22611c5151831 0x1d9c5174c258a2a 0x5f43fc835c984f 0x30ae3b3899e9853) (w 0xdca616c33b06e5 0x10a43184c2f8de6 0x30ce038817a9863 0x30d611986690539))) (q (q (w 0x1e3e3c7880106e5 0x15325f6cbed02f5 0x1c44a64c378852 0x40c2a54c3992ae) (w 0x30f60388c349877 0x30fe4c985d7133d 0x2f12620c8d3105d 0x188a621c11d0b5e)) (q (w 0x1ca2622c87d111e 0x234c3ea4c478af6 0x1c82400c8011893 0x15cc3944c4b8af6) (w 0x313e0818536989b 0x314630f8b390a6d 0x21b2629c5230ac1 0x2b362f484a5159a))))))) (q (q (q (q (q (q (w 0x31561bb8b930aa9 0x221a62bc5230a91 0x1bc430f4c5991a6 0x315262ec35d18b7) (w 0x131c36f4c5f878e 0x301c0be4c618dca 0x114c224857e98c7 0x10dc2f3855698cb)) (q (w 0x1554377863e98cf 0x1d14313836098d3 0x1ca439286f70dfa 0x31b6340872298d7) (w 0x1d1438182dd06c1 0x2a740ba4c6f85be 0x31ce2da853698e3 0x31d60cc819b1625))) (q (q (w 0x1c8a63bc8c111ad 0x31ee3868c798cea 0x31f616282c707b5 0x31fe004800702d1) (w 0x2f961a48be517b5 0x1c5c0ae852b0ac5 0x320e57085389903 0x14da642c15d1409)) (q (w 0x23b2643ca711586 0xd8a644c07100d6 0xcb41f84c8b8206 0x306e60d8174991b) (w 0x2082647cba50a71 0x9541b048219196 0x2252648c2c70696 0x1a344e04c93919e)))) (q (q (q (w 0x1440298382992b 0x3dc0188a04992f 0x32661a4836317b6 0x190a64dcbe108ed) (w 0x19d43944c9d8dde 0x325c1818288993f 0x55c2b183830702 0x2aa456185549943)) (q (w 0xdda651c515086e 0x235c402875b0dda 0x225c44c88c11162 0x21f444d8642994b) (w 0xb2a432c8650de2 0xfc419683211746 0x15544328c549747 0x3156652864090cb))) (q (q (w 0x223a445c8c11115 0x2ce430e4ca590fa 0x32a63538744994f 0x18fc3ad8c77112d) (w 0xfc41968ab498ef 0x22c444c4cab87d6 0x214e6498852995b 0x283a624cc491125)) (q (w 0x2245b54c938d1a 0x32c605b8c74995f 0x65c05a80b716f9 0x7e40ee81e10332) (w 0x21666228858816b 0x632446c8b11119 0x1c82622c191004a 0x2ad2659c70d0cde))))) (q (q (q (q (w 0x32d61f583f10656 0xd8a65bc0c50619 0x40c65cc7470e06 0x14cc29c85a11977) (w 0x1c0c6548622997b 0x32fe1b483630456 0x1552660c27f06fd 0x10c43214cc3993a)) (q (w 0x331e1e682ca998b 0xda2664c1a7073d 0x2852665c025004e 0x1d12666c66b0cc2) (w 0x1d1452d4ccf8d5a 0xb2c352869f19a3 0x334e5ed83f105ba 0x15543108c5910b9))) (q (q (w 0x316630684370812 0xd8266ac10306d1 0xbfc5954cd7961e 0x336602486509657) (w 0xd8c1b4834b1655 0x4ec2a44cdb87e2 0x337e383836099bb 0xd92670c40308f5)) (q (w 0x148c66e4ce38e0e 0x134e26980b299cb 0x31d23bec77d0009 0x7e40e081c5013a) (w 0x339e18486e2813b 0x11ea674c7130ca1 0x10dc4324ceb80de 0x33b605f80e690cb)))) (q (q (q (w 0x772677c24f06c9 0x1ef429c85330372 0x218446988c110a2 0x1454204855310ba) (w 0x29ac18183828373 0x19023dec2cb0692 0x1c54660485d8c1a 0x330638a8a6a90c3)) (q (w 0x33c6004800702dd 0x190a5f8cbf108ed 0x33d621b8cf38c1a 0x226644c8ad714e1) (w 0x38256bcca50f5d 0x1c2a025c0470096 0x340b54ca581fa 0x310423b416b82da))) (q (q (w 0x13c1bf416d9126 0x225e46088969127 0x321a460c6110c95 0x2a2423c4c418a2a) (w 0x321e01485489513 0x1f0267bc3d306f9 0x216429947c1903a 0x12945c1882290b3)) (q (w 0x1a7c3a24b838832 0xfac1b18cdb0e06 0x28742048a4699b7 0xd241a6816e99f3) (w 0xb4170825482df 0x29fe0178a7e99f7 0x117a367c6a10d9d 0xff422c445f87fa)))))) (q (q (q (q (q (w 0x11761fe845c88b3 0x116a309c4010c25 0xfec217445b87fa 0x10ae1fd842a885f) (w 0x2d5a216c3fb0859 0x1c4453546a18d42 0x2eae3878baa96af 0x339267ec7110e45)) (q (w 0x4cc1b14ce58ada 0x1aae34b86aa99ff 0x9ba135c22504d5 0x894136426f844a) (w 0xd1e113834684db 0x1062290c3f70a41 0xfd4220441987e6 0x11161fa84448883))) (q (q (w 0x1b12221c3f50885 0xfcc20b46c58d32 0x1b0e34c86c2882f 0x8f2307c69b0c1d) (w 0x57c3f4423d8446 0x33d632d8cf48fd3 0x32d25ecc71517b1 0x12c454d4cb5842e)) (q (w 0x2a660078a989537 0x1211dc2230475 0x1dcc002477b8ef6 0x163bc80048ee7) (w 0x8a3bcc7870045 0x1e8407a40238f02 0x1e063ef82c281eb 0xb0a3c3c7e10585)))) (q (q (q (w 0x1fd41a342c38fca 0xe564058394868f 0x12923d0c83b0949 0x210425247df907a) (w 0x1f9642184a48fc3 0x1482252c8450949 0x21a42c74521909e 0x1fd6442860e8b1f)) (q (w 0x183a405c8810c1d 0x22d437a460f9106 0x20f645c86f49077 0x1cd237ac8b70de9) (w 0x234c3dd4735919a 0xe5646983948f77 0x3d22c7c8d30b1d 0x233c41d40f5919e))) (q (q (w 0x1e76458879c9077 0x1eba3bcc8b10ef1 0x21f43df47af90fa 0x1ee640e87b88f7f) (w 0x20423cfc81d0f3d 0x23243c048119192 0x1e8646487a08f03 0x22823e2c8cb0f89)) (q (w 0x232c3b9481d9196 0x1e1e46587868ee7 0x202a3efc8cb0fbd 0x22ec3e3480b9196) (w 0x1f4645d87d08f8f 0x20aa411c8bb1045 0x22ac3e4482b9176 0x1fc645587f08f93))))) (q (q (q (q (w 0xb0a002c8ab0009 0x22ac3f042c39156 0x1e6643887988fc3 0x1dea412c8711049) (w 0x21c43f2477b90e2 0x206640d88188fcb 0x1f323cdc81b0f35 0x206c3ca47cd9036)) (q (w 0x1fce40d87f28f2b 0x4a256c4ad0025 0xfec00943ff87fe 0x206e4b8801287f7) (w 0x4a1fec3fd0025 0x12a400944018802 0x12c625880128953 0x4a420c98d0025))) (q (q (w 0x27bc009484393f6 0x213e4f98012908b 0x4a434c9d70025 0x283400948719412) (w 0x22064fb801290fb 0x4a441c9bf0025 0x2444009488593fe 0x22ae4d380129143)) (q (w 0x12ca009c9350025 0x2c25940118022 0x3e00784b28017 0x183a259c2290fe9) (w 0x8a4405460f8452 0x202e5ec837c8feb 0x3282458c4ab1535 0x1c54c48b58e2e)))) (q (q (q (w 0x22e632d8c58916f 0x188a45dc23318b9 0x21541ac48c98466 0x199c50948cb8466) (w 0xcf45be48cd8cd6 0x107c24848cf867e 0x29d446548d38d06 0x4450248cb965a)) (q (w 0x244652b800b001e 0x9e449ac7150ca1 0x26363ee837092e3 0xd924d3c3c7154d) (w 0x2c4a4dfc247069a 0x188434b82d3097a 0x10dc4d849d78c3e 0x10e43ba49ef9352))) (q (q (w 0x27ce2a985570a3a 0x27de5248409143d 0x27ee50f86651491 0x27fe4d48665135d) (w 0x2e40ee8cb103c1 0xcac6634a0983c2 0x28361f883eb063e 0xd8254cc4030a95)) (q (w 0x32441a58a9b8062 0x31bc17f82cb17b3 0x316666d83f107d6 0x75262ec81f082d) (w 0x2dea648c36919f6 0xdc2650c5190a2e 0x1d7c5314c5b98b6 0x331e088853a9963)))))))) (q (q (q (q (q (q (q (w 0x5f4680cc030a75 0x34162d781111a07 0x1bbc1b4822b0c41 0x341e29d85330206) (w 0xd6a684cae314ea 0x2d565968ae316aa 0x1d2c3a382df15b9 0x2b762b5872485bf)) (q (w 0x9945be4d0b8e1e 0xb8c12a4d0d84be 0x1c0c1b083630062 0xd8a687c74b0e8e) (w 0xb2a5ecc34b17b2 0x3a2195c32b063e 0x8ac67d82a100ae 0xd044eb4d11851a))) (q (q (w 0x1c042b14d138de2 0x345e131885c9a2b 0xcac39c834b1991 0x88c14d4cc987da) (w 0x14a45c64d19844a 0x4025c6c7370bd6 0x6941a6852b02b6 0x168c2524d1b8256)) (q (w 0x347e3d8817a9a3b 0x34864ae821711e5 0x348e473821d125d 0x14da692c1651931) (w 0x4240bb4d278bf2 0x19c02d877c9a53 0x34b6694817b1a57 0x9743c2834106e1)))) (q (q (q (w 0x34be150829f045e 0x34ba698c34306e1 0xe02695cd311a56 0x1c5c1a4816307a6) (w 0x34ce4e789631a5f 0x2d1269ac5a30a65 0xf4c4b34d378b42 0x1bcc1b84d3993a6)) (q (w 0x2b8c3c585371a77 0x34f60bb87a90f4e 0xfea69fc7390e8d 0x143d24d41817e) (w 0x187c11a84168f4b 0x40c0bb4d438c3a 0x351e1a483631a8b 0x132c1b380350859))) (q (q (w 0x151c2a587030ad2 0x170c0a087470e96 0x4140bb4d498a46 0x353613186429a97) (w 0x151a6a7c4c91221 0x2bc26a8c5c30282 0x50c2a34af18b7e 0x17b42f589109aa7)) (q (w 0xff42dc8d529aab 0x113c223815b1222 0x2bc46aa855d0ac2 0x444344d538a46) (w 0x344a6abc00b001e 0x89c1b9428f851e 0x35663ee8d13844a 0x356e038840908f5))))) (q (q (q (q (w 0x21f26aec26106e5 0x357e52f800b001e 0x3586052808501d1 0x382676c07b19d9) (w 0x27026b1c0bf0152 0x34bc4e34d659a5e 0xf4c1f34d6793be 0x45420a87789ad3)) (q (w 0x5ea3bcc23500ce 0x187c4bc4d6b80b6 0x21f26b6c2230452 0xc40978d6f82ca) (w 0x15a41b083630ac2 0x274c50f87170692 0x15a46a94d718a46 0x35ce0f581ce9aa7))) (q (q (w 0x35d608a81090ee9 0xe2c1e582c3102d 0x35de0818546902f 0x10b26bcc3b507d9) (w 0x7542a584cd005e 0x15a42a34d7b8282 0x27646bfc1411afb 0x157a6c0c5231262)) (q (w 0x33b45024d838bda 0x16ec4884ced9ac2 0x56c0b08a049b0b 0x32160b28c849b0f) (w 0x36261fb83f30a65 0x252c6ac8d2f12d9 0x2b54054804a9b17 0x2ad403d80bf02c2)))) (q (q (q (w 0x143c6b08cc910fa 0x12e68d8a5f11fe 0xc62664c6bd0dc5 0x35aa6c6c2b9057e) (w 0x20743f64d8f8f62 0xb4c25c83190d56 0x1e8444f86aa9b23 0xbac033829c9b27)) (q (w 0x1fcc4128319082e 0x12f435588a7114a 0x364a30dc2d30c36 0x2ad41f647f38d2e) (w 0x365616987f29b27 0x1faa6cbc22b0539 0x188a6ccc3190f02 0x1e844234d9b803e))) (q (q (w 0xfe46a14d9d8a0a 0x141442488210fbe 0x1c4c226855c9043 0x368616986aa9b3f) (w 0x7c20b877d104d 0x15a42b04da387e6 0xf6465b4da58a46 0x5ec14a8372996f)) (q (w 0x2f426d3c7b10fba 0x36326d4c3f507e6 0x17a4566886f0fe2 0x21be1158bf68fe3) (w 0x2b3653a861f1076 0x190a5fbc69b0c3d 0xbac1ba4d8d8de2 0xbb41b74dab85da)))))) (q (q (q (q (q (w 0x894111829c9b5b 0x145c5df85049b5f 0x211c61985049b63 0x1e9409147a18f42) (w 0x1e9669789668247 0x2172423c9d313d6 0x369a6d9c2f105d6 0x12a6dacd990682)) (q (w 0x287c47f8949042e 0x4540be404b94ca 0x36ac6da4db780ce 0x211c38e88c70fba) (w 0x36e644688c29b6b 0x36ee306871d0c3e 0x1fc26dec04b12cd 0x127c24c84a31402))) (q (q (w 0x3d224fc9831b6a 0x1464084819f068a 0xc646cc87ed0ee6 0x14ec2078ca081eb) (w 0x22fa0cfcd890a6e 0x1df4252840f1a12 0x36246db819f0212 0x1ec46b588bf15c6)) (q (w 0xd1652e871d118e 0x18fa251c22b06d1 0x1bc46d347ed89c6 0x231c45f8a750c3e) (w 0xb4c16788470e3a 0x2d8c4e9449f893e 0x1ec40bb81030fe3 0x9526dac71d118e)))) (q (q (q (w 0xd245b183610062 0x188430d861e9b7f 0x5ec3788071052e 0x1ec43ec8da714ea) (w 0x36d438e88c7117e 0x127c2e985dd068a 0x1da43b189830bfe 0x347c46343458eda)) (q (w 0x174e035849f8e3a 0x1c722eec8bf0e39 0x231438e461b918e 0x1ec44634dc18f5e) (w 0x17fc2e983449b87 0x174e3d289d2868b 0x29943d2cd491291 0xa546174d49945e))) (q (q (w 0x316a14ac1790a6e 0xadc16982cf0796 0x36ac40a87ef0632 0x316e6ba8294985f) (w 0x1faa6a4c2071a91 0xd0418c83cb1022 0xdd414e8373059e 0xa5462d817304c2)) (q (w 0x35246c48dab185e 0x1ec43ee820d1ab2 0x364430f41738fb2 0x369c6d582970de2) (w 0xa563d887dd02f6 0x36823f5c4b5082d 0x209c3f586230972 0x20463ba877d1146))))) (q (q (q (q (w 0x1bcc37886ed1599 0x2b363b48a649147 0x5cc14a4c2f8ec6 0x22fc53a876315c6) (w 0x1db43b4871d118e 0xaec6c88d6c98b7 0x19dc2268ce88577 0x182c674ca1f14a6)) (q (w 0x35d61c983ca9a93 0x316a6e2c60d0c39 0x21ec0b9860917a6 0x23143d88ae314ea) (w 0x211c38e88c7117e 0x5ce3b187690eda 0x136c1e481a103bd 0xc6428282b7093a))) (q (q (w 0x36443c184b50812 0x127424b8db08793 0xbb417781df0342 0x1fbc42583c9057a) (w 0x4443ba88150f66 0x36dc6b581770212 0xa720d0cae31b12 0x204413781df80e2)) (q (w 0x1f3c18c82cf1b76 0x36443ba87730fde 0xaf611a8d9a84df 0x1a6c25a858f0f41) (w 0x136c30f86230dd2 0x3b40bd81db052e 0xaf46b5826f01e2 0x2082078cd9102ee)))) (q (q (q (w 0x280424a84a11b52 0x3c66c880f10936 0x3c417682ef03c1 0x21ec30482bb0342) (w 0x1f643e08a75106e 0x22fc45e88c50f62 0x3c60ff871d118e 0x14120d0c22b17b5)) (q (w 0x1c720edc49d092e 0x127a137c7db1186 0x3c6078806b03fe 0x5ec304806b0529) (w 0x23143d88a7510f6 0x3c438e88c7117e 0x1d8c1a2817303fe 0x188a078c76d0ed2))) (q (q (w 0x16da0b9c4bb0982 0x1dd44358109020a 0x35f2082c83f0fc2 0x111423c42958a46) (w 0x1ad455a42bb882e 0xd9c3818746857b 0xc665a2861c85df 0x1a5c6d08785114d)) (q (w 0xf262988da2868b 0x12566cc834106e5 0x209c41685a30575 0xaee3ba877d107e) (w 0x276a24dc60501e1 0x130430e44a19b02 0x16de1778a648b1f 0x231c3d8817d0206))))))) (q (q (q (q (q (q (w 0x168411582970e3a 0x1c41e48620852f 0x5ec0bb86f10686 0x5cc6c787b11b4e) (w 0x1c7446388bf14ea 0x1d8c24d82971b6a 0x3c63b1898301e2 0x152a14bc44d0c95)) (q (w 0x143c24543c98a46 0x23fc33b844d0937 0x11e2374ca1f14a6 0x1a5c5fb47a180e2) (w 0x1fbe2918d7e8fc3 0x36a44f8893313da 0x205627d84789023 0x249a410c03507f5))) (q (q (w 0x1fbe4ab89590fde 0x3c2413c50308f5 0x1ad412a40f18ed2 0x212e3b18a48908f) (w 0x212a00ec01d0539 0x19c15040f181e2 0x15a4576486b846a 0x1ebc0bb48c38a46)) (q (w 0x28060a188709267 0xa7a5fbc76313d5 0x1d8c4e94c5b8fb6 0x35fe60382a09afb) (w 0x40c1158d8182fa 0x29926c7cb6317b6 0x95417187630e96 0xa345b18bdb0062)))) (q (q (q (w 0x35f66be87690b42 0x15a4476821d1af5 0x10ba6c8c5230a8e 0x7546b0848b099a) (w 0x143c19b8677089a 0x283c4778a25043a 0xd0c1b982631b22 0xd4c0bb81030246)) (q (w 0x2fc4274d9b9ad6 0x5046c84da39a36 0x4bc45b83fa9b23 0x151c2a286b50e6e) (w 0x1d2c3a3856515e2 0x15a428783370a46 0x24dc46f8939128e 0x1ac2508d9b1286))) (q (q (w 0x20440bd805700e2 0x287a408c86b1a32 0x151c2b489438ec6 0x1ec46a28d9b8a46) (w 0x281a6d3c71d118e 0x36a61f983f90632 0x369a6d8c763145d 0x11126dacdb100e2)) (q (w 0x100c23d847709f6 0x40c13183c91b36 0x36c46da817d053e 0x352c6d487731052) (w 0x346443587691022 0x1f6453a88371ad6 0x22fc46287dd0f62 0x3c46be871d118e))))) (q (q (q (q (w 0xb2a408c76d0b42 0x35f607383ed060e 0x8ac137c26f0541 0x21c26cdc10306d2) (w 0xd2c1a682cb0182 0x35141b340c194b6 0x39c07480a90182 0x143c19b8d611a22)) (q (w 0x15c4a388fd043a 0x84c0d940c180d6 0x74c0ea80090367 0x1ce439b8cfb04aa) (w 0x1d2c3a382ef0d6a 0x36a619082ca9a23 0x3041468d451a21 0x1ec43ec80711286))) (q (q (w 0x2522688c71d118e 0x2fdc0bd8d110ec6 0x16bc38e88c70f62 0x3c43b688110b5a) (w 0x368c07348118b42 0x283c28783371ac2 0x3502688cd9111de 0x151c2a280e7025e)) (q (w 0x143c19b85230aca 0x24dc46f89390ad2 0x2144274d119a22 0x346c4778a0f00f6) (w 0x4bc0094d419b22 0x21403d85230a8e 0x24dc46f89390ad2 0x4e3f78d111a82)))) (q (q (q (w 0x355a042c6051021 0x1db45fb47ef93ca 0x344611586229023 0x231c6a0c7b102ed) (w 0x355e0818d458e3a 0x16da6c8cda71b61 0x5f4081826f0456 0x1da43b18dc10b6f)) (q (w 0x36460788d9100e2 0x368e25a84b90f05 0x369e3b6876913d1 0x87428783371af9) (w 0x23fc52f87390d6a 0x3043a3874b1292 0x35f60358057143e 0x1f646be811102ed))) (q (q (w 0x37042db871d118e 0x364407887690ec6 0x40c25145b79022 0x10246cd8d028947) (w 0x3c46c885b700e2 0x4c25045b7810a 0x251c2918d7a8027 0x1e9451744a1945a)) (q (w 0x1da43b184a10f4b 0x81c0fa801308c2 0x16dc10681ff041e 0x13ec0218b7a8027) (w 0x11dc28b85191b46 0x20dc14f85331ab6 0x22fc46287d915c6 0x12862048071118e)))))) (q (q (q (q (q (w 0x255a5bdc20f17ed 0xcdc47f4bf79aca 0x1da43b18dbd1acb 0x2dec10681ff040e) (w 0x362434b84a09afb 0x102445f8ae30f06 0x88c11a871d0943 0x4c6be807104de)) (q (w 0x4e04280f10b6e 0x9be34b869b0c39 0x3063d280c11439 0x8bc3558a8f1a85) (w 0x227c40f85b78536 0xb6c0d181c29a87 0x188c35582b705b2 0x227c3d98d430522))) (q (q (w 0x19c6a5876f0eea 0x1f643d887dd00b6 0x22fc53a88c70f72 0x124c24e84170e3a) (w 0x1ec46a5876f103e 0x19c02d871d118e 0xb6416d81c28347 0x350c14886230d56)) (q (w 0x17a424b858d082e 0x21b440f889f0346 0x282c6a587730ede 0x1f643dc8a750182) (w 0x231c45f87dd0f62 0x19c4c185d30e3a 0xcdc1f441a380b6 0x34e469788e1056f)))) (q (q (q (w 0x124c2db42db93a6 0x12766a48620892f 0x345c24b825b0522 0x22fc53a87dd09b2) (w 0x1fac44f88bd1696 0x1ec46a5876f103e 0x231c3ec8d1900b6 0x2a3a24bc0670e3a)) (q (w 0x12e4311861d0522 0x207c3f584970a0a 0x352c3b9876f1092 0x346450586090182) (w 0x1ec43ec8a7510f6 0x231c45f88c50fba 0x1ac0d182db0e3a 0x2e8a060c06700b6))) (q (q (w 0x25644b081410442 0xb6c6978b6301a6 0x1c1c67441a393a6 0x8ac12d826306ce) (w 0x5f4150829f0206 0x1c7446387b10fb2 0x5c440880c10346 0x357a060c7690ec6)) (q (w 0x35c409786e309e2 0x28bc28785bf0b72 0x72c1108a1f14ca 0xb1416e82e319a6) (w 0x2d8c5ec803104aa 0xdca0d1c9d317b6 0x127216dc29b10de 0xb6c12d829104c6))))) (q (q (q (q (w 0x148c2b485490806 0x40c53a8a1f145e 0x1ec43ec817b02ee 0x1c7446388bf0fba) (w 0x3040eb88110346 0x1da43b1828d02e2 0x304038849e8183 0x306009808501e2)) (q (w 0x3420d1c33906c5 0x172400680e3094e 0x23fc39b81470a1e 0x334c3a281cb143e) (w 0x9541628c6f05c6 0x2d8c5ec8cfb0062 0x1c40358a6517b6 0x274c6978d8f00ae))) (q (q (w 0x10ba24bc28d02e2 0x1714287821d1ac2 0x25246b288ff0dd2 0x299416d8263143e) (w 0x40c088805700d6 0x3464250817702f6 0x1f743d887d91b6e 0x1d8c24b871d118e)) (q (w 0x30429788110ed2 0x4e009808501e2 0x4a060cbd90595 0x128402542db96f6) (w 0x29943d289671aca 0x231c3ec8d8b10d6 0x21407887690e3a 0x4c10681ff040e)))) (q (q (q (w 0x724072401385b6 0x3c2f6850903e2 0x13da025c161017e 0x31c28486c708a6) (w 0x1d8c00940858bda 0x3c600883fc8027 0x2a605486b505cd 0x1b9a009c0131095)) (q (w 0x212a0e4c3ed057a 0x1f9a009c0130cce 0x193215ec311062a 0x220216dc6c904fe) (w 0x28dc008800b001e 0xc561e883e88623 0x28f224bc3d307d1 0x4e009849d8ec6))) (q (q (w 0x1582250c13d039d 0x158a282c717190a 0x163638b844f02ca 0x15242cc84471a9d) (w 0x4bc0808c810a8e 0x14142c68a0502ba 0x141629185650692 0x14ca2dbc2650c85)) (q (w 0x157c2898431179e 0x28ac2c284090ac2 0x145c29945d39436 0x14162b485048bd3) (w 0x1ba62e285bd1221 0x298a3d2c7970175 0x1fae4f387b38ece 0x35542af48498026))))))))) (q (q (q (q (q (q (q (q (w 0x17046bd486b9b0e 0x21ec304486d843a 0x2a3e229865492c3 0x35ea5bdc01314c5) (w 0x28ac4a285230426 0x2f3e2d085ad0b66 0xa72669c40d08ed 0x1834131862117c6)) (q (w 0x34663af8b7a99d3 0xc5c1b983411625 0x1eb43c587db053e 0x23ec2d8817b0f4e) (w 0x84c10b825b128a 0x33c36583ed061a 0xb2c48882e90642 0x1ad439c8737156a))) (q (q (w 0x16843a587470d66 0x280c52b8a5512fe 0xa3a186c0710cd2 0xdd4147c3711b56) (w 0x1ea43d38a750f16 0x280c4bf875502f6 0x177c69980710cd2 0x286c5bd85db0ba2)) (q (w 0x4c5228a391092 0x11ec20384a49a87 0x1e2c3ed88351a56 0x1d540bd87a70f5a) (w 0x19a45018a5512fe 0x176c50d8071148a 0x34cc6a185fb0ba2 0x21245bd8a390bbe)))) (q (q (q (w 0x34941c14d438026 0x1eb43ed829d04b6 0x2f6c081822b02fa 0x349638b834916c6) (w 0x98c25d840d0575 0x34c423d84790082 0x1e2c41a81e1180a 0x5ec3d387ad0f76)) (q (w 0xaee0388669078e 0xfb42d382131289 0x244426a8ab5061a 0xb2c19087370d66) (w 0x1d1c39c874b0d6a 0xaea186ca570b42 0x135418689630c02 0x1d1c35987371222))) (q (q (w 0x29544bf85a10e96 0x98c14e42bb9406 0x182468f887e861b 0x22b43614d4980e2) (w 0x1bb405d875b0f32 0xdc401f826304ba 0x1e2c46881e1180a 0xf1c0bd87a70f76)) (q (w 0x25142048d048f77 0x24442df85c51456 0x1b8c39b86950d8e 0x1ad43a2874b0dce) (w 0x258c10b83ed156a 0x13ec47d83370f76 0xaec6a484f90a06 0x29846a18d25139e))))) (q (q (q (q (w 0x19a40388b7b1a32 0x291452b828d1436 0xaee42480131472 0x1eee69985df14c5) (w 0x2442456cc0106e9 0x2b43a28c018e6e 0x29841f68ab50d6a 0x2b610b833714ae)) (q (w 0x3a407380c70ebe 0x23ec19b850f042e 0x13da68cc05700d6 0x1b2c06784470a0e) (w 0x1ce439b82cb1222 0x1d2c3a386b30d6a 0xa3c69540cf94ae 0x29d43c587db06ea))) (q (q (w 0x34b43d487a70f5a 0x280c52a897f094a 0x34ae69d8532851f 0x1ea43d38ae30f16) (w 0xa3c2078d3b82f6 0x176c3aa8d531456 0x33c2d087bb0ba2 0x33e2e685df12c6)) (q (w 0xdbc0be81031145 0x227444a87dd0f62 0x98c3aa87511a2e 0x1d4619b8c1e851f) (w 0x1d1452786a7051d 0x298406786f70e26 0x298c51c87bb0ebe 0x20ec04d8ca0819f)))) (q (q (q (w 0x194405e860b01ae 0xa6412d826106da 0xf143f38317045e 0x1de206bc3bf0eae) (w 0x1dd41a087e70136 0x34c41b8825d04c2 0x1f6c3ce80d706ea 0x143c10b81c88137)) (q (w 0x1e2c04d40d7866e 0x34b43d487a70f5a 0x1f7c25287e50f2e 0x280c52a897f107e) (w 0x316204dc44d0e26 0x103c68289450426 0x28ac06b88fb0136 0x1c4c3af8a611aa6))) (q (q (w 0x33c32b865d149e 0x17442ef89631a32 0xa343dd8a630bb6 0x4c51c8a4514ae) (w 0x190a04dc2bb1092 0x183432e8d1709be 0xf0c5be40cf84c6 0xdcc1ba83410686)) (q (w 0xa6c169861e8393 0x1f6453a81c9045e 0x72644e88950fba 0x10bc019803506d1) (w 0x113424586e70996 0x182214cc677051f 0x2d2c43b863f09ae 0x1afc0bb87a70f56)))))) (q (q (q (q (q (w 0x216c3d88d4686db 0x16bc088836d033e 0x18345d1821d128a 0x29544bf8299149e) (w 0x273c2828a2b14ae 0x16c0338057148a 0x1ac47d850f066e 0x19741478a4e8533)) (q (w 0xcdc28782990cae 0x291402b806b11f6 0x1822147c9cf0a0a 0x21dc27c82998b42) (w 0x1ad43d586e70e96 0xc412a817d065a 0x29845b18bdb0206 0xa3c69286570ebe))) (q (q (w 0x367a147c28d139e 0x28121b6c5690a46 0x1ad40978737116e 0x295c3a585470e8e) (w 0x211c1b344df9aa2 0x1bdc37e85430e8a 0x2444223855d0912 0x298457884df0b72)) (q (w 0x148c2b485650ebe 0x143c19b8057051a 0xd9a3abc06b11f6 0x10bc1a58033006a) (w 0x1b2435a86b30596 0x113437286e70916 0x32407347798cee 0x1cdc10e82cb1222)))) (q (q (q (w 0x251435a86b30e72 0x16842d7874b0e8e 0x1102064c33714ae 0x34b40678643105a) (w 0x21fc43987b11696 0x190a3ddc2630c1a 0x36742208da3112a 0x21340ed882d0c1a)) (q (w 0x85c05680e883b7 0x135406781c912c6 0xcdc5018a5512fe 0x67a056c2630c1a) (w 0x34b408487a915c6 0x182405681db0efa 0x293c13180c90f76 0x28ac3af8a610ef2))) (q (q (w 0x29544bf8757015b 0x11845228a0314ae 0x2dec51c809b051e 0xcdc02d806700ae) (w 0x1ac47d850f1092 0x38a064c2bb0026 0x159c0b380e903ca 0x14a40048007005e)) (q (w 0x1b1c2658911085e 0xdb424586e50dce 0x19745278713089a 0xcdc28780c90cae) (w 0x5c402b806b11f6 0x2dec147836b148a 0x28e442482bb0136 0x111c48840c98026))))) (q (q (q (q (w 0x67e37b87370aba 0x76e0bd8a911809 0x2444223886b12c6 0x2bc40cf87470b72) (w 0x293c131875f14c2 0x148c2b4856506da 0x192c18282ca833f 0x1ad437f87390ca2)) (q (w 0x24420f2c74b0e8e 0xed469e47578d8e 0xd2c4a2839f0222 0x244416585bd0b26) (w 0x1acc3a086c70d92 0x295c37386e50d6a 0x1b4c3a247bb8b42 0xb2c12d87390ca6))) (q (q (w 0xc3c1968321053e 0x228e27c8608909b 0x1f6c42688770f76 0x16840bd87ad0f56) (w 0x1c4c33b844d03ca 0x1d4c1ba484d94ae 0x1e9c3c58b4b1a2e 0x34661318b7d82f6)) (q (w 0x1d7c530884d149e 0x67e51c819f1456 0x1eec19683210181 0x1eac43b860909f2) (w 0x29840f285a102f6 0x11341b68a2b0ebe 0x195c32e8a4f0e26 0xa3414780c9033e)))) (q (q (q (w 0x4c51c8a4514ae 0x2dec04d82bb1092 0x13cc00680d08193 0x33ec01880e3028e) (w 0x8745b18bdb062a 0xcdc52b81711746 0x15c03588fb0a1e 0x273c2828d2f051a)) (q (w 0x172425385f0833f 0x2d8c0f285910396 0x2e8c226875f14c2 0x349432b865d149e) (w 0x1c5c6978505033e 0x67e5228a57139e 0xa3e33b844d091d 0x1b8c07186b50165))) (q (q (w 0x16e42f884f109e6 0x2bc46a884df1aaa 0x15a42b2875f14c2 0x143c19b8a390a46) (w 0x295c52a897f015a 0x67c2308a451406 0x2dec51c809b0192 0xcdc02d806700ae)) (q (w 0x1ac47d850f1092 0x2982056c2bb0026 0xa3c2b4875f0ef2 0x143c056865d149e) (w 0x15c03588fb066e 0xaec5bd8a4514ae 0x2b60098a391092 0x194c37686bd0eb5))))))) (q (q (q (q (q (q (w 0x1e2c468825b06e2 0x258c3d383c703b6 0x15942b18d8702f6 0x113438985230ad2) (w 0x141c28589108167 0x258c12d81da89bf 0x1acc3698d550ca6 0xc8416587390e8a)) (q (w 0x164426f87bb065a 0x28ac3af8a6103ca 0x1c4c33b844d0166 0x1d7c53040b394ae) (w 0x293c32e8d188a0b 0x67c52280ad0166 0x212415d809b0192 0x26e5bd80131472))) (q (q (w 0x148c6bd886d1b09 0x12b405280e4815b 0x16ec02580c70a12 0x148c6bd80ad10da) (w 0x12e19b8d1b14ae 0x7ac2e384c501c9 0x2940e781d50b26 0x2f3c2e98d87027a)) (q (w 0x2442056ca450e7a 0x2b45308b8d165e 0x12c19b8713010a 0x157c5a58cc48167) (w 0x4f429d8d8710a2 0x2b437e83670206 0x28ac2048585179e 0x2b6522860d1436)))) (q (q (q (w 0x29841f680a91569 0x98c674822b015a 0xcdc52b80b3149e 0x12c51584090cd2) (w 0x25a025ca451436 0x3a405f81ed0942 0x3554055850d01ca 0x5c450d80710096)) (q (w 0x33b2025c337051a 0x346c19b804b0a1e 0x279c4b18d3311f6 0x83c0ff820d128a) (w 0x28e404d81f5040e 0x19d467e40138026 0x25e3b38a1e8097 0x2a6038809b93b2))) (q (q (w 0x151c2a484c90859 0x2ce004812f015b 0x5f205fc7390e89 0x40c31080c995ae) (w 0x9545ed419f8456 0x342c61341eb9732 0xa241628dbe83db 0xa34535837f02ca)) (q (w 0xd2467e86750e1e 0xaec63e8dbe8577 0x1d9c52442bb851a 0x171e603829c8943) (w 0x2f6c081822b02fa 0x174e1c1825b16c6 0x1ad43a247798692 0x19a43bc47bb8596))))) (q (q (q (q (w 0xaec250870f02c6 0x157402881668577 0x148c2b580b30ac2 0x1d9c4e947798e1e) (w 0x2a404d82bb1093 0x100c23b42bb8026 0x1eb40a188350a92 0x584218817b07fa)) (q (w 0x15ac05985610aba 0x2e12059c70f0a46 0x1eb409e87db1b2e 0x57412d817b10d2) (w 0x1c3c535837f02ca 0x1d7c4f5484d8692 0x24c463e81ea90db 0x58c2e941eb9a0a))) (q (q (w 0x3414498884d03d6 0x342c1a489db174a 0xaec4ef89bb0cd2 0x2a404d870f051a) (w 0x309c4ed409b8026 0xaee007882083d7 0x1524264800b0859 0x21244dd45d38a8e)) (q (w 0x287c33480b2909b 0x5c43bc87671492 0x1f7444e4b7b86d6 0x176c2e8883e9733) (w 0x4c5bd8c268ba3 0x19a405987788bb7 0x176c4ef89d913b6 0xdac054801302e2)))) (q (q (q (w 0x347c44e40b38136 0x1f9428b8d348bb7 0x356c15e84fb09fe 0x2b8c3ed8835053e) (w 0x102433487a90f5a 0x22423bcc3b702f6 0x1de25bdc26f1a3e 0xeec5bd89831416)) (q (w 0x1f525bdc4090cd2 0x2dec45647778eee 0x36bc5f1862096f7 0x357a5e7c2230452) (w 0x114c39b8c078022 0x2cbc52f81e50e8e 0x301e52f8c06984f 0x301c36384530ca5))) (q (q (w 0x19d45978c270b7a 0x1d9c532894914a6 0x98c682870f0ed6 0x25c2048b7b04b6) (w 0x8f42e3817a96f7 0x2dec25045c78f8e 0x2dd43044b7b8026 0x79428185a11ab6)) (q (w 0x19d4042845311d2 0x2dd633489e50e1e 0x2dd44f085db1a2d 0x1fbc33487550ea6) (w 0x1d7c4f48b8d165e 0x254c4568d051262 0x176e4ef89eb03b6 0x182c3c3822f0c41)))))) (q (q (q (q (q (w 0x10c422286511052 0x20d46ad847709f6 0x5ec3d487ad14ea 0x98c12d8669077e) (w 0x1fba5bac26104ba 0x2cbc0f2873708a6 0x16842d689e90e8e 0x309e33a89e50e1e)) (q (w 0x19d44f58b751a76 0x24c42ed826313c2 0x278c4ec8ba51a0a 0x2cc5bd89df12de) (w 0x26c05480130e1e 0x148c2b585468167 0x2dd60f680128bb7 0x4c5ba8d0b13b5))) (q (q (w 0x19a45e7877896eb 0x21e430447798812 0x1de63bc88ac96f7 0x31f62d584ff0c11) (w 0x340c29981151941 0x11ec63e860109f6 0x1eac571883510ee 0x9840bd87a90f5a)) (q (w 0x10243348bcf0ef2 0x173450f8a5d1416 0x1fba3bcc7671492 0x34aa5e7c5eb0bda) (w 0x2784571878b184e 0x5ec13187a90f4e 0x2f3c4a981db078e 0x27ac3af89e9165e)))) (q (q (q (w 0x1de45d28d051262 0x4c04d80b316ea 0xa241c1409b8152 0x2f940a3800d02ba) (w 0x2e8c10e8b63062a 0x19d40b889c10692 0x342c38787231432 0x34b441640a9866e)) (q (w 0x190c40384410f5e 0x30e40e48c05019e 0x2a41318a1f196a 0xa34033805b1912) (w 0x286450b89730cae 0x18346858c9313da 0x1c3c3918675142a 0x136428b8d948153))) (q (q (w 0x187c3ad82a1096a 0x21dc68186090a6e 0x2b8c53a88d10fb6 0x1eac1da85a10e56) (w 0x1d143d487a70f5a 0xb8c0be83e90e96 0x36fc081822b05ba 0x1d7c50e8b6317b6)) (q (w 0x2fdc4e08a1f0bbe 0x324c4f68657051a 0x19d450a860d1a16 0x2ce509870f0e46) (w 0x2cc1318b7d143d 0x195c5098a150152 0x1c3c04d87230cea 0x67c5b140a98026))))) (q (q (q (q (w 0x27dc529860d17b6 0x195c51789d31492 0x143466440b380e2 0x23442e482210eb6) (w 0xed439587370396 0xfa4558874b0f4e 0x40c16e82e302fa 0x28b45b18bdb1b7e)) (q (w 0x2e8c4ac85df0ebe 0x5c44e18a291a5e 0x320a0cfcd0b051a 0x5f43d48ae314ea) (w 0x2f6c5b1822b0206 0x11061968da88393 0x29d40be8103197d 0x11ec41c88310f62))) (q (q (w 0x274462c8d230a06 0x34143af81c9139a 0x1c8c32b828d0812 0x99407a41c980e2) (w 0xa743ff80d305ea 0x340c110875b0542 0x72c39588d10fb6 0x1e9c3d683b50b42)) (q (w 0xfa43a587450f52 0xb7417182cd02fa 0x2f6c6df81030456 0x177c3af8a4716c6) (w 0x359c51f8ba312ba 0x29044bc89f9138e 0x2cc0cf81c91486 0x342c1ef828d02e2)))) (q (q (q (w 0x1c3c39186750cae 0x335468140b380e2 0x22b2069c5ad0456 0xed452980f584c6) (w 0x1c8c33a844107d2 0x297c1468bd90e1e 0xed4456419f80e2 0x2894220826307d2)) (q (w 0x257a0e4c0711452 0x1de61da807101ea 0x341410980f5127d 0x3d61da80710812) (w 0x8746ad850311e9 0x98c3d6893f106a 0x3d43bc81db02f6 0x341422083e907e2))) (q (q (w 0x296a07ac0710812 0x29343a28ce901a6 0x102407a86a50d3e 0x174430440d380e2) (w 0x10143d585c710ee 0x444682817d0ffe 0x140c49e82cd0b5e 0x25746908213156a)) (q (w 0x98c1f483f103b6 0x29044fc8a3f0882 0x2f640e480d31486 0x34e038828d06a6) (w 0x67a07ac75f1459 0x342c05480b301a6 0x26c39186750cae 0x51a04dc0130e1e)))))))) (q (q (q (q (q (q (q (w 0x11041f440a98396 0x34e10e83f08167 0x18220cfc5ad13a1 0x8ac5b441c990ea) (w 0x2d8c12d810317b6 0x171e1a481630706 0xa7c68b82f10929 0x20bc3ee87d91696)) (q (w 0x83c4f542f19072 0x1de653a861c892b 0x16ac6ad87f31062 0x102433486030b46) (w 0xbc613182f08c07 0x1af429988531a2d 0x10c421d84f71942 0xbc46ad8bd109fe))) (q (q (w 0x33a411a822f0c06 0x142404289e10c1a 0x2f3c3f784d5018e 0x1d7c4f48b8d165e) (w 0x278c4ea896f17fe 0x83c47481ff12a6 0x1c42048669041a 0x16b468789e885e3)) (q (w 0x1c3c14685c70b42 0xbc424a45c793be 0x276c03885c71376 0x83c4ef89d912a6) (w 0xfc2178cd0b03fe 0x171e4708495866e 0xfc4655833711f1 0x8340ff81f50b8e)))) (q (q (q (w 0x26e009809b05e2 0x3c6223844f01e1 0xbc6594842f0919 0x121a2e3c6a30c25) (w 0x121a301c48f0052 0x4bc2a44613885e 0x1eae54d83628d47 0x1c823ffc6bd10b9)) (q (w 0x214e2b7870f0d1a 0x39204dc0130136 0x28f2072c323018a 0x23e64ee88d18ece) (w 0x1a345b849cd8136 0x290e2ba87289433 0x2eba526c54306cd 0x2f640594a9b8136))) (q (q (w 0x2ac6346857e8167 0x2d8c67e87250a7e 0x211c1b04b298e22 0x1bdc37e87450f56) (w 0xdbc400829c908f 0xd8c1b483390456 0x28cc038853f04c6 0x1a3433a8a110afe)) (q (w 0x211c39187250cae 0x2cc1da8b29138a 0x5c454d8a3b1a1e 0x273404d8a37051a) (w 0x20b422240138026 0x2ce03688268137 0x10b2222c4350fd9 0x9a41b948278996))))) (q (q (q (q (w 0x28de3f3877b139b 0x136626c84d70c7d 0x2a6e03c808310d1 0x27b2594c8a90d89) (w 0x2da61fa83f308e6 0x1c92323c6470c99 0x2df63878b758ae6 0x1d0a5e7c57515ed)) (q (w 0x55c0c64bf78d5a 0x30e60238cd8984f 0x1d1263ec6af0dcd 0x63a641c3f10db2) (w 0x1d2a662c383008e 0x19d43934cc98d6a 0x55c5a8856299ab 0xfac5a4874499b3))) (q (q (w 0x1dfc0514b49977a 0x33b603f83fe8eff 0x158468cc4ed08b9 0x263c32f89969a37) (w 0x1dbc40f84189a3f 0x207e64e8a668833 0x3276358824b0c5d 0x34862d7811d1881)) (q (w 0x192a42cc40910b1 0x184431746478c8e 0x215c44686209a47 0x19bc308862c9a4b) (w 0x34b629185629a57 0xd24388889316ad 0x34ce5a58cf49127 0x331a69ac4f90dc5)))) (q (q (q (w 0x13c1444cc78812 0x19bc30886469a77 0x1b641f44d438e1a 0xb5e16b87f29a8f) (w 0x18fa4f9c9f3107d 0x31b26a5c55715b2 0xfc26a7c6ad1566 0x190a195c21d0656)) (q (w 0x1af469a4d5195b2 0x95466580e29a6b 0x148c2a24ccb860e 0x1a1c2b787269aa7) (w 0x357e68488308e4f 0x196c6b0c4091675 0xb40704d678c1a 0x2a1c5a58c68805b))) (q (q (w 0x1ce417187bc98d3 0x2f6c3a3874b0dee 0x2f6c1e68b2a8f7b 0x35ee0b28d2c9ae3) (w 0x14da6bec4090a75 0x22f22c5c5870b16 0xcec1ad4d858f16 0x24ce49987fc9b17)) (q (w 0xcc2a34d8f86b6 0x81c6824d918a8a 0x16bc68081769a0b 0x23aa680c111040e) (w 0x15c03682b30662 0x366e2d68d889b2f 0x20826cec57f0e49 0x367e1b48363069a)))))) (q (q (q (q (q (w 0x81c6d4c10f02ed 0x36d610781769b5f 0x14ea6dbc6570e45 0x262a6dec1110b5e) (w 0x19d434789fd1a9a 0x32b41fc83f50cae 0x2a1c5c48a0a9b7f 0xfdc1fa85549b83)) (q (w 0x37263b18a0a9b8f 0x2a1c6e5c8bd0e39 0x4fc210854c9b9b 0x37466e48a029b9f) (w 0xda26e9c4490c95 0x1c4c14b4dd5848e 0x375e08e835a852f 0x36e638e8db90c41))) (q (q (w 0x376610d82150359 0x9426edc7130ac5 0xccc5b34ddd85c6 0x3786048818e9bbf) (w 0x3532576c71315d9 0x15226f1c3f907ea 0x170c3a44de5883e 0x184e30186129bcf)) (q (w 0x30926f4c98d10cd 0x14cc4fa8851150e 0xfcc1fb83f50ae6 0x37b63c688909bd7) (w 0x5da6f7c6fb0a91 0x158a6f8ca81153a 0x15826f9c56109da 0x17c26fac70f0ad6)))) (q (q (q (w 0x15846fbc56309da 0x2e246df88629bf3 0x37ee1fb83f50e46 0x37f62a384c90a91) (w 0x1c926ffc3350565 0x380e37d8e018af2 0x20ea6f1c6631bc5 0x1442b04e058676)) (q (w 0x11542af4e078aba 0x382e38787229c13 0x1c3c291856b1c0d 0x383e38787209c1b) (w 0x158a708c7bf100d 0x1c346fd4e13809e 0x45c29c4dfb93ea 0x282a70ac3f307ee))) (q (q (w 0x1cac41d4dfb9bf6 0x1ab4359842c9c2f 0x386e036817a9c33 0x23ac70ec3350dc9) (w 0x18fc27c85030d7a 0xfe41f983f508e6 0x148c2b48af091d7 0x388609a8b269c3f)) (q (w 0x1242711c5230ada 0x1c043a34e258a0e 0x38a6335871c9c4f 0x38ae37b87011c0d) (w 0x38460ee8e1106e1 0x1532716c3330dcd 0xffa717c13b083e 0x199c38e4e318a4e))))) (q (q (q (q (w 0x38d629385469c67 0x382205fc6ad017d 0x149c6f24e0982aa 0x2d1e5a3871c9c6f) (w 0x131c2a287010e85 0x11343294e398986 0x1a3c3944e3b8e26 0x27b46f189fc9c7b)) (q (w 0x371a71fc68d0cea 0x39064f88d9b1586 0x3902721c52b15d9 0x2bdc42989f50aea) (w 0x391634687229c83 0xd8c2d081030a69 0x27c470a89a50e8e 0x39142ba86f70dfa))) (q (q (w 0x2b8c7208a0715ee 0x27d41f98dc710be 0x311c487453590a6 0x299a29ac68d0a6a) (w 0x2df44fa8a0b0bae 0x27f471f889b1112 0x1ca434786751316 0x14d44f689bd07ee)) (q (w 0x20dc2fa8b689c2b 0x218c44d8a67177e 0x38fc4fe89f910ae 0x195c33a86811b7e) (w 0x14d44f683f70e46 0x15cc4fa857913e2 0x1c8a44dc9bd1c2a 0x226c4c58b698d1e)))) (q (q (q (w 0x353c2d08dea9137 0x262c475865b13f2 0x32b46cd8de3140e 0x217c4318ae3106a) (w 0x1c7c50589fd1712 0x27d44f8889b0e1a 0xfd470a85730af2 0x14d44f689bd07ee)) (q (w 0x37ae2bf87289137 0x15041b24e158a5e 0x391e1238e418c62 0x27f4475865b13f2) (w 0x1be437e870d0e52 0x7d453d48eb8e46 0x27541998d9707de 0x96c50585d70ece))) (q (q (w 0xed41fa83f7181a 0x219c3ee833b06e2 0x38544f888eb134a 0x20d46568dbf0a9e) (w 0x14d44f68dc710c6 0xfbe44d890f137a 0x262c6f18dfb13f9 0x371c4318cad07de)) (q (w 0x14d44f689bd0a9e 0x23ae601817887df 0x300e1f78e0b13e9 0x300c32b816d1c7d) (w 0x26f41f983f500e2 0x14d44f6889b121e 0x14d63878b6882db 0x5b44c583ef13ea))))))) (q (q (q (q (q (q (w 0x68e08181a282db 0x1b7a0b6c16d1ba1 0x121a1f7c6e709d6 0x111c2838683083e) (w 0x26f611586349137 0x354a601c5771c5d 0x14a42b04c0d883e 0x354e382862c8a53)) (q (w 0x365e3188ddd0c59 0x4a471b4dbf8e0a 0x33160a98cc49ba3 0xfdc1fa8dcd0aa9) (w 0x378e3888c6c9bbb 0xe1a6fdc6b10c69 0x378c0b64e158e2e 0x38de12d86429c5f))) (q (q (w 0x38be6e48e2f1405 0x20ea583cb070c39 0x26943958e3f86aa 0x1a9c1158b850e86) (w 0x18842d08103140e 0x362429c8d9b0c3a 0xfcc1fb8e0113e2 0x217c0b6871107f2)) (q (w 0x21444438a0b1712 0xfd46e083f707ea 0x15ec56f4b8587ee 0x19744f6898b1b13) (w 0x27f24c5cb850cb6 0x280c388898b18f2 0x38bc4fc816d1b92 0x5b438b87249317)))) (q (q (q (w 0x27d46e48a030ae6 0x9e41c1498b9316 0x11c0248cd893db 0x12ac2f84b858e2e) (w 0x314e38b8c529b37 0x2d8a6e0c7111c01 0x1a043904dc98276 0x91c09383649c5f)) (q (w 0x392e08b81769c93 0x213a726caa306e5 0x28a4007800b0022 0x91c1a583609453) (w 0x2bee18d8afa9c9f 0x394613a831d0565 0x312a729c71506fd 0x150c2174c4b8e1a))) (q (q (w 0xa4423b45438066 0x230a72accf5086e 0xf1458948c38e26 0xd41284e57877e) (w 0x386e1068e1a9cb3 0x396e086811f0ef9 0x2c00780111141 0xe640d8491f923e)) (q (w 0x1e2c55183708363 0x7dc6d44399950e 0xc401282aa9cbb 0x233e467835a9cbf) (w 0x1d120d8c1b103e1 0x10c2aa41f18dfe 0x22f43ee8a8706e6 0x1d9c4c14e61918e))))) (q (q (q (q (w 0x1bd44448a709cc7 0x8a411385150bae 0x22e628a88b89ccb 0x33d4733cad90aad) (w 0xc541654e69886e 0x343c153873905c6 0x1c9429f87470e96 0x25f45b1872317b6)) (q (w 0x39a44bd4e6b8e22 0x179c4bc8e6d92e6 0x25dc34486930cfa 0x89402281650566) (w 0x1a4c33e8e6c9cdf 0x1c443918e6d844a 0x398c4b74e718bce 0x2f62739c3d11cc7))) (q (q (w 0x25e41ef83db1ce2 0x5944bb815f1296 0xd241b180f71036 0x343a738ce7317ca) (w 0xfc40a38e6f0396 0x39c44b78e6b1ae2 0x57c4a5815306f6 0xd241b180f71036)) (q (w 0x32920a3c97d17ca 0xb2c40d85c70736 0x25f411f827704f2 0xa22652c7110692) (w 0x51c1c18ca50096 0x2f941b187111306 0x12e1a48e7306c2 0xfc43de81870151)))) (q (q (q (w 0x1c444be87251cd6 0x1ef61a4836317ca 0x343de876712dd 0x329406082dd0096) (w 0x1c444c181470706 0x39cc1b18be506c2 0x1c44636834912fa 0x3dc5f2881a8097)) (q (w 0x12c5ab889316c6 0x1c421b8a7c8097 0x51e3af89828183 0x2da2025c04b1302) (w 0x10dc32147bd8e22 0x158a40dc229044a 0x8940ef496f82ae 0x59458c41df8446))) (q (q (w 0x2d5e20486209633 0x25fa652c2290446 0x260c0258d718ec6 0x25fc3b189828097) (w 0x39be3b489809cd7 0x2cf2738cdc302f9 0x15dc2b24e7387a2 0x2d1e5a385369ceb)) (q (w 0x64273bc06b02f9 0x1e2c6e54e79970a 0x1c746c283729cf7 0x39fe37b8cce9cfb) (w 0x25ec740c5d71cd1 0x3a0e112870d1306 0x1c8c73685d71305 0x39042bf4e6d9d06)))))) (q (q (q (q (w 0x1c8c39486f90dfa 0x39b44bc8689048e 0x390623081710a9e 0x3904736c53512ed) (w 0x3a165d885529c83 0x260c28a8e878bae 0x214c2ba897712ea 0x894720897315be)) (q (w 0x3906025896d044e 0x33d44bc824717bd 0x10dc5d48863195a 0x25ec4ba89730bae) (w 0x1c342bc857b1306 0x1a3c39187290df2 0x39044828b7d12ee 0x399c40d4e41844a))) (q (q (w 0x399e2eb8663086e 0x15d44ba8bb114e1 0x25ec2eb8e6712e6 0x1c3c386898312ee) (w 0x89c11287290e46 0x1c8437d8de49763 0x3a261258bfa9ccf 0x25a40258bb112d9)) (q (w 0x206c4b94e8b9c82 0x32b433a868d12f6 0x3a367458657100a 0xdca747c21507d5) (w 0x25b411382251d1a 0x1a040094e8d8096 0x25a45be89051d23 0x3a344bb8e8b1c82)))) (q (q (q (w 0x132c2154e419cd6 0x1a3c74889689d17 0x153c2b989050e46 0x3a3638787250e1e) (w 0x8a411385151075 0x12c689896c9d23 0x25ec40d889d0fba 0x195c74689770cea)) (q (w 0x399240dc68d12e6 0x2f3c4ba89830e5a 0x3a344bb8e411302 0x3a0c72389789ccb) (w 0x39944b981710afe 0x1be43948e8d12ee 0x2ec44b487230dfa 0x12e025896d1036))) (q (w 0x25d4748885f1751 0x10dc02589050af2 0x260c4bd872d0bae 0x260439187290e1a) (w 0x39944b9881b1c82 0x25ce8d12ee 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372529668),(5,1053962173398220933),(7,1053962173398220935),(8,1053962173398220947),(9,1026920226614485017),(14,89464347758918367367462917),(17,124521868339641412000743429),(22,53198824209243672341971077),(37,16711589923),(66,1040449725315408017),(75,13422362689),(77,15053002578593220976646),(78,25942836127355921462632720756362311845709443399697),(84,66800973678358627643179140),(86,68916741670855888258367620),(89,12101532526851450413073),(90,389300641935207681905832887037490209366020),(95,16980418747),(96,3800421132486674997273),(100,1607802660835196936),(103,13208332683068297371689),(105,106114684526737),(107,76473192211797418792181905),(114,7674633752569565028492),(120,70730204196258027646017668),(122,138552693219412),(130,1382790497486574173689316830798016512346079236),(145,1703885830509216145507382959587332),(163,1024035),(181,963870386419859607),(182,1491011),(183,7896021713497137275014),(185,13134550210374026240036),(207,1135007167897313334),(208,12282404901),(209,12147122197),(212,75566055071195379098968221),(216,4503234731599910820776388678795406),(217,65893578449967793822720146),(220,2048756128993477216217928395120669),(223,25692182568136027200978956),(228,1873549128207302688),(237,38385424085766964454301704),(239,10920940906132227252249),(242,76473634942679432057028806),(245,14228652116),(246,136903626752065),(248,16980476131),(285,28318010464902690997973752619012672195767316824068),(286,10773348927599370608644),(309,10846928735012546469894),(310,10847144907794660253702),(311,1603340298196131908),(327,8523368657784785150088),(330,990910129817329812),(331,8781695141208057897161),(332,1585388571178172448),(347,12953567377),(349,70730204155725630730969234),(350,122105418783587037975224354),(353,14794766160564486242338),(363,37480722203628425615786021),(365,9076843046387410460847),(367,1139539363350585518),(375,1139531664151838868),(376,574473094970082794893887996036),(390,89464348038150891455676424),(392,981902380337037398),(394,106115154444463),(396,107603732989052392986918980),(405,1053948428160311441),(418,307042075775525141743355133986),(419,14757656497436332810258),(438,1040453574143418569),(446,104465886920854),(450,2892073),(458,124826092160020613624643610),(460,1860038328989499447),(484,990910129817288852),(503,129757943029936),(509,108311694327940),(510,109411205955716),(511,116008275722372),(512,124804368744580),(523,11953868503918762827780),(524,2028429149014349121198275170451460),(533,954875284611965060),(534,1026932878649892996),(535,1026937276964839556),(544,128655813984433),(545,12027736546106405347334),(546,108202698242201286787850313),(556,1035945575865450695),(557,963883583378350214),(558,1035941177416278150),(559,1035945575865442438),(586,12953321617),(587,106115154444447),(589,8560194582591139094664),(590,14362288214),(591,544992731664162824),(592,15301640257),(593,12147007509),(594,15053020595190753755202),(596,112709740839044),(598,113809252466820),(600,120406322233476),(601,1837524729771876418),(617,1067447680156934276),(620,13208337187768711651407),(623,1117012568382709880),(642,138555109138552),(656,14757800630218742456338),(660,9076798003793396162710),(666,16711868585),(673,1026942224767164565),(687,999917878962077846),(690,7969952822025367494789),(709,1531276106215890964),(710,7969961829224622252167),(711,107598235323386772811522116),(731,108202698242201285109817351),(739,15436906723),(744,14610393321811133169730),(745,4746648413806832134428326526255252),(749,1121517267924459668),(750,27918278760),(756,1531274456948449348),(769,8560262142083443769477),(775,1819510331262394434),(777,574473094970082798742581878982),(781,28992020584),(803,9187586565073144701154),(848,131407076188334),(849,7969952822025031950483),(853,1639378441399271468),(861,76171108339870595208839340),(865,1648378493358686254),(866,1648386740299874350),(871,131407076245678),(884,9335169515514481582200),(890,1927607717301207090),(915,1121531562515161289),(922,14905536733288342437946),(936,106115624067217),(939,9150661547879103561848),(951,14351864145614343290884),(952,106113543676049),(953,14499438098204019703812),(954,14647012050793696116740),(955,1337603177880895526),(956,15385071003414905503812),(957,14942159955973048942596),(958,15089733908562725355524),(959,2150158270771006118234128973406212),(960,14352044302795457003554),(961,126034501659974905484714052),(962,15089914065743839068194),(963,14499618255385133416482),(964,3800452665382795665449),(965,3383607),(966,3547445),(967,227052842532902),(969,13134568226422340083780),(970,3350797),(972,3318031),(973,3350799),(974,3481873),(975,3547409),(976,99135754491495030974652441),(978,14462598659849064669190),(981,12148162693),(983,3514649),(984,3547417),(985,16643981377),(986,3416349),(987,2287643992259098345492),(988,3547421),(989,1139548160383205550),(990,16711606441),(991,3514655),(992,3547423),(994,3219749),(995,3252517),(996,3285285),(998,3350821),(1000,3252519),(1004,3547433),(1005,3481897),(1006,3547447),(1007,14499618272979467206722),(1008,1603340298196131876),(1009,14610298719827390726178),(1010,14942340130748496445506),(1011,14905446625006743552034),(1012,869295344739147911),(1013,16644571256),(1014,108202698242201286787850310),(1015,981897982156210240),(1016,99515735457846),(1017,37480722203628425615786028),(1018,1769970735361318978),(1020,2531609),(1023,13208945174268498190374),(1024,2548009),(1028,11363577185613537116185),(1029,8634116662475879710870),(1032,1572985),(1034,12101532530150321209352),(1035,2555846072693576652367855465283614),(1036,3350847),(1038,3219821),(1039,7261949420530040974526888299511846),(1040,108312969494662),(1041,3252549),(1042,3318085),(1043,1067478469435760772),(1045,3252551),(1049,3449161),(1050,3481929),(1051,3514697),(1053,1878068121400131634),(1054,1945622115810689074),(1055,14610298737421724516418),(1056,756685010740740136),(1057,1026900988382969956),(1058,900800198816596040),(1059,1139546510713069736),(1060,12214345782),(1061,15301812324),(1062,12886392886),(1063,954843394345042004),(1065,16711868617),(1066,13134550210372348305444),(1068,267426484283608800526548410404),(1070,13208364209916567396390),(1072,1040435979809603759),(1074,257522661221316978011508498470),(1076,864771401797632064),(1077,614083549412826601206813065336),(1078,12885925952),(1079,99515734843429),(1080,1134987379439861884),(1085,3514721),(1086,80273342496894),(1088,963850593599782998),(1089,819735405523927094),(1090,1035908187637710950),(1092,3514711),(1093,3449189),(1094,3481957),(1097,1121500773102297223),(1099,3449191),(1100,197368646131797),(1101,8449581681490282537161),(1104,684627416702812184),(1105,1585381974108504096),(1109,810728206269186100),(1110,2287643984012358393864),(1112,9335043413626075128008),(1113,1860053722890649650),(1114,569517707998579924663146971289),(1115,38884340957047103400135936313234882695),(1116,3800484190580992712740),(1117,881506399244266231986032812052),(1120,9076870068535266418886),(1121,1040449725718405270),(1124,107598382910851808959569961),(1125,126034354072493372836585513),(1126,1026930674324283433),(1127,419245489656327939787882393938688118669316),(1128,14362001473),(1129,8449581680390435315848),(1141,187468410421256),(1148,14362869846),(1160,1117012568181407864),(1167,981897982155882520),(1177,169876694179860),(1178,8560329705973257527462),(1185,13422764104),(1194,711649014467035166),(1200,1932095923363119136),(1207,74356907868128918665355417),(1208,8560329705973257527465),(1221,1253443),(1222,238048428613682),(1235,1396185707164639263),(1246,1062977070777794597),(1247,1031423831812767891),(1254,1396172513025081351),(1259,3969674219586581375372662935562599130225475618),(1270,9076838516396282683542),(1271,8486403092793753395252),(1273,465523892125557326400555437718122615029764),(1275,1026930674659663941),(1277,1026930674659958889),(1279,8412616116501197168692),(1280,76170185763930494244798588),(1282,1116972980930379896),(1284,3189150858733424164177580376735061221398781969),(1286,1053948427959009425),(1292,136905708183753),(1300,981901280825409620),(1307,3456759802610970293228846808983953707645419524),(1313,136904768659657),(1318,8154420255614295228580),(1331,12618036868861838114889),(1332,1540287703248683087),(1333,1107989974220185750),(1334,99517144924293),(1335,99517144998021),(1336,188022797295701),(1337,6383316631413488566420),(1338,3416421),(1339,227055460081734),(1340,154487692648518),(1341,3468379737510031597576),(1342,391851652568784904),(1343,108313439240333),(1344,188022327394335),(1345,11363577188362316300313),(1346,11363577188362450542617),(1347,3383639),(1348,12654934852911363571720),(1349,180875971715142),(1350,31133308234815862963773448),(1351,74357719596934553157623974),(1352,2547993),(1353,2287643992258695602196),(1354,3136225745947647541273),(1355,1071984270166614182),(1356,990909030103941189),(1357,7084310912915574169664),(1358,2810137),(1359,154487692648530),(1360,28412966863747914834059281),(1361,188022797295667),(1362,9335115471769868869780),(1363,170428463505461),(1364,1531274456680013844),(1365,188022327517254),(1366,11363464594523139842073),(1367,1067452076055625780),(1368,9187528006731908677784),(1369,139104798736604),(1370,1053948428495978655),(1371,7969862721992052097160),(1372,13208364209916567396422),(1373,8006751685094735937600),(1374,1121515614495211592),(1375,977365239832674376),(1376,977347095474798616),(1377,2810197),(1378,137454792196220),(1379,1121526064083878012),(1380,136904835055688),(1381,136903694205000),(1382,16912466041),(1383,2892119),(1384,1544781406935744532),(1385,3468379745758919294996),(1386,64987179143083960426365063),(1387,2924825),(1388,2941271),(1389,2548021),(1390,136905708200149),(1391,136903694819497),(1392,13134550210373355077668),(1393,3416405),(1394,1535779156154515488),(1395,1139538264443338948),(1396,8707894651363880632489),(1397,1544786355409256480),(1398,8523368657784919367830),(1399,3449173),(1400,9335025395928628043977),(1401,8191327264457543041159),(1402,7121168378863580069916),(1403,16711876809),(1404,16577372308),(1405,1053948428160475305),(1406,8006697660043565269044),(1407,7969952819276588228756),(1408,12953395360),(1409,1873515038850056200),(1410,1387138925356941332),(1411,881489781753121847771413585988),(1412,136905774579798),(1413,9150274193224595308596),(1414,16980418780),(1415,16980476083),(1416,689132665060360244),(1417,2150158270771006118241827568320546),(1418,16711876823),(1419,972887478728573000),(1420,9076766458802244755591),(1421,16711876791),(1422,12147990675),(1423,14295670931),(1424,12953567401),(1425,968384434159108228),(1426,99517413531796),(1427,9335025395928627650708),(1428,1765480330611507246),(1429,1053947328648847525),(1430,3416373),(1431,16980222109),(1432,2793781),(1433,1535756613347213332),(1434,25692699239112873404039188),(1435,977365239832690760),(1436,2924885),(1437,257522057164249056065618214932),(1438,855784546259771542),(1439,3514709),(1440,1134990675222896664),(1441,1044941227764777096),(1442,16980344941),(1443,4464580490782197825556),(1444,76473782516610576491471005),(1445,3383655),(1446,2941285),(1447,1139541563179573456),(1448,116010759012502),(1449,16980590685),(1450,15384967400829514850324),(1451,107598235323386772274618404),(1452,8560158544446727987336),(1453,1139538263033618601),(1454,169878707691570),(1455,279253417023799316),(1456,968374537145335958),(1457,12282405012),(1458,905329639316308104),(1459,106114684526745),(1460,16712122537),(1461,7969714102104837128325),(1462,8560320698775009566884),(1463,9076816018191502762162),(1464,1121531562716471497),(1465,1387154318989631508),(1466,136905708200089),(1467,13023869734385554604040),(1468,5608458756888971116553),(1469,1909577925226266656),(1470,16711868569),(1471,89464347885020807342129157),(1472,1387141674270367780),(1473,2150183033198643116711202311913476),(1474,7969961814377993674887),(1475,16712007911),(1476,1540300897388216390),(1477,2793801),(1478,1139531116677685405),(1479,1396149973036736550),(1480,107598235323386771133603881),(1481,2810167),(1482,89464348029142593159110694),(1483,1053942930132549804),(1484,2941239),(1485,1531270608053510173),(1486,105563317854232),(1487,130857454403665),(1488,1387199398496583700),(1489,128655813959840),(1490,8412616123095850721344),(1491,1044961022799618244),(1493,136904768676053),(1494,170980367065158),(1495,14362320982),(1497,3468379737511575330854),(1498,12885934205),(1499,1572989),(1500,1950076232515354632),(1501,14228103252),(1502,106114684543133),(1503,12544240884268099321929),(1504,810733700538114069),(1505,12214837302),(1506,4685887373722404831252),(1507,12953444519),(1508,1531274456545517588),(1509,102770058275970783453151252),(1510,130857723297873),(1511,16711852233),(1512,99135643779503741924089881),(1513,1261030437799796753),(1514,9076816018191838306482),(1515,8412616116498780954676),(1516,125356876406952),(1517,12282405028),(1518,125906363785389),(1519,1139538264443338916),(1520,2924873),(1521,2924841),(1522,12282404997),(1523,11363577184513824161817),(1524,38386530966984125631946777),(1525,105565196902452),(1526,180871810457608),(1527,1481701871268823048),(1528,257517220870620737397615394824),(1529,4685855830930679390233),(1530,8117288054694178070661),(1531,139105000005852),(1532,756683907134595081),(1533,9335097462319832473764),(1534,105564391596072),(1535,105563585519641),(1536,9335183041156771053688),(1537,8449599694788474871961),(1538,1396185707164516383),(1539,119860593524862),(1540,3210116313278843133972),(1541,3210102802481504731174),(1542,8449599696438682099913),(1543,106115154313375),(1544,138551351042172),(1545,16913006716),(1546,15975263202941212065817),(1547,187468880224276),(1548,3394583760613008416788),(1549,27808430166941764950327304),(1550,1387155418031349785),(1551,869299193499607185),(1552,1126004372998119578),(1553,3394592769461530599444),(1554,1540300897388240966),(1555,7969961814378463568020),(1556,16020111946448387969286152),(1557,11274821672),(1558,170427993727014),(1559,2064505),(1560,8560320698775009263749),(1561,1261048030589878297),(1562,89464237222577360865640456),(1563,8449599696438547349637),(1564,9076843046387410083975),(1565,990909030104334357),(1566,89464237222577360865640473),(1567,117659019239464),(1568,423388948346871828),(1569,4685864854623749578781),(1570,972865490711134341),(1571,136904768561305),(1572,2941225),(1573,1121523866067869849),(1574,136904768675993),(1575,1531305793096949842),(1576,2190757759251544686369216355663892),(1577,8191327264458348617878),(1578,2576138397908276708165766120661030),(1579,972895731307806868),(1580,76473192193778621430956192),(1581,15680200863405396246536),(1582,14315051745353585434628),(1583,314463067140644518311135330335),(1584,130857454641328),(1585,1337586683192967176),(1586,8523373159735077953688),(1587,12618144960200697258015),(1588,15237506058024617959494),(1589,1139547610292093109),(1590,16712122597),(1591,139100369068205),(1592,1544752266052009992),(1593,12544348966810663755796),(1594,17613853160286055090968586459025743899),(1595,2576168110282645202722654188519486),(1596,16712122599),(1597,2040039),(1598,1044961021591658672),(1599,963857191877664901),(1600,972895730301067411),(1601,1139548160316154016),(1602,9150553435095270719608),(1603,7969952822021810364549),(1604,900799093062967305),(1605,12148162581),(1606,12953428128),(1607,841868142865338988141386137620),(1608,68916889100670197430460564),(1609,1121524414547656776),(1610,1121524412534292534),(1611,1107994922022486151),(1612,9150409318807683252344),(1613,13171443683126738976776),(1614,1044961022799421613),(1615,16711999704),(1616,2150145892881844370974053398265860),(1617,3800443658184346378260),(1618,13134550210373489336355),(1619,12581165904211053658180),(1620,16980590701),(1621,128655813771423),(1622,3481959),(1623,7969898751339095335045),(1624,16644022392),(1625,136904701681880),(1626,128655813763217),(1627,71937838568131166416920721),(1628,139102986346644),(1629,139102986346517),(1630,12544925480339727073348),(1631,107603732813436196976631876),(1632,1040435979809628310),(1633,108211478896886720403914790),(1634,74356907723996135383269511),(1635,102762421323924269040902169),(1636,16980345005),(1637,310372082434174708282176697775766365151372),(1638,1035937873579024425),(1639,16980590821),(1640,137454793089148),(1641,99135754586070623149162501),(1642,136905708331224),(1643,139104060088484),(1644,74356907868122320588816537),(1645,1139516820744831124),(1646,7969952822025031950489),(1647,15235195044),(1648,12101951378660031799304),(1649,124806717800596),(1650,968391031027835033),(1651,1062963874087960751),(1652,257522661737762751783578664968),(1653,99135754491495030840434705),(1654,7785431306752970793092),(1655,1031423832416747653),(1656,963870386419851397),(1657,13208337187768912887846),(1658,13208332683068834390054),(1659,869295344537821334),(1660,9298185943824139460677),(1661,125355601207437),(1662,16712007863),(1663,99517748977817),(1664,46733807820825),(1665,27808430103891370167140360),(1666,382843353668198408),(1667,881516073344047783783642603588),(1668,126037194884609667079249988),(1669,16711868629),(1670,17614360195764927671581866039235985412),(1671,1139536064815734952),(1672,13134824933800324931652),(1673,20804198435),(1674,9261373529272213880982),(1675,108202919607636520111366185),(1676,1035950523265114246),(1677,4990042280206309504225034221305990),(1678,123314344729317302069723202),(1679,8486403086198965608488),(1680,423386199433322525),(1681,1062977070912282788),(1682,12581147888163075162148),(1683,12544213858821842673684),(1684,1261054627055607827),(1685,1121526065091354820),(1686,9076770979996407218326),(1687,968380035039142047),(1688,170428463505427),(1689,15237474531176885067814),(1690,129754184147025),(1691,16979435613),(1692,869299739899117598),(1693,1035923583082487959),(1694,27808430076882417256439828),(1695,16980345019),(1696,238046415101972),(1697,136905171460325),(1698,544992731664162836),(1699,130307765838014),(1700,28413151322181453278871577),(1701,33249297426094277889024070),(1702,108202698242201285109932073),(1703,139104932896988),(1704,12654934865557425012774),(1705,1062977070777917636),(1706,9150589481488032718968),(1707,671102871911268377),(1708,29058588707),(1709,812120101569144593535388164121),(1710,1396146124410396679),(1711,99440826853087825235714116),(1712,257522057164249056065953759252),(1713,435807185773826451725500874887),(1714,106114751381520),(1715,31133566480230643780583444),(1716,869295345208918175),(1717,1261030437799796743),(1718,1603406818918072355),(1719,7932924193449842868350),(1720,16644038691),(1721,48362899556348771184009356),(1722,96114251792847536963043358),(1723,990910679573217301),(1724,106114684551231),(1725,74356907868130567932797063),(1726,12544240884268099248148),(1727,10367538570177045364744),(1728,257506036793989633953746812936),(1729,7969961827575153287318),(1730,3088695),(1731,9150553421901131186296),(1732,136902687924377),(1733,1387141674270367764),(1734,13208337187766832357414),(1735,2213848007115335213076),(1736,990910679573217413),(1737,8633945517992719941791),(1738,37480722203628425615786033),(1739,70126147164355531113824388),(1740,262462633281657466569179283472),(1741,122609372602526),(1742,9187586551877662736536),(1743,108314043252870),(1744,1639378441399271473),(1745,126034354072506568654069837),(1746,9076798001594171465878),(1747,16913006713),(1748,1261037034869596185),(1749,170427993694255),(1750,11437229051170506792998),(1751,153935184896025),(1752,14228070484),(1753,13208337187768912715823),(1754,153935990169620),(1755,16712122473),(1756,4464580495730872451108),(1757,4464598511778985189412),(1758,1531270607113789465),(1759,70126147096801536703266948),(1760,136903493345433),(1761,3088665),(1762,13134568226422474448964),(1763,22951944259),(1764,117110270763161),(1765,27649843304),(1766,23019331688),(1767,8117540287063193264261),(1768,8449581680389965160595),(1769,74357719601440902302261449),(1770,125906229469332),(1771,11363577188362316300317),(1772,8043649699386536173714),(1773,8523368657784919343254),(1774,66527433515075),(1775,106114214764697),(1776,7969898756286629200020),(1777,16711983287),(1778,8449581680390569533588),(1779,1139548160517644445),(1780,188570405363762),(1781,9187523501482879549592),(1782,2924853),(1783,1112507869512106132),(1784,3210048738393644539924),(1785,9076770979996205965462),(1786,9187478466036428849302),(1787,609133904986603922695329661078),(1788,74356981659611562715103382),(1789,1044961020786090148),(1790,972894631594926228),(1791,1044928033423761544),(1792,136905708183705),(1793,136903493574809),(1794,15385134050509878386741),(1795,9076798002144061571207),(1796,8191327264457945718919),(1797,16712007895),(1798,1121518367436087431),(1799,136904768684247),(1800,28412044404934395033804826),(1801,74356907868128918665224327),(1802,7932955736241568268438),(1803,1878139039900123186),(1804,1139541011276013700),(1805,153936527040529),(1806,1071984268623028369),(1807,1139528917520589001),(1808,9335025395928627650713),(1809,1139528917520195737),(1810,8560262141533687939208),(1811,16980345043),(1812,206716306792489),(1813,1130525566757953671),(1814,1062977069368484009),(1815,136905708314840),(1816,117112149426308),(1817,206716307021865),(1818,990910679572709523),(1819,13208620915095327490118),(1820,9335043411976606326989),(1821,8781695141207319584934),(1822,16711876777),(1823,126035018141776923609833493),(1824,16980025379),(1825,8523368657784314970259),(1826,16712122569),(1828,8449424035159406223507),(1829,1261054628464951321),(1830,12618969113984703586342),(1831,125906632220841),(1832,1044962118888398984),(1833,1040435979809603750),(1834,59489605699247644798192750719882567717),(1835,21103644591356310488466181658901839906),(1836,887308094182588581),(1837,123615801299355078483943430),(1838,1261037034802487321),(1839,792726454291046533),(1840,13909236889828251287559),(1841,1572899),(1843,75264192591703943576887444),(1844,3800484194429417627686),(1845,2031651),(1846,136900539760675),(1847,16912424995),(1848,1697874653382606856),(1849,869295345141883030),(1850,7859258841835083341957),(1851,10330361346455935025169),(1852,65289927183388373549236359),(1853,20871848040),(1854,544992733207871526),(1855,16980566245),(1856,4685936921015021543462),(1858,3468379744108645072934),(1859,4685864852973475479590),(1860,9335097462319832539309),(1861,1067469673342738564),(1863,106115624067225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755963,get4 s2755963 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755963 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39ba396c5ad1551 0x12e025897f1c82 0x5f240dc2151b25 0x1a044bc497f8406) (w 0x2ea62bc87289553 0x25ec67a8b4d1949 0x1a0433a897312f2 0x2ec632b82250d1a)) (q (w 0x88c4048adb1a25 0x1c8a56dc04b12d6 0x2ec47354d939762 0x24a410a8b489763) (w 0x10dc62f8c431296 0x260c4bd857b12e6 0x1c8c39486f70e1a 0x25f411382251762))) (q (q (w 0x39ac28a804b12d6 0x2b6c48281471302 0x1c446c9494b9cc6 0x252e735894b12da) (w 0x2eca4bec5c31251 0x2d262eb8adb886e 0x25b44c1897b12e6 0x1ca4388870d0aea)) (q (w 0x12c4b582250e46 0x34aa5d8c94b12ea 0x1c042a54d938a7a 0x24a42e18de71c83) (w 0x252c70089749253 0x1a045d84de78e22 0x77c6248cf49c8f 0x1a3433a897312f6)))) (q (q (q (w 0x195c1128e4712f2 0x77e6f389051762 0x43c35384031251 0xd746b686210206) (w 0x227444a878d14ea 0x25cc4bc897b19ea 0x89434986890cfa 0x25ac1148223044e)) (q (w 0x26044a589750096 0x24a65d88657028e 0x1a9c087897d0e95 0x25a24bdc61f06ba) (w 0x379c482892903be 0x24a66f78e0083bf 0x25b24bec7dd06e5 0x25d26acc1df1ab2))) (q (q (w 0x1fda6b6c94b1c06 0x1524081835d0f1e 0x224431084031ada 0x89c11285791ab2) (w 0x252c4ba82290446 0x2ec432b81df12da 0x25ea112c04b12d6 0x344c4018b2d14ea)) (q (w 0x88c1138225120a 0x25d4025896b0452 0x26040ef896d1296 0x2aa45d88657028e) (w 0x170c3a341479762 0x260c0a38d7083bf 0x88e5988536828f 0x39b2112c6691949))))) (q (q (q (q (w 0x2df44824227828e 0x241668589748453 0x252e0a38e0b12ed 0x8a40258c1d12d5) (w 0x25cc11288910f1a 0x252c340868d12f2 0x89c4b4814712ee 0x12e0a38977120a)) (q (w 0x1b3a0a3c14d1c85 0x89636f86e709d6 0x10aa025c04b1cd5 0x86c1f64227806a) (w 0x24162b88aec8453 0x183a487c98b121d 0xfe4259460f87f2 0x1fd61fc87f48967))) (q (q (w 0x37d22a1c4c90a85 0x15a4606494b8a46 0x25ae2bb8dd092d3 0x33ca0a3c571028d) (w 0x1c34323496d8cb2 0x25ce2628e388c8f 0x2c624bac7171af5 0x19e472849778e2e)) (q (w 0x25ee33d8c4a92f3 0x22c244dc5691135 0x19646dd48b18b72 0x260e38b8cd89303) (w 0x33a24c5c6691ab5 0x12bc2f94aa98cba 0x1be432945ef8bde 0xd3472445f38c9e)))) (q (q (q (w 0x194e32e8d168c9f 0xbc225bc4b71b45 0x28fa58cc48d0066 0x28125d8c6610cce) (w 0x2f6a606c99b0102 0x340544c1d847e 0x347429940a9800e 0x13ec02f8ca11cb6)) (q (w 0x47c239847709fe 0x16ac2524c4b8096 0x18345c84ca58b46 0xaee00882ba9723) (w 0x33662e181411971 0x244a674cccd1a3d 0x14e25bccc8916f2 0x34dc4644cf39c7e))) (q (q (w 0x22fc5718a75177e 0x22fa689c6650e3a 0x25f25aac71d16aa 0xa6a4bec2630676) (w 0x19746d982f90eee 0x1f523bbc65304c6 0x98c19d8d178f1e 0x1cbc28c883c9a3b)) (q (w 0x12f46d0877b082e 0x187c4eb801b08ce 0xf44be88910c42 0x227c68e829d0536) (w 0x5b43f38781104a 0x197432180cf06d6 0xcec3bb860d04c6 0x12c32986990466)))))) (q (q (q (q (q (w 0x1ccc28f883c8e5f 0x105c650883c8a3f 0x20fc3f988230e62 0x317220bc04b097a) (w 0x147c41e876f0a2e 0xb4c39784170e66 0x188430f8467097a 0xdac0b6897d1122)) (q (w 0xa6c3298699019e 0x1974321829d007a 0x105e025860d04c6 0x25244dc8cff1249) (w 0x8e41ae451f8dfa 0x106602584188e63 0xcbe35a832f0dcd 0x1d1a399c5d713d5))) (q (q (w 0x343a3c0c7370b7a 0x1d1c58686f716d2 0x2df4009890c9047 0x26ec1318cf513ba) (w 0x14ea412c9df1312 0x2f6c081822b1a4a 0x342444a882516c6 0x277c4ec8ba50c1a)) (q (w 0x19d4340868d13c2 0x3102412c6570d1e 0x2be44ee81030e66 0x276c41287230e1e) (w 0x208e41185a10b86 0x209625384af0b91 0x223441ece550c41 0x214442b8b4b106a)))) (q (q (q (w 0x275e3068515177e 0x2ffc05980a3037d 0x229c3b78795033a 0x8bc3f986ab113e) (w 0x12e426b843b046a 0x262c5e886210c3a 0x44442b8835111a 0x27745be890d198e)) (q (w 0x1cf44ea85a113ae 0x262432b88231262 0x278430689d90d1e 0x276c3468ba50cea) (w 0x28e025868113be 0x331c42b888d0631 0x275c4ee8b7d121a 0x2e9405185af0c1a))) (q (q (w 0x195c411893113b6 0x19d44f0868f1312 0x1a344ec868113be 0x676265874a8147) (w 0x29ea0dfcd0b13b9 0x10dc4118bff0e66 0x19d44f080a3037e 0x262434689d900e2)) (q (w 0x1c920dfc90d0d1e 0x12e62bc813b15f2 0x1fba051c0a3037e 0x1b1c0f285bf0b72) (w 0x2a1c726825b0be6 0x10c43d3870d0f16 0x1e2453d817b13c2 0x208c5ff89e500e2))))) (q (q (q (q (w 0x26ec5d589dd0e66 0x39320dfc0a319fa 0x276226bc78b150e 0x24344c481bf1486) (w 0x33d44ef41bf8146 0xacc15a825b048e 0x11e435e8b9e8f2b 0x277c306865b1a96)) (q (w 0x15c54d812f137e 0x386c47483350f2a 0x218c3d88835195a 0x278421b855710ce) (w 0x1c8c5e7870d13b2 0x2eac4ee8733037e 0x5da0dfc90d0146 0x44443387b117fe))) (q (q (w 0x1ccc53847959262 0x6fc4ed88230f2a 0x382c4ee41bf921a 0x89a0dfc0a3037e) (w 0x18b431787338992 0x277c3cac6ad1a9e 0x2e2442f8ae3177e 0x276421b85af0a2a)) (q (w 0x15ec4f089eb13b6 0x277437c870d0af2 0x6fc5be87230e52 0x28e41189310146) (w 0x6fe1ae8ded0c41 0x1fbe0bb8a9d14e1 0x1fce1c5838d06dd 0x208e01a86290859)))) (q (q (q (w 0x183431fc4370c7d 0x279633b848c937f 0x290e0aa814d10f9 0xdc254dc667133d) (w 0xfa41da871d1b0a 0x297c1a58afb0672 0x5225d2c34913a6 0x15520a4c00d000e)) (q (w 0x2e641b94bd1886e 0xd0c1b94c5d99ea 0x1dbc3d181208687 0xb3c11e41218096) (w 0x38cc26b88bc8f47 0x34966e68a709a3f 0x287a536c13b14d9 0x172c2a54d598ebe))) (q (q (w 0x12a425883fb1ab7 0x177c2ec8a3c9adb 0x256c2eb89669ae3 0x32c45304d719ae2) (w 0x36163b18a649af7 0x33426adc42d1ab5 0x1c0c52b869f0ed2 0x295e2bc813b06c6)) (q (w 0x116425384af1ab5 0x2e9222ccd6d00aa 0x2b3c2ab4ba58ec6 0x23ec28184370c12) (w 0x2e9455f8a39149e 0x195c22c87470b42 0xc1c15989791ae2 0x86c10f81830312))))))) (q (q (q (q (q (q (w 0x2c041f48bc703ea 0xccc52b82cb1036 0x1c241a6834b047e 0x37541b183690e06) (w 0x15dc536813b0a5e 0xda222cc5790ada 0x33940b7481b8276 0x85402783631b3e)) (q (w 0x4ec1518193031e 0x2d9252bc81b08b2 0x15241fd842d00fa 0xd8c384834d1bfa) (w 0x91c22c8a6d0276 0x249a22cca571036 0x237a40dc8e10412 0x206e40d81fb0402))) (q (q (w 0x1e34470ca751175 0x295e38e88c7117e 0x29b602780530abd 0x2b3e02280490abd) (w 0x110a5d2c5e30aa5 0x4543be8cd1905a 0x34a40bd8177007a 0x104429c4d298096)) (q (w 0x20a43ef8773022a 0xdd469880430886 0x2a1c2aa8d2903b2 0x178c3ee87b115c6) (w 0x349446388bf117a 0x104602585150e3a 0x12c2f085e51625 0x2a0e19e8a828bc7)))) (q (q (q (w 0x2d2694c7050a95 0x12c63a40b58096 0x276025809c98eb 0x1dba686c04b1a19) (w 0x12c002476f8096 0x1dce0258772800b 0x1df2650c04b1941 0x12c3ba477d8096)) (q (w 0x1dee025877a8eeb 0x28223f3c04b0fcd 0x12c3c24a098096 0x1f8e02587e28f0b) (w 0xb0a3c3c04b0f0d 0x12c58942c38096 0xaf602582bc9627 0x4126adc04b1b31))) (q (q (w 0x12c09141058096 0xd1602583448247 0x28da40bc04b102d 0x12c4f94a378096) (w 0x35b60258e5693e7 0x396a467c04b119d 0x15b451c404b8096 0x15e448b4d999242)) (q (w 0x27226cccd990ad6 0x101c30e4da38e1a 0x15cc48a4dbb9626 0x1ef44854dcd9442) (w 0x4c45024dd18af2 0x1f4c1364de7824a 0x16442f84ded8ef6 0x3b607681dc9bdf))))) (q (q (q (q (w 0x373638d8d991b99 0x37d651882331325 0x1e42701c6cf0dc1 0x1d603a87918ede) (w 0x9aa70dccfd13a5 0x358271cc7e30fa2 0x1c345294d618c1a 0x390e3be84a49c7f)) (q (w 0x391e2e285bd123d 0x1582724c21d07d9 0x3936295871702ba 0x17220cec4c90339) (w 0x39463a2874b0e6e 0xcec72ac23306b9 0x396e04588a09caf 0x398e15980270559))) (q (q (w 0x24e2732c7030e85 0x1872735c117021e 0x2b3c56a4c9b9936 0x314a536c15514da) (w 0x115c3284ad582ae 0x20fa629c71304f6 0x2e5a736c5d50b9e 0x1c441be838104e2)) (q (w 0x375e1d48dd6972f 0x27b2737c4051c85 0x2b8c5e549ed8e2a 0x2f2e46388bf0f1a) (w 0x1d12741c2850ca9 0x18ba34fc69f0d4a 0x116a113c62d044e 0x39ec55346a58092)))) (q (q (q (w 0x11fe23f862c9d1b 0x297a748c2330541 0x1a7e34f8a5b0ebe 0xdd252dc263171d) (w 0x7f40bd4a5f84c6 0x3a4e08b817883fb 0x1c9a74ac7b102f1 0x98c68f47278e1e)) (q (w 0x3a5e131829e9a3f 0xd641df82d90e5d 0x1e2c596833b14b6 0x29d430f87d51696) (w 0x197430682330fae 0xdfc69d83808e5f 0x34ee3d78e5c8fab 0x334274cc72f0535))) (q (q (w 0xcc2154cd18efa 0xdcc37985549d37 0x3a7e0378e909d3b 0x3a863178e590c59) (w 0x3a8e0a68129031d 0x3e601980f907f9 0x187a5a8cb510ac1 0x3a62752c2d505b2)) (q (w 0x3a6632e82630466 0x3a9e19e833f1a19 0x2e422e8c7750ba1 0x10dc40f4ea98812) (w 0x1ce3c88072903f 0xdba3c8c43f1985 0x1f7452f4cc39b1a 0x55c1be4d8d918e)))))) (q (q (q (q (q (w 0x3ab637e83609d57 0x384a757c0710541 0x2d2c40f4e1380a6 0x14c22e4eb1950e) (w 0x117633189d680a7 0x632759c77b0fa5 0x1dc0c84eb5826a 0x3ade119835880ef)) (q (w 0x28da75cc4090a71 0x175c2ab4ebb820e 0x10242d485e89d7b 0x8d420a86208b53) (w 0x99421f896c846b 0x25b608b8b548bd3 0x1dd25aac07108f5 0xd7275fc7e304c2))) (q (q (w 0xec74e4ec19546 0x1e1c3e74e9d807a 0x2cb42ee47cf84da 0x30de09f8c369d87) (w 0x1902762c2690f21 0x63a763c2f305f2 0x15c46f04ec98272 0x3b2e34282589bc3)) (q (w 0x2b8275ac21b1d69 0x1c242b34ae18812 0x3b3e08f87749d9b 0xa7a768c05b02f1) (w 0x110c01e8ed38086 0x1df42aa882d1dab 0x9843b94ed780b6 0x3b5476b8829053e)))) (q (q (q (w 0x4540848a7109ba 0x3b5e6e385150aaa 0x3b663be843f0aa9 0x163e207858f0a65) (w 0x1a7416083471165 0x1bc436286408583 0x22bc1ba83730776 0x1fb21a3ced904c6)) (q (w 0xb0441f8a71087a 0x2a1c28a80050eea 0x16c76947ed9696 0xb02769c77d0aaa) (w 0x161c08242c18d36 0x2efc21c84b704de 0x2b8c28a898b0812 0x231441b88bf14ea))) (q (q (w 0x110a2c3c4dd022a 0x1df441684a50b52 0x3b6e20785328b53 0x194c1a186991c85) (w 0x1f843ef4edd84c6 0x110c1a188290522 0x105474e8edd19a2 0x5e42c584bb0812)) (q (w 0x1ec43ee85370a72 0x22fc53a8ae3118e 0x155426e8dc71696 0x22f45438a710a2a) (w 0x9bc2d44dc78e3a 0x262c2048587096e 0x22fc53a8ae319a2 0x45426e88c5106e))))) (q (q (q (q (w 0x17e46a244b78212 0x2b8c69285878a6e 0x16a628a871d117e 0x16a408485cf0fd9) (w 0x18342f482350b1e 0x29d457183530a2a 0x1c7445e8b4b117e 0x14542c347ed9a4a)) (q (w 0x161e38e88bf15c6 0x110a74eced10ef9 0x3a7441485550006 0x272a74ec4a50fbe) (w 0x15520d0c7e10342 0x1ec40d08e9d09ba 0x22f45438a75118e 0x102429b84bb0b16))) (q (q (w 0x2b8c28a8539082a 0xa720d0c71d117e 0x16c2aa8e9d8086 0x3b4425b85549da3) (w 0x2a1c46387d90a2a 0x1fb40d084a3117a 0x274a0d0c71d1a4a 0x128c31047ed8bae)) (q (w 0x2b8c1f983f90a72 0x2e941e543f994ea 0x1d6425283411026 0x163c1b9877305f2) (w 0x17a46c686531db2 0x231c3ee860d04c6 0x2d2c45f8a7515c6 0x29c428a855509ba)))) (q (q (q (w 0x45438e88bd150e 0xf2a251cdc70212 0x163c3c385e31026 0xa7c117841105da) (w 0x10e41ba86f10682 0x984730805b1da2 0x1f643ee84a3096e 0x22fc53a8ae3118e)) (q (w 0x14542aa84dd1b8e 0x1c7445e8a8714e2 0x7d46bc83748823 0x3b5c6b58261061e) (w 0x278c3298409096e 0x29c4208869904de 0xfe40d085551b8e 0x1f6453a8a871696))) (q (q (w 0x22fc45e87dd0f62 0x1db428a871d118e 0xfe661f8d248343 0x2c320d0c1a10a9e) (w 0xc3c1f844118b42 0xfc2251c2a103ea 0x1e8c76844b783ea 0x178e3e68ed30efa)) (q (w 0x1f24002823d1da1 0x329454382b90582 0x178c692855509ba 0x16a408a81091bba) (w 0x231c3ec88bd150e 0x14541a981a10e3a 0x2d541a38cd0847b 0x17d46b582bf13c6)))))))) (q (q (q (q (q (q (q (w 0x1f7411e85f9194a 0x231441b8b4b0f62 0x45408485e30a62 0x68446387d90b52) (w 0x155426e8ddd06a6 0x145438e88bd150e 0x1cd4459423d9a4a 0xafe2ff817a8573)) (q (w 0xb0602b86830919 0x98c74b87a30539 0xd1e3bd8cd10f96 0x10144ec82c1057d) (w 0x1ec44ef89e3094a 0x178c2aa84dd0862 0x16a408a81091bba 0x231c3ec88bd150e))) (q (q (w 0x14cc20183530342 0x1c7445f8ae3047a 0x160469285cf0a2a 0x5c4297871b0a9e) (w 0x21bc768423d8eda 0x2a1c46387d91cc2 0x1e8c14f42bf917a 0x297465242c1853a)) (q (w 0x17e65b189c68beb 0xd0432082f90795 0x98c1ba83730de2 0xafc3b98cd11026) (w 0x2d2c46387dd0fe2 0xf7c45e8a870aaa 0x129215fcddd0206 0x14cc15f840514ba)))) (q (q (q (w 0x175c2e785d90bea 0x155426e85e3047a 0x16a408a81091bba 0x1f645718a871a4a) (w 0x1c7446388bf117a 0x6860d083530a2a 0x8f600d84670831 0x137400d84671705)) (q (w 0x29c42c5855502f2 0x145429b85390976 0x153c0d083f8857f 0xecc161880e8343) (w 0xd7c16c86aa8587 0xfe62eb89b88797 0x161a0d0c1a11a4a 0x68669281a1022e))) (q (q (w 0x13761d3823706bd 0x32422d4c763133d 0x2dfc20c45e38266 0x8f611e843704c6) (w 0x17d620584331c85 0x178a1c7c38f1165 0x178e49289490436 0xb2a39ac2830ca1)) (q (w 0x1a7c1c083cd07a2 0xbbc3538d108eb3 0x5c00e42ef8e96 0x1a7434d88b2803b) (w 0xc4e18987e28f47 0x1f2611683a706bd 0x1f2e11682d106bd 0x188c46582d90765))))) (q (q (q (q (w 0x1b2432a42d994ea 0x8cc1e588ba8767 0x1a7c5d189c68797 0x36e06d80728f9b) (w 0x8ea407c4091a25 0x18ca11dc33b045a 0x8cc11d48138d72 0x10dc3f2860e8477)) (q (w 0x1f9415c460f8866 0xc4a15cc4330c1e 0x1a0c31a4313862e 0x36c14f43178d5a) (w 0x98c1b940db921e 0x47c1188b048c6b 0x2f617b80bc90df 0x70a17bc3931165))) (q (q (w 0xd043f9836f0722 0x98c03980d50626 0x124c25f8cd1068e 0x243c3ba85310832) (w 0x70e667891881ab 0xcfc15c838f06b5 0xd1e28a860f0bea 0x26e21c7c7cd13bd)) (q (w 0x229c1e543918fe2 0xe4e20a833f0efa 0x25244e9821b1745 0x27ac1e5c69f124a) (w 0xd1e21c83468833 0x2994249cb0d1491 0x14c628a85370b42 0x17d620284390be9)))) (q (q (q (w 0x3a723e6c737180d 0x3b6a3f8c555007a 0x1062453c4a502e6 0x14c62988b7f823a) (w 0x14c25d2c1f10c65 0x5cc1c945318bae 0x8cc29b853906ba 0x8cc3f88b7f02e7)) (q (w 0x1f643b68531150e 0x2b8c53a8d25117a 0x1c74463878d117e 0xe4e28a81a1121e) (w 0xe4c2f085e5114d 0x1f843f881730096 0x14543b685310466 0x1f6469281a1121e))) (q (q (w 0x29d457188c70f1a 0x1c7445e8a87117e 0x8b41d6835e82e7 0x2e0c1a385548727) (w 0x162c25d85d50bae 0x22fc57185370a72 0x231c3c6886f150e 0x1c7419d88bd0f46)) (q (w 0x98c66843478a2a 0xbe436244bb86e6 0x14c61318a5b0c8a 0x1cac5328ccf1491) (w 0x14c419d84b31166 0x329429984050976 0x22bc2ea85d71cda 0xd1c086804b0eea)))))) (q (q (q (q (q (w 0x1f7469281a1121e 0x21bc5a588bf15c6 0x22f43d188c70f1a 0x145438e833b1cc2) (w 0x329476d434782e6 0x12c3ba85d51cda 0xd1c1198b05021a 0xcec43787a31cc2)) (q (w 0x684487851502e6 0x231c3c688bd1a4a 0x12e38e88bf15c6 0x12a0b9c2630c89) (w 0x17dc29b404b8ed2 0x145438e88bf15c6 0x1bfc31643479a4a 0x12ee37c862c8967))) (q (q (w 0x25444dd8d391d1d 0xfe43b68b631216 0xd1c2eb85d90206 0xd1e0258d250342) (w 0x15521fcc66d0c59 0x6c14e45318886 0x162e1a1877d0042 0x178600f85f519a1)) (q (w 0x9842f2c03d0581 0x9842f285548c8b 0x9422f2c7c50ee6 0x18441fc47c58d72) (w 0xb2e34f82ca87f3 0x2ad2437c69f116d 0x1a7c40548a78d3e 0x1aee34f86ba9017)))) (q (q (q (w 0x2e8a45bc69f1955 0x1a7c5954ab58d3e 0x2dfe34f8cb49657 0x3162005c69f0015) (w 0x1a7c5064b838d3e 0xb7e34f82de941b 0x42007c69f001d 0x1a7c06b40118d3e)) (q (w 0x79634f81e481af 0x174a3ddc69f0f75 0x1a7c22045d38d3e 0x3c634f80f08883) (w 0x2bea195c69f0655 0x1a7c15d4afb8d3e 0x1a7e34f8b968577 0x36ac18982cf1ab5))) (q (q (w 0x191476a83410f8e 0x17842fa8e610fe2 0x1f7428a85e51052 0x22f454388c70fb2) (w 0x12c28a8555003e 0x22f454381a1121e 0x173c2ea83470e3a 0x175c52e828d1a4a)) (q (w 0x35d445942cf9a4a 0x20a441687f51032 0x183c17b82b88bc3 0x9742f08443080a) (w 0xd0c69885550f46 0x1454167800301de 0x231c3ee81a1121e 0xd1c38e88bd150e))))) (q (q (q (q (w 0x175c2ea85d90e7a 0x3be1468d250b9e 0x1b1437882f906dd 0xae613181730c86) (w 0x3541ba80bd01b5 0x12fc03982090572 0x1ee425284b5080a 0x175c2ea85d90f3e)) (q (w 0x22bc0908d250b9e 0x14542f287970b16 0x1e443b787c30582 0xd0c45e8a871696) (w 0x12c0d0890f0fba 0x231c3ec801f04c6 0x7e14683470e3a 0x126434c823d02e5))) (q (q (w 0x98c1a18791003e 0x1f740d0890f01de 0x2d2c54388c70fb2 0xa341a3871d117a) (w 0x1ce2d08492803f 0x2b8c28a801f0a66 0x34942eb871d117e 0x7c0398536803f)) (q (w 0x1c7445f8ae30a2a 0x2b343b68d250bae 0x22aa00fcd250bae 0x175c1c840738016) (w 0x22fc57185370206 0x349402585150e3a 0x3b7429840d5851a 0xbb43f340038006)))) (q (q (q (w 0xd041ba822f1daa 0x9843f885e90aaa 0x20ac00187751cc2 0x17542e78e6d0fca) (w 0x2a1c46387d90fba 0x103c71988bd1696 0x2b8c5df8533082a 0x145406a8e33117e)) (q (w 0xa340d0890f1a4a 0x178c4f54003803e 0x12c2eb85af1372 0xc2d086150342) (w 0x1db400f828d1a4a 0xc8c3648cb68007 0x44438401f84fe 0x4400788848097))) (q (q (w 0x297400140d58016 0x241a001cd250bae 0x1b9206dc0030342 0x45c5a340ef8d7a) (w 0x2f42090c9b9124a 0x3c03941a19586 0x90c6fd40738022 0x2bec1f3422f8d0a)) (q (w 0xd2c109823d914e 0xda41b18949047e 0x161c121c1030222 0x2494090854f1ae2) (w 0x210206dc0db0a2a 0x2bd2090c00b0022 0x2c044cf42b9842a 0x153c6b882150006))))))) (q (q (q (q (q (q (w 0xfac1e68afa8007 0xc06d42c187e2 0x183430f400393d6 0x32c0d881f281b7) (w 0x45c48540cb829e 0x3c025414f9342 0x1db4001404b8016 0x6c619c883a8007)) (q (w 0x24220f9c60d0c41 0xb3e5e08901023a 0xa17bc1171231 0x1a4415940038bee) (w 0xca41654323866a 0x7dc6a24329863a 0xd1e1238bda8683 0xdbe1ec83d70595))) (q (q (w 0xd661d3823706b1 0x4821ebc35113d9 0xf341654121801e 0x124e1f483150887) (w 0x349224ccc1d0666 0x16bc4a440038006 0x1c1c33c8970896b 0xf5c43e44bf93da)) (q (w 0xe3b1800287af 0x8f2298c13319b5 0x8f60e881a7834e 0xf9c26883310161) (w 0x69c453823d039e 0x16843538c508163 0x73e12d8376834f 0x393c3458afb0569)))) (q (q (q (w 0xc94453423d848e 0x110a1f3ce8f07e2 0x1f4155444387a2 0x3b2c159458784e6) (w 0x102c73745e18556 0x42408a877c8bc7 0x2b8c306858e8bcb 0xccc5de458f94ea)) (q (w 0x21445438a708bd3 0x1ab425945f58a72 0x2ad2259cbf70d0a 0x191649f860f8436) (w 0x1e464ec8ddf126d 0x1b3a3cbcddf1375 0x1d8c52e47b98a0e 0x57c0ac8a048f87))) (q (q (w 0x2f4456c8cf48f8f 0x251408889208fe3 0x206664b86508feb 0x20a64a481111249) (w 0x3102352c6a50565 0x19f45c3482b8b5e 0xc8e04783228cfb 0x2c65378b250161)) (q (w 0x14e2416c6c90c99 0x15c23b484191d6 0x145460b85389157 0x25c619888fa91d7) (w 0xaca561cd510aa9 0x1acc4884af584e6 0x2812592c74b0e6e 0x6845df4b4780fa))))) (q (q (q (q (w 0x222415f41a18a2a 0x200c4038ae30f5e 0x2e8e03c8d62972f 0x2f0635686850c5d) (w 0xb2a60bc6b90595 0x13242154bfb97f6 0x393c66f8bfa98a3 0x2fee15882b505fa)) (q (w 0x2f4262cc68f1c35 0x2ce465e4c918a2a 0x91c5fd4b39997e 0x32ae12d82b097f7) (w 0x2f3256ccad9137d 0x10dc4df84730d7a 0x32d64018370979b 0x38f265bce9510cd))) (q (q (w 0xcc7454cbf8afe 0xd94688c6310c5e 0xb2a689c6f90dfa 0xd8c1b4834b047e) (w 0x21c40408af49a4b 0x29bc692834d0636 0x40c088894706c6 0x96c3ff8a5095eb)) (q (w 0xccc5b2867d0d76 0x34c65ac8a470d26 0x3542193c3271745 0x41476c843f04d2) (w 0x4540848515194a 0x69a082c5a30b56 0x1d143a3822b0206 0x1bdc7568af90c1a)))) (q (q (q (w 0x1d1c37b8722834f 0x306c10688fe9747 0x27ac11e8057011e 0x32ae1158caa9aa3) (w 0x358e28a88b90fe2 0x3142653cca70a65 0x1be45e0862d0492 0x1cf45578d4f18da)) (q (w 0x14ca6bac6890c2a 0x20d423c4b07960e 0x91c68987229af3 0xc3d94d138d12) (w 0x363424c89e69b1b 0x1ef46d5c003139e 0x37763af8c589b8f 0x16846fdc1031881))) (q (q (w 0x1a3c5b48ba315f2 0x37744e88e4f8bae 0x36ae6d58dc713a6 0x329a39fc73f0ef1) (w 0x10243068bcd0d4e 0x215c41a88511696 0x10023bcc515177e 0x2fec5e0808700fa)) (q (w 0x2f36123864f0d0a 0x2ce25fdc0031961 0x73c5b24dc78266 0xd8c3ee80910672) (w 0x6e408188671436 0x258c2d78c4114e2 0x8545228945076a 0x2f345b383e903ea)))))) (q (q (q (q (q (w 0x73e2eb83331602 0x298a6eec5910b91 0x102465e41cf839e 0x375466f8d109cc3) (w 0x398452282470d0a 0x124266fc52f1436 0x29bc58e84df181a 0x29be348828d0f02)) (q (w 0x29bc4a287f51055 0x2b8c66f8cbd0806 0x14542eb8a7110be 0x1606297854f0b02) (w 0x36344f381cf14c6 0x36ac0018bfb14c2 0x33e44558d6294df 0x218c41a8437148e))) (q (q (w 0x22ae28a8a1d17a2 0x15fa39fc73f10bd 0x303671e854f0a5e 0x15fa6b1c2471781) (w 0x344c4554dab8d26 0x19f4528852f1b12 0x22ae537875f0d1e 0x18140ba80571a61)) (q (w 0x27a43478af51882 0x219c3d887670ebe 0x175c5388863195a 0x18c4241823c95eb) (w 0x248c2bf8af5048e 0x1c8c39486f91156 0x1d9c3af89e90d1e 0x120e537854f0a5e)))) (q (q (q (w 0x1de2455c76b14c9 0x147c50f8a490b5e 0x5c434787231c7e 0x147e2978d891a26) (w 0x2be457acd711bf5 0x1aea698c54f177a 0x96c6a88a490ffe 0x15c5a58b6516b2)) (q (w 0x81c6398c1b10a2 0xccc69889490222 0x29944f589250b5a 0x303434987231c7e) (w 0x145424188ab0a3e 0x61c57c448394de 0x2da40518b010a3f 0x23c24d47ff9c7a))) (q (q (w 0x229c257822108be 0x1ad405485430b92 0x2be466781cb099e 0x1bdc1f883e90e8a) (w 0x28c1998ba30afe 0x19f43478e3d16d2 0x371c25a87788153 0x38fc50f8a4913ee)) (q (w 0x344c28a868f16d2 0x120c727852f1b12 0x358c52444cf94de 0x38fc37c8515034e) (w 0x133c65f86930e46 0x14bc53784831c9e 0x1d7c4dc41a78a9e 0x2f42241c1a7136e))))) (q (q (q (q (w 0x145430681a10e7e 0x133e3b389b88343 0x2f1c145473f834e 0xab415a80470ef3) (w 0x1d14353861f0456 0x175c538885f14ea 0xccc3de89af0c1a 0x1c8c37b867d1362)) (q (w 0x120c39f89a31372 0x69c00189b50d1e 0x11fe23f86e694df 0x1be45378d750d5a) (w 0x268c19987231c7a 0x120c297868f0e7e 0x69e00181a7136a 0x1d141f586b9114d))) (q (q (w 0x217c5718cf28907 0x102428a8bd11172 0xd54310473f8c1a 0x2b8c53a883b0a72) (w 0x13bc19486a486ab 0x27b425f834f152e 0x1740bc46a584f2 0x1244273845e9173)) (q (w 0x10e472149ed891a 0x1ebc59f82be94df 0xafe3fb87fd150e 0xdbc34f4a97950a) (w 0x1a7e37c863086df 0xff256ccad914cd 0x10c45e24c0d992e 0x2cc46eb4b199632)))) (q (q (q (w 0x299a598c33b1736 0x2b4628a840915a2 0x306e4288a871921 0x19cc1b98cab1011) (w 0x280c5228b97057e 0x2a9a339c33b022e 0x1a243904c738fba 0x32ae30b85389923)) (q (w 0x2b92679c2f3102d 0x251447d8b9b0a06 0x2b960fa821b043e 0x2982698c2151ad1) (w 0x1b9a5fdc00317f6 0x1d844e94d518a16 0x2ee65dc885a9ac7 0x1c8a54bc117152d))) (q (q (w 0x2edc6094d698d12 0x375e3b388aa9aeb 0x37ee3af8e3f0e45 0x294a727c75f1249) (w 0xebc40b4e6d8cfa 0x29c41b982f303b2 0xcec5538e4b150a 0x216c3c687b10fba)) (q (w 0x392a737c851150e 0x145445987a7096e 0x36245094e8b8676 0x252460d8b9a9d1f) (w 0x69c28a8a531bbe 0x14bc2a784610afe 0x2fec6ba868f0e52 0x3a3e74789189837))))))))) (q (q (q (q (q (q (q (q (w 0x306c50f8d891249 0x306e5fd875f0cfa 0x38f42bf86931c35 0x14dc3af8e6f1c37) (w 0x306c0b881170b5a 0x69c28a854f0a5e 0x306e5fd8d7507be 0x10dc6218b67128d)) (q (w 0x2874199867d14a2 0x35d40d389231b12 0x25925fdcc1b17f6 0x7fc4a388fd0ee2) (w 0x31043f785af041a 0x69c5fd85d7022e 0x306c5328c1b1aea 0x10fc21e8e4297f7))) (q (q (w 0x31e06380e69837 0x298a073cde914e1 0x37a60018d758bae 0xb2a737cddf1289) (w 0x3a5e3a58e958d6a 0x217c5718b9b1cdd 0x279c737c51514e2 0xc49081a71b1a)) (q (w 0x8541f34de99bd2 0x2d9c18d82de87cf 0x2fc19483ee9d3b 0x39ba194c6850d5a) (w 0xb2a765ca630bae 0x1e345424ed1905a 0x29c407383e110ce 0xf8619d81170fde)))) (q (q (q (w 0x2cb43c283a71509 0x1ea465283b70772 0x36d42ea8a951832 0xb5416143b9841e) (w 0xccc35a849285ab 0x31042d0874b0f0b 0x3062542c1171aea 0xfb254ac5af040e)) (q (w 0x7d410683b512e2 0xcec6ba87ef01ce 0x36344f38a85139e 0x69c0018de9022e) (w 0x8ac5f3497197f6 0x1a3c67e89c89b1b 0x3b4e3de816c9bd3 0x3b564e08d891215))) (q (q (w 0x3b5e48d8d891429 0x2c1a76cc7a702ed 0x217c3958ae314ea 0x102428a8bd10e7e) (w 0x1cac583473f8c1a 0xd565718a7506aa 0x2c1e3b38c5912e1 0x39b276dc11d1291)) (q (w 0x301a76fc9710ece 0x2fdc19485bd0b8a 0x252439f8a491dc3 0x287c5b486f71662) (w 0x2c1c76f89251b12 0x69c5fd89710ece 0x14541dc4b318a2a 0xf8408b836b02da))))) (q (q (q (q (w 0x69c5838b310773 0x2c1e2bf8b1a87c3 0x10241aa4b319216 0x1e5c49743558c1a) (w 0x37a421b8c430f7a 0x11845988c590cfa 0x1e5e0d3854f0a5e 0x1e5e3cb87bd1da9)) (q (w 0x2cc64ef8ddf1279 0xd545988e7f1ad1 0x69c6218b8910be 0x25225fdc515086e) (w 0x217c5718b9b1dc2 0x14546b486f71556 0x2aac39f8a489557 0x2aae0d3843717f6))) (q (q (w 0x2b8c5cd8ddf127d 0x257c2ec855310be 0x145455589e107ce 0x118465f867d034e) (w 0x1e42555c54f0a5e 0x154c42f8ae31736 0x27641f389570bb2 0xab23c8c5151b12)) (q (w 0x1d34320825b1742 0x2d2c459833b0666 0x2e6c42d88510f1a 0xd4c28a8901059e) (w 0x22ce30681a70676 0x40424580811cb5 0xc240e381cb0d42 0xfa41f886e502d6)))) (q (q (q (w 0x100c1998507177a 0x391c3538ca702d7 0x22cc3a387450b42 0x1bf473f8e8f0c1a) (w 0x1c8c49286f70df6 0x1e4448689130d26 0x14542a78aab1dae 0x1e5c1b5867d034e)) (q (w 0x1a243498c8e8f2f 0x15c11582b107d6 0xdcc0bc880904b6 0x1f743d8878d15c6) (w 0x7d4433885f076a 0x14543f7855301ce 0x35c2344c33b022e 0x25244f588b38bd2))) (q (q (w 0x153c54a86890bae 0x1c8a344c1170a2a 0x1d1c37b87251b56 0x153c2978c410b42) (w 0x2aae2eb811702e2 0x386a5d0cb1b13a5 0x153c29786891556 0x36ac58d4bfb82e2)) (q (w 0x2d4c6204c8f99fa 0x2fec0d34cbf822e 0x15ec57b47978f2e 0x36ae4c7890717f7) (w 0x105470dcb4b082d 0x1cbc1ae81bf0fee 0x396e19d82330c1a 0x296a11dc2310475)))))) (q (q (q (q (q (w 0x3a3e1da829f1002 0x175c6d582631d09 0x36ae3cb833b0a2a 0x265476ace7f18d9) (w 0x5cc3a98a5a9daf 0x1f741aa8cad1dae 0x2e24433885f10c6 0xb7a76bc4370a2a)) (q (w 0x3b7e1f883eb05fe 0x36aa771c2631815 0x2cd26d5c7971dae 0x246a76bc2330812) (w 0xb541ae4ee598f6 0xf14433878d06b6 0x39c53885af077e 0x3b9e2eb833b1882))) (q (q (w 0x3ba62bf8c9f1235 0xed41e382b907d5 0x47477480e70573 0x14bc23085d71dce) (w 0x36ac19d873d0a9e 0x24dc4bd893e9dd3 0x246c33d8b869dd7 0x16bc15c4eed9226)) (q (w 0x175c19d8c4101ce 0xfac1da80e68573 0xae408e8eeb0436 0x36ac77485d71dda) (w 0x10e460542b98676 0x203416c443984c2 0x29c43b783bf10be 0xcec28a843901ce)))) (q (q (q (w 0x8cc086811f023a 0x1e5c4c4873d0812 0x175c4f0897b13b2 0x3b9c5c3866f13be) (w 0x3a1a16cc73d13c2 0x145419d898904c6 0xae4487890d05b2 0x19d448d42b98f2e)) (q (w 0x2ac216cc7110e46 0x1c8c392854f0a5e 0x19be48587110873 0x2722406c2331ac1) (w 0x35863918b870e22 0x36ae4e4897b1381 0x3a1e6b086751391 0x358474386750c89))) (q (q (w 0x191615c866f023a 0x1c942bd86751429 0x36ae6b08dab0e22 0x154a743c50319d5) (w 0x17d2773c851150e 0x36ac2eb85150812 0x19d43408a3e8beb 0x19146b085f51b57)) (q (w 0x27022fac2b90cde 0x1ca4391857b0e22 0x183c49b4645992a 0x191438887250af6) (w 0x299c1aa885e8c8b 0x325608e85150c8a 0x1c446b0cccf138d 0x86c1c74ee98dee))))) (q (q (q (q (w 0x3ba43918681127a 0x19bc2eb8c95071f 0x325608e85f50572 0x19162eb882b0c89) (w 0x10dc5688c43071d 0xae433785d70c8a 0x277a1c7cc950bea 0x299c42f83550d02)) (q (w 0x27822fac5d70a2a 0x15ec4ec85f50cea 0x26ec38887230e4a 0xae615c838f121a) (w 0x224444387d91c35 0xcec30682330c3e 0x17d615c8924871f 0x1916392857b143d))) (q (q (w 0x2d9c56386d90e51 0x1cf450f89490af6 0x20ae6368a488cdf 0x19bc33a8a530e7e) (w 0x3b8a39fc723023a 0x267c4e984370676 0x1cfc563c7111c7e 0x1e5c28a811d0cde)) (q (w 0x1054353838e8cdf 0x18341198b3b0e8a 0x15ec39486871492 0x38fc4cf8a1f13a6) (w 0x145432286f70e22 0x294c406882a8c8b 0x191428a899f0cea 0x2b1c3cb866f0e46)))) (q (q (q (w 0x14542fa866f0c8a 0xae44f582b90f2e 0x285413183768573 0x29c443386750fba) (w 0x270419c8957078e 0x2d8c2eb8363042a 0x2bf44c78a1f19b6 0x1c6c39287230af6)) (q (w 0x26a457e8af68beb 0x19be72289128c8b 0x1bdc39fcccf108d 0x19be484866f101b) (w 0x2bf40c38c6d1705 0x17d638d87250bea 0x191638d88470c89 0x20ae2bd86870e51))) (q (q (w 0x17d437b8ccf0c89 0x17d615c87970cde 0x19164848af91b39 0x26c4337c4091671) (w 0x20f2563c6751b56 0x218c53a8835195a 0x2f5c5c4860d10be 0x118428a8985135e)) (q (w 0x98c4ca483d886e 0x19bc2fc895d18be 0xd8c5c18339042a 0x14545638437107a) (w 0x189c58745f98e46 0x17e2313c36906c6 0x189c52445f998da 0x14542fc89b90cde))))))) (q (q (q (q (q (q (w 0x19d44d845f98e46 0x2f5c4eb4627907a 0x2aba337c461135e 0x26c42d0866f0c2a) (w 0x2be43a28747130a 0x17e438686f70e7a 0x11842a7852f0c8a 0x11842a78d9c8bf3)) (q (w 0x26e2322c909101a 0x1c8c6368b830c4e 0x26c2313c725030e 0x26bc5eb898513ae) (w 0x16846678461108e 0x189c38686f70e8e 0x14bc2fa85f90c8a 0x268a2fac2b90f2e))) (q (q (w 0xae42fa85f98146 0x4745998b9a8573 0x1fbc3028c408beb 0x2f4a313c1170bae) (w 0x7fc3f74645841a 0x203654a892c8cdf 0x14e414886171329 0x1e3457181791012)) (q (w 0x217c44486f50f62 0x29c4742872b10ce 0x45c28a833b197e 0x1bd61068e768c2f) (w 0x23cc4ae87711279 0xae40b88438907b 0xcdc28780ee955f 0x191434688e50c82)))) (q (q (q (w 0x1e243d386f11352 0x2b1e13184d71d0a 0x2cea568c0f70705 0x2ce676b8b338de2) (w 0x2e5c59682331011 0x45c5538bd39006 0x325665b8a7098bf 0x2ce611984091671)) (q (w 0x5e265bc2171419 0x179c64a4cbf9afe 0xfce1f985e29aff 0x2b1a2f1c6270571) (w 0x14544d889a11132 0x1c3437b873f0bae 0x2abc15c87970e22 0x120c4a648998bc6))) (q (q (w 0x40c3f7866f03ea 0x22644c28363108e 0xae43cb85d70bc6 0x120e55786fd0dee) (w 0x178e2f381f70fdd 0x22662f383c701cd 0x1ebc59f8d271c95 0x292411988090ffa)) (q (w 0x185e08b85150c2e 0x1f561bf8bc70fa9 0x2522337c5d90cdd 0x8b440b4a95952a) (w 0xdc454b880904ba 0x19bc5cb82bf06e6 0x45c1b5833b02da 0x26e2116c6170c2a))))) (q (q (q (q (w 0x267c4e9822d0e7e 0x1e5c55786f70e22 0xdca116c4830572 0x29ca241c33b17a6) (w 0x1e341af41a5834a 0x29ce5a288ba8c2f 0x17e4241c1170905 0x27844dd85f984c6)) (q (w 0x2754557870d0e22 0x1e5c15c822d1312 0x18fc33a8a4a845b 0x175c5388863195a) (w 0x285c52e869b0d32 0x8b439287230af6 0x217c2a942b98872 0x1bf462783628873))) (q (q (w 0x26cc3a385a115c6 0x1a6c38889cb1c0a 0x10e437b85150d3a 0xae452e85150bae) (w 0x1b1c2f9422d845a 0x10e6217848a8573 0x8b211dc23b06b9 0x1cdc3a3463f9b6e)) (q (w 0x202430c85388f2f 0x219c42f878d15c6 0x2a5e08b851514e2 0x120c15f82931011) (w 0x7ec0dc4293822e 0x257c5b383c7127e 0x19a44cb83e70666 0x175c394857b142a)))) (q (q (q (w 0x195c71f89c91236 0x263a0dcc7110e1a 0xfa215fc9070af6 0x2abe0738483876a) (w 0x1684723816b0a65 0x153c5cd89010e8e 0x1ad4453416b8a2a 0x240c563c74507d2)) (q (w 0x175c773816a97a7 0x14bc3c889250afe 0x1bec37b85150a9e 0x1ca415f870d0dfa) (w 0x6e432d865d0cae 0x5ae31f8711045a 0x2bf23c8c0a91211 0xafc0b587910ffe))) (q (q (w 0x6e432d865d0e52 0x195c38d854f0a5e 0x1e520b5c63f045a 0x14bc48d8a3f1056) (w 0x6e638686f90cae 0x284a0e1c6f70385 0x198c0e1857b0f2a 0x70e32b87290df2)) (q (w 0x241c4ca857b0f29 0xccc23f42bf8cae 0x15fc48c847f8d5a 0x1ca437c854f0a5e) (w 0x1ffc62189ae8f23 0x284c5248b31086e 0x1e5432b87290af6 0x70c15f87910af6)))))) (q (q (q (q (q (w 0x195c29781b90e52 0x5ac31f86f9045a 0x26c4054884682d7 0x5c42a7852f0c4e) (w 0x5ac31f870d1c7e 0x189c4c241b98c2a 0x274a0e1c99f108e 0xafe3888aab0d12)) (q (w 0xed4602863b0eb5 0x189e5de83e9129e 0x1bb431382cf1019 0x1f740b88515155e) (w 0x29c444488d910ce 0x26e44d083330bae 0x14bc0e182bf0152 0x18540b887110a9e))) (q (q (w 0x18fc0b581b90cba 0x39fc51f41b9845a 0xa4c6b041c38e1a 0x333c4d7429382da) (w 0xa3437b873f0dee 0xa4e38886f70526 0x18f41f581f51811 0x2e5c5538373076a)) (q (w 0x1e5215fc1170676 0x271c313c72908fe 0x1be429782bf130e 0x195c0e1871102da) (w 0x18fc0b581b90526 0x333c4ca41c3845a 0x2a44d742bf8dee 0x153c29782bf0c4e)))) (q (q (q (w 0x5c437c822d0cae 0x5ac0dc82930386 0x26220b5c63f045a 0x196c32e89d91b12) (w 0x20ac4ec41b9921a 0x195c3ca41c38cc6 0x277c0e189891b12 0x8b4297890d0372)) (q (w 0x5ac38689e10df2 0x5b42fc41b98c7e 0x5ac4dd870d13c2 0x70e0dc863f0e22) (w 0x26ec05186891345 0x26240dc863f0e22 0x29020b5c16b0386 0x15ec50b865b0f2a))) (q (q (w 0x2e1c39486f91496 0x26ca0dcc6570e46 0x266405483331d16 0x1a6c34e854f0cba) (w 0x272c29781b9123a 0x278c32b87230e22 0x6e46678a408373 0x2e1c52587230dee)) (q (w 0x5ae116865702d6 0x11040dcc6c70dc9 0x1cdc39c891109be 0x47c11187308387) (w 0x10740e187448447 0x19c430886ad0c5a 0x19b459782268387 0x10aa113c6110d5a))))) (q (q (q (q (w 0x18bc01a822d833a 0x1ab433682938c5a 0x22dc4b142bf8c22 0x2514490821b1132) (w 0x1454119833b0bea 0xc53185f982d6 0x854607462782d6 0x18f669089448c77)) (q (w 0x18fe4e78d750c1e 0x25c44cd89210c4e 0x1b92313c16b0006 0x11043dd83e90612) (w 0x182438184f90cee 0x2a1c081887306c6 0x258c2ec8a711882 0x343c0fa82150b42))) (q (q (w 0x26d4344cb8317b2 0x24844b88a1b0c4e 0x18540b58003149e 0xa8440083708c4f) (w 0x64c18783b500ae 0x251410d8b6707d6 0xcec76b85f50206 0x11842be80030a2a)) (q (w 0x17d6119854f0a5e 0x86c34ec5af1289 0x35d455a86ed95ca 0x266c28a85f5139e) (w 0x3a1a2fac00312e2 0x87c42b88fb106a 0x17d44da8b831cc2 0x248428a86270812)))) (q (q (q (w 0x5ac00189711336 0x70c50d45f58c2a 0xc52785f5148a 0x86c298462782d6) (w 0x31bc05f82ca8a63 0x1cfe1f583f105fe 0x1ab4316841d1ca1 0x14bc23082be8f23)) (q (w 0x140c5758a708f2b 0x1cfc0fa821f11f6 0x14c44a285af0bae 0x29143ca86268e7f) (w 0x5ac0018a4f0bea 0x189e19d88988beb 0x47c20a8b330445 0x18b43e286308447))) (q (q (w 0x17e4737899a8f8b 0x18fc2eb816b1242 0x29122fcc16b1242 0x286c52785f90386) (w 0x17e60b58a6302d6 0x266c3ca86691489 0x5ac49085d71cde 0x293c2fa85f914c6)) (q (w 0x61458c45f982d6 0x273c5b18103030e 0x1a2430887908c7f 0x273a344c52f0a62) (w 0xfa40e7c443039e 0x1a24048833316b2 0x1a2632b8a1b1242 0x108e211824f0c61)))))))) (q (q (q (q (q (q (q (w 0x26d452786890be9 0x8b2344c16b0bf2 0x1ab4317862d049e 0x195c3348a450c22) (w 0x140c304479188c2 0x87c43a88fb0f2b 0x7ec66f8b0115c6 0xf9c4b18d710b5e)) (q (w 0x14c44a287911336 0x118428a854f0a5e 0x293c2fc89b50d12 0x14c62fa816b1242) (w 0x1a2649285f98ec6 0x107415d85070dcd 0x18bc31687370882 0x263c15f88cc9003))) (q (q (w 0x2440c086a4901b 0x394a352c2790566 0x2bec159482b869e 0x2fc37f880091b3) (w 0x2922400c6ad199e 0x2a6e40089899536 0x2aba406c657101a 0x259c4e985d90676)) (q (w 0xccc1f883e70d4a 0x14bc40686570a9e 0x17d434485f914a6 0x2a6c50f46898a62) (w 0x20345294a9b8cae 0x31041a58c8a901b 0x25e42ec85af0596 0x25244b3809116b2)))) (q (q (q (w 0xccc5b38a1f1372 0x2034529865707ce 0x14bc34485f9124a 0x26522fcc5310bea) (w 0x18b2344cce9057e 0x2f043568249045a 0x14bc425822d8c22 0x8b44fd480d8cae)) (q (w 0x13ac2884aab8cae 0x1b9c36f821f098a 0xccc3568b0d07e2 0x195c406891b147e) (w 0x118433586650d12 0x52c405480d8a5e 0x20342fc4aaf8886 0x2952298c5310bea))) (q (q (w 0x14c6298816b0f86 0x183c1878e99139d 0x24842eb863d16ce 0x17d652a89711336) (w 0x2a1c37288731145 0xdac1ee8a710612 0x16841f485d70c7e 0x343c22081f5042a)) (q (w 0x17d44da8bd91706 0x29544b889210a5e 0x17e650d8801148a 0x1f6c6568235082d) (w 0x1834401880514ea 0x298a11ac33b0466 0x17d453145f98bf2 0x286c2fc8683148a))))) (q (q (q (q (w 0x217c0d883628beb 0x3104538874d0206 0x6c628a826318aa 0x1cdc21884df0911) (w 0x6142a187bb178a 0x2d8c18a8103030e 0x298c1da81b1139e 0x8542d083e91ae2)) (q (w 0x2f645c18d0f0882 0x291430685f5136a 0x24842a785f90d06 0x29544b8899b1436) (w 0x19744008a448363 0x2d640e745f58cae 0xccc1f48ecb136a 0x266c4908a1b0122))) (q (q (w 0x14c40d886570bea 0x24620d8c16b1436 0x26520e7c9131002 0x1b9a2fcc98f1002) (w 0x1ab45868e51098a 0x14bc1998b671096 0x1eda31ec0030cae 0x17e231fc25b0456)) (q (w 0xc32b81cf0c7a 0x6c400186610cb2 0x27c04e41b18a62 0x189c4b1409d838a) (w 0x27e55a88b7139e 0x27c28a85d70dd9 0x5ac49081b114c6 0x343c2d089d6813f)))) (q (q (q (w 0x198c14686150812 0x73c39f8a44839f 0x2f3452241cf94c6 0x73c4cd81a70cb6) (w 0x6c4298809f136a 0xa04fc16b1242 0x14c40d8809f0cbe 0x6c63378962813f)) (q (w 0x80c6c041cf8426 0x34dc45d420380d6 0x2cb45718a750a6e 0x216c3d886f48a63) (w 0x258c10b8b9b11f6 0x14540e789450bc6 0x1ac6bf41cf822e 0x28341e988fb12c6))) (q (q (w 0xfac1da8c5f139e 0x45c5018a55039e 0x5ac04f8a63039f 0x325402b86728bc7) (w 0x25c408b85d7152e 0x2a144e745f994aa 0x27c0b585f90c4f 0x293c2f1899b14c6)) (q (w 0x175c3f745e382d6 0x22644b1463d83ea 0xd8c4e782130672 0x40c3fa8b6319b6) (w 0x7d42d08c188cdf 0x27c28a8b831a1e 0x27c31e83ea8ce7 0x18f445381b08c7b)))))) (q (q (q (q (q (w 0x19cc33886111d12 0x31020d8c16b013e 0x6c231ecd0f0b42 0x286c04f81710cde) (w 0x5ac2f189b5149e 0x6c60b58a63051a 0x5ac04f81710b01 0x6c44cd8a630ce7)) (q (w 0x6c60b585e3136a 0x26d22f1c03104ad 0x73e0b5809f039e 0x2002376c16b14c6) (w 0x1f0e522873f8d06 0x19bc146873f0c79 0x35d40b5809f02e2 0x5ac53186ed02d6))) (q (q (w 0x18e470b87468ddb 0x29c474285a110be 0x45c28a833b1882 0x5ac52a89710c4e) (w 0x110a31cc5d7013e 0x16044da4801983a 0x266c04f81710c72 0x5ac531816b0dda)) (q (w 0x6c60d8816b1436 0x44005800f1089 0x1bb632c8a528b03 0x203616081f50fdd) (w 0x26e408b8a9713a6 0x1cfc50f48458006 0x211642288999492 0x274c3f781a301cd)))) (q (q (q (w 0xfa40fa83b51002 0x2a6c19988451602 0x175c073c7630006 0x17dc2ff8c188347) (w 0x39c28a89b9022e 0x17de0d8809f0346 0x35c445982431529 0xc54d85150a9e)) (q (w 0x6c407381a30bee 0x185c46340e7813e 0x6c63fc835e8347 0x293a121c6691671) (w 0x27c0b586390bf2 0x26d40e7899b0c4e 0x2b4a0e7c09f02d6 0xc64a847108da))) (q (q (w 0x2e5c34d883a88db 0x1d543a78aa71006 0x145408b833b08da 0xdac0b680030cca) (w 0x27fc11689b088db 0x8b44e444718cae 0x195c297880d138e 0x19ac344865f0006)) (q (w 0x14bc23080030cca 0x11c408b846d0bae 0x19ac332865f0d12 0x27c29781cf0006) (w 0xbba0e7c0e708c2 0x2b8c53a8bbf0b42 0x17f4538422d8812 0x20c442f817b1316))))) (q (q (q (q (w 0x2104081822d0f52 0x8b603885150812 0x1e243fa8227149d 0x5c42978461192a) (w 0x8b452285d700e2 0x27c073816b039e 0x198c3c88a4e844f 0xbbe05f8440845b)) (q (w 0x2f6c125844307d2 0x11b42eb863c88db 0x8b411389cf0cde 0x27c0b8852f051a) (w 0x27e0b581cf01ce 0x73c04f86731335 0x298a04fc76302d6 0x294a0e7c09f02d6))) (q (q (w 0x19ac344865f1556 0x27c0e780030cca 0x27e29780e708c2 0x27c0b5876313cd) (w 0x5ae22482b881cf 0x27e04f80e713d5 0x1b9a073c5070371 0x1d9c04f41b98d66)) (q (w 0x244422481e4839f 0x298a113c7370e82 0x1bdc113422d970e 0xae636482ca844f) (w 0x1ad437f87390c8e 0x11c6113874688db 0x8b22fbc6c7180d 0xb6c74b422d839e)))) (q (q (q (w 0x17e63a386ff0e72 0x17f633a86771435 0x1d9c492422d845a 0x189e3d9809e8c2f) (w 0x1b7a31cc6c71ba5 0x1ea40bb463d85fa 0x45c107865d0a62 0x14544928a4914a6)) (q (w 0x88c1c74531813e 0x1d143a386a70b42 0x19742bd87210dee 0x294c29889d30466) (w 0x33f428a8a1f1492 0x73c4dc822d1592 0x8b611a8a5a8447 0x36a11acac919f9))) (q (q (w 0xc1431e40db8cba 0x18f63468cfc8a63 0x3b540e7822314c5 0x3a8416e862e8447) (w 0x88e11186268c5f 0x19be39b85bd0e91 0x88c339cc2b013d 0x14541218a488447)) (q (w 0x20c459f8c4a8487 0x3aa41aa8437111e 0x29245298a5d13ee 0x45c48784610a2a) (w 0x19a4119885886ab 0x1a26353846d16a6 0x1cdc59785f70c8d 0x1a243a289490dfe))))))) (q (q (q (q (w 0x90c08e85151492 0x292433483548d13 0xd52344c2430d12 0x90c34486570cea) (w 0x96c2f94243839e 0x90c267809e86ab 0xb6c16542238446 0x1a2637f87390487)) (q (w 0x105a34dc4e70db9 0x8cc4e98a530676 0x1d3e2188a7a8e83 0x1ab466786ff0525) (w 0x1d9c52942938d02 0x19cc76a82228f23 0x19b469142238c4e 0x203632e8e5a8ce7))) (q (q (w 0x1bd2420c739182d 0x83c3f748458f52 0x228e5c9855290b3 0x21063a388410e95) (w 0xa7a098c13117e9 0x15b456a48b384be 0x5ae33b816a9177 0x29b24b8c65d1721)) (q (w 0x15b4751498b8ae2 0xb6e38a82da93af 0x328231cc6770c71 0xb4c1a243f787ee) (w 0x27fe3348ea8868b 0x3342536c71716a1 0x19d42364a8587ea 0x32e00680ca88db)))) (q (w 0xd0254ac3f51835 0x19741c74341821e 0x105e1198416871f 0x3b72504c1f91411) (w 0xa97819e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,1805979735667294212),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,1026920226614485017),(14,10920940888539839766533),(15,1040432130981879953),(17,124521868339641412000743429),(22,53198824209243672341971077),(37,1135026966690889852),(41,1035941177416278183),(57,981897982156111924),(58,178283314408939000453610389508),(59,7969714099905612619911),(66,1040449725315408017),(75,13422362689),(77,15053002578593220976646),(78,3166850113202627106908418604445470220431294481),(79,139094060081216),(81,1139547607808778304),(84,626472923406834755950917910592),(86,68916741670855888258367620),(88,58337349278956849164689556),(89,12101532526851450413073),(90,47522051017481406482645614444041871364),(94,9961593115210722435078),(95,16980418747),(96,3800421132486674997273),(99,62871780364728738858016904),(100,1607802660835196936),(101,549711271537550549223010934919),(103,13208332683068297371689),(105,106114684526737),(106,1035947774888738918),(107,9335097446924454977681),(109,13134568225872583925796),(114,7674633752569565028492),(115,1044962121036144816),(118,86441664369572614550757395),(119,127557308907631),(120,8043748802220925706372),(122,138552693219412),(124,896324638145159302),(130,11327819770384600176567614741690773678745526149141),(144,981897982156013608),(145,207993875794555023565875363844),(152,8117288054694513614981),(163,1040449724912705683),(164,954862087519248519),(167,6715425574331791884309),(181,127007486189734),(182,1491011),(183,7896021713497137275014),(185,108202919607636518030991401),(206,16980222149),(207,1135007167897313334),(208,309516445693139239664316129348),(209,1697890048424574996),(210,52292129844540398049067155),(211,761165517469425716),(212,75566055071195379098968221),(216,1265544484197007380),(217,65893578449967793822720146),(220,1139538263033880752),(223,257522057164172478927826354196),(225,76473708716143276732194936),(228,1873549128207302688),(231,139096744452181),(237,38385424085766964454301704),(239,139104999874717),(242,9335160514364219031750),(245,14228652116),(246,136903626752065),(248,16980476131),(249,13134550211474074664996),(254,1261024939771830280),(257,257506036793989632304479371281),(273,9334863241596990316629),(274,1062977070844739758),(275,5132071150585739495916721929789560),(276,869299193499590809),(278,257522661737839316826474324009),(279,125907236135081),(282,136901479612488),(285,28320028710927873761723731219455199240286527176710),(286,8449514115399096279176),(289,74357498236005666696650924),(309,10846928735012546469894),(310,10847144907794660253702),(311,1603340298196131908),(327,8523368657784785150088),(329,1139547610292060360),(330,990910129817329812),(331,8781695141208057897161),(332,1585388571178172448),(347,12953567377),(348,131407143190700),(349,981897982156251301),(350,14905446628855839596585),(351,1139537714687410376),(352,106115154387104),(353,307041168638452088749129302044),(357,12483674284),(359,810733705034899477),(362,307041168638452088749129244700),(363,37480722203628425615786021),(364,1121496922730577944),(365,1044962122311065775),(367,139102986313902),(375,139103590424753),(376,574473094970082794893887996036),(379,8412399899736201928725),(390,89464348038150891455676424),(392,981902380337037398),(393,14610298719827592028177),(394,106115154444463),(395,1139536613296603300),(396,107603732989052392986918980),(401,110512261349521),(403,52292277418492987725455495),(404,139103590539433),(405,106115355615377),(407,1139538263033618577),(416,4464580469338096771097),(417,170427993604115),(418,4575283464424686755886),(419,125906363785385),(426,1071984270166769703),(428,11363649248705133297709),(438,1040453574143418569),(439,9187302802008508194966),(446,104465886920854),(450,2892073),(455,32644797613767974375989252),(456,81372316614708),(457,11363433064927097757716),(458,124826092160020613624643610),(460,1860038328989499447),(473,9076838540037124907174),(476,32039744336098204737511449),(484,990910129817288852),(485,869264000939163672),(491,69822218352266621926539390),(496,6235476935654773530689),(499,106114214781081),(503,129757943029936),(505,262470492295739760873408970758),(507,32039670540121858879045636),(508,129757876101316),(509,108311694327940),(510,109411205955716),(511,116008275722372),(512,124804368744580),(520,16980418653),(523,7261835529744121302002566739337220),(524,567488741044879384),(529,8560320698774204096645),(533,954875284611965060),(534,1026932878649892996),(535,1026937276964839556),(540,4706083592785844875715963922743428),(544,12953534641),(545,106115691372716),(546,108202698242201286787850313),(556,959372835650085017),(557,963883583378350214),(558,255046176864326375480163336233),(559,1035945575865442438),(566,1139548711146070247),(568,5132063719620773307744458267762808),(575,626467786025566786176352264361),(577,12953452607),(585,106115154444460),(586,12953321617),(587,106115154444447),(588,106115154485417),(589,8560194582591139094664),(590,14362288214),(591,544992731664162824),(592,15301640257),(593,89467631563091914466271240),(594,15053020595190753755202),(596,112709740839044),(598,113809252466820),(600,120406322233476),(601,1139536614571671721),(602,85770363445333),(603,12953452577),(604,136903493329049),(605,1112518865903722692),(607,1040440377856041110),(615,12080128052),(617,1067447680156934276),(619,1860038328989442086),(620,13208337187768711651407),(622,11363649248705133256724),(623,1117012568382709880),(642,138555109138552),(655,1112508417120149657),(656,14757800630218742456338),(660,9076798003793396162710),(664,129757942767783),(666,16711868585),(673,125359158239381),(687,999917878962077846),(690,7969952822025367494789),(704,981897982156275784),(707,6494042136800291659911),(709,67963069564372893894241612690201296902),(710,7969961829224622252167),(711,126034354081518715711144013),(724,11275280424),(731,108202698242201285109817351),(739,15436906723),(744,314468810017930061359093956612),(745,564566552341255224669725327508),(749,1121517267924459668),(750,27918278760),(752,54408155911284314405404804),(753,1026919682362613909),(754,15089819494548301324294),(756,106114214781085),(759,14967029918),(761,1071984270166769830),(762,626472620695678904444855836713),(763,1076487319165960318),(764,9335160514364219031735),(766,128108607766600),(769,8560262142083443769477),(775,106115154288793),(777,574473094970082798742581878982),(779,10201079832),(781,28992020584),(787,1139547053220356181),(791,71335183677961894102442152),(794,1396172513025081385),(796,1108012517094449353),(797,106115154305177),(798,16711753911),(799,6161955648646058254356),(802,153934379556881),(803,1121527164670107874),(807,1031423831812808851),(809,13208364209366676987945),(823,139104060399773),(825,129757876101284),(830,16711999657),(836,76473819464163364680687788),(845,1071986469257208007),(846,1116978477548675157),(847,1112516666678870180),(848,131407076188334),(849,7969952822025031950483),(850,574474001590529911435895775385),(853,1639378441399271468),(861,9298230997419579277484),(865,1648378493358686254),(866,1648386740299874350),(871,131407076245678),(884,9335169515514481582200),(886,1035897191648796773),(890,1261030437329993745),(915,136904567349449),(918,1531292598621872148),(919,89767428043307229095829545),(920,11363649242107861958661),(921,995412079304810661),(922,74357498236005667501957255),(927,139103590490305),(928,7261835568130504767088946007318532),(935,7342227527532277866504),(936,106115624067217),(939,9150661547879103561848),(940,9076667379610442629270),(951,1751936540138848260),(952,106113543676049),(953,1769950938648330244),(954,1787965337157812228),(955,886396201694677381888801579044),(956,1035934029382475910),(957,1823994134176776196),(958,1842008532686258180),(959,2150158270771006118234128973406212),(960,16980336797),(961,126034501659974905484714052),(962,1139541010806137001),(963,1769972931565568044),(964,3800452665382795665449),(965,3383607),(966,3547445),(967,227052842532902),(968,15435874369),(969,13134568226422340083780),(970,12986931216838931251217),(971,16980345051),(972,3318031),(973,3350799),(974,3481873),(975,3547409),(976,99135754491495030974652441),(977,227056332455986),(978,14462598659849064669190),(981,12148162693),(983,3514649),(984,3547417),(985,16643981377),(986,3416349),(987,2287643992259098345492),(988,1076486768806142126),(989,139104999653550),(990,16711606441),(991,3514655),(992,3547423),(993,9335169504518492586084),(994,626467786025566774630070681732),(995,9150409306713055330424),(996,11363487112520941248532),(997,11363433067126389547028),(998,1139548708260118654),(999,262474118076930293647676858374),(1000,3252519),(1002,74357424277872794607698088),(1004,3547433),(1005,3481897),(1006,3547447),(1007,14499618272979467206722),(1008,1603340298196131876),(1009,1783483730447679532),(1010,14942340130748496445506),(1011,1819512527466643500),(1012,869295344739147911),(1013,16644571256),(1014,100061934182454),(1015,3468379745756368805908),(1016,3800484190580791386150),(1017,1396149423549374502),(1018,9150287705672744869909),(1020,2531609),(1023,9335173997121393336384),(1024,869299743725363369),(1028,11363577185613537116185),(1029,1040435979809554582),(1030,314467903544966805623409025044),(1031,626434233611070915574023757865),(1032,1572985),(1033,9335083949869669654692),(1034,12101532530150321209352),(1035,311992928795602618697247981598),(1036,609136625549358419929361334407),(1037,86871888756769),(1038,3219821),(1039,886468435123296017398301794342),(1040,108312969494662),(1041,1049450876786745509),(1042,121510263644316),(1043,1067478469435760772),(1044,702645113209921557),(1045,1040435980078080166),(1046,9076843046387410395302),(1049,3449161),(1050,3481929),(1051,3514697),(1053,1878068121400131634),(1054,8412584547317232926736),(1055,14610298737421724516418),(1056,139103590645934),(1057,1026900988382969956),(1058,1873519986652381201),(1059,1139546510713069736),(1060,12214345782),(1061,15301812324),(1062,12886392886),(1063,954843394345042004),(1065,16711868617),(1066,13134550210372348305444),(1068,3468379745758583398420),(1070,13208364209916567396390),(1072,1040435979809603759),(1074,257522661221316978011508498470),(1076,864771401797632064),(1077,614083549412826601206813065336),(1078,12885925952),(1079,4422080338314117699579800034803847),(1080,1134987379439861884),(1085,3514721),(1086,80273342496894),(1088,963850593599782998),(1089,819735405523927094),(1090,1035908187637710950),(1092,3514711),(1093,3449189),(1094,3481957),(1097,1121500773102297223),(1099,3449191),(1100,1139516817053352008),(1101,1031442526463713481),(1104,684627416702812184),(1105,170980367065170),(1107,106115691282591),(1109,16912465985),(1110,2287643984012358393864),(1112,1139531116745236680),(1113,89464348038147043567673352),(1114,569517707998579924663146971289),(1115,12953321631),(1116,1261048029516038151),(1117,999917329071923353),(1120,9076870068535266418886),(1121,1040449725718405270),(1124,107598382910851808959569961),(1125,126034354072493372836585513),(1126,1026930674324283433),(1127,51177427936563469212387987540404125700),(1128,14362001473),(1129,8449581680390435315848),(1132,8560158547195238596744),(1136,1032535084037082625523725967380),(1141,3210116312179331506196),(1148,14362869846),(1154,8523364151435908554902),(1159,548888),(1160,1117012568181407864),(1167,981897982155882520),(1172,9187451443338011680916),(1177,169876694179860),(1178,8560329705973257527462),(1185,13422764104),(1189,1121518367436087446),(1194,711649014467035166),(1200,1932095923363119136),(1204,1031445275377049801),(1205,1031441426146336915),(1206,36573843348953219870400537),(1207,74356907868128918665355417),(1208,13134545706772720951337),(1209,1139529467276435661),(1210,7969961830873688367239),(1211,968374537145360519),(1212,127005338443912),(1213,136904701452441),(1214,1950115267191676969),(1215,10330307299411780313096),(1216,544994935452770340),(1217,7969961822626344386713),(1220,1026913082473914473),(1221,8191322753158112985223),(1222,238048428613682),(1235,1396185707164639263),(1246,1062977070777794597),(1247,108202919607636520111628361),(1254,1396172513025081351),(1259,968391028141875336),(1266,8523368650087532626056),(1270,574473699433001609407595872390),(1271,8486403092793753395252),(1273,56826646987983072070380302455825514500),(1275,1026930674659663941),(1277,1026930674659958889),(1279,107598198429891477224464425),(1280,76170185763930494244798588),(1282,1116972980930379896),(1284,47522051017484428944849675546907615249),(1286,106115154313361),(1292,136905708183753),(1300,981901280825409620),(1307,421967749342159459622661963987299036446724),(1313,968358042658701438),(1318,8154420255614295228580),(1323,36573991008492343938850836),(1325,11437445230550093045801),(1327,1396172513494884393),(1331,12618036868861838114889),(1332,1540287703248683087),(1333,1107989974220185750),(1334,8191327264456335212694),(1335,17614096576439607659686152916426702852),(1336,188022797295701),(1337,7221300466436869591622176962060308),(1338,3416421),(1339,227055460081734),(1340,154487692648518),(1341,3468379737510031597576),(1342,391851652568784904),(1343,108313439240333),(1344,188022327394335),(1345,11363577188362718978073),(1346,30830486416546749686530052),(1347,3383639),(1348,12654934852911363571720),(1349,180875971715142),(1350,31133308234815862963773448),(1351,74357719596934553157623974),(1352,2547993),(1353,2287643992258695602196),(1354,262474421489161483201370275844),(1355,487335859104958825437320304544149458173956),(1356,990909030103941189),(1357,76471679290511761938915400),(1358,2810137),(1359,154487692648530),(1360,28412966863747914834059281),(1361,188022797295667),(1362,9335115471769868869780),(1363,170428463505461),(1364,31133566403654604560826376),(1366,11363464594523139842073),(1367,8523265057398753271955),(1368,9187528006731908677784),(1369,139104798736604),(1370,12953510048),(1371,7969862721992052097160),(1372,13208364209916567396422),(1373,8006751685094735937600),(1374,1121515614495211592),(1375,977365239832674376),(1376,977347095474798616),(1377,31435871780660140451610662),(1378,137454792196220),(1379,1139548157631660191),(1381,136903694205000),(1382,16912466041),(1383,999917878961578119),(1384,9076622340864584360083),(1387,2924825),(1388,272378244514577835265767391305),(1389,31133308234815862091456550),(1390,136905708200149),(1391,136903694819497),(1392,107598235323379625314820132),(1393,3416405),(1395,1139538264443338948),(1396,8707894651363880632489),(1397,1544786355409256480),(1398,8523368657784919367830),(1399,3449173),(1400,9335025395928628043977),(1401,8191327264457543041159),(1402,7895918114208603627605),(1403,16711876809),(1404,16577372308),(1405,106115355779241),(1407,7969952819276588228756),(1408,12953395360),(1409,1873515038850056200),(1410,1387138925356941332),(1411,9187442435589269807256),(1412,136905774579798),(1413,9150274193224595308596),(1414,16980418780),(1415,16980476083),(1416,689132665060360244),(1417,262470492037476332793191841836),(1418,16711876823),(1419,972887478728573000),(1421,16711876791),(1422,12147990675),(1423,14295670931),(1424,12953567401),(1425,968384434159108228),(1426,9335183041157710594168),(1427,9335025395928627650708),(1428,1765480330611507246),(1429,105015844151461),(1430,3416373),(1431,16980222109),(1433,257522056684620191652565516308),(1434,25692699239112873404039188),(1435,977365239832690760),(1437,257522057164249056065618214932),(1438,855784546259771542),(1439,3514709),(1440,1134990675222896664),(1441,1044941227764777096),(1442,16980344941),(1443,74959636504734939191738488),(1444,38387195193896963911622694),(1445,3383655),(1446,2941285),(1447,1139541563179573456),(1449,16980590685),(1450,99135754491495030840434713),(1451,107598235323386772274618404),(1453,1139538263033618601),(1454,169878707691570),(1455,279253417023799316),(1456,968374537145335958),(1457,12282405012),(1458,905329639316308104),(1459,106114684526745),(1460,16712122537),(1461,7969714102104837128325),(1462,8560320698775009566884),(1463,9076816018191502762162),(1464,1121531562716471497),(1465,1387154318989631508),(1466,136905708200089),(1467,13023869734385554604040),(1468,900803498021822473),(1469,1909577925226266656),(1470,16711868569),(1471,12953313425),(1472,1387141674270367780),(1473,9335079428127093751968),(1474,7969961814377993674887),(1476,1540300897388216390),(1477,2793801),(1478,1139531116677685405),(1479,1396149973036736550),(1482,89464348029142593159110694),(1484,2941239),(1485,1531270608053510173),(1486,105563317854232),(1487,130857454403665),(1488,136903694204982),(1489,139104932921564),(1490,1139540463466348708),(1491,1044961022799618244),(1492,136904768659609),(1493,136904768676053),(1494,170980367065158),(1495,14362320982),(1496,1035953266741813289),(1497,3468379737511575330854),(1498,12885934205),(1499,1572989),(1500,1535745066797269000),(1501,14228103252),(1502,106114684543133),(1503,12544240884268099321929),(1505,12214837302),(1506,4685887373722404831252),(1507,12953444519),(1508,1531274456545517588),(1509,13909259409475521249300),(1510,1139536611954204825),(1511,16711852233),(1512,1540287703248683081),(1513,76473782331953645382516760),(1514,9076816018191838306482),(1515,8412616116498780954676),(1516,125356876406952),(1517,12282405028),(1518,125906363785389),(1519,1139538264443338916),(1520,2924873),(1521,2924841),(1522,12282404997),(1523,11363577184513824161817),(1524,38386530966984125631946777),(1525,105565196902452),(1526,180871810457608),(1527,1481701871268823048),(1528,257517220870620737397615394824),(1529,4685855830930679390233),(1531,139105000005852),(1532,756683907134595081),(1533,16711753881),(1534,105564391596072),(1535,105563585519641),(1536,9335183041156771053688),(1537,8449599694788474871961),(1538,1396185707164516383),(1539,119860593524862),(1540,3210116313278843133972),(1541,3210102802481504731174),(1542,9076694401208206639236),(1543,106115154313375),(1544,138551351042172),(1545,16913006716),(1546,15975263202941212065817),(1548,3394583760613008416788),(1551,869299193499607185),(1552,1126004372998119578),(1553,3394592769461530599444),(1554,1540300897388240966),(1555,7969961814378463568020),(1556,16020111946448387969286152),(1558,170427993727014),(1559,2064505),(1560,8560320698775009263749),(1561,1261048030589878297),(1562,89464237222577360865640456),(1563,8449599696438547423365),(1564,9076843046387410083975),(1565,990909030104334357),(1566,89464237222577360865640473),(1567,117659019239464),(1568,423388948346871828),(1570,972865490711134341),(1571,136904768561305),(1572,2941225),(1574,136904768675993),(1576,995412079304810628),(1577,8560329705974398263431),(1578,2576138397908276708165766120661030),(1579,972895731307806868),(1580,136900540088374),(1581,15680200863405396246536),(1582,31133566489232894025154598),(1584,130857454641328),(1585,1337586683192967176),(1586,8523373159735077953688),(1587,12618144960200697258015),(1588,15237506058024617959494),(1589,1139547610292093109),(1590,16712122597),(1591,139100369068205),(1592,1544752266052009992),(1593,238048428613685),(1594,2150128559605231334346751075393563),(1595,2576168110282645202722654188519486),(1596,16712122599),(1597,2040039),(1598,1044961021591658672),(1599,963857191877664901),(1600,972895730301067411),(1601,1139548160316154016),(1602,9150553435095270719608),(1603,7969952822021810364549),(1604,900799093062967305),(1605,12148162581),(1606,12953428128),(1607,9187442435588128841880),(1608,1121531562515169449),(1609,1121524414547656776),(1611,1107994922022486151),(1612,9150409318807683252344),(1613,267426484283635815526437519368),(1614,1044961022799421613),(1615,16711999704),(1617,3800443658184346378260),(1618,15053020596840490975298),(1619,267426484283635825972804730948),(1620,16980590701),(1621,102762421355449467036540948),(1622,3481959),(1623,7969898751339095335045),(1624,16644022392),(1625,136904701681880),(1626,228702579777586),(1627,106115154305169),(1628,139102986346644),(1629,139102986346517),(1630,12544925480339727073348),(1631,31433842382078812268691464),(1632,1040435979809628310),(1633,886458763716739087169086742566),(1634,74356907723996135383269511),(1635,102762421323924269040902169),(1636,16980345005),(1637,310372082434174708282176697775766365151372),(1638,1035937873579024425),(1639,16980590821),(1641,99135754586070623149162501),(1642,136905708331224),(1643,139104060088484),(1644,139102516584605),(1645,1139516820744831124),(1646,7969952822025031950489),(1648,12101951378660031799304),(1649,124806717800596),(1650,968391031027835033),(1651,1062963874087960751),(1652,1035937876733272169),(1653,99135754491495030840434705),(1654,7785431306752970793092),(1655,1031423832416747653),(1656,963870386419851397),(1657,311992928795602618697113722910),(1658,13208332683068834390054),(1659,869295344537821334),(1660,9298185943824139460677),(1661,125355601207437),(1662,16712007863),(1663,99517748977817),(1664,46733807820825),(1665,27808430103891370167140360),(1666,382843353668198408),(1667,881516073344047783783642603588),(1668,126037194884609667079249988),(1669,16711868629),(1670,2150190453584585897409895756611588),(1671,1139536064815734952),(1672,70126147164364328548991125),(1673,9187509989583680348329),(1674,9261373529272213880982),(1675,163281168121894),(1676,1035950523265114246),(1677,4990042280206309504225034221305990),(1678,1337625717869289513),(1679,36573806527536961952342057),(1680,423386199433322525),(1682,99517480640660),(1684,1022438075987951764),(1685,1121526065091354820),(1686,9076770979996407218326),(1687,968380035039142047),(1688,869295345208909977),(1689,15237474531176885067814),(1690,129754184147025),(1692,869299739899117598),(1693,1932073379280691225),(1694,27808430076882417256439828),(1695,16980345019),(1696,238046415101972),(1697,136905171460325),(1698,544992731664162836),(1699,130307765838014),(1700,28413151322181453278871577),(1701,33249297426094277889024070),(1702,108202698242201285109932073),(1703,139104932896988),(1704,1062977069167222960),(1705,1062977070777917636),(1706,9150589481488032718968),(1707,671102871911268377),(1708,13422796872),(1709,32038895664264827462058000),(1710,1396146124410396679),(1711,99440826853087825235714116),(1713,100063947268150),(1714,106114751381520),(1715,31133566480230643780583444),(1716,136905708314793),(1717,1261030437799796743),(1718,2576128490155799620174094440783916),(1719,7932924193449842868350),(1720,14362591327),(1721,48362899556348771184009356),(1723,990910679573217301),(1724,15680200880999730036744),(1725,16913465464),(1726,12544240884268099248148),(1728,257506036793989633953746812936),(1729,7969961827575153287318),(1730,16912449657),(1731,9150553421901131186296),(1732,136902687924377),(1733,1387141674270367764),(1734,11363937490076401287193),(1735,2213848007115335213076),(1736,990910679573217413),(1737,75264340174670879870623957),(1738,37480722203628425615786033),(1739,70126147164355531113824388),(1740,977398225181523992),(1741,122609372602526),(1742,9187586551877662736536),(1743,108314043252870),(1744,1639378441399271473),(1745,1121532109115932726),(1746,9076798001594171465878),(1747,16913006713),(1748,1261037034869596185),(1750,11437229051170506792998),(1751,153935184896025),(1752,14228070484),(1753,13208337187768912715823),(1754,153935990169620),(1756,4464580495730872451108),(1757,32519615815150316170870776291770212797987491790892),(1758,1531270607113789465),(1759,70126147096801536703266948),(1760,136903493345433),(1761,3088665),(1762,13134568226422474448964),(1763,5131897811474077516908810577002564),(1764,117110270763161),(1765,27649843304),(1766,1121515609998917656),(1767,8117540287063193264261),(1768,9187455946935826300952),(1770,125906229469332),(1771,2064449),(1772,8043649699386536173714),(1773,8523368657784919343254),(1774,1004424227167240348),(1775,106114214764697),(1776,7933005268139210096788),(1777,16711983287),(1778,8449581680390569533588),(1779,9150292209824074612856),(1780,1121522762394681398),(1781,9187523501482879549592),(1782,252559716987521837668862312452),(1783,122610379243678),(1784,3210048738393644539924),(1785,9076770979996205965462),(1786,8412679160296561352741),(1787,609133904986603922695329661078),(1788,74356981659611562715103382),(1789,136904767938662),(1790,972894631594926228),(1791,1044928033423761544),(1792,136905708183705),(1793,71335183682455599869984942),(1795,9076798002144061571207),(1796,8191327264457945718919),(1797,16712007895),(1798,1121518367436087431),(1799,136904768684247),(1800,28412044404934395033804826),(1801,9076770979996205637767),(1802,7932955736241568268438),(1804,1139541011276013700),(1806,1071984268623028369),(1807,1139528917520589001),(1808,9335025395928627650713),(1809,1139528917520195737),(1810,8560262141533687939208),(1811,16980345043),(1812,206716306792489),(1813,1130525566757953671),(1814,1062977069368484009),(1815,136905708314840),(1816,117112149426308),(1817,206716307021865),(1818,990910679572709523),(1819,13208620915095327490118),(1820,262460819745340580137078677510),(1821,8781695141207319584934),(1822,16711876777),(1823,136905774579814),(1824,1130524467044843668),(1825,262470492037476332790507159556),(1826,16712122569),(1828,869299193499590801),(1829,1261054628464951321),(1830,999917878961954963),(1831,10201571352),(1832,1139540462325563548),(1833,1040435979809603750),(1834,11363649242107862130708),(1835,11363649243207575085076),(1836,887308094182588581),(1838,1261037034802487321),(1839,792726454291046533),(1841,1044931881915957381),(1842,139104060407987),(1843,75264192591703943576887444),(1844,3800484194429417627686),(1845,954848886466486293),(1846,136900540088422),(1848,1697874653382606856),(1849,869295345141883030),(1850,7859258841835083341957),(1852,65289927183388373549236359),(1853,20871848040),(1854,544992733207871526),(1855,16980566245),(1856,4685936921015021543462),(1857,4990062091780815668180820811907206),(1858,3468379744108645072934),(1859,12101532526851450544145),(1860,9335097462319832539309),(1862,544992733677674549),(1863,3874197756957509645713084594307080),(1864,89464348029142593159110664),(1865,1261054628464893960),(1866,139104127238318),(1868,38387195256937462955900969),(1869,954875284611965077),(1870,9335043399329269391513),(1871,732891939054826197901231071249),(1874,13134550210374361653293),(1875,2150190453584401461496005454520324),(1877,968378385771577497),(1878,16577372324),(1879,89464347903039054343864345),(1880,124825428261900238379884582),(1881,1328598175166021636),(1882,7969952812676565639318),(1883,11363649245956354228265),(1884,12544240880419607224340),(1885,28317776302989068642130713966038496449290116964356),(1886,188025011888198),(1887,17613609726801645310645872814238875652),(1888,103374521194786396806873108),(1889,20737630312),(1890,108211478896886720403791879),(1891,13208337187768711503919),(1892,7969952790685863182469),(1894,9076798001593164652694),(1895,119989023840511190087385094),(1896,74357498236005666696560806),(1897,16711491651),(1898,16980582629),(1900,226501543010324),(1901,702630816807034901),(1903,139102986444960),(1904,9335178527109299806334),(1906,136899399041048)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755963 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc9a4dfc65b137d 0x102422e43278422 0x32e25780ca88bb 0x34ca058c2130161) (w 0x359c5f888510522 0x145452489f71d72 0xa46331843708c2 0x294c4cf823518da)) (q (w 0x2a5a11acc7b0e22 0x1e2c5a5843f082a 0x1e9c60488eb0b1e 0x36d410785cf0f52) (w 0x27c32e851510b2 0x24942bd8aca8b1f 0x287c524858f10b3 0x83c2088c188b1f))) (q (q (w 0x21642c7809f0a2a 0xa4c148458f943e 0x267c4e9858f08c2 0x8d40b6852f14a6) (w 0xb2a11ac1cf18f6 0x3a2437386dd0602 0x1d12148c6ff0a0e 0x285c1f0430185c6)) (q (w 0x29741dc89b88b1f 0x195c349858e8773 0xee61dc809e8b1f 0x1d1c3a587391d29) (w 0x141c36586e490b3 0x1bdc5a98c1891d7 0x163c28a820f0e46 0x24922c7c235013e)))) (q (q (q (w 0x73c50f858f17f6 0x39b432d83e08b1f 0x163c54bc09f14ba 0xa4c5244235846a) (w 0x8d42c784610a5e 0x163e63d89b0846b 0x292211ac1cf0469 0x1a1c5244a97952e)) (q (w 0x1f6c20b4aab943e 0x8d43d94ac99696 0x1a0c5734235813e 0x2b5603f848e95a7) (w 0x1e9a572cb990c85 0xbf4142478f8f1e 0xa1633b816b01ce 0x301a17ec0070016))) (q (q (w 0x11c2454afd8ece 0x10bc632816b050a 0x27a17ec50705fa 0x1a9c58748499092) (w 0x10bc01a8ca706ce 0x316a58cc52f0806 0x5ec1db87ad057a 0x2c642458057115a)) (q (w 0x2b0c218843f0ef6 0x98c32e860d020a 0x267c52e8a531492 0x141c17e88490ece) (w 0x2cbc3c08afd09aa 0x40c28a852f0e7a 0x83c08a868d02da 0x2522082c109013e))))) (q (q (q (q (w 0xa42084c1110ece 0x2bf466786ad017e 0x4245978781020a 0x27c30b868d013e) (w 0x45657c8e44820b 0xa4656186f11815 0x8d4111863d0209 0x9c01a8490820b)) (q (w 0x1d141b386b504aa 0x1bdc37e8507199e 0x2cbc3c0872115fa 0x27c08481030d1a) (w 0x4240e789248213 0x22b673f87208213 0x8d408281090445 0x294c13187f0820b))) (q (q (w 0x1d9c4cf8a1f1492 0x14bc1498c9f1092 0x15fc58d809f0a2a 0x416082854f0a5e) (w 0x371c25a410997f6 0x27dc524866308ba 0x14bc63d829314a6 0x73c4cf8a1f0a2a)) (q (w 0x189c08281090446 0x179c4518c04820b 0x98c33188648213 0x1f746568cc28447) (w 0x2faa3f8c86710c6 0x1ef40a783b9022e 0x8d4082809f07be 0x4146c4809f0c2e)))) (q (q (q (w 0x14bc1498a96829f 0x73c0a78105143e 0x8d40818114829f 0x25e04f8097029e) (w 0x14bc6898767152d 0x118404f8105029e 0x27a04bc627012e 0x265a04fc0970eda)) (q (w 0x4165d889950cb2 0x4564cf866114a5 0x1bdc39b8639180d 0x73e37b882c829f) (w 0x21f211ac6ed1491 0x34fc165415f82be 0x199432c8a148773 0x284c32f8a3e8c4f))) (q (q (w 0x2c20046278c4e 0x1d1a376c00f0022 0x19a44d748498dfe 0x7c42c4865930a) (w 0x8cc614401f8b86 0x29ca54bc0711147 0x5da539cb2d14ea 0x24cc1ae4a9f953e)) (q (w 0x2a7a19fc33f1587 0x29e40bb4a9f8a3a 0xd7c11c88ce94f3 0x2cb447044dd89ba) (w 0x2c346c9857e919f 0x482470cc9f0d5a 0x2c9a57ec5b90b7e 0x23a258cc12d0a4e)))))) (q (q (q (q (q (w 0x26ec5ff8953003e 0x2c0a00fc20d03fe 0x7d460748e994e6 0x80450688dc9607) (w 0x2c0e0fa8b031206 0x1d2a3e9c7990fa5 0x10943ab4b318b86 0x18b431786df1162)) (q (w 0x70c33686ad0b06 0x2a1c76041c38c22 0x18be3d487a7165a 0x30c43abc0310a99) (w 0xc7c16f4b398852 0x35a18fc3d107da 0xfb25a8c8ff0cee 0x2db25a9c8590642))) (q (q (w 0x9625acc6110ce2 0x2e1e1568e6305c6 0x2e462dc85bf1221 0x2442236c46d0e8d) (w 0x2bc6380873715e2 0xaaa5c9cd790f59 0x160c2a480291042 0x2bec7318e5f0cfe)) (q (w 0x5643e38709069e 0x1fa41e98cf706fe 0x1b9a3e3c2790e2a 0x17ca3f4c3330f0a) (w 0xeb43f346d58daa 0x103442a47e78746 0x37b242ac2390e62 0x4b45024b978a3a)))) (q (q (q (w 0x154c1e28b969763 0x5b4543839909ae 0x19ec5b84b9786d6 0x154c28e823a8cf7) (w 0xdac0b685d7077e 0x298c19d837304c2 0x2cb43c58a87154e 0x8ee52a87a90f4e)) (q (w 0xfea130c70d0cf5 0x10a4212800f0022 0x2dc613f88588cf7 0x11ec23c840714dd) (w 0x1cdc29281a894df 0x10c75e41a98b86 0x175c54384d7172e 0x170c2368b30972f))) (q (q (w 0x2f063d3817a88db 0x2d4e42c83d516a5 0x2e3a5f8c51d0aa5 0x2d1a5fac3c504ba) (w 0x13ac0074b47810e 0x40c54c4c098986 0x19e419986a49533 0x303e221880a8d4b)) (q (w 0x1f9c08581190ef5 0x306e19d8eb6982f 0x1d1a60ecb2d1ca9 0x39c578cb9115e2) (w 0x30a64f3899b0666 0x137c2248ad50509 0x38c2224c5b91722 0x2b560c78547009e))))) (q (q (q (q (w 0x2b5414588eb1721 0x2b560c78cf1009e 0xfa41ee82c704b1 0x4e450282730e7e) (w 0xd4c2a78ad50252 0x1a4415983e7056a 0x137a56ac3330122 0x1e143f487450e6e)) (q (w 0x24844cd869115aa 0x1ad42214ad593ce 0xdf2615c3e90dce 0x3764006814b0512) (w 0xf9439c834f073e 0x52e55a83210882 0x310e3538a7501b5 0x1eec73a82c504a9))) (q (q (w 0xd8c5ec87030e12 0x312e22c873f06d2 0x107c3418d531bc9 0x12e44d44c4f8d5a) (w 0x4643984c5b979e 0x16e4292854498bf 0x325613184d698cb 0xcec131878f02ed)) (q (w 0xdcc1d68cf28f1f 0x2cb43c58d8b154e 0xcec0bb87a90f4e 0x46420b4ca1821e) (w 0x2cb43ed8cad1caa 0x329e19d8803100a 0x40c4a28513164d 0x1fe46c54cc38aa6)))) (q (q (q (w 0x98c73e4cd182ee 0x5da66fc33b0cc2 0x1e9c4448e5d1986 0x7fc5538399100e) (w 0x33c60488b649987 0x61450282730bc1 0x17866c885470252 0x38845228ca71289)) (q (w 0x42450d85130e7e 0x266c1318a5b0f12 0x1c042f04d23878e 0x21cc30485a10e8e) (w 0x10dc2818557150e 0xb145e38cf11436 0xccc1f8821f11f6 0x217c3a6883a99e3))) (q (q (w 0x286c2a9865b15b2 0x18343858ad50a26 0xe5c05f8a450b8e 0x2c8467883dd0e72) (w 0xccc5b3894503f6 0x330c4908d23051a 0xf7c1a98963078e 0xcec5278a630bae)) (q (w 0xe5e2a7836b0e32 0xcec103810f1b1d 0x140405e80d88e33 0x2c4c3cc80610132) (w 0x10f428d87e7146e 0x155c2a983c504d2 0x2a1c1cc84d70f3a 0x5dc3d387ad0f16))))))) (q (q (q (q (q (q (w 0x43c1d683a3153e 0x85c4a288fb0e32 0x295450181f50426 0x1860eb833b0bae) (w 0xe644a287a71b5d 0xfb45a983b50b86 0xf9c199892100c2 0x18445b40998bae)) (q (w 0x3a6452240619242 0x207a05ec30f05de 0x291439f8a1b0cc6 0x201c6538cad1112) (w 0xfb41da8a5b100a 0x2d4c2e18945017a 0x266c1318061042a 0x298c2eb83970132))) (q (q (w 0x225c4df40d9949e 0x1d6c50d8a4511ae 0x2d6c35e86910d0a 0x10dc53b43978dc6) (w 0x141c3048a1b10e6 0xed4221839709f2 0xfa42d08b910e56 0xb043a5874503ea)) (q (w 0xe5e2eb83330f0a 0x2a8c50d8e550f85 0x1e9c5968a8718ce 0x266c0878e5d0f52) (w 0x137c27b443d9242 0x209c36580cd0896 0x15146c8891107f6 0x1d1c58687010e6e)))) (q (q (q (w 0x2cbc3a58b1910b2 0x16e416f40cd8b86 0x25c20a5c3210296 0x29d450480b50826) (w 0x1d6c46d88d50f82 0x137c52286e30d7a 0x266c52a8a030e7e 0x140c54485568827)) (q (w 0x286c21b866300de 0x1cac4cd85d70826 0x1ad43a587450b72 0xfa41da8443059a) (w 0x2ad410f88fb0296 0xe5c0668945087a 0x175c2a785ef12c6 0xd12209ca4f14c6))) (q (q (w 0x3954101833d1b66 0x17d45228233119e 0x140c2808a1b0e7e 0x2cb45a5887f0c12) (w 0x1bd43d487a70f62 0x43c2d0899b0e7a 0x80e2e18945040e 0x40c2faca731089)) (q (w 0x1c0452285470cba 0x23ec1018747161a 0x24841cb899b0ea2 0x273c20983d30c76) (w 0x298c2eb8a4f01b2 0x248438c89ce81b3 0x104e2a783e70f8e 0x29ba3a6c7af0de9))))) (q (q (q (q (w 0x182420684330b4e 0x1bc2818e8708f2 0xf1c66147998cd2 0x37c159479d8bae) (w 0x9e416087e90442 0x258c490879d139e 0x2e1a06fc6790666 0x1f74356837704b6)) (q (w 0x1824363887f0dbe 0xb0633c85a11722 0x1ce435a85e107b9 0xb043a3874b0e02) (w 0x273c47d833b0a06 0xfc450d86a5043e 0x37c5908c29076a 0xd4c14683330cf2))) (q (q (w 0x7ec53185d707be 0x153c2f780cd128a 0x8cc31740df92c6 0x43c5228e5d0bc3) (w 0xd4c2a789210386 0x4641c9462f9336 0x1b0c45487730f0e 0x104375875b05f6)) (q (w 0x7842ab855309c2 0x2cb43df888911b6 0x201c3ee81970332 0xf1c5538e111006) (w 0x103405a42fb8676 0x21dc3e088331d0e 0x19b43048a4510fe 0x1b7c50d84f90cae)))) (q (q (q (w 0x1bfc36386390dc6 0x1d2c3a285a11722 0xed422182cd0d6a 0xbec4e7871507d2) (w 0x29542eb863703f6 0x37641cf44e19406 0xb7c39c834f0b72 0xc8422083e5155e)) (q (w 0x87c47d84e1065a 0x18bc17d89cf156a 0x25140fd80df1336 0x153c2f78963019a) (w 0x298c2eb8a551406 0xf143e740cd8c6e 0x2e5c1cc84d70002 0xeb41d181770f4e))) (q (q (w 0x2954209810f040e 0x273c14686370bae 0xf9c490854f0f8e 0x37e1098b528003) (w 0x8ec0bb42df8b86 0x23ec2f086f48477 0x8ec4e783d30ea2 0x70c0878207148a)) (q (w 0x25141a9854f1242 0x3a0a0e1c99b05be 0x1bfc27484e70196 0x1ad43a286e30dee) (w 0x8541f688a707aa 0x182211dc6c70c76 0x1bc1c2c2a1070a 0x112450d86690a06)))))) (q (q (q (q (q (w 0x8243a282330db2 0xbbc47d8739148a 0x8ec18783370882 0x18ec5a985a11722) (w 0x44cd81c3042a 0x36406682df128a 0x2262066ca630bae 0x287a06cc6590cbe)) (q (w 0x13e42818c2b0d22 0x2ca432044138666 0x6643778e390f0e 0x155c2a98041016e) (w 0x2d2c0fd81e103ba 0x21fc43987c1150e 0x301c26a84130c12 0xb342d085b90b7e))) (q (q (w 0x274c3c284430e96 0xfc410f88ff1d1a 0xd044928b21076a 0x153c6b88a5d03f6) (w 0x364199828d12ce 0x35140818b268083 0x1d1c492870103fe 0x1044a485c31d3a)) (q (w 0x35da05bc96701b2 0x2a8c2a9835b0a26 0x18242808a088827 0xb3435a874b0b42) (w 0xfa447f83b50886 0x249455a814b043e 0x282c52e81fb0682 0x4544b3854f1ae2)))) (q (q (q (w 0x212c1ab80da8297 0x351458686a70826 0x10642e1874b03fe 0x32544e9814b1292) (w 0x1e3453a8a8710f6 0x22fc45e88c50f82 0x267c08a871d118e 0x35c41ef8a53016e)) (q (w 0x2de3b189670a9e 0x16fc30485f7173d 0x7921abc5a10b72 0x10c41ab87470dee) (w 0x2a1c43f8a810827 0x7ec72e87a70f62 0x21ec20985568893 0x274c55388071112))) (q (q (w 0x2c841da83f10d4a 0x153c0fd8449124a 0x73a209c6790666 0x21643a3884904ea) (w 0x19e420989490b86 0x104e3358a9a839f 0x187c23186ef0aa1 0x287c42582331192)) (q (w 0x1b8c33b866d0d4e 0x16fc2dc85f706ae 0x168430484f90ec6 0x2e5412d816a8893) (w 0xbbc281884b143e 0x301c224830f1aca 0x16842dc85bf0c12 0x40c53944498ec6))))) (q (q (q (q (w 0x2c34380884b0a8e 0x7ec4a445518e8e 0x15442f0c5c30892 0x1f6453a8a8710f6) (w 0x231c45f88bd118a 0x73c4cf84130e3a 0x153c6b88967016e 0x34e41f440b78ec6)) (q (w 0x25241038ca10c3f 0xf9c199892505be 0x19060eb8a5d07be 0x1bd469c875111fd) (w 0x29741ef810f1942 0xc3c5ca46c383ae 0x3ac41da889907da 0x18ec4e9826314b6))) (q (q (w 0x81c3614787842a 0x1f643c389250f3b 0x231c45e87dd0f62 0x267c52981150e3a) (w 0x24946b2823a8f0f 0x112460382070412 0x2a1c43d85b90b7e 0x23143ec8a750aa2)) (q (w 0x1c7446388bf117a 0x19044cf87870826 0x1d8c05b82df1292 0x18d619d86348893) (w 0x1b0c492863b13a6 0x1c7446387dd0f62 0x1e1e4cf8a53022a 0xa144258e9f143d)))) (q (q (q (w 0x32c1878d6505de 0x301c10a863b0476 0x1b0c2dc85bf124a 0x22fc3d887d90aa2) (w 0x1e1c209871d118e 0x252422485cd0bfe 0x2dc320899f05be 0x1faa05bc0cd0ec6)) (q (w 0x2de05b80cb9022 0x3365538d3b100d 0x1e3a142c789139d 0x1062224c10f040e) (w 0x274c1ef81710296 0x35c4529899f192a 0x87418f414b8a9e 0x252447f85c310b2))) (q (q (w 0x52c4928e5d0c8a 0x1f0464a887b13a6 0x231c45e88c50f62 0x294c4cf81150e3a) (w 0x52e4b3854f1ae2 0x2d9c020c0411291 0x23ac3e6431f8666 0x170c59788590e8e)) (q (w 0x160c34880410833 0x153c0a58333063e 0x162c457404194a6 0x17ec2ea84730d8a) (w 0x296c7628eb105f2 0x274c21b826302e6 0x282c2bb863b143e 0x25220a5cb4b150e)))))))) (q (q (q (q (q (q (q (w 0x52c49282df0f3a 0x1f743d887d9106e 0x1c7446388bd118a 0x104320899f022a) (w 0x1063b180b714a6 0x259c2a78d710bc1 0x232208ac763133e 0x212c38088cf1532)) (q (w 0x1d2c58687470d4e 0x29d4543887b022a 0x22fc45e88c50fb2 0x287c3358e29118e) (w 0x4563b1899f0aee 0x170c42c83210831 0x19dc20983411292 0x267c08a89250b06))) (q (q (w 0x259c02080b70a9e 0x35c44b381cf0ec6 0x45602087630a9e 0xbbc0378e911095) (w 0x301c11d830f1aca 0xb7c5a985b90b7e 0x19ac71488c70fb2 0x267c10a8577143e)) (q (w 0x1c746e1879c8297 0x249416f84131292 0x454320899f0296 0x10605b87630082) (w 0xdf42d08cc90885 0x3ac443c825b0c12 0x1bc23c882f106a 0x87c0c188fb0a06)))) (q (q (q (w 0x198c1428ab503ea 0x45604f8abf086e 0x1ec42408c3b02ed 0x36c488889111d6) (w 0xc8411987010e6e 0x216452287470d4e 0x1cfc2e18b2f0e96 0x10f42c181ff128a)) (q (w 0x153c4cd81151242 0x2eb455341158bae 0x194011414b878e 0x8dc05d8119081a) (w 0x31d43cd877d0142 0x29140cd8197094a 0x2e42d085b1161a 0x784304826704d2))) (q (q (w 0x1f04439837703ba 0x140c4338a870fba 0x87c19d88fb0aae 0xe5c1f883b5139e) (w 0x10dc4a281fb1642 0x280c04f8abf16ce 0x45419985d714aa 0x1d1c4758c008047)) (q (w 0x25142e18b2f10b2 0xe5c4e783c7019a 0x8c49085830d22 0x258c2a781150666) (w 0x175c0fd82fa8047 0x754017882680cb 0x4d410d8b0d0a96 0x1944a285c30e96))))) (q (q (q (q (w 0x201c44485530a26 0x295450183c7154e 0xf9440540a18bae 0x251447d84e1065a) (w 0x2ad410d821f0306 0x15dc52780a1139e 0x34fa050c9630046 0x140c1ee833b0582)) (q (w 0x1a9447d8979139e 0xed40fa821f0312 0x266c1998b2107e2 0x27c2a78abf0142) (w 0x8c52785d706a6 0x11c43a540a194c6 0x45633b85c3165e 0x1d2c3a386b3044d))) (q (q (w 0x18bc19980e71722 0x160c33b8115128a 0x258c0118a4f0142 0x8e53185d70a9e) (w 0x1fc44028cad103d 0x98c1f683b514b6 0x175c21b8663017a 0x8cc33483848143)) (q (w 0x2914104850300de 0xc3c19b82ef11f6 0x2e440508a4f0476 0xb7c5a989450b42) (w 0x2afc31d899b139e 0x175c04f821507ce 0x17d2050c02314c6 0xf4c3a888fb0406)))) (q (q (q (w 0x293c030865d139e 0x43c2eb899b0386 0x18649082df128a 0x293c04c8397139d) (w 0x251452280610002 0x2842c182df0e7e 0x153c0208a630046 0x2a12000c0cb016e)) (q (w 0x1e2444c402380e2 0x1bdc1d940419a3e 0x1d1c66488490772 0xed41cc8dca80c3) (w 0x364020899f1642 0x249410f83ec8083 0x1e640bd8d6511fe 0x301c0b58a1f08d6))) (q (q (w 0x16842dc85bf0c12 0x10c41b88061076a 0x155c5518bf104b6 0x2a1c26b883710f6) (w 0x22f446287dd0f62 0x282c52e8e33118e 0x2664dc8cd91292 0x21cc0bb83571975)) (q (w 0x24941da83990f4e 0x116419986791642 0x1b7c74482b88143 0x184433682ef017e) (w 0x267c04c8a490d5a 0x7ec0208a530142 0x1064dc8cd91292 0x200412589891a89)))))) (q (q (q (q (q (w 0x249419b83e90886 0x2ad46e481030442 0x1044e9839117b6 0x259c66c894903f6) (w 0x42a789b91ae2 0x312a020c0cb0ec6 0x249204cc9b91622 0x33d450f80990c8a)) (q (w 0x231c45e87b11696 0x267c47f82631c66 0x26604f8b210ea2 0xdd2050c23f06c1) (w 0x98c71988c70fba 0x1eec38180a1133e 0xed445383cf07aa 0x18ca04cc9b90132))) (q (q (w 0x229c12580b7949a 0xbbc37f870307d2 0x29243568b0d199e 0x28204cc9b90132) (w 0x2c8456388a70e06 0x8545c140bd8666 0x2d440388a1e81b3 0x2494322820702f6)) (q (w 0x38cc46387b101b2 0x17da06cc99f0c2a 0xbbc36f85b90b7e 0x2924356866d161a) (w 0x252404c8a5301b2 0x2664dc80bd19b2 0x36663782ef04a9 0xe445ed84970286)))) (q (q (q (w 0x26e405e809913a6 0x32c02087630002 0x23ec0368a1a8083 0x2fc40cd8a6e8133) (w 0x1f04543883303ba 0x21fc4398877002a 0x1ad4304866904aa 0x1354281806f148a)) (q (w 0xf1c47d8ccf0e8a 0x1c0c2d08b911436 0x312c1b489cf043e 0x372466d83631972) (w 0x176452a8a030276 0x266c66c894503f6 0x1b0435f87a4822b 0x236c3ad877303c2))) (q (q (w 0x19c02d806b0f7e 0x201c3ee86eb0a3a 0x98c52f810903b6 0x1ec34a405b878e) (w 0x14240618c2b01c6 0x332412582e11722 0x281419b83e90886 0x2ad409781430442)) (q (w 0x16c4e78b6317b6 0x258c66c8a030c6e 0xee2061c9211336 0x1b941978b910d92) (w 0x286c2fe850f01ce 0x5ec47d8071066e 0xf1c1cc87a70c8a 0x33644a281fb0bb2))))) (q (q (q (q (w 0x142436386e282d7 0x1842218b910d6a 0xcdc1418c9707d2 0x4bc0a18221140a) (w 0x2d8c1a48ab50e2a 0x30c527816b139e 0x17644cd81151242 0x33644a2896303f6)) (q (w 0x2e4459287468187 0x2814024886e822b 0xc1c1a6824509ee 0xd8c1b482c50612) (w 0x5ae25784a71a4a 0x5ce16282c707b9 0x50c502807910de 0x12bc284816b025e))) (q (q (w 0x8844008115094e 0x11641998b011642 0x32c2f78a630186 0x1044da8cd90a9e) (w 0x4ec66d40c38002 0xcdc063416b842a 0x5ec47d8057042e 0x286c3d384df0c8a)) (q (w 0x12bc131878909ae 0x125c3d580d8818f 0x36605e8bdb0692 0x96c30485a100c1) (w 0x1e9c3d884d710fe 0x14242738b7902f6 0x1e62030c4f90a0e 0x2a8441a887f0a3a)))) (q (q (q (w 0x5ec47d87ad0f62 0x291445380710ea2 0x1b9435686b50bfa 0x81c52a8a030dc6) (w 0x10c41aa84d68387 0x1d1453d87a70db2 0x23ec39c806b0c8a 0x1840e183370882)) (q (w 0x273c0638a4f0d8e 0x5ac490820701b2 0x2f408a85d71336 0x251406180cb14c6) (w 0x402089b519b2 0x10600488268003 0x1864958719120d 0x2a02061c3991781))) (q (q (w 0x1512063c7a7150e 0x3663a18d91104e 0x263c08ac4370295 0x265a0b5c99f129a) (w 0x257c49f8a4b00ca 0x45450941c39c7e 0x1d1208aca4912ba 0x80e37b81cf9a8e)) (q (w 0x8cc3a28c431005 0x70c0b5811514b6 0x89e2a78d710dee 0x87c43d879511cd) (w 0x1b6406d83f1111e 0x8cc0fd87450d4e 0x272449789871382 0xed41138951138e))))))) (q (q (q (q (q (q (w 0x243c2a78d710406 0x1ca458d8c9f02e2 0x1bec06c85a11c42 0x15e45e78e010dee) (w 0x80e6538a5a81b3 0x39fc06c82151905 0x15e470087290dee 0x89e6538c0481b3)) (q (w 0x3952066c3c70199 0x22443ec878d003a 0x1974119838f01b6 0x45400ec2630676) (w 0x1a9c0e18bcf02d6 0x35c43a387450b86 0x5b438686f70a9e 0x2b5c72e41158e22))) (q (q (w 0x170c353892f01b6 0x261c11987470e8a 0x254448589c71392 0x1bdc388870d022a) (w 0x24f45208064822b 0x24ac06689068387 0x2402066c99f129a 0x98c4928903044e)) (q (w 0x16e0ff805a844f 0x35c42248949124e 0x8ee1b5816d0a9e 0x89e11d82271231) (w 0x257c49f8a4b00c9 0x8ee1b5816d14a6 0x249448180651201 0x1961b5816d123a)))) (q (q (q (w 0x43c72e87f91ca9 0xf1c03880c2850b 0x7fc1428949126e 0x81c45140c38676) (w 0x255c4938071021e 0xcec2a78d710186 0x29240e1895c8187 0x8ec13080650186)) (q (w 0xdac0b680cd044e 0x5ac34688ea80cb 0x30e4cb812110b2 0x29244ae805b1231) (w 0x5b42a78d71003a 0x44c011405b86d6 0x5dc0bd8d6b020e 0x7fc26a83990f4e))) (q (q (w 0x246c06a814b078e 0x30c02d8a5312be 0x1a9c39c87370882 0x11b4597874b0e8e) (w 0x153c6b880650b86 0x265c633898e8047 0x1e9c63d8e45150e 0x253449589071cba)) (q (w 0x1bcc5c4405b933e 0x30e12d8e6880cb 0x1af463b40cd86fe 0x1cac48f85090dc6) (w 0x1d2c3a285b90b7e 0xfa41da84430d6a 0x8844898337086e 0x183432e8ab51c8a))))) (q (q (q (q (w 0x35c449289191216 0x2a1c55141218a9e 0x5ae72e87a7050a 0x24da0e1c94912ce) (w 0x89e060816b179e 0x2cb454380651ca9 0x1c40be87a90f4e 0x39144ab8065886e)) (q (w 0x89c493810f040e 0x70e2a78d710386 0x25740608e451425 0x8c02d81210386) (w 0xb644854121822a 0x257c0b5893e8387 0x31ec51f416b98f6 0x4840e1816b044f))) (q (q (w 0x4542a78d7100b6 0x110c3ea405b8046 0x242a0b5c9870243 0x3044e0423b8242) (w 0x286409089c912a2 0x1ad4381816b0476 0x170c236874b0e8e 0x3b5408a802300b6)) (q (w 0x28dc5cb402381b2 0x135c1cc873105e6 0x1ea43d38b2d0f16 0xeb41d18a9f02ee) (w 0x241c030810f040e 0x30fc4cc892b132a 0x5b419d854f133e 0x18c3ba405b86d6)))) (q (q (q (w 0xb4c1df87e31ab6 0xa741a18d5d17ea 0x1974653801d171e 0xcec131872f1d32) (w 0x186119836b02da 0x249448089191dca 0x105a031c3df123a 0x1974656829d00ce)) (q (w 0x24f4402872f0466 0x98c22483731292 0x24cc72a40678676 0x24fc08ac10f040e) (w 0x18c0338c7b147e 0x16e16f833b00b6 0x10dc031cb9302f9 0x265c32b806d0a06))) (q (q (w 0x31ec39188e3131e 0x81c3888cb71432 0x24ac4c38907021e 0x48638181ce80cf) (w 0x2c6c3918ac1019a 0x242c2eb871107a6 0x1c6c04f89251232 0x1d4437a88e682d7)) (q (w 0x1ad446788a70f52 0x24bc08787450d4e 0x8ee32e86f70e22 0x43c4e980651381) (w 0x1c0c3ea4065840e 0x1941e98723039e 0x1c8a032ca190c6e 0x175c1e980cd0242)))))) (q (q (q (q (q (w 0x1944a4892f126e 0x196033823b1432 0x140c37a84371725 0x23cc6448a130cae) (w 0x1c4465b8a190e46 0x19449e89c7021e 0x19602d806702d6 0x356a090c7111b45)) (q (w 0xa743cc833d05d6 0x20d443f8e550f96 0x1eb43d88b2d0fb6 0x5f46c0816b8f52) (w 0x27042eb866900e2 0xcfc0b689d31396 0x5b61198207021e 0x1ec441a887f0f31))) (q (q (w 0x28540be85d70f5a 0x23d44fe8a531496 0x5b465b8c7b1912 0xf7c0878207067e) (w 0x24fa0b6c2330386 0x5b411341c398f6 0x1940908a190386 0x8c16f805b00ce)) (q (w 0x22da011ced501b2 0x98c734405b842a 0x316c58d858f1342 0x175c4d780010af2) (w 0x66c72140659372 0x5d40ee80ed0246 0x101c20687b10f82 0x219c13287530d7e)))) (q (q (q (w 0x319c7348d4b151a 0x27bc306865d00e2 0x31ec5e7858f1352 0x26cc000809f03fe) (w 0x19e4dc85d7134a 0x1a3432280d711c9 0x1e2426b89a90f4e 0x1d4447240d984c6)) (q (w 0x21fc5f883b50f32 0x1ec45438399106a 0x81c0bd87a70f5a 0x11b44d4892d00e2) (w 0x26cc06c89b104c2 0x2a2c3d040d9934a 0x27bc32e88e50a06 0x2f3c2c78cb71352))) (q (q (w 0x253c06c89a118f6 0x175c032890900ce 0x8c4c289af1372 0x267a011c0011daa) (w 0x32a400e406597fa 0x29243b389de80cf 0x4863c889e081b3 0x1e3452d83e31d6d)) (q (w 0x2e52091c33b0fba 0x22a440e8d1d1b42 0x33c3bb84bd0d8a 0x224444e89710ca6) (w 0x98c19d89eb0246 0x33e00e865d0466 0x24c42e181351549 0x1a9c067876700c2))))) (q (q (q (q (w 0x213439e801d0d2e 0x48e00085791636 0x48c06c86811159 0x42bc8c9f0242) (w 0x2762091c02300ca 0x5b63b385d715b6 0x5b40678ed501b1 0x31ec5e7812104c6)) (q (w 0x8c03280010e7a 0x24940608a1e819f 0x312461a416d92ce 0x83c53d41c399ea) (w 0x36520e7c071086e 0xa844b880db080e 0x20e441887d914ea 0x17ec2ea85cf0f42))) (q (q (w 0x287c21b8071039e 0x1cf44f58a0b124a 0x1c4450c865d0466 0x20d43d041cf8002) (w 0x29ec2ab860710c6 0x24344ec843700e2 0x28640e787670bae 0x73e32e80010e22)) (q (w 0x14f431686ff199d 0x2c3435686810e42 0x1c4403281cf01b2 0x48c00080cf109a) (w 0x6c40be41cf8046 0x89e1d4810f0363 0x89c4a485c30bf1 0x249450f820f00e2)))) (q (q (q (w 0x5aa11dc23313d6 0x43c0be8d81067e 0x5ae03886690466 0x2dc4364874f0be5) (w 0x5ac49885c310b2 0x24344ec801f00e2 0x1d9c2eb89e313aa 0x19d447080d90476)) (q (w 0x1c4450c81cf0242 0x153c09180cf109a 0x7e01180650002 0x7c067c4cf1345) (w 0x2e1c3a2401f8046 0x287c19d8c5c8047 0x52c5e9412393a6 0x175c04f8ac1086e))) (q (q (w 0x15e4199871b1ba2 0x5ae5b486f71c7a 0x39a43d38da9126d 0x39a44e041cf89ae) (w 0x48c2eb816b039e 0x1bdc0ef8bcf0f7a 0xfc40fa825b16d2 0x2d24524416b8666)) (q (w 0x96c0b589c71426 0xccc5e787bd0046 0x5ae5b486f70d1e 0x1ab46a7853d0c59) (w 0x43c26b8ed8839f 0x246c529893f0bae 0x15e433e816b1bd2 0xfc40fa825b03be))))))))) (q (q (q (q (q (q (q (q (w 0x38f437c81cf0046 0xccc3478b690dee 0x163c74089a882d7 0x96c0b589af1372) (w 0x1bdc37c81cf0046 0xccc5e78e3d16d2 0x15e471e416b8d1e 0xd641db8eba8477)) (q (w 0x1ec43c68aa71b6a 0x29ec43380690fba 0x10dc107833b0aae 0x13743fc8db4850b) (w 0x11e215cc3a9021e 0x31401642c197da 0xabc47f82590422 0xc74160805700da))) (q (q (w 0x25242e18859058a 0xa142fd8d710572 0x10dc12d826904ce 0x153c50f81230cb6) (w 0x297406c8ed30d1e 0x8ec49289eb041e 0x7c3de816b109a 0xea438c402d8002)) (q (w 0x1bdc0ef8949018b 0x27ac492802d1432 0x5ac11d87bd109a 0x31ca016c001003e) (w 0x3af46a588670ea6 0x175c306865b086e 0x1cc41e28a368247 0x1e9c596878b0732)))) (q (q (q (w 0x2a7c1d683a30f52 0x2ffc087871902ee 0x278c2eb833b1262 0x9cc04082ae84cf) (w 0xb1418e886904b2 0x170c42c8b191b22 0x276439086fb04ce 0x1d9c48681231576)) (q (w 0x1c6c04f80d9005a 0x5ac4268ed30d1e 0x400f823b0f7a 0x13ac3e68ee0805b) (w 0x1b7c37389490a1a 0x23fc6da8335021e 0x29ec433806d0f62 0x36610786ad0aae))) (q (q (w 0xca40d4867b0965 0x35c406289490b86 0x153c21b80d90b9a 0x107c25d8a18818b) (w 0x24940628a1e81b3 0x2ffc6d440c593d6 0x1cdc33d41239262 0xca40d4cbf70966)) (q (w 0x219c3d881230b86 0x24344ec84371d7a 0x1ab406c80c50ece 0x5ac426868f005a) (w 0x400f823b0f7a 0xb463d8120805b 0x33c000801f02d6 0x7e000801f02d6))))) (q (q (q (q (w 0x302c1b986ef15c9 0x3162ba8ade805b 0x33e159833111fd 0xb02090c4b91249) (w 0x1c43c481238bf6 0x1bcc016416b886e 0x2f3c50f42678522 0x1ab406c416b82d6)) (q (w 0x19743318a49143e 0x81c000816b0cae 0x36600f8cd91292 0x5ae5298e3f18f1) (w 0x29ea06cc00101b2 0x33644a482070246 0x19d452984370cae 0x287c038801f19fa))) (q (q (w 0x3644e987111432 0x7c090899f0002 0x31ac42340d98002 0x332c11041218e4a) (w 0x2b1c3dd86b50dae 0xda43818cfb0e8a 0x110429f83e906c6 0x211c5ec8d0f0e46)) (q (w 0x48425c8cd91706 0x31b437c81ce8247 0x28c09081230d02 0x7c00080d90ece) (w 0x2e8c29f83628147 0x1a3c71e8b690dfa 0x600080a3003e 0x351200fc1b71ca9)))) (q (q (q (w 0x13c437140a3821e 0x48e73d8b8e81b3 0x179c0a541b7876a 0x73e13182668297) (w 0x9a6131843704cd 0x3172142c0f70289 0xc52148c33b04c6 0x74a15cc8590642)) (q (w 0x8cc11342d98366 0x1b3c3714205840a 0x27c0008db0844f 0x289403389aa85f3) (w 0x1c4438688471386 0x26445158a230dee 0x2892033c001013e 0x288c4c8866904d2))) (q (q (w 0x27ca17dc001013e 0x101c206851b0d7e 0x2d2c4b88a67137e 0x20c44178a75150e) (w 0x140c03789ab08f2 0x87c0c388ef16c6 0x270c6ce8b1b156a 0x31ec51282fb086e)) (q (w 0x27c42a78a2f0bae 0x26443348a2b144e 0x283c51182f900ce 0x27c0f5809f0002) (w 0x30c01140678002 0x1bdc2bf85d70ffe 0x2da43948a25145e 0x153c1ef83330cfa)))))) (q (q (q (q (q (w 0xbe451580670d1e 0x404f8a0f1446 0x19e04f800103d6 0x2892061c6f317a1) (w 0x1bdc01142fb98f6 0x8e347833316d2 0x19a18ec66304d1 0x417c8a2b0526)) (q (w 0x141c5144067813e 0x24e43738b2f0cde 0x74030830f0d4e 0x26440338a271d32) (w 0x186000809f07be 0x28a218fc8470e45 0x24e4597878105fa 0x25ec64f8915022a))) (q (q (w 0x270c030833b144a 0x324c18f89ab0c7a 0x288c17c8a2b145e 0x27c4c8806708c2) (w 0x1cfc03340618002 0x404f81eb00c2 0xbe66d88a2a80c3 0x1d1a17ec09f0002)) (q (w 0x2a5403a85010532 0x14740bd81770226 0x10fc3d388730a36 0x2ecc26b8e8503ea) (w 0x8c19d825b07e2 0x175c19980a91356 0x245437b89c3145e 0x1a4c3918a25191e)))) (q (q (q (w 0x153c17e867d1b12 0x19c2308a2713e2 0x1841468001013e 0x1be423f402387be) (w 0x36c45158d6915be 0x27c03380230d16 0x27c0f580610002 0x3bc42e40018002)) (q (w 0x24fc103891a8047 0x19e33b80e680c3 0x1d620f85770a89 0x3792054c2831ca5) (w 0x1f9c1ad40e78aee 0x46608c885481df 0x7ae34c89bf1495 0x33d43ef82f51651))) (q (q (w 0x2c20f5c1eb137e 0x27ac4a489b90282 0x107c24540b192ce 0x5640af42998d16) (w 0x57e2988b6482b3 0xbf626384c30c59 0x2c00784010c59 0x25cc27580110cf6)) (q (w 0xccc71686df1162 0x197c50f431f8d5a 0xf34415432994a6 0x4e46df433d91b2) (w 0x12440248486867f 0xd0e58889248683 0xd56283850b0015 0x30821abc06919a5))))) (q (q (q (q (w 0xcc460f4359879a 0x93c214863286eb 0xe3e0ab8904870b 0xe5e226867f0ca1) (w 0x10240df86f31675 0x3b221d9c2330cd2 0x1d8c52a43b78112 0x25021f1cb7d0773)) (q (w 0x2cc6de88f7043a 0x9bc4478837167e 0x285c32b8a270812 0x1c8c55a8d0b1482) (w 0x1d9c4f18c6d1c8a 0x1c72137c91d0e2e 0x9bc1dc43e79ce2 0xee636388c084df))) (q (q (w 0x9ba0ecc1d902ed 0x272c51a8a5d07c6 0xf8e5b9853684df 0x8cc55c8b4d0fc1) (w 0x1102209c6990cba 0x3afa1cfc3e9073e 0xcfc2a2441984ba 0x68c38e433f8a9a)) (q (w 0x25c28241a38752 0xea60008a20812f 0x1c461a82eb0541 0x10246e242a18466) (w 0x10f627786e285d7 0x1d2c29c86a70f25 0x7f221fcae314ea 0x1c5c4b741fd80d6)))) (q (q (q (w 0xc4404f8a288893 0x11c637b8d1488d7 0x17c223fc0010a09 0x12062af85630b2a) (w 0x12960b2815d07f5 0x12ce0bd801702ed 0xbfc1a78afb07b5 0x30c217fc37d0706)) (q (w 0x190a1edc24f19c6 0xee0bd803b007a 0x14ac1a8815d0201 0x1bf4384855c807b) (w 0xff41ff855c8203 0x133e3b2887c8977 0x13764e2809f1385 0x1102270c18716c5))) (q (q (w 0x46e644f7869e 0x5c451685019636 0x38f44c845139776 0x1184583451d8afe) (w 0x380a289c5130a9e 0x308a2a8c4a70986 0x1a3c5a145838b6a 0x163e00989928b17)) (q (w 0x26a44c2886516a9 0x3ae22cac9ab17ae 0x365a2dac3b30dde 0x1ab433945e18d02) (w 0x22ec68c85628bcf 0x15b4291871702ae 0x17d621a84728bdf 0x43476744d989b2))))))) (q (q (q (q (q (q (w 0x17e628c8536821b 0x28122fdc6610e39 0x45c2da45fd8ec6 0x1fdc56487fa8b6b) (w 0x168418c45ff8676 0xe1a303c6ef0633 0x18be38b816307a6 0xfc2319c0711d25)) (q (w 0x392a320c3eb1656 0x4e42a4466f83fe 0x1a4e08387728ce7 0x2c2471f826913a5) (w 0x208c2a442698e22 0x16b453246999bfa 0x14ca35fc09f0d4b 0x1b0e5718a7515c2))) (q (q (w 0x1b5e4dc84b9145d 0x27ac0368b7f11fd 0x81c3d78db502ea 0x188420381ea8db3) (w 0x35c436c888f0e13 0x15542ab84e30a36 0x282c5438b4b18d2 0x10dc32d860d0c6e)) (q (w 0xf3c1ba44e3947a 0x9cc73482cb1ae2 0xcc434782b304b6 0x27ac02b806d11fe) (w 0x138c3d38db502ea 0x28f42ba8a1f1492 0x21f21bac2070ad6 0xdd64928375163e)))) (q (q (q (w 0x375c05881ff1be1 0x26e41ba894919b2 0x24942ba8a1f086e 0x352a1bac56b147a) (w 0x1b945bf86bd1ae2 0x13e428188ff0d1e 0x2362271ca3d086e 0x15c133825b0d1e)) (q (w 0x28f421b8a490cb6 0xb242ba8a1f0ad6 0x1c2236cc1031a4a 0x15542ab84450a36) (w 0x20bc53a8a871696 0x138c36c84791062 0x282c4f58d250636 0x196c30686371372))) (q (q (w 0x15d450f84371492 0x1116081856b147a 0x1e9c2e78b4b03d5 0x5ec53d84fb09fe) (w 0x10dc32d86370582 0x23fc3478dfe8583 0x96c160805700da 0xdd4222820f04ce)) (q (w 0x292432d89251416 0x287c2b58a3d086e 0xdba133ca2f0aea 0x1f4c05d42c182b2) (w 0x2ee02e806d04d6 0xd5c13580ed1d65 0x1ec441a803f02ea 0x1f040f084e50176))))) (q (q (q (q (w 0x219c43183b505ea 0x2a040668e691a96 0xb044b38d7103fe 0x99c4e987110692) (w 0x282c306865b086e 0x29244dc828d124a 0x15ac51e8575143e 0x81c058403f945e)) (q (w 0x39b2058c20f03fe 0x91411f8e3d007e 0x1b5c4dc822b048e 0x31c4b3403f94c6) (w 0x5d205dc15902ea 0x28f46b88eb10f4e 0x3b600088aa818f 0x31c1e9815993d6))) (q (q (w 0x81c05d838304b6 0x50443e89491126 0x2f941b18b1f0206 0x9a40e789d30692) (w 0x15ac51e8663086e 0x267c2ba8a1f00e2 0x299205dc92502d6 0x114c1dc40c78002)) (q (w 0x99e2fb8d42839f 0xb1416e82e30449 0x9a618e8a1e844b 0x9ae5298e3f19a9) (w 0x298c135831d1595 0x1a045d542c1933e 0xd5e51e801305eb 0x24941ab82c11741)))) (q (q (q (w 0x1b5c01f80bb133e 0xfe5178a631372 0x2ee584831d1c7d 0xb0601a862904ad) (w 0x9844e9863514a5 0x399a1abc99f1636 0x44c3a08a491556 0x1f6c656835d0206)) (q (w 0x200c402833b165a 0x2c6c130835713a6 0x1184492899f0456 0xd5e58d8a6284c3) (w 0x267c50f831d04d5 0x1a6434085e284d7 0x9ac51e85230e42 0x287c1ab89d30176))) (q (q (w 0x298c4cf835304c2 0x98601a87568177 0x9ae10783ab0361 0x27ac135884114c9) (w 0x294c18e80c10c3e 0xb1416e82e31a56 0x14fc2a0825704a2 0xd4c11581030062)) (q (w 0x287c038856b147a 0x9ae4cf89250aea 0xd5e2b581591479 0xb7411285f70dbd) (w 0x5b4529436f85c6 0x17041b78675177a 0x15ac51e85750b76 0xec40d8437585ba)))))) (q (q (q (q (q (w 0xdd44a4810f040e 0x8ac000825314ca 0x1c42b58a3d06a6 0x267c4928575143e) (w 0xec4063437586ae 0x5f43d48b2d06be 0x2494038810f040e 0xeae6f189d2818f)) (q (w 0x11165c087f902f5 0x99c529831d0755 0x31c4a485bb0b82 0x15ac51e822b06ea) (w 0x99e4cf8575143e 0xdd62a586fb18d9 0x10c41dc85110dcd 0x5b453e8a531c7e))) (q (q (w 0x75410e821312ce 0xb0431582dd05c2 0x15ac51e83751cb2 0x24942ba8a1f00e2) (w 0x1a045d3416d933e 0x5b60b684251a52 0x7542a5859b0365 0xb1c004803503a6)) (q (w 0x5b467d825304ae 0xd4c11580c71292 0x28f42ba8a1f133e 0x99c1ab826b0ad6) (w 0xb2004ca630176 0xcec016c263086e 0x2c244e986571556 0x267c7008dc11752)))) (q (q (q (w 0x15e46598a530c2a 0x24a205dc35304ae 0x15e405d8139006a 0x31e2f585288177) (w 0x220b6c3550921 0x298a004ca630176 0x2b0a05dc0090476 0x8ac38f86990206)) (q (w 0x1c444e9833b0df6 0x25243b888fe8367 0x83c103820d13d6 0x1b42228c5884cf) (w 0x29941d88b7f11fe 0x342c50f8a3d0002 0x99e133822b018a 0x342c135c0ed1479))) (q (q (w 0x249413389eb0583 0xb042f489ea84cf 0x692133c2671292 0x696193887d025a) (w 0x56e0ad816110f9 0x2ec004826714c5 0x28f20b0ca2f007e 0x99e5318d0b0002)) (q (w 0x15c036825b019d 0x259c6b88a7d1766 0x287c33e8a53086e 0x6ca067ca3d018a) (w 0x274c06782a7096e 0x342c0628b690e22 0x99c5328bb5124a 0x58405d800914c6))))) (q (q (q (q (w 0xb2a004ca2f007e 0xe0a01fc759069e 0x16e4381836f054a 0x1e1442c87450b7e) (w 0xfa4532844307a2 0x267a05dc3330762 0xca4335861118a6 0x21f2067ca1f0cae)) (q (w 0x19ac067899f0492 0x226c60340cf943e 0x1da45328c650b7e 0x244b4841f0ad2) (w 0x128c0be4161945e 0x32c30d87b10fb2 0x4bc4cf80cf00e2 0x1c6c1158a2f048e))) (q (q (w 0x240b08a1f0206 0x301c1428df28367 0x22c42df85c30dee 0x14fc3b48a65199e) (w 0x2c3453242498a46 0xc412482678ed2 0xa9e342831e8493 0x28bc49281b30491)) (q (w 0x2b320d9c1610012 0x17c438185910e8e 0x68c4f58ab7192e 0x22ec4ba84550092) (w 0x2c120d1c56d0e2e 0xb064e982499d86 0x33c43e89490346 0x4a45218b11026a)))) (q (q (q (w 0x28bc08180310366 0x33e0b080090456 0x68e3b4831f14c9 0x2b3c41a85cd16f5) (w 0x267c04a866b19d6 0x287c47f85030346 0x6340fa821f031e 0x151c2d084030d32)) (q (w 0x15b42a480351486 0x58406780cb0a46 0x68e004871b145e 0x1a6427484f10db9) (w 0x33c2a4862b02c2 0x2b120d9ca2f0a46 0x152431580090ed2 0x1bdc51780cf0a46))) (q (q (w 0x28bc29181b30aba 0xb863b480088367 0x19ec0d984ef0d35 0x18ac1708a650b72) (w 0x148c2a485470d32 0x6ce5178161019e 0xc7e27784f10abd 0x267a186c0710619)) (q (w 0xc9e18783351d5e 0x6cc004853d04cd 0x1ab456641b3945e 0x1740bd42678012) (w 0x1da46678a6486af 0x99c31686ff0012 0x170c56641b38366 0x249410382679292)))))))) (q (q (q (q (q (w 0x18a41e480090346 0xdbe0678a2f0366 0x1f641868685133d 0x221bac657118e) (w 0xeae0d986570e3a 0x2524038810f07cd 0xe4434285c3133e 0xdd432b876914ca)) (q (w 0x58450f822b0756 0xf2400481a3124a 0x33c51781b30c52 0x6cc3368a5306de) (w 0x5860ae8d6e819f 0x3844a48d7312cd 0x127c0fa820703fe 0x127a070c07111fe))) (q (q (w 0x287c0708071041a 0x249410380a281c3 0x170c2a489490ada 0x148c4dc876914ca) (w 0x68e01880351312 0x33940d9c0131249 0x384492436f8a9e 0xb74130856d0ad2)) (q (w 0xc41b782530346 0x262467d8027006a 0x6cc12b40e1933e 0x267c2a780e11486) (w 0x2aa402b818e81c3 0x100c4e98aed14a6 0x15b46728dc9015a 0xd4c0098343124a)))) (q (q (q (w 0x148c2a7822b04ae 0x33c070899f1492 0x63a0d1ca2f0012 0x6ce01880270ada) (w 0x94e018803518ad 0x2524087820707cd 0xf243b48a650b86 0x94c2b48a1f00e2)) (q (w 0xdbc4dc81b3124a 0x267c0d180350062 0x2406780e11312 0x1c41f340e1945e) (w 0x6ce3068db88347 0x2b32129c0350159 0x8d40d942618b72 0x292411582dd94a6))) (q (q (w 0x123c15185f286df 0xdb433f84e909e2 0x98407882bb06de 0x148c129841b0a8e) (w 0x1942129c0350806 0xdcc529825b0cf2 0x1884378860b0c1a 0x231c45f87dd14ea)) (q (w 0x156c2ac89d30e3a 0x21f2130c403094a 0xbcc22b8ded01d6 0xdc42b384b306ae) (w 0x259c2f881ff06e6 0xaee52987131416 0xc9c37086490565 0x10c423b80570cf2))))) (q (q (q (w 0xc9e49280b311fe 0x3a607181e901d1 0x3a415482a30ca1 0xaec1938567066a) (w 0x183447f8a530e26 0x188405986f10c16 0x1ec43ec8a75106e 0x231c45f88c50fba)) (q (w 0xa34291822b0e3a 0x3a649280350806 0x32a0d9c1b314a5 0x8ac0d9827919ee) (w 0x7a62018a490e36 0x159c154c45707ad 0x1c5c0d981e90be2 0x130c13080e913a6))) (w 0x209c25384ab099a 0x15a450f89fb085a 0x148c11582530ada 0x3a601a84031492)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072663),(1,66527433515093),(2,1805979735667294212),(4,90718165991508),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,1026920226614485017),(14,3984960646211910934569),(15,762601591827481013987880181787),(17,886435193500508150699014266918),(22,31435871731112846157037609),(29,886449696773091992841425723399),(30,968374535534575763),(31,9076667379610174193814),(32,1067478469435760787),(37,1135026966690889852),(41,1035941177416278183),(45,12953313433),(48,1035913686403563553),(49,257515709381291294091886362632),(50,12886278184),(51,127007486189744),(57,981897982156111924),(58,8449599694789079015577),(59,7969714099905612619911),(66,1040449725315408017),(75,1116962534630023253),(76,9150485859658302169097),(77,15053002578593220976646),(78,3166850113202627106908418604445470220431294481),(79,16979255381),(80,99517749108905),(81,4464580469338163879961),(84,1040435979809603719),(86,68916741670855888258367620),(88,7859074153010017083417),(89,12101532526851450413073),(90,47522051017481406482645614444041871364),(91,584376917884796161217141293220),(93,334873243660549412075431498449896677482525),(94,1139516820744904863),(95,16980418747),(96,3800421132486674997273),(97,1540287703248609331),(98,136903493492905),(99,9076784491345179041942),(100,1607802660835196936),(101,2031808),(102,4989943235028163120981304092057673),(103,1031442523241824340),(105,106114684526737),(106,1035947774888738918),(107,9335097446924454977681),(108,1062972121566273712),(109,13134568225872583925796),(111,1139531664957104285),(112,968366289935384660),(114,7674633752569565028492),(115,8449568167941815607444),(116,4624921768232042243021281701118073),(118,8456429633),(119,1000348642941646050462498267156),(120,8043748802220925706372),(122,138552693219412),(124,896324638145159302),(128,999917878962077875),(130,1035953269896061033),(132,4685864852973475381279),(134,14647097636781151133702),(138,3726481021160122458137),(140,881506399096678753204311400453),(144,1139547609419391144),(145,4464580474287509905446),(152,8117288054694513614981),(163,1040449724912705683),(164,954862087519248519),(165,4685864846376405737503),(167,76473819396606069923455102),(172,12885934167),(173,968361341193584766),(175,71335183551842962258600072),(176,968374535333118078),(181,16711139430),(182,70125741290952663082532997),(183,7896021713497137275014),(185,105015575683230),(206,16980222149),(207,1135007167897313334),(208,309516445693139239664316129348),(209,36573843294895179055702036),(210,35394204663108424227239104473000345726),(211,761165517469425716),(212,9335083946572275892393),(216,18135842811238431282331656),(219,7047201228890256613414),(220,1139538263033880752),(223,257522057164172478927826354196),(225,255046176679795866753950859272),(228,1873549128207302688),(231,9076843046387612049615),(236,10330604557878645956628),(237,38385424085766964454301704),(239,139104999874717),(242,9335160514364219031750),(245,487322567291501352247799435107966036549698),(246,136903626752065),(248,16980476131),(249,13134550211474074664996),(254,1261030437732687889),(257,31133566376633007601950749),(258,30527775260712291088408584),(273,31133049957880832490659881),(274,127558785278117),(275,8707899145068238733486),(276,869299193499590809),(278,257522661737839316826474324009),(279,125907236135081),(282,1035953267077488745),(285,136903493230745),(286,8449514115399096279176),(289,74357498236005666696650924),(292,4464580470439084851220),(307,995412624093945884),(308,7379265139667557081129),(309,14362329153),(310,10847144907794660253702),(311,7181353014),(322,6641530511650326749316),(327,8523368657784785150088),(328,31133566489232894025179177),(329,1139547610292060360),(330,990910129817329812),(331,8781695141208057897161),(332,69218862422772157221511304),(336,732891939054826197901163962393),(339,76473007672305685198545065),(340,571993285255278366308546150526),(347,12953567377),(348,139102986444983),(350,14905446628855839596585),(351,1139537714687410376),(352,55010773916964935329677332),(353,307041168638452088749129302044),(357,12483674284),(359,810733705034899477),(362,307041168638452088749129244700),(363,37480722203628425615786021),(364,4462669912998029629435390536597644),(365,1044962122311065775),(366,69521646910658869381857316),(367,1139527816666407069),(368,90718166032468),(373,107598382910852910686052425),(375,139103590424753),(376,574473094970082794893887996036),(378,136904567349461),(379,8412399899736201928725),(380,16644735060),(381,136903425572948),(382,1044961022799651021),(383,74355690211860725858812054),(384,139104999547045),(390,732891939128613175295111102489),(392,981902380337037398),(393,14610298719827592028177),(394,106115154444463),(395,1139536613296603300),(396,107603732466633186743132228),(398,463918595274367017),(399,1076479072627450006),(401,110512261349521),(404,1035937873914699881),(405,106115355615377),(407,1139538263033618577),(414,70126220802705890685010056),(415,4706086071084070274140598082797721),(416,8560262142083443753095),(417,671105619348324376),(418,4575283464424686755886),(419,125906363785385),(426,119860794826885),(428,1126006022265561242),(438,1040453574143418569),(446,104465886920854),(450,8707894651364685815941),(455,8523364151435908800665),(457,11363433064927097757716),(458,124826092160020613624643610),(459,74357461319993474833260710),(460,1860038328989499447),(463,1126006022466846874),(468,139102583947348),(473,30528992889953937791459348),(475,7969952817074343690373),(484,990910129817288852),(485,869264000939163672),(493,8560320691626036068485),(496,6235476935654773530689),(497,102770058275970783923052564),(499,4464580457792821952520),(503,129757943029936),(505,262470492295739760873408970758),(507,32039670540121858879045636),(508,129757876101316),(509,108311694327940),(510,109411205955716),(511,116008275722372),(512,124804368744580),(520,16980418653),(521,3948067158065498464297),(523,7261835529744121302002566739337220),(524,2150098843603716459575852614696964),(529,8560320698774204096645),(533,954875284611965060),(534,1026932878649892996),(535,1026937276964839556),(540,4706083592785844875715963922743428),(542,1062963875161890992),(543,1032518465439133596885661024276),(544,12953534641),(545,106115691372716),(548,7969961829224420925593),(556,959372835650085017),(557,963883583378350214),(558,31133566511758590756855849),(559,1035945575865442438),(565,9335034403677772824780),(566,1139547610426286237),(568,1130522268155822230),(575,136347965653079),(576,74356907868126719641895062),(577,12953452607),(585,106115154444460),(586,12953321617),(587,106115154444447),(588,106115154485417),(589,8560194582591139094664),(590,14362288214),(591,544992731664162824),(592,15301640257),(594,968382234062151812),(596,112709740839044),(598,113809252466820),(600,120406322233476),(602,85770363445333),(603,12953452577),(604,136903493329049),(605,74357129233564148096352388),(607,1040440377856041110),(615,657599221734514753),(617,1067447680156934276),(619,1860038328989442086),(620,886464203882927368394676707396),(622,1139528367697477686),(623,1117012568382709880),(624,977381736601362585),(635,106115154469041),(640,1139547607204003864),(642,138555109138552),(649,9187433412439512350793),(654,75263528432347296180109352),(655,1112508417120149657),(656,14757800630218742456338),(664,129757942767783),(666,16711868585),(673,125359158239381),(680,71335183682453949998563502),(687,999917878962077846),(690,7969952822025367494789),(704,981897982156275784),(705,37782141979249549630447636),(707,6494042136800291659911),(709,1121502421430075528),(710,7969961829224622252167),(711,8412679167448890130457),(714,6653194914736109980405179775090713),(724,11275280424),(730,102762421292392473237463065),(731,108202698242201285109817351),(739,15436906723),(744,314468810017930061359093956612),(745,564566552341255224669725327508),(749,1121517267924459668),(750,27918278760),(752,75264081897717705106325636),(754,15089819494548301324294),(755,139103724937380),(756,106114214781085),(759,69521167687169556727668870),(761,1071984270166769830),(762,99135754595081671299113028),(763,1076487319165960318),(764,1531274456545263635),(765,206716307038249),(766,1116972980930379903),(767,93393320049403090404974596),(769,8560262142083443769477),(771,107603732466633186407505988),(775,106115154288793),(777,574473094970082798742581878982),(779,10201079832),(787,1035953272043544681),(791,7932969247040450379935),(793,10330559527381406916633),(794,1396172513025105961),(796,1108012517094449353),(797,106115154305177),(798,16711753911),(799,6161955648646058254356),(800,106115355680928),(802,153934379556881),(803,1121527164670107874),(807,1031423831812808851),(809,13208364209366676987945),(823,1261054628464943129),(825,7969952822025031721093),(829,1031444175731146949),(830,16711999657),(836,76473819464163364680687788),(841,118779396986059571631013892),(846,1116978477548675157),(847,1112516666678870180),(848,131407076188334),(849,7969952822025031950483),(850,138546921578581),(853,1639378441399271468),(861,9298230997419579277484),(863,69275474387029),(865,1032473428561973810413603160100),(866,1648386740299874350),(871,131407076245678),(874,8560329696627408642214),(884,9335169515514481582200),(886,124809201172684),(890,1261030437329993745),(915,136904567349449),(918,1531292598621872148),(919,89767428043307229095829545),(921,995412079304810661),(922,74357498236005667501957255),(927,139103590490305),(934,1932066781808197649),(936,106115624067217),(940,9076667379610442629270),(951,1751936540138848260),(954,1787965337157812228),(956,1035934029382475910),(957,1823994134176776196),(959,2150158270771006118234128973406212),(960,16980336797),(961,126034501659974905484714052),(962,1139541010806137001),(964,3800452665382795665449),(965,3383607),(966,3547445),(968,15435874369),(971,16980345051),(975,3547409),(976,99135754491495030974652441),(977,227056332455986),(981,12148162693),(983,3514649),(984,3547417),(985,16643981377),(986,3416349),(987,2287643992259098345492),(988,1076486768806142126),(989,139104999653550),(990,16711606441),(991,3514655),(992,3547423),(993,9335169504518492586084),(994,626467786025566774630070681732),(996,11363487112520941248532),(1000,3252519),(1002,74357424277872794607698088),(1004,3547433),(1005,3481897),(1006,3547447),(1009,1783483730447679532),(1010,14942340130748496445506),(1012,9335097450772745871529),(1014,100061934182454),(1015,3468379745756368805908),(1017,1396149423549374502),(1018,9150287705672744869909),(1028,11363577185613537116185),(1029,1040435979809554582),(1030,314467903544966805623409025044),(1031,626434233611070915574023757865),(1033,9335083949869669654692),(1034,12101532530150321209352),(1035,311992928795602618697247981598),(1036,609136625549358419929361334407),(1037,86871888756769),(1040,108312969494662),(1042,121510263644316),(1043,1067478469435760772),(1044,702645113209921557),(1046,9076843046387410395302),(1049,3449161),(1050,3481929),(1051,3514697),(1053,1878068121400131634),(1054,8412584547317232926736),(1055,14610298737421724516418),(1057,1026900988382969956),(1059,1139546510713069736),(1060,16980402396),(1061,15301812324),(1063,954843394345042004),(1065,16711868617),(1068,16980345006),(1072,1040435979809603759),(1074,8412526037910505988148),(1076,864771401797632064),(1077,614083549412826601206813065336),(1078,12885925952),(1079,4422080338314117699579800034803847),(1080,1134987379439861884),(1085,3514721),(1086,80273342496894),(1088,963850593599782998),(1089,819735405523927094),(1090,1035908187637710950),(1092,3514711),(1093,3449189),(1094,3481957),(1101,1031442526463713481),(1104,684627416702812184),(1107,106115691282591),(1109,16912465985),(1112,1139531116745236680),(1113,89464348038147043567673352),(1114,569517707998579924663146971289),(1115,12953321631),(1116,1261048029516038151),(1117,999917329071923353),(1121,1040449725718405270),(1124,107598382910851808959569961),(1125,126034354072493372836585513),(1126,1026930674324283433),(1127,126034501659974902867107860),(1128,14362001473),(1129,8449581680390435315848),(1140,42041297754332823351920070234126581768),(1141,1044948926493753519),(1148,14362869846),(1159,548888),(1160,1117012568181407864),(1178,8560329705973257527462),(1185,13422764104),(1189,1121518367436087446),(1194,711649014467035166),(1200,1932095923363119136),(1204,1031445275377049801),(1205,1031441426146336915),(1206,36573843348953219870400537),(1208,13134545706772720951337),(1211,968374537145360519),(1214,1950115267191676969),(1215,10330307299411780313096),(1216,544994935452770340),(1217,7969961822626344386713),(1221,8191322753158112985223),(1222,238048428613682),(1235,1396185707164639263),(1246,1062977070777794597),(1254,1396172513025081351),(1259,968391028141875336),(1266,8523368650087532626056),(1270,574473699433001609407595872390),(1275,1026930674659663941),(1277,1026930674659958889),(1279,107598198429891477224464425),(1280,76170185763930494244798588),(1282,1116972980930379896),(1286,106115154313361),(1292,136905708183753),(1307,421967749342159459622661963987299036446724),(1313,968358042658701438),(1323,36573991008492343938850836),(1325,11437445230550093045801),(1331,12618036868861838114889),(1332,1540287703248683087),(1333,1107989974220185750),(1334,8191327264456335212694),(1336,188022797295701),(1337,1032518465439133596883513319444),(1338,3416421),(1340,3468379737510031597588),(1341,3468379737510031597576),(1342,391851652568784904),(1343,108313439240333),(1345,11363577188362718978073),(1347,3383639),(1349,180875971715142),(1351,74357719596934553157623974),(1352,2547993),(1353,2287643992258695602196),(1355,250085952787434856848778534932),(1358,2810137),(1362,9335115471769868869780),(1363,170428463505461),(1366,11363464594523139842073),(1368,9187528006731908677784),(1369,139104798736604),(1370,12953510048),(1371,7969862721992052097160),(1374,1121515614495211592),(1376,977347095474798616),(1382,16912466041),(1383,999917878961578119),(1384,9076622340864584360083),(1385,1139536614974365892),(1390,136905708200149),(1391,136903694819497),(1392,107598235323379625314820132),(1393,3416405),(1395,1139538264443338948),(1396,8707894651363880632489),(1397,1544786355409256480),(1398,8523368657784919367830),(1399,3449173),(1400,76473708648580486564225144),(1401,8191327264457543041159),(1402,7895918114208603627605),(1403,16711876809),(1404,16577372308),(1406,9335047913926496157736),(1407,7969952819276588228756),(1408,12953395360),(1409,869295343597264920),(1410,1387138925356941332),(1412,136905774579798),(1413,9150274193224595308596),(1414,16980418780),(1415,16980476083),(1417,262470492037476332793191841836),(1418,16711876823),(1419,972887478728573000),(1420,1139529467276009619),(1421,16711876791),(1422,12147990675),(1423,14295670931),(1424,12953567401),(1425,968384434159108228),(1427,9335025395928627650708),(1430,3416373),(1431,16980222109),(1432,139104060350621),(1433,257522056684620191652565516308),(1434,25692699239112873404039188),(1435,977365239832690760),(1436,70126147164368727669645445),(1438,855784546259771542),(1439,3514709),(1440,1134990675222896664),(1441,1044941227764777096),(1442,16980344941),(1443,9150346253019401756792),(1445,3383655),(1447,1139541563179573456),(1451,107598235323386772274618404),(1452,1040457422299799716),(1454,169878707691570),(1455,279253417023799316),(1456,968374537145335958),(1457,12282405012),(1458,905329639316308104),(1459,106114684526745),(1460,16712122537),(1461,7969714102104837128325),(1462,8560320698775009566884),(1463,9076816018191502762162),(1464,1139537714083192999),(1466,136905708200089),(1467,13023869734385554604040),(1468,900803498021822473),(1470,16711868569),(1471,12953313425),(1472,1387141674270367780),(1474,7969961814377993674887),(1475,71637415128336662732808358),(1477,2793801),(1478,1139531116677685405),(1479,1396149973036736550),(1480,9335169515514951745656),(1482,89464348029142593159110694),(1484,2941239),(1485,1531270608053510173),(1486,105563317854232),(1489,139104932921564),(1490,1139540463466348708),(1491,1044961022799618244),(1492,136904768659609),(1493,136904768676053),(1495,14362320982),(1496,74961259836229473207877752),(1499,1572989),(1500,1535745066797269000),(1501,14228103252),(1502,106114684543133),(1503,12544240884268099321929),(1505,12214837302),(1506,4685887373722404831252),(1507,12953444519),(1508,1531274456545517588),(1509,13909259409475521249300),(1510,1139536611954204825),(1511,16711852233),(1512,1540287703248683081),(1514,9076816018191838306482),(1515,8412616116498780954676),(1516,125356876406952),(1517,12282405028),(1518,125906363785389),(1519,1139538264443338916),(1520,2924873),(1521,2924841),(1523,11363577184513824161817),(1524,38386530966984125631946777),(1525,105565196902452),(1527,1481701871268823048),(1529,4685855830930679390233),(1530,11437553313092724973609),(1531,139105000005852),(1532,756683907134595081),(1533,16711753881),(1537,8449599694788474871961),(1539,119860593524862),(1540,1076480171736342663),(1542,9076694401208206639236),(1543,1040437629076996246),(1544,138551351042172),(1545,16913006716),(1546,15975263202941212065817),(1547,262463237855265752723526688774),(1548,3394583760613008416788),(1549,11363649245956488470569),(1550,15385039450176544382996),(1553,3394592769461530599444),(1554,1540300897388240966),(1555,7969961814378463568020),(1558,170427993727014),(1559,2064505),(1560,8560320698775009263749),(1561,1261048030589878297),(1562,89464237222577360865640456),(1563,8449599696438547423365),(1564,9076843046387410083975),(1566,89464237222577360865640473),(1568,423388948346871828),(1570,972865490711134341),(1571,136904768561305),(1574,136904768675993),(1575,9335083944373252595860),(1576,995412079304810628),(1578,2576138397908276708165766120661030),(1579,972895731307806868),(1583,11363649242107862032389),(1584,130857454641328),(1585,1337586683192967176),(1586,1139531116745236676),(1587,12618144960200697258015),(1588,15237506058024617959494),(1590,16712122597),(1592,1544752266052009992),(1597,2040039),(1598,1044961021591658672),(1599,963857191877664901),(1600,972895730301067411),(1602,9150553435095270719608),(1603,7969952822021810364549),(1605,12148162581),(1606,12953428128),(1608,1121531562515169449),(1612,9150409318807683252344),(1613,267426484283635815526437519368),(1614,1044961022799421613),(1615,16711999704),(1617,3800443658184346378260),(1618,15053020596840490975298),(1619,93997782959210404992327709),(1621,102762421355449467036540948),(1622,3481959),(1623,7969898751339095335045),(1624,16644022392),(1626,228702579777586),(1628,139102986346644),(1630,12544925480339727073348),(1631,31433842382078812268691464),(1632,1040435979809628310),(1634,74356907723996135383269511),(1635,102762421323924269040902169),(1636,16980345005),(1638,1035937873579024425),(1639,16980590821),(1640,2213857015963857395732),(1643,139104060088484),(1644,139102516584605),(1645,1139516820744831124),(1646,7969952822025031950489),(1647,544992183452082217),(1648,12101951378660031799304),(1650,968391031027835033),(1651,1062963874087960751),(1652,1035937876733272169),(1654,7785431306752970793092),(1655,1031423832416747653),(1657,311992928795602618697113722910),(1660,9298185943824139460677),(1662,16712007863),(1663,99517748977817),(1664,46733807820825),(1665,27808430103891370167140360),(1666,382843353668198408),(1667,881516073344047783783642603588),(1668,126037194884609667079249988),(1669,16711868629),(1670,2150190453584585897409895756611588),(1671,1139536064815734952),(1672,70126147164364328548991125),(1673,9187509989583680348329),(1675,163281168121894),(1677,4990042280206309504225034221305990),(1680,423386199433322525),(1682,99517480640660),(1684,1022438075987951764),(1686,9076770979996407218326),(1687,968380035039142047),(1688,869295345208909977),(1690,129754184147025),(1692,869299739899117598),(1694,27808430076882417256439828),(1696,238046415101972),(1698,544992731664162836),(1700,28413151322181453278871577),(1701,33249297426094277889024070),(1702,108202698242201285109932073),(1703,139104932896988),(1704,1062977069167222960),(1706,9150589481488032718968),(1707,671102871911268377),(1708,13422796872),(1709,32038895664264827462058000),(1711,99440826853087825235714116),(1713,100063947268150),(1718,2576128490155799620174094440783916),(1720,14362591327),(1725,16913465464),(1726,12544240884268099248148),(1728,257506036793989633953746812936),(1729,7969961827575153287318),(1730,16912449657),(1731,9150553421901131186296),(1732,136902687924377),(1733,1387141674270367764),(1734,11363937490076401287193),(1735,2213848007115335213076),(1736,990910679573217413),(1740,977398225181523992),(1741,122609372602526),(1743,108314043252870),(1746,9076798001594171465878),(1747,16913006713),(1748,1261037034869596185),(1750,11437229051170506792998),(1752,14228070484),(1757,32519615815150316170870776291770212797987491790892),(1758,1531270607113789465),(1759,70126147096801536703266948),(1760,136903493345433),(1764,117110270763161),(1766,1121515609998917656),(1767,8117540287063193264261),(1770,125906229469332),(1771,2064449),(1773,8523368657784919343254),(1774,1004424227167240348),(1775,106114214764697),(1776,7933005268139210096788),(1777,16711983287),(1778,8449581680390569533588),(1779,9150292209824074612856),(1781,9187523501482879549592),(1783,122610379243678),(1785,9076770979996205965462),(1786,8412679160296561352741),(1787,609133904986603922695329661078),(1788,74356981659611562715103382),(1789,136904767938662),(1795,9076798002144061571207),(1796,8191327264457945718919),(1797,16712007895),(1798,1121518367436087431),(1799,136904768684247),(1800,28412044404934395033804826),(1801,9076770979996205637767),(1802,7932955736241568268438),(1804,1139541011276013700),(1806,1071984268623028369),(1807,1139528917520589001),(1809,1139528917520195737),(1810,8560262141533687939208),(1811,16980345043),(1813,1130525566757953671),(1814,1062977069368484009),(1815,136905708314840),(1817,206716307021865),(1818,990910679572709523),(1819,13208620915095327490118),(1821,8781695141207319584934),(1822,16711876777),(1823,136905774579814),(1824,1130524467044843668),(1825,262470492037476332790507159556),(1826,16712122569),(1828,869299193499590801),(1829,1261054628464951321),(1830,999917878961954963),(1831,10201571352),(1832,1139540462325563548),(1833,1040435979809603750),(1834,11363649242107862130708),(1835,11363649243207575085076),(1838,1261037034802487321),(1841,1044931881915957381),(1842,139104060407987),(1844,3800484194429417627686),(1845,954848886466486293),(1849,869295345141883030),(1852,65289927183388373549236359),(1855,16980566245),(1858,3468379744108645072934),(1859,12101532526851450544145),(1860,9335097462319832539309),(1863,3874197756957509645713084594307080),(1864,89464348029142593159110664),(1866,139104127238318),(1868,38387195256937462955900969),(1869,954875284611965077),(1874,13134550210374361653293),(1875,2150190453584401461496005454520324),(1877,968378385771577497),(1878,16577372324),(1882,7969952812676565639318),(1883,11363649245956354228265),(1884,12544240880419607224340),(1891,13208337187768711503919),(1894,9076798001593164652694),(1896,74357498236005666696560806),(1898,16980582629),(1901,702630816807034901),(1903,139102986444960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755963 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38b20d9c2dd1491 0x230c21684c30cf2 0x209c06584030366 0x1c6c11581b31186) (w 0x33c07080350806 0x6fa0f4ca2f0012 0x9b432c82538c1a 0x1f8c3c587d106e6)) (q (w 0xef41e187f7059a 0x2d7c582833b04b2 0x3a2130c22b06a6 0x1b54247426d9aae) (w 0x195c4fd82350566 0x5044a481f704da 0x13c02282611372 0x259c43e803700a2))) (q (q (w 0x56c07b89d3124a 0x15040f484a51486 0x100c01a80e90206 0x29240048a2f14ba) (w 0x3a6070828d019e 0xe5c2c880f71a51 0x1141518c0710fa 0x1234283850b004e)) (q (w 0x230c226836d090e 0x27ec11a85690e26 0x35141a1415b8cae 0x58405d41e98206) (w 0xd7c58289d30e2e 0x8ac58081f503d2 0x231c3c680310206 0x384074815b0e3a)))) (q (q (q (w 0x32c5178009019e 0x15242a285c31292 0x148c38d82e114ca 0x2ee517800901d2) (w 0x301a0f4c2a9097d 0x16ec32a82cb0d9a 0x1c1c1a783c90b82 0x110c72e8e531292)) (q (w 0xc412089671372 0x15640b08163048a 0x9e438b856d124a 0x303c12081e884c3) (w 0x99c1e441e984c2 0x26e41ae8103021e 0x231c3c683390692 0x169435542618e3a))) (q (q (w 0x20fc45285cd0c12 0x10d43bd87750ace 0x190c075843108c6 0x1d6412d887d059a) (w 0xec130838312ee 0x1ec42918a0b14ba 0x21ec45e8b4b118e 0x183438b871d118a)) (q (w 0xee20684071302 0x23fc4b381a504b1 0x8340ff894906a6 0xec0fa82070162) (w 0xee0ad8a490456 0x110c1a78b3d0595 0x1c5c01d82410eb2 0xdfc2338e368077))))) (q (q (q (q (w 0x110c0ff8261093e 0x5840b1824112ce 0x294c0d9860d0076 0x15b4492822b03d2) (w 0x231c3d88569143e 0x292438e88bd1696 0x1c6c065871702b6 0x33c07080e90176)) (q (w 0x2a9a01dca2f0012 0x7d405883ed076a 0x2c7c437887c8163 0x14244dc823f048a) (w 0x16fc4a48c07021e 0x23fc2a585c30b72 0x5dc02b806d0206 0x1ec43ee80b1093e))) (q (q (w 0x299438e88c70666 0xec4e987690196 0x15b42b48925143e 0x56c291871b0176) (w 0x2406780e101d2 0x4566403b945e 0x26004803b147a 0x110201dc5270d45)) (q (w 0x329c1b940b197b2 0x94a05dc33b04c6 0x108433940cf8466 0x3a62dd854681c3) (w 0x3542075c73f0525 0x12bc2e5415b8d6e 0x111c0054161894e 0xc2c06840f181e2)))) (q (q (q (w 0x69600089b681a3 0x1c468241b3935a 0x1ce2de807283d3 0x6ce4d488530365) (w 0x26b20dcc50d0371 0x2ee2129c1a50a6a 0x6cc129898500e2 0x36f41498bd684c3)) (q (w 0x6cc23089b704c2 0x5c4167852f040e 0x1c0a24261925a 0x98456e89aa84cf) (w 0x9860d289ad0e1e 0x1c3c1308b751211 0xa7a130c1a5135a 0xc3c12d861d17c6))) (q (q (w 0x1b942f986a70c16 0x9b633a86dd0c8e 0x1b2442c85c500e5 0x13e42ca40738d8e) (w 0x1e0c218883104da 0x212435385a11936 0x2f5c323860b03e2 0x1cc4d589af10ca)) (q (w 0x118423686750526 0x2df4484807104c2 0x6cc0d289ad136e 0x2cc2039c253130a) (w 0x1514136cd91104e 0xa7e2b585230b86 0x2cc2075c0eb136d 0x170c2a28bab0c4a)))))) (q (q (q (q (q (w 0x26dc075856b0a46 0x2fac13081a5135a 0x87424a40eb9372 0x2ef42ef894e8547) (w 0x1ce42d084410c12 0xbac35387450e96 0x20c441a8a7510f2 0x239410685031d0e)) (q (w 0x9844dc89a30546 0x261403989b10cc6 0x15cc48489b704a6 0x26ac0d9846117ae) (w 0x26bc0d289ad0ad6 0x1c944dc876701d6 0x1ce0d289ad0e1e 0x962075c70f1c5d))) (q (q (w 0x10ec23b41a5864a 0x1b7419086ce8367 0x9862eb8c4084a7 0x2b7a154c4f707d1) (w 0x1d7c03942bb8ade 0x1b9a166c9b9136a 0x84c45b425384a6 0xb862858c7c85bb)) (q (w 0x3ec2b085970e15 0x1c4c0e740fb81ee 0x19ec35783f8839f 0x58c38b85668617) (w 0x34627a80d082c7 0x1c4c291856d0ab9 0x15ac291855c864b 0x208424643278e1e)))) (q (q (q (w 0x2260448cec86af 0x38721afc4a71b35 0x39221b7c50f0d22 0x19b40e74375866e) (w 0xacc0d282b0839f 0xac622b8dda834b 0x1c5c1a8815d0705 0x20422582988723)) (q (w 0xe5e09c8c868533 0xff2166c71b0599 0xc9c706894b01ee 0xb343b189b4864f) (w 0x99e0068266859b 0x3e62a280f90b3d 0x15ac6c883270bb5 0x36642a343278a46))) (q (q (w 0x108425288c28757 0xf5e08986928773 0x15c40a3844d06ad 0x101e0a88ab686af) (w 0x111648b810f1275 0x1cd20f5c63703d5 0x3272228c71508a2 0x2dba233c6710c22)) (q (w 0xb6c02582cb0a5a 0xd2435787150c72 0x1844228842310e2 0x2d8a025c4670ce2) (w 0x3dc660446781fa 0x119c385839b16c6 0x3de1a486110e2a 0x184413f8c9d0595))))) (q (q (q (q (w 0xd24568446781ee 0xd9a236c71508ce 0x11b476884958496 0x184438a80f708ce) (w 0x344467740f78692 0x18b2233c24f0846 0x1ab4344874718a2 0x1844744871508a2)) (q (w 0x1ab41fd862c88db 0xd24308846708da 0x11441fd446d81ee 0x125431880331a22) (w 0x3dc1a486110496 0x1c5414188188067 0x2812228c3490c22 0x21c467e84958eba))) (q (q (w 0x3dc228887d093f 0xd24308846708da 0x19ec5d3800e88a3 0xe1c1cd870b0a4a) (w 0xd24324845b00a2 0x184416d8c9d0596 0x146363871508a2 0x93c004849510e1)) (q (w 0x30c41fd43878506 0x33f41c3439b8c62 0xa0c1cd852f0d5a 0x184407b80510ca2) (w 0x2084316871508a2 0x14432882830736 0x1c5422880f70c22 0xff4127839a80a3)))) (q (q (q (w 0x1844326864b0506 0xa0e38a845101ee 0x18b4356875f0095 0x14420f8b590012) (w 0x1844228852f0506 0x192c24f85f68097 0xff425484b10d12 0x3dc1cd824f0496)) (q (w 0xd2402585230e16 0x1cd2028c7150c22 0x2a141c71508ae 0xe1e1fd84270d8e) (w 0x12a42fb86ad093d 0xe1c318862d049e 0x9fc01982cb17aa 0xd2438a86510c96))) (q (q (w 0x12c141805101ee 0x2f54121427f8c22 0x93c31884270016 0xd2438a803307fa) (w 0x1844141805101ee 0x19b4025827f08a6 0x12e5ee84428067 0x14648a809f122d)) (q (w 0x3de4c8809f1325 0x18b2121c24b1025 0x27c51c427f8cf6 0x16ec13342839456) (w 0xe1e29285490a8a 0xe6e09481390959 0x27921dbc577076d 0x25fa213c3fd07f6))))))) (q (q (q (q (q (q (w 0x1ccc2f34451821e 0x3b222bc6ad07f2 0x864098445b8ece 0x8660a183da8263) (w 0x39e2170c68305c1 0xcec20b415382a6 0x105e37b868887b7 0x15420a7c6ff029d)) (q (w 0x198c18644678996 0x11b620486c2861b 0xb2067c65d019d 0x4442c1402d8cc6) (w 0x2760fc809c892b 0x7e64af865912b9 0x127e4918117136d 0x6ae39d81ab06b1))) (q (q (w 0x8d20fec1fd1249 0x197c2c044a38eba 0x1d744fd40d581aa 0xffc2248882894b) (w 0x36b414d444987fa 0x12ae1d88aac8537 0xe2e1c6838b06e1 0x2e921c6c13706d1)) (q (w 0x5c0df44b38d5a 0x2e0414e85ff0036 0x183419d82630e5e 0x4b471a40178466) (w 0x12fe0008a328037 0x6a42df85b901a9 0x1ab471686df09d6 0x33a419986270cae)))) (q (q (q (w 0x6a63348e9081ab 0x2cb472a811307b5 0x201465687db1006 0x2942271c373099b) (w 0x2a7431944e598f6 0x305227ac51517a2 0x16d41d9885b0de2 0x2cd227bc1170466)) (q (w 0x83447e451b9666 0x14b62eb8a648a53 0x14d6532876314c1 0x191429ecb7f11f9) (w 0x17fa2a0c7a712ca 0x31ec29a4415882a 0x15044f4455194a2 0x175c3b3810909ae))) (q (q (w 0x2674131851514ca 0x1e2450e41098aa2 0x248c5fd8551133a 0x42629685350212) (w 0x251c2d7845d09c9 0x26745fd860f143a 0x27443888c6d148e 0x11764f485350212)) (q (w 0x11743928ab119f9 0x2744388852f0a9e 0x4266eb85350212 0x42222ec1170fdd) (w 0x27a226bc5350f7a 0x11a430444e59602 0x2b8c5438875184a 0x3092234c5d710a2))))) (q (q (q (q (w 0x14cc232846f15d6 0x11962eb851508d2 0x2994084876709c9 0x86c690894688d3) (w 0x248c52c83e113d2 0x29942eb84690212 0x251c10d8c1087c3 0x362450e84650b5e)) (q (w 0x14d42348a6507c2 0x14d21f0c9230212 0x2592232c1090d1e 0x7ec10489e90a7a) (w 0x27a2104c3e10416 0x4244918dd71bbe 0x23f2104c209128e 0x3a14106825b0646))) (q (q (w 0x274419d852d0fde 0x1194394857f09ae 0x153c1048171022e 0x42429a85150a5e) (w 0x100c283848a8413 0xc1429c86cf0d42 0x15c5b2823d0d76 0x12dc645833302ea)) (q (w 0x219c42f87b115c6 0x153c0b8857f14e2 0x29942eb85150a5e 0x195c394870d0666) (w 0x2da437e80a1034e 0x14d410480730212 0x344c32d8a468143 0x2844918c47143a)))) (q (q (q (w 0x14bc5b4870d14a2 0x69c32b853500e6 0x1ce60981090412 0x2865c08c171609) (w 0x14d2084c3550911 0x49c60642098972 0x72209bc349026e 0x14641f9420b88da)) (q (w 0xc1629d85370a2e 0x2982191c34916c1 0x1cc51d8d8516fa 0xfc2104c209145a) (w 0x4c4d643e18882 0x26a1f9c61509ee 0x9e419e409b8bca 0x11962198814867b))) (q (q (w 0x1c146df802716d9 0xb3616689b888d3 0x11ea172c2e509a5 0xbbc058446f80d2) (w 0x2c3468740b18666 0x8ac2368874896f 0x198c1b48a310c12 0x61c6e682930a06)) (q (w 0x48425c8a111466 0x1d8c51c8bfb18f6 0x5c44c984b70b42 0x8546b88a3d03ea) (w 0x2c41f8821f11e2 0x2da428f8e3c8973 0x134c3b18a3889a7 0x2c41f88a3d0972)))))) (q (q (q (q (q (w 0x1f743ec829a8973 0x4746c5425d84ba 0x245c66780128537 0x39040ef44d38972) (w 0xfce1f98a2089af 0x139600087691459 0x68a28fc12f1401 0x14fc76f452d840e)) (q (w 0x16bc516453399b6 0x14e63af8a488a6b 0xac229ec0011421 0x2fec50f42b182aa) (w 0x27c039875f0a83 0x154638d8b37157a 0x1ca270c4e11569 0x2c6a2aac09f0ebe))) (q (q (w 0x329c49b45578aa2 0xfc41da821b171e 0x98c74c830f07d2 0x1d7c50e4559931e) (w 0xb342c1c1210ab7 0x1a3c64f8a150ab2 0x150439486811426 0x2fec2a885571382)) (q (w 0x31b4009898e8a83 0x15fc2a7870f16d2 0x14cc2ad45519226 0x160a299ca1f0aa2) (w 0x287c29987290d1e 0x28ec0398a2c8a67 0xfc22acc75f0aaf 0x322c62045838162)))) (q (q (q (w 0x28bc35f89670bb2 0xfac4538559147a 0x160c39186fd191a 0x2bdc2b785750d1a) (w 0x14ce2a082cd0a66 0xcec72a8415019d 0x1ae0358d5a882b 0x271451e820d17d1)) (q (w 0x1656478895b1442 0x25444e181ff08b9 0x23bc322899088bb 0x1e9c403888914e2) (w 0x35c422e8399154e 0xed41e683cf0b2a 0xfc4220833707d6 0x2bdc2b78bcf1602))) (q (q (w 0x1e8c0ec8cf28733 0xebc13083730aa6 0x16b419d8d8b154e 0x1e343d887dd0a2a) (w 0x1cb44288a8710b6 0x98c27141d9822e 0x1d7c000855684c3 0x1d7c52843cf9442)) (q (w 0x2fd43f9806a88bb 0x5c14e869705a6 0x7474c872f099a 0x98c19d82330cba) (w 0xcec2668a5a80d7 0xe661cc853285a7 0x2eac14944cd9ab2 0x5da271c0011422))))) (q (q (q (q (w 0x16045c68937040e 0x255c47681b9010a 0x1e2c3d789a70dea 0x395450a87f70ffa) (w 0x45c2718a1300d6 0xcec1ef8bab141e 0x4508898f143e 0x27042668a1d1602)) (q (w 0x154e1cc8533156a 0x1a0450a806b1425 0x1d343fe45958cea 0xcdc08b8e5511da) (w 0x138c2a98a0f1426 0x450885951756 0x287450f8b01131e 0x2ad44e0833b099a))) (q (q (w 0xe6629983df0732 0x155a266c595143d 0x14ce2b780511c9e 0x244c38d8ac115ed) (w 0x14cc57b89128aa7 0x14ce48985530a5e 0xa2a1ccc5410732 0xfa4023828b8606)) (q (w 0xd74115858b055a 0x1ef433e89c10676 0x154e087868f0666 0x154c3fe87af1b51) (w 0x77c2bf455383ea 0x1ca439186f70e1e 0x16546ac8a1c8b2b 0x154e2a989370d1e)))) (q (q (q (w 0x392c3d48c1d1425 0x2eac50784e3022e 0x4508833b131e 0x263c0fa83df099a) (w 0x28742a083990aa6 0x1bcc60c44cd9ab2 0x2cb45398e550b42 0x138e08b8e4b0f52)) (q (w 0x283a29ecd0b0a79 0x284c32b853d09c6 0x27043888de30e46 0x263c6ac8a1d099a) (w 0xe640fa85410aa6 0x105463d8a32899b 0x27c26e80f71462 0x18f4429852f022e))) (q (q (w 0x10545e783a8882b 0x39fc72243a990a6 0x16b461143a98752 0x138e0fa8415822e) (w 0xe6427183cf145d 0x13341d48557175e 0x13345e784cd10a6 0x1b9c3dc86de8753)) (q (w 0x20412c858a879f 0x2e1c35a8779000e 0x19f4199868d06a6 0x12140af44e38f7a) (w 0x57e19986e7079e 0x19f40af86ad09c5 0x314346875f0aae 0x13341d48adf0576)))))))) (q (q (q (q (q (q (q (w 0x2c2404f8a2e890b 0x105451744e396d2 0x3142718557147a 0x13341d484850576) (w 0x1504299839903ea 0x153c5e785588577 0x105624a89488753 0x10541098af506c5)) (q (w 0x155c1d48a2f0b5a 0x2f3c2a781f50a66 0x434687230dfa 0x42ad43a9859a) (w 0xe6415d83a9143e 0x342c2a843a98a82 0x105638d8a11162e 0x1bdc51e84d30ab1))) (q (q (w 0x2f42ac44858e46 0x12bc18486ce892b 0x72c11085c906de 0x2e8c3598b2106c6) (w 0x57c24a875f0aae 0x28f437e84851326 0x214c5e78af70e46 0x31ec1d484150d1a)) (q (w 0xe642a082bb059a 0x98619d826082bf 0xdc41c582f305a9 0x112c24342bb86e6) (w 0x49c0a68de085ab 0xdbe048823c85e7 0x233a154c2a90fa9 0xcb40ad438b821e)))) (q (q (q (w 0x110435b82268733 0x129c1e6844307a2 0x1b8c3578694844f 0x126425b43a98dca) (w 0x152c02082d8882b 0x74c380859d073a 0x74e10489228083 0xb662d685b31271)) (q (w 0x142c0ad8677044d 0x1ec25686ce82b7 0x1b8c19784890cee 0x14fc1108c0d0a1e) (w 0x56c7288dc9163e 0x150c42382550d6a 0xfa418a84970396 0x2c420a87ab0e7e))) (q (q (w 0x12645ed8b630b06 0x250c1668349185e 0x15a463f838280f7 0x1c2a482890aee) (w 0x89e12b8031006a 0x8842a481830705 0x1084053802b0512 0xe4424e402b800e)) (q (w 0x12720c1c289095a 0x369424e425582ca 0x1b3c278818304aa 0xac057850f0dc6) (w 0xf4c33b822705ce 0x1104221815b07a2 0x1c0c38086f7079a 0xc4445d82208057))))) (q (q (q (q (w 0x1b9c283850f0be2 0x1cfc1e98ab50056 0x1cdc1e6844102b6 0x1d2c2e180010e8a) (w 0x23fa015c4430d6a 0x1d8c69c899f03fa 0x195c38e88c70f62 0xb9c12b83550dce)) (q (w 0x2ad45b380d3039a 0x1d1439b802b1ca2 0x11040ad873f06d6 0x110c35a874b079a) (w 0x2be000849c8057 0x250c03d83530055 0x11f40f889348057 0x1fa41e7833d04f2))) (q (q (w 0x110435a802b0d22 0xf441e689430886 0x2c8438b82a88057 0x2ba03dc0af0056) (w 0xfa4196880b02ae 0x2124369864a82b7 0x5a40e3844d0e96 0x3fc05481e30442)) (q (w 0x1104405834f06b2 0x2ad41f48337065a 0x2a60ad87150cee 0x105c1cc8763029d) (w 0xac03d86770152 0x1d8c492402b9286 0x2a65c5853a80f7 0x27a207fc3a11505)))) (q (q (q (w 0x144c507415b8ebe 0x1ea42d0843e82d3 0x27620c1c17d1a06 0x78e4ef89db09ee) (w 0x176a0f8c3d110c1 0x13dc49e41fd8b86 0x13dc5234227926e 0x4e00982cc84ab)) (q (w 0x95e1d986ef0a35 0x2432113c2271201 0x5a451041e383c6 0x287c27b892482d3) (w 0x11840af8bb68623 0x19a41198256865f 0x1dac0ec42578812 0x1ca0ecc09f00e6))) (q (q (w 0x57a19ec09f0e5a 0x4bc1b3434f88c2 0x8cc0df412f869a 0x15ac2a241bf8676) (w 0x302424743558a46 0x36ea1acc48d0be6 0x11b441843679d4a 0x5446c143999d0e)) (q (w 0xece68382cc873b 0xb32074c52501d1 0x16e43a4436386c6 0x10244c844158e6e) (w 0x15bc0284417931e 0x2c1ff443f8af6 0x11402783588897 0xd661f98a30809f)))))) (q (q (q (q (q (w 0x17542198a8b08c9 0x10ce007844a87e7 0x112e2ab856f1439 0x112e22585751439) (w 0x5e2232c76713b9 0x30d2242c8070f5e 0x1226038833b1a2e 0x123e4d38a910c65)) (q (w 0x5da24ac15f13b1 0x3e42a3449983ea 0x2fe207cc7370b72 0xb744958d0516fe) (w 0x2fbc05944af82be 0x2ad410e88e317f2 0x7fc4c38d011256 0x267c257894d17e6))) (q (q (w 0x57c63d89970cb6 0x335c16644af822e 0x2d5c353822b095e 0x331c42b888d05d6) (w 0x11844c884170b5e 0x31ec4cb865b0c1a 0x264a266c90702be 0x134e4ce80011a16)) (q (w 0x343c05985a11abd 0x12bc15182cd11c6 0x2df448384cd1256 0x134c4c880f7082e) (w 0x31ec4cb86150cb6 0x3de4ce815f08c2 0x1b7c2758afd0525 0x353c35682ef0dce)))) (q (q (q (w 0x267407b89950d02 0x267c3af815f08c2 0x105e3d582cc81ef 0x38ea257c4470739) (w 0x32ac5f344cd8cee 0x231c3c686f10dde 0x134e08b88bf15c6 0xcfe2bb841f067d)) (q (w 0xe520a0c1410599 0x19ec1fc41998332 0x3dc03243958d5a 0xb32032c5a91336) (w 0xd3416640f78266 0xd360aa88c28267 0xb3211fc23f0599 0xd8416644e399fe))) (q (q (w 0xd961b282cc86c3 0xb32289ca6b0599 0xda4166413b8276 0x5161a9814486d3) (w 0xb3209ec13d0599 0x49c166412b8256 0x50e0a182cc824f 0xb32122c2450599)) (q (w 0xd2c16643498692 0x91e12382cc8697 0xb32125c24b0599 0xd4c128424f849e) (w 0x9661a9825884a3 0xb32299cb630599 0x3374166453d97b6 0x154667282cc8a97))))) (q (q (q (q (w 0xb322a9ccbd0599 0x336c16645599932 0x15ee68482cc8ab7 0xb320b7c16f0599) (w 0x34bc166458b963e 0x15962b282cc8b2b 0xb322cdc8470599 0x3754166459d9806)) (q (w 0x16966cf82cc8b3f 0xb322d4c3531b7d 0x2be416645b38c9e 0x116622c82cc8b6b) (w 0x5222e2ccd90599 0x3ab4166414986a6 0x8f611e82cc8b93 0xb32167c353059d))) (q (q (w 0xd1c16645d5963a 0x178e65c82cc868f 0x1f122f9cbcd0599 0x2f6416645ff86a6) (w 0x108e21182cc8c17 0xb3205ec0bd0599 0x2dc16641218242 0xe161c282cc816f)) (q (w 0xb3210cc2190599 0xd4c2f046119a4a 0xa161a982848bc3 0xb3201dc03b0599) (w 0x12c16640338066 0x127e1a9849e8097 0xe1a0d2c3530349 0xd4c133438786a6)))) (q (q (q (w 0x90e12182cc84cf 0xb32191c3230599 0xd4c23442098412 0xe361c682cc88d3) (w 0xb3209bc1370599 0x160c16641d383a6 0x12e625c82cc8b07 0xb32097c12f0599)) (q (w 0x2c4166451f8a3e 0x12de25b82cc8163 0xb32179c2f30599 0x1384166436f86de) (w 0xb362c782cc89c3 0x28e219fc353067d 0xbec5154353893a 0x25e04b8a6285f7))) (q (q (w 0x1b4228458f9472 0xdce24283728c37 0x39fc242c75f1475 0xa346fa8c6d147a) (w 0x188676a8a308c3f 0xcec0af8d170619 0x187c63d8a3304c6 0x186c5bf88f08c3f)) (q (w 0x189650887fd0f5e 0x398c1128ccf04b1 0x120c5c74627855a 0x23c430d87a70f16) (w 0x189c12d83f1042e 0x31ec31284ab1476 0x1a3c19986f70676 0x24ec508861f1326))))))) (q (q (q (q (q (q (w 0xf1c0fb8a92842f 0x24ec222821712b6 0xfc20fbcb0902e2 0x77c24242178932) (w 0x1ebc10b81171442 0xccc4ad89a7100e 0x187c0fb899305ba 0x2c2437b815f08c2)) (q (w 0x6be2c981ae83ef 0x85e2c884c51221 0x12a2242cdcf1761 0x2224ccdcf025a) (w 0x3a6c1b244ab8eba 0x1cfc25984c90e06 0x1ca2c9cb0d199e 0x1bf41b24073813e))) (q (q (w 0x189e3b480728c4b 0x189c314c47f14c5 0x1c5c64687588c57 0x18c60ab8a0506a2) (w 0x8bc1fc81871169 0x6bc2018a45007a 0x332435a853b1afa 0x1824530887515c6)) (q (w 0x140c08e875f0b5e 0x87c10d88fb128a 0x298c2ef863103ea 0x14ac1a88759058e) (w 0x55c0eb8717140a 0xf041d18198835f 0x2e43ba80dd0626 0x1bcc37585190816)))) (q (q (q (w 0x2b8c5cd853b060a 0x21fc43a88730f3e 0x47428185df0c12 0x298c05cc06f0b5e) (w 0x7d401b8a031336 0x86c4a2821f11f6 0xb8c3a28a6081bb 0xbfc53182ab0ebe)) (q (w 0x9dc5a38703007e 0x1c5c06e89771ce6 0x2ad4006815703ae 0x1ae45d240dd835e) (w 0x35f42018a45049a 0x298443a8ae30a76 0x7d42ef875f0c12 0x251453185af023a))) (q (q (w 0x87c47d85030436 0x182421d8b768333 0x1bc53185df0172 0x293c739899b0cc6) (w 0x16bc0cc8c0f007e 0x86c47d89450a06 0x37455a81f5043e 0x2e638b8a0302ae)) (q (w 0x3765968ae307c5 0x18ac4e780b91471 0x1a0c31640b994aa 0x62a0ccc41d0d5e) (w 0x62e03f857102aa 0x152401882e304a1 0x1be437d869f0c5a 0x1a0c0b640318e42))))) (q (q (q (q (w 0x6be312872482db 0x28e45b487671611 0x119c21741d793ba 0xb1e44681f2845f) (w 0x16bc49d821b1dbd 0x2da451c42ff8b42 0xf0658081d68627 0xbfc115865b0415)) (q (w 0x37340c482b51462 0xccc34782930a06 0x36240af8e3d0476 0x23c46b8875f1476) (w 0xf040fa821f042a 0x5c40eb83131612 0x75e51c8c7b1466 0x12e452d8ca70c41))) (q (q (w 0x75c4c98c7b1466 0x86c49d820b9472 0x87c232423b88ca 0xf1c11d42ff91e2) (w 0x20dc74382fe8477 0x102429989ff111e 0x2cdc0c386571462 0x2c6c3918c6d1b9a)) (q (w 0x264c63d8a3302e2 0x8ec4e2871103ae 0x8ee51d8a3d1472 0x8ea17fc4e11635) (w 0x85447c423b975e 0x35f211dc23b12b6 0xd2c320431395c6 0x27141da820a8783)))) (q (q (q (w 0x1d7c51d8ab507d6 0x23444ee823b147a 0x138c1a583e08417 0x1bc74783ea87c3) (w 0x198c187833711e2 0x27141f08b6704c6 0x31ec519815f0c1e 0x277411d81d71326)) (q (w 0x82c49d8a3911a2 0xaa20ebc49d00df 0x187c1a9420b9642 0xb3211dc9c51326) (w 0xb3611d835318da 0x234a073c13501cd 0xc3e4b580890aee 0x10ca19fc683067d))) (q (q (w 0xc3c1f0c4c50a0e 0xcfe19f896b0a4a 0x123426384e70865 0x15dc20f868b15d2) (w 0x25ac04485250e0a 0x167219fc33f061e 0x1494187833f07c2 0x1fc1fe430f92d6)) (q (w 0x178203fc491090e 0x2814200848d0122 0x107c2a5896b07fa 0x1a0c2bb830f01c2) (w 0x152c6c48030867f 0x107c3418577061e 0xcfc00785b91af6 0x1fc2838075098a)))))) (q (q (q (q (q (w 0x15dc18780e10d06 0x30ba018c41f12d6 0x1d4262800f0b72 0x384341807f0a0e) (w 0x15dc187803112d6 0x2442ff4031883e 0x12c4200848d0b96 0x1fc262803107fa)) (q (w 0x39c03a80e10d06 0x25ac2bb830f0a96 0x1ab413f4031883e 0x2203ac5cb0dda) (w 0x3146bd807f8ec6 0x316341852f16da 0x1be46178a191af5 0x37940128093018a))) (q (q (w 0x141c03a85250b72 0x123424384c50a1e 0x24e3418031083e 0x58422f807f16b1) (w 0x24c297854f0002 0x387c632807480ff 0x31644d8683083e 0x1fc24e87691b0a)) (q (w 0x942348de480ff 0x35ea073c41f0116 0x2213fc6831756 0x31413f430f8ebe) (w 0x58422f40c580fe 0x14bc1878a6084ff 0x1fc51c800100fe 0xc5c13f407f818a)))) (q (q (q (w 0x24c20f807f16b2 0x2d3c0b0407f818a 0x27b422f847d09de 0x24c062807f18f6) (w 0x172a03fc683083e 0x379462787050332 0x107c03f8267070e 0x2ce40a2407f8062)) (q (w 0x15142a687050a4e 0x1a0c018841f00fe 0x204712800e80ff 0x14942d483ff0332) (w 0x151461b801b0e0a 0x6e03f8683083e 0x16a41ff85070531 0x1a0c20f85270866))) (q (q (w 0x3c28382d48127 0xfc46d38a04818b 0x121c31686db179e 0x4b40e583fd0802) (w 0x3142e180931bca 0x1fc00d85c10b76 0x5b2049c41f0d06 0x6c2dd809301ce)) (q (w 0x6e341841f00fe 0x10cc06284230959 0x2bfc6f280e90e0a 0x6c01d86830282) (w 0x1d42a2407f883e 0x1a0c25484ad07fe 0x1fc20f801b0076 0x314285834080eb))))) (q (q (q (q (w 0x108c382856480ff 0x107c03f80748127 0x1d6341801b0126 0x107c6328c2f1af5) (w 0x1a0c37c872100ea 0x39e23f8008818b 0x3a62278acf0919 0x3a461780e71471)) (q (w 0x16440628b6d179e 0x149463284b10a8a 0x6c01d809300ea 0x6e341841f0a5e) (w 0x6c2b480af185d 0x1d629489228077 0x28e2049c2811059 0x15a42ba80c58c52))) (q (q (w 0x38a00dc01b0076 0x451c40e785ca 0xec40878cd081d3 0xec674412d840e) (w 0x229c0f7403b820a 0x37cc2f8804d042a 0x1360aa8e070ac6 0x229c35c824b1749)) (q (w 0x10aa082c2ef07da 0x4162c98105049e 0xf720a0c13306c5 0x181c2a941618612) (w 0x29d457184090af6 0x666057828282db 0x102432d82c710ad 0x2cdc57941ef9afa)))) (q (q (q (w 0x93e0aa854f1436 0x9fe0ff83c71525 0x59413e83d91c29 0xa063b1892084fb) (w 0x13a406c42999bc6 0xa6614c8924858f 0x5b2012c02518ad 0xb562048a7512e2)) (q (w 0x23543048d350eb5 0x19439582d510ea 0x1ad45b485a10e8a 0x1c8c32b84411992) (w 0x214c48d8b031226 0x1c5c03d892118f6 0x24942ef891500a2 0x14bc28040519232))) (q (q (w 0xa6402889250502 0x240c22183cd076a 0x393c491405187a6 0xd1c032405180a2) (w 0xa0632d82ea80f7 0x251a0cfc19f1385 0x28f214cc2d90a6a 0xc3204fca2f013e)) (q (w 0x1d1a16ac07118c6 0xc5e37b85b50a7e 0x1bdc2218b690599 0x1bc48b874707d2) (w 0x21641908cc90e36 0x6c219fc8d113ba 0xd060328df500e2 0x15fc29f81f706c5))))))))) (q (q (q (q (q (q (q (q (w 0x2da471e89c50dfa 0x1c6c03789170f7a 0x23444ee815f08c2 0x3a9c61e41f7867e) (w 0x1f6c54b83ad0232 0x28c41a08b2d14ea 0x5f46f187a90f5a 0x27d451a84450476)) (q (w 0x1c6c037891700e2 0x31ec51980650cc6 0xb3208cc93b02be 0x15fc29f83170a66) (w 0x24ec10381190242 0x23444ee815f08c2 0xcfc38d806f122e 0xa4c1ac411983ee))) (q (q (w 0x7dc03281190b86 0x27740af8461067e 0x1c6c037891711a2 0x48608b8d8e8233) (w 0x1542021c04308ed 0x34b20fbc13b0b4a 0x5540c780490b6a 0x7de0fb856d0276)) (q (w 0x50211dc2b500c9 0x5b42ee4127824e 0xd7c6ee87468283 0x192166c55f08e2) (w 0x1c1c1b143179642 0xd061998064867f 0xd921a3c24700c9 0x61c16641338266)))) (q (q (q (w 0x1c5c299813702ae 0x3a1c2d788de826f 0x20dc45f84090af6 0x1c744258943118a) (w 0x86c2ad435980ca 0x8241ac836581ee 0x5841d443598ed2 0x85409b8457098a)) (q (w 0x2fc25b8e5107d2 0xd9405886ad0b06 0x82438d81d706b2 0x160a0b0c52f0ed2) (w 0x1da41048161043e 0x75c0fb8db082c3 0x29244c08a5286b3 0x1c0c3a286a70ec6))) (q (q (w 0x12ec1c684170456 0xc1c184898b099a 0x20941ee8def178e 0x12dc1f4860b0b36) (w 0x15c409380b10e7e 0x8540fb821b026e 0xafc66643658b06 0xd641b28161119a)) (q (w 0x1da410481f700ca 0x2c8c178416183ae 0x1a445a1823d048a 0x8f617985710122) (w 0x61c1b185b51d99 0x11cc2e68431059a 0x140c41888750c12 0x290c4fb88ff02da))))) (q (q (q (q (w 0x212c5178a1f13f6 0xccc5b3823d0ec6 0x7d422c85f3017a 0x9141048583043e) (w 0x1c0439b8df8857f 0x1d1c0c3817f0dee 0xd2c3dd417f8bc6 0xaac1b083030e06)) (q (w 0xfa40bf85a1057e 0x1da410480bd0b06 0x61e0b0833303ae 0x30bc09383fd0599) (w 0x86c10a81810312 0x606043807d08b2 0x75c0c08583185d 0x160a0b0c18702c2))) (q (q (w 0xad20bfc0bd02fe 0x16cc1238685168e 0x293c13a86108303 0x195c32d81030566) (w 0x21d4571816d1afa 0x23ec2ef85030c12 0x16840fa821f12c6 0x160c05e8a45168e)) (q (w 0x60450d812702fe 0x1d7c199823d0412 0x11645be8a2b14c6 0x72205ec16103ae) (w 0x19a428184090af6 0xddc5cc8d4c82ff 0x98c19c81010862 0x293c20b865d0c1a)))) (q (q (q (w 0x2cdc12784cd0976 0x2f1c184817f1436 0x1854305859b07ba 0x28ac0fa812700ca) (w 0x23ec2d083e9076a 0x12dc4128def043e 0x273c4b185df017a 0x2d9c2c18215026e)) (q (w 0x1d7c10481f70162 0x4060b08a6303ae 0x39441ee84c519cd 0x40452286ad017e) (w 0xfa425b8215026e 0x2c42c18b6703ee 0x2f40eb875f0412 0x281205ec16114c6))) (q (q (w 0xe62080c14d02aa 0xeca093c6690812 0x2f209bcaef1116 0x1da05ec1d716fa) (w 0xc6c2c34077843e 0x5fe648806482c3 0x12ac0c0c4a50005 0xda41e08362830f)) (q (w 0x8f6187836883ef 0x33a40b780930595 0x63c2cf824b0cae 0x163c2be81810006) (w 0x2f42a7823d0a5e 0x8541b4833f0b6a 0x822049c34b03ee 0x2f4049816f8002)))))) (q (q (q (q (q (w 0x30e4674409386c6 0x25411e80030cae 0xcfc2da80bd0b3e 0x24c01381f7043e) (w 0xda405e818706d2 0x24e05e816f1962 0x2428a822314a5 0x4104875f13a6)) (q (w 0x19422083e9076a 0x2da417f815f0696 0x2f40498c7b06c6 0x298a049c3690b6a) (w 0x24c5fd875f185e 0x24e05e816f0e7a 0x1cc23085411961 0x19840014095817a))) (q (q (w 0x19405e809502df 0x61e2728b0a8303 0x4ec05e85410302 0x2f20c0c4610126) (w 0x24c2a0813b030e 0x128c0d3418788c2 0x2f40c38073012a 0x2560c0836f0c6e)) (q (w 0x8220c0c0010179 0x28bc0c0c1810ebe 0x2f120c3c0930276 0x3dc081807305b2) (w 0x10dc0c380930276 0x35c207bc0bd0a82 0x4ee05e854f042a 0x176409d88b712cd)))) (q (q (q (w 0xcf44288a8714ce 0x1454049810301ee 0x24e2a080bd030e 0x155453183290005) (w 0x2f404a81870c6e 0x189c05e40038126 0x1f603e80648127 0x61c05e8093012d)) (q (w 0x31ec0c08a528127 0x192001c0030126 0xb403240938d1e 0x1d7c1e5402d8676) (w 0x1aa4175409582e2 0x173c524865b03d6 0x243c2a08a671bc6 0x215c4468b4b02e2))) (q (q (w 0x1d7c5298a6913a6 0x2e6c4288a8718f6 0x25628a8003012a 0x328c1998b671db5) (w 0x15545298003005a 0x2542d6854118f6 0x25e1198126812b 0x25405ecb7d00dd)) (q (w 0x2d2c1ed40958e36 0x20343978887023e 0x1cc05e40f793fe 0xb204ac71b012a) (w 0x27445fd8a1d1c7a 0x155c52885791b82 0x2df40378c7b0006 0x4037402d8e36))))) (q (q (q (q (w 0xb6016871b16fa 0xb204ac0951776 0xa44524402d8ebe 0x2ea44e980650d02) (w 0xc2a08b1b1c7a 0x15e463d802d14a6 0xb638d80bd012a 0x1da42218cc914c9)) (q (w 0x384c6f9837d1bde 0x298c4e987171176 0x274204ac155005a 0x1b8a05ec7691162) (w 0xf441f286a10d62 0x64405e837d0886 0x1d7c3a38a60817b 0x165c2a2842d017a))) (q (q (w 0x2c8c2f88def0a22 0x384c6968df306be 0x1dc04a802d1c0e 0x101c4eb844902aa) (w 0x16e42a1807e817b 0x58203fc8590d22 0x1fc00182c504b2 0x1c5c3b189ce80ff)) (q (w 0xb42248095017a 0x1124158840713ae 0xb4658409593ae 0x47e45885f0817b) (w 0x101c27680bd14c2 0x13cc08f40bd805a 0x1d7c530840700aa 0x4ee016815514c6)))) (q (q (q (w 0x5862a28bf70859 0x6062818961111d 0x6041b3819b1c21 0x60632d860d0676) (w 0x2720c3c7b50391 0x140c0c383c70302 0x2743608c54813b 0xe2432d860d078e)) (q (w 0xa9c5908a4507ba 0x243c3538bc7050e 0x293c52a836b02e2 0x298c3af8a6112c6) (w 0x96c01680031436 0x13540b087450b42 0x1d7c530813b023e 0x2f4238835f14c6))) (q (q (w 0x40c0fa80950b9a 0xac475a8945031e 0xb447d8191080e 0x58203bc15500ee) (w 0x2e442a287430996 0x3824531875f14c2 0x1de01680771c56 0x38ac6178e190e85)) (q (w 0x13204ec54500ee 0x22c45fb81ad0dee 0xd7c617842d1992 0x55475a840713ae) (w 0x13604e854500ee 0x15412d81b7073d 0x13cc06a86f70dfa 0x37bc2e58df308aa))))))) (q (q (q (q (q (q (w 0x6b400182b106be 0x55475a84070b22 0x25403b804d13ae 0x16fc2dc800e809b) (w 0x382404e8c2f00ab 0x63a026c077009a 0x55403bc03100fe 0x194119824880ff)) (q (w 0x40c3b18a4900fe 0x5540c780030062 0x2765b2806480ff 0x18fa03fc07f185d) (w 0x8d40d28b43078e 0x1fc32b803b03f2 0x63c08184070006 0x298201dc1550062))) (q (q (w 0x554531875f00ee 0x80c0324077805a 0x291453183c700ee 0xec4a28a4f12c6) (w 0xac475a804d0062 0x101c016800302aa 0xd145ca403b812a 0x1fec1de83c30fb6)) (q (w 0x39543db873d097a 0x40c09a85cb019e 0x196419d8c570a8a 0x194131801d0466) (w 0x12a4258848d0d22 0x109c44283fb07fa 0x275c01d884312aa 0x15c420380030062)))) (q (q (q (w 0x387c07c80f08063 0xb9a026c44f0a46 0x7c41544077865a 0x332442c87850886) (w 0x17c46f7879680ff 0x2f62f48064812b 0x21a206ac68515cd 0x444040f9899e)) (q (w 0x4d62e184d6823f 0x47a09dc76310f9 0x12b409d89111a16 0x47e43884a90962) (w 0x15242a285c30289 0x214c09d8a0482ab 0x12a4258811f08d6 0x1920b0c871095a))) (q (q (w 0x5842c041818d22 0x58625884a9095a 0x17820c3c1ff1a89 0x2da403240d581aa) (w 0x2df445084f7031f 0x244438780d51086 0xfec20081610276 0x12c408f846b109e)) (q (w 0x35625684a910e2 0x228442780730025 0x1c3c5b4806516fa 0x12a4258811f08d6) (w 0x4ee43880d5095a 0x11fa0b0c0010231 0x15d421f41a58ec6 0x6b62b884ae834f))))) (q (q (q (q (w 0xc2a0dbc4e9042d 0x15dc07041c9894e 0x7ae33482a081c3 0x3ea0f8c21d1419) (w 0xfd404d40fb81fa 0x5e32e80168137 0x682020c04103a9 0x3f620480730cb6)) (q (w 0x1920d0c24100c9 0xc6c03241d5847e 0x7e6198806483ef 0x192101c68500c9) (w 0x19fc03242178cf2 0x8f619a80648447 0x192046c08d00c9 0x244032408f811e))) (q (q (w 0x21e04380648123 0x192041c08300c9 0x204032407980f2 0x8fe12280648103) (w 0x192120c27100c9 0x9d4032424584e6 0x93e13d8064848f 0x192138c27900c9)) (q (w 0xa94032408b8116 0x9d613b806484e7 0x19213bc2ad00c9 0xacc03242798556) (w 0x196157806484f7 0x942143c28d0511 0x4ec2fe4251851a 0x79c082413b90fa)))) (q (q (q (w 0x158c25d831502ce 0x333c2c282cb0dee 0xff400182ef017e 0x12b4258846b07fe) (w 0x2b4c12184a9023e 0xfec356862d0d02 0x3e406a88710802 0x1ab43168681140a)) (q (w 0x4ec438840107f6 0x604047849a81ab 0x4160c2823a81f3 0x35643e875f01a9) (w 0x1b7c35d82e304ed 0x1ca208fc6bd04b6 0x1c3c0c7413b8126 0x5e400c835c82cf))) (q (q (w 0xe4406a40198226 0x612013c027030b 0x6f42fc4185810e 0x22e43b781770576) (w 0x277442989d8837b 0xb44f041e782be 0x32a121cc7b1236 0x10c14e428987be)) (q (w 0x10e41887d700be 0x15a4593858d0909 0x352146c5230b86 0x309c6228153024a) (w 0x9e20a9c1570436 0x1f401d42918342 0xa9609480d48543 0xa9e03583bb05a5)))))) (q (q (q (q (q (w 0x34b2154c0910475 0x364414242ab9a36 0xabe2148c56855b 0x148c0038b850075) (w 0x382402a8ab28077 0x17c202ac5231c0e 0x1ab41778055058e 0x1c29182a080ab)) (q (w 0x14e27680528543 0x17c442c8e6504f9 0x37cc21684c90996 0x1c0b28e0d02aa) (w 0x1a04291870f001a 0x352006c8b11c1e 0x4fe0fe8b19027e 0x34b20aac5230555))) (q (q (w 0xa401240498092 0xa60228048804b 0xa1a022c2710309 0x5741c883810606) (w 0x85c13d404986a2 0x7d46ab415d84e2 0xdc419c858306c6 0x7f638e88c70fba)) (q (w 0x159a13ec4e70879 0x9f428480d981b2 0x9ce13982248557 0x9d413885ef1ca1) (w 0x1dc58784d10706 0xfa42218cc90d6a 0xace0ab87170682 0x356a15ac34116cd)))) (q (q (q (w 0x10645ca829d00b2 0xeb41d180a10216 0x306c1198e5504ba 0xcec3c68c5f0fb2) (w 0x16bc5e5871c80b3 0x2861198667023a 0xb5a085c78d1835 0x183414081f309b2)) (q (w 0xa764be88c684bb 0x44633581110a59 0xfc41f4821502e5 0x27ec11582a8842b) (w 0x962154c1230f6e 0x96c13d8277010e 0x1cfc22b42a98552 0x120c15442bf961a))) (q (q (w 0xad42978edb057e 0x85400189d3042e 0x41405642a98682 0x15b4048808707e2) (w 0x28bc2f3823b0a46 0x41610b83410012 0xaa40ae807d0089 0x3932022c341020a)) (q (w 0x61406a8c8100a6 0x14e03e80870312 0x90401f82730565 0x41638b8157056a) (w 0x9e438183010885 0x14c08283831d56 0x2ad40ab871708c2 0x12ca029c3410056))))) (q (q (q (q (w 0x35f429d8a490806 0x1c7411588bf15c6 0x4161948a1f0492 0x8d43568531079d) (w 0x9ec11d822b0492 0x16bc08281810122 0x25241a080031db6 0x3840184185856a)) (q (w 0x30b2018c5230122 0x315a0c4c27904b6 0x23fc094850319c2 0x15c043808d01aa) (w 0x23143ee88370312 0xca450f871d118e 0x28bc2b682a10062 0x14c4e981850012))) (q (q (w 0xc60018341008a 0x199c7198059118d 0x98c2418122808b 0x179c00d8a530652) (w 0x25240228a4905de 0x282c0048a2f1c46 0x27ac00189d314ba 0xed41148eda80a7)) (q (w 0x294c2d08a5b020a 0xbbc15f873f161a 0x16600187dd0a5e 0x2361198ae1101d) (w 0x51c0c58caf01a9 0x86c0468a1f0ae2 0x39544a48a530206 0x16442580a1053a)))) (q (q (q (w 0x231c45f878d14ea 0xc4e9833b0e3a 0x27ac057803100a6 0x1663b1876d185e) (w 0x199c52982bf1491 0x14c29780590cc2 0x27ac61780af0062 0x12ca029c7630eda)) (q (w 0x2f2c1158e51033a 0x1ab415f8a530bf6 0x2842d7811d1492 0x22c46fb40598a5e) (w 0x28bc291856d1176 0xf2c230821b00b2 0x18ec0ab8717156a 0xc4029836b0056))) (q (q (w 0x27ac05781710006 0xc661787630eda 0x102029c66b0345 0x1ab4413802f805e) (w 0x77c59885c3026a 0x236081810f1292 0x7fc4a482df12cd 0x53c04640a1840e)) (q (w 0x8cc4c08a5714a6 0x1a9c356884b0cce 0x27ac0ef8b2f1662 0xc44928c2f0eda) (w 0x11442541858ec6 0x287c015801b13a6 0x6144a4810f00a6 0x28bc0508a5d1416)))))))) (q (q (q (q (q (q (w 0x27ac6178031124a 0x2da022c7630eda 0x1ab458686ff0e06 0x40228013199e) (w 0x240188925185e 0x9e2022c763145e 0x1eec122853f0052 0x1c0c1a580d50e8e)) (q (w 0x17241b483610286 0x8d2014c341025e 0x301c05189fb00ce 0x1d143a386b30b72) (w 0x25241a080a1199e 0xa4018892503be 0x2bc0048a2f008a 0x1d8c3b689eb185e))) (q (q (w 0x8d470f814e80a7 0x1bfc32b8bdf13f6 0x17dc229864a8147 0x1b2442c414f980e) (w 0x53e0a785bf18c2 0x287c4a4861b11fd 0x61670f8b2f0372 0x23fc12d85090045)) (q (w 0xf9c02b806d00ca 0x2d2c1a08a1f011a 0x1b9a011c71d117a 0x8c28388eb1d2a) (w 0x231c3d88185180e 0x212c0a78a530e3a 0xa41a080a117be 0x1bdc0188925008a)))) (q (q (q (w 0x28c39c87370dfe 0x2bc0048a2f00a6 0x1d8c617876d13d6 0x36613e80d88047) (w 0x8c0c0808d1a89 0x11401480530146 0x2bc0048a2f0142 0x2494617876d13d6)) (q (w 0x20b2011c7630062 0x3542022c217048e 0xca46a240538302 0x1bfc39c82cb008a) (w 0x252410388290dee 0xd040298925165e 0x1acc01887450d66 0x1db44f58c2f0046))) (q (q (w 0x85c36740538ec6 0x332426286e70dc6 0x27ac1a08053058a 0x1acc25387630eda) (w 0x44450f4053985e 0x16400982ef05c2 0x27ac597894900a6 0x249461780010eda)) (q (w 0x14e01187630062 0xb2c186831513a5 0x2fc50f822b0496 0x14bc009873f0b26) (w 0x294c2fd88c70fb2 0xdd40828d3880b3 0x68c4a4860503fe 0x1db44f58a1f0222))))) (q (q (q (q (w 0x45c37a88ff0cc2 0x294c2fd88c70f62 0x337c4e940a18ec6 0x16405084610056) (w 0x43b689eb14a6 0xb0202cc763124a 0x13dc11981170056 0x27ac42580130cce)) (q (w 0x249461780010eda 0x28601187630062 0x28417782bf00b1 0x30bc3b1876d13d6) (w 0x166011852f0062 0x13ac60387370e89 0x1ab410186df0dce 0x3b1c40b40a18682))) (q (q (w 0x15c032825b0246 0x35c47f820d07ce 0x27ac1a08a5d12ce 0x362c0c088bd1696) (w 0x8ac38e88c70f1a 0x92411b81870492 0x27ac50f802b13a6 0x972032c1170c1a)) (q (w 0x35f414085170982 0x20dc0328eb90812 0x23145718a751696 0x45c38e88bf117a) (w 0x7f44e940659416 0xfa41da81410056 0x284425823500ca 0x2494617876914a6)))) (q (q (q (w 0xd0402980230062 0x1d8c3b689eb00b2 0x16844148d3c80cb 0x274c60381e50f02) (w 0x287c0158067089a 0x2861da8713124a 0x23fc15188291a89 0x19940b688310166)) (q (w 0x160c0fa80a10812 0x85c1a0892507d2 0x15c0fa81828143 0x28e1a0815d156a) (w 0x187444f84c10d55 0x2b8c53a81bd1afa 0x8dc11c87dd0f62 0x25b446388bf09a6))) (q (q (w 0x274c19d871d0492 0x27ac20486650146 0x28e08b8a5d1416 0x3512059c3190a75) (w 0x100c07c88ff041a 0x134c5718a750166 0x2ce08b871d117e 0x2c1430c8dbd0575)) (q (w 0x1e9c5968ae30f16 0x45c72581210f52 0x2e344b340d78676 0x35c10381ff1292) (w 0x11344e98c070166 0x28c50f802b00ce 0x19415f884b0142 0x14bc02980590682)))))) (q (q (q (q (q (w 0x2bc01889250046 0x1d8c4f58c2f14ba 0x352011c7690eda 0x2e005800f0022) (w 0xb52007c03504a1 0x28b449189d1093e 0x954491401194a2 0xc744e8402b945a)) (q (w 0x2ec48c403194a2 0x352029c9011236 0xc8a02cc07d010e 0x2daa032c27502ca) (w 0x23c11d407d8436 0x16e4005408783f2 0x28e26a800a8143 0x13142a384990509))) (q (q (w 0x1234243804f0116 0x15a4291844d1186 0x12d4517404f8836 0x294c4ff8a48815f) (w 0x13dc47940b3943e 0x8cc23640bb91ba 0x2cbc0518b1281af 0xba41d08797074e)) (q (w 0x59c06540a390b2 0xbf4005410587be 0x1b9c36f86ff0d96 0x3554026886a8223) (w 0x48e2b48e1f1b22 0x148c09482b101a9 0x2be3b380ae8283 0x25a400585c701f5)))) (q (q (q (w 0x5140aa8df31c3e 0x3ee291828504ce 0x24420a2c435107d 0x29140a7c1cf0392) (w 0x31ec3c841558cd2 0x3c316416d8512 0x3e5fb86ff17be 0xa22006c00d027d)) (q (w 0x15ac006413f83da 0x364407d400d90a6 0x31ec291856b0bb6 0x1ab400741838e1e) (w 0xb14250800f8d02 0x22ca0c2c5a110b2 0x10d43f28b13057a 0x3fc3e4860108f2))) (q (q (w 0x1eb459687db106a 0x198c038817d0f52 0x1a0410787210896 0x296424f8a471246) (w 0x168c3878185140e 0x1d9c18840ff8b56 0x1bcc28d418590a6 0x33e32e8233019e)) (q (w 0x224207fc18501fd 0x2cc4e980a30216 0x1a04250876714ba 0x16844298e0f1636) (w 0x15cc2d585a318f6 0x28e07f8171121e 0x2ce07f857301d5 0x1804239810d0289))))) (q (q (q (w 0x223c53a88370086 0x33e450e8971019e 0x8cc52c8171121e 0x168c2d58a470cba) (w 0x3fc05180b317f6 0x5b409f852f015e 0x10e082876b0512 0x148c1aa856b04d9)) (q (w 0x2164162800f10a6 0x39436786dc8147 0x84428680ab0d5e 0x2be15685468157) (w 0x24644e3848f12b9 0x33e2d689e88167 0x78a072c5ad0055 0x2164162818f001e))) (q (q (w 0x270a075c70f0b42 0x373417d8a2305a6 0x23245f0847a81ff 0x2ec05985030812) (w 0x1fc5bc83b501fe 0x1b9432b832b07d2 0x1c0c2f684e909e2 0x1e043a386a70016)) (w 0x1c3c2a7874b165e 0xc84164856f0ad6 0x3fe664800f10b2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2072663),(1,12953264180),(2,1805979735667294212),(4,11073994836),(5,14631420108),(6,626472923443732748796670705717),(7,76473745600619275146928169),(8,343042845461506279594637863719187186483232),(9,1026867997530464281),(11,38387195256940211869229097),(12,11364455386441161318405),(13,15369674953),(14,3984960646211910934569),(15,762601591827481013987880181787),(17,121),(18,972895731307323525),(19,7932924201697455186054),(20,76472491149949824915636264),(21,623990696393653794982947364905),(22,16711688345),(23,341682879392931493082508784550312372502661),(24,76170812957718852141654057),(25,127008962437172),(29,65289927318514506325500039),(30,968374535534575763),(31,9076667379610174193814),(32,41709335863394957651673433412612554892),(33,118203741642805),(34,1108012517094187048),(36,74357424376948135702872105),(37,1031430430359216180),(38,76472749417889753648931015),(39,38552297654187848600544746572335194152),(40,869299743725125656),(41,569521332599061688697422684184),(42,42041480578304347768854296562576334983),(44,84122438541352),(45,12953313433),(48,1035913686403563553),(49,257515709381291294091886362632),(50,968374534258720808),(51,127007486189744),(53,314467903544872230031234244633),(55,117658012811350),(57,8322211925),(58,1134990678645768225),(59,1062955626542694540),(60,79723788034088),(61,125906362728488),(62,7969862720892540354693),(63,76473634956183631318933682),(64,110510113611816),(65,79723788017704),(66,1040449725315408017),(67,8560194579840212541480),(68,950370032562618505),(69,110510113595432),(70,626462042557863791587202637845),(71,110510650499112),(72,110511187370024),(73,16712015912),(74,139103187878046),(75,30528771529025053276839953),(76,9150485859658302169097),(77,252565763055637102942576877574),(78,905329639114735656),(79,139102583947390),(80,1139532216055480524),(81,626472923628209213225694568489),(84,1481734860644581396),(85,574473699912580928723565650065),(86,68916741670855888258367620),(87,544758907139085328025174335541),(88,139101174374452),(89,37886689669652963263024583813592686633),(90,47522051017481406482645614444041871364),(91,584376917884796161216939851828),(92,5030515472806618623608389731000351),(93,564546602408323900595048357904),(94,106113543675944),(95,16980418747),(96,3800421132486674997273),(97,1540287703248609331),(98,16644751480),(99,9076784491345179041942),(100,1607802660835196936),(101,2031808),(102,4989943235028163120981304092057673),(103,1135012665455452224),(104,131402243891334),(105,106114684526737),(106,9798992004),(107,1032473428561973810413603037225),(108,609137833884810180351634047126),(109,13134568225872583925796),(110,15384998935372755279892),(111,1139531664957104285),(112,959382182840967301),(114,5111731784856811748895314776858665),(115,586846449257846766231025156228),(116,139104865665144),(117,42041886219067571087233958881220100149),(118,8456429633),(119,1000348642941646050462498267156),(120,981902929958609095),(122,138552693219412),(123,314467903544966815519147991081),(124,905332389907144744),(125,2821379143682941574636535628685637558354346037),(126,463926292795531337),(127,189339823199359376767822551087965214059273548556836905),(128,9150553418602596302968),(132,65894427067769522454855813),(136,75868803088981793883685039),(138,3726481021160122458137),(140,139104932773974),(143,76170886951889318751567911),(144,3136216737648679845913),(145,5132063714482211304013487098028152),(147,30528771529025052471492625),(149,86321663205428),(150,562980193548083225),(151,117108995416116),(152,990878239953133701),(153,90169886793780),(154,1139527816867717268),(155,127243279892121197828669492),(157,16711876648),(158,86321663090740),(160,69823436044575705507471492),(161,117107988668468),(163,1040449724912705683),(164,954848892909838389),(165,4685864846376405737503),(167,74961924243313238510051448),(169,7969961819877565243545),(170,5030609575898154339107605217615913),(172,12885934167),(173,138551351042112),(174,1040432131048800296),(175,16711688264),(176,16980582614),(177,8191322758108935544991),(179,16711868456),(180,9187442435589269807188),(181,16711139430),(183,544992185599828009),(185,105015575683230),(191,1121531562515169320),(192,15638011944),(193,626472923628209213225628270645),(199,16712122408),(204,139104865665236),(207,1135023666544484406),(208,95118829854760),(210,16644038743),(211,1139547609486663704),(212,89464237222577361335427080),(213,986394433817075869),(214,968387732828315801),(215,1121515065478119476),(216,18135842811238431282331656),(217,99135754595077822269685767),(219,1117015317967151224),(223,257522057164172480027539349524),(225,255046176679795866753950859272),(231,127008962699471),(233,138546787024920),(234,95118829191208),(235,14362550358),(236,391859900516835353),(237,38385424085766964454301704),(239,139104999874717),(241,564564738362135384879714967593),(243,136894969610304),(244,3136275292689568866329),(245,89464237222577361268318233),(247,31133566511757490439618580),(248,106115154288785),(249,13134550211474074664996),(251,106114751782952),(257,15638241320),(258,30527775260712291088408584),(260,138548733771828),(261,1108011965123903671),(266,869294795453210777),(267,15638257704),(268,1044961021926613044),(273,128108608430120),(274,127558785278117),(275,564561109961182881686277660700),(278,257522661737839316826474324009),(279,574473699875714457777005248644),(285,1044931881580167208),(286,11879456808),(287,90718635196456),(288,100617059360808),(289,136896043286552),(290,96218475716648),(293,125905692565556),(295,127004801294376),(297,8707908164362255843521),(299,3726625148993387438100),(300,1026915284114505781),(302,32705069114395361789558216706421112410616195743810),(304,3800484172986658922521),(308,7379265139667557081129),(309,14362329153),(311,7181353014),(312,127005875298344),(314,100616522227752),(315,1044931881714614312),(316,792724804889280552),(317,1044931881714384936),(318,129756265242800),(319,4685720721840870203412),(320,13134568225872584286281),(321,1139547059529613432),(323,1035923583015108649),(324,2031681),(325,1035932929870848134),(326,626472621212277855036726550648),(327,8523368657784785150088),(328,6494033127949890265128),(329,1139547610292060360),(330,990910129817329812),(331,8781695141208057897161),(332,138552693456989),(333,11363577188362450542621),(335,76473745596112929493155997),(336,65289927318514504312086568),(337,12953297041),(338,959350843269759108),(339,38387195256937462955843609),(341,609137833884810179799797645457),(343,8449581681490282053765),(344,8523368657784918974599),(346,106113409425448),(347,12953567377),(348,139102986444983),(351,1139537714687410369),(353,307041168638452088749129302044),(355,129757339050160),(357,12483674284),(359,702645110458195989),(362,255037713018322819097787834388),(365,1044962122311065775),(366,12953313437),(367,1139527816666407069),(370,130302598029444),(375,139103590424753),(378,136904567349461),(379,8412399899736201928725),(380,16644735060),(381,116556286443604),(386,841831266642862133021270769670),(393,15385039471619370197012),(394,106115154444463),(395,12953567272),(398,463918595274367017),(399,1076479072627450006),(402,8523395679382884892825),(403,1121518367771648213),(407,16711753853),(416,12953460776),(417,671105619348324376),(418,4575283464424686755886),(419,125905154768936),(420,12282388532),(422,8523364153085175996551),(423,16711753921),(425,16644751446),(427,574474001627504458328219648134),(432,11946721332),(433,11946590260),(436,11007066164),(438,1040453574143418569),(441,2029367048981818015752),(442,106115624050833),(450,8707894651364685422644),(453,1032474637598514404287347662873),(455,8523364151435908800665),(457,11363433064927097757716),(458,9335092958719668560078),(459,7969952822022145908869),(461,959380530352267398),(462,7969961827575153287321),(469,66498779337617298539855896),(475,959377231817392261),(476,8523364153085176357047),(484,990910129817288852),(491,14499438108649850052614),(503,129757943029936),(505,468422195304538120),(507,32039670540121858879045636),(520,16980418653),(521,3948067158065498464297),(522,139104060399829),(523,11946467380),(534,1026932878649892996),(540,4706083592785844875715963922743428),(545,106115691372716),(552,10330415388002196004872),(557,712769),(558,138553901178982),(567,99135754491495030840303621),(576,74356907868126719641895062),(580,30528070417631267571154969),(585,106115154444460),(586,136902620020800),(587,106115154444447),(601,139103590449316),(607,139103657705574),(622,1139528367697477686),(623,1117012568382709880),(634,31133049971391630768676889),(635,3726625148993387438105),(642,138555109138552),(649,1107989974219931700),(654,75263528432347296180109352),(655,9298118361792853803060),(656,14757800630218742456338),(665,12282134580),(668,15301845092),(670,12282265652),(682,8523538517),(683,138552828133500),(684,9150409302313867870260),(687,999917878962077846),(701,126034354072506568653963316),(705,139101174235188),(709,14295392308),(713,9335083942172886859828),(714,968380035038961716),(731,108202698242201285109817351),(738,139102516387892),(740,16577232948),(744,314468810017930061359093956612),(745,564566552341255224669725327508),(746,10537295924),(754,15089819494548301324294),(759,69521167687169556727668870),(762,99135754595081671299113028),(769,8560262142083443769477),(777,574473094970082798742581878982),(779,10201079832),(791,7932969247040450379935),(794,1396172513025105961),(796,1108012517094449353),(797,106115154305177),(802,153934379556881),(809,13208364209366676987945),(823,1261054628464943129),(846,1116978477548675157),(850,138546921578581),(866,1648386740299874350),(871,131407076245678),(884,9335169515514481582200),(890,1261030437329993745),(915,136904567349449),(927,139103590490305),(936,106115624067217),(959,2150158270771006118234128973406212),(960,16980336797),(965,3383607),(976,99135754491495030974652441),(983,3514649),(984,3547417),(985,16643981377),(986,3416349),(991,3514655),(992,3547423),(993,9335169504518492586084),(1005,3481897),(1010,14942340130748496445506),(1014,100061934182454),(1018,9150287705672744869909),(1028,11363577185613537116185),(1030,314467903544966805623409025044),(1037,86871888756769),(1042,121510263644316),(1049,3449161),(1050,3481929),(1053,1878068121400131634),(1054,8412584547317232926736),(1060,16980402396),(1065,16711868617),(1068,16980345006),(1077,614083549412826601206813065336),(1078,12885925952),(1079,4422080338314117699579800034803847),(1107,106115691282591),(1109,16912465985),(1112,1139531116745236680),(1121,1040449725718405270),(1125,126034354072493372836585513),(1140,42041297754332823351920070234126581768),(1160,1117012568181407864),(1208,13134545706772720951337),(1217,7969961822626344386713),(1222,238048428613682),(1235,1396185707164639263),(1246,1062977070777794597),(1254,1396172513025081351),(1282,1116972980930379896),(1292,136905708183753),(1307,421967749342159459622661963987299036446724),(1325,11437445230550093045801),(1334,8191327264456335212694),(1337,1032518465439133596883513319444),(1338,3416421),(1340,3468379737510031597588),(1341,3468379737510031597576),(1342,391851652568784904),(1343,108313439240333),(1347,3383639),(1351,74357719596934553157623974),(1353,2287643992258695602196),(1355,250085952787434856848778534932),(1362,9335115471769868869780),(1370,12953510048),(1393,3416405),(1398,8523368657784919367830),(1400,76473708648580486564225144),(1414,16980418780),(1415,16980476083),(1418,16711876823),(1421,16711876791),(1430,3416373),(1431,16980222109),(1432,139104060350621),(1435,977365239832690760),(1439,3514709),(1440,1134990675222896664),(1442,16980344941),(1445,3383655),(1454,169878707691570),(1464,1139537714083192999),(1470,16711868569),(1471,12953313425),(1478,1139531116677685405),(1480,9335169515514951745656),(1485,1531270608053510173),(1486,105563317854232),(1489,139104932921564),(1492,136904768659609),(1493,136904768676053),(1495,14362320982),(1503,12544240884268099321929),(1505,12214837302),(1507,12953444519),(1508,1531274456545517588),(1529,4685855830930679390233),(1531,139105000005852),(1533,16711753881),(1543,1040437629076996246),(1544,138551351042172),(1548,3394583760613008416788),(1561,1261048030589878297),(1566,89464237222577360865640473),(1571,136904768561305),(1574,136904768675993),(1579,972895731307806868),(1587,12618144960200697258015),(1588,15237506058024617959494),(1590,16712122597),(1592,1544752266052009992),(1597,2040039),(1602,9150553435095270719608),(1618,15053020596840490975298),(1619,93997782959210404992327709),(1624,16644022392),(1626,228702579777586),(1631,31433842382078812268691464),(1634,74356907723996135383269511),(1635,102762421323924269040902169),(1636,16980345005),(1639,16980590821),(1662,16712007863),(1664,46733807820825),(1665,27808430103891370167140360),(1669,16711868629),(1670,2150190453584585897409895756611588),(1688,869295345208909977),(1692,869299739899117598),(1696,238046415101972),(1700,28413151322181453278871577),(1701,33249297426094277889024070),(1706,9150589481488032718968),(1709,32038895664264827462058000),(1713,100063947268150),(1718,2576128490155799620174094440783916),(1725,16913465464),(1726,12544240884268099248148),(1728,257506036793989633953746812936),(1731,9150553421901131186296),(1734,11363937490076401287193),(1735,2213848007115335213076),(1736,990910679573217413),(1740,977398225181523992),(1766,1121515609998917656),(1771,2064449),(1777,16711983287),(1779,9150292209824074612856),(1781,9187523501482879549592),(1785,9076770979996205965462),(1789,136904767938662),(1797,16712007895),(1799,136904768684247),(1800,28412044404934395033804826),(1807,1139528917520589001),(1809,1139528917520195737),(1811,16980345043),(1823,136905774579814),(1825,262470492037476332790507159556),(1829,1261054628464951321),(1831,10201571352),(1832,1139540462325563548),(1834,11363649242107862130708),(1835,11363649243207575085076),(1844,3800484194429417627686),(1845,954848886466486293),(1859,12101532526851450544145),(1868,38387195256937462955900969),(1875,2150190453584401461496005454520324),(1883,11363649245956354228265),(1903,139102986444960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755963 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x23a2082c5af044d 0x43c0388663040e 0x373417d8a231272 0x15ac00780ff020a) (w 0x153c02181e70ade 0x3ac0c785a11992 0x15bc2b5870f0086 0x33c4ed40ff962a)) (q (w 0x42e2b580f4819f 0x1d426189bd0021 0x2c35780ab04a6 0x2fcc4b285eb0bda) (w 0xac3408de3033e 0xa6408585ad1246 0x33c0af856b18f6 0x10c58a856b01fe))) (q (q (w 0x442008c70f031e 0x270a015cbf70d5a 0xbec511806b062a 0x1d2a035c3211b9a) (w 0x1d63a3870300fe 0x13dc48d80f71215 0x31ec03a80df0166 0x4140c78cc9001e)) (q (w 0x21640c7800f00d6 0x153c0f380eb1992 0x44193870f0086 0x1ae58a856f0b42) (w 0x57c07a8c6d01c9 0xc9c0358167019e 0x1c3c02185a10022 0x1ae5a2801c8023)))) (q (q (q (w 0x60a03acb411229 0x292427b8a2f0146 0x153c0f38cc9001e 0x24940b380430b42) (w 0x25c403880c8801f 0x342c3528a2e8147 0x30ca007c011001e 0x4606d88910f62)) (q (w 0x445278b71151d 0x258c48881ff0d96 0x1c5c42c82df165e 0x2cc435388490f02) (w 0x8cc522828d1436 0x279c2d08411148a 0x19a447440118086 0x3ea055ca1b00e2))) (q (q (w 0xa542a28d910772 0x291405580b38ad2 0x2514103810f0822 0x24842d087170022) (w 0x1912008c00f0a46 0x23ec4d388070f5e 0x3b7c109821d12c6 0x9f42b340c98b42)) (q (w 0x293c05788c2819f 0x2914055806b0ad2 0x2514103810f161a 0x168400889cf0192) (w 0x148c490804313ce 0x148c0594011801e 0x7dc18a40af8e2e 0x84c1ea83ec8167))))) (q (q (q (q (w 0x1bdc03f8b308193 0x1203fc1df0e06 0x7840bd85210072 0x1efc2c480f30032) (w 0x384441d8b2d0f5e 0xf1c3068803100e 0x293c2ef81ff134e 0x216416f804512c6)) (q (w 0x1684424852f1406 0xcec0ef872b0dee 0x2c34522807f139e 0x10c4f385a10a9e) (w 0x80c39b802a800b 0x6642c834117ee 0xd6a015c5230245 0x200c7088b2d0376))) (q (q (w 0x43c19d89a7078e 0x1f9459680ee8073 0x244422884d50f52 0x1cdc35988fb0132) (w 0x29543a3874b0ea2 0x2164174810f1406 0x1160158cc9114e 0x1144b185df0071)) (q (w 0x16c44f385a10676 0xe602182070b4e 0x251401c80b3139d 0x21644908011000a) (w 0x10c00789e70b42 0x2162002c00f14c6 0x124c4e740118192 0xd04008896317e6)))) (q (q (q (w 0x6ac48840119992 0x293c16d86390596 0x29d453980db0cae 0xdd447d86f50f52) (w 0x2fcc4e787170886 0x95c50d80df12c6 0x1a9c52280110466 0x1d2c5978b0d1092)) (q (w 0x248408b85a11992 0x1451585af128a 0x298c021800f13ce 0x298c0078505001e) (w 0x102c2374005801e 0x364415082a4801f 0x28ac2918d990756 0x1a74008c1710a9e))) (q (q (w 0x273a01cc5a1056a 0xec306865d037e 0x50406a8403149e 0x36442a281030252) (w 0x28ac2918d990756 0x140b885a10a9e 0x2242022c04313ce 0x19a42048623131a)) (q (w 0x14119854f166e 0x1664488407f8676 0x23ea059cdf30ac2 0x40470881310402) (w 0x379c0e881950166 0x1c4c03f8e270562 0x177c19d801d149e 0x298c4b189cf078e)))))) (q (q (q (q (q (w 0x86c06f8ab50d4e 0x16bc4a28b2f0e96 0xe42088a45008a 0x279c00285a114c2) (w 0x145be8cb10086 0x81c6a0887e800b 0x84404401d821e 0xeb4596878b146e)) (q (w 0x17ac02740218a32 0xe61b682231aaa 0x1824281875111f5 0x2a4c3d8875510fe) (w 0x9fc4b1820702ee 0xfbc5c84043821e 0xd0400c82030d5a 0x10e00280428033))) (q (q (w 0x286a022c3b51525 0x81c08780450086 0x21aa022c9450087 0x16e402684df0c06) (w 0x387c0c0802b1aaa 0x9fc4b180450ad2 0x82015c945021e 0x1ea43d383bf078a)) (q (w 0x5dc5498d8f1832 0xcec08782071a02 0x2954002802b1456 0x35ec53189451406) (w 0x1ad41558b908043 0xd041f484431992 0xa42015c5230e2e 0x20c1f4844306f6)))) (q (q (q (w 0xae1a0802b190a 0x1b3c371850d1ca1 0xf4466486b5104a 0x88401583e90886) (w 0x35ec55a8341092e 0x24845278021139e 0xae12d83728043 0xd0424b8043139d)) (q (w 0x13f447d404394c6 0x145c07c86091ada 0x100c2078755075a 0x340454981211832) (w 0x28ac15f801d148a 0xcec021844d0072 0x29540028497139e 0x43c10383411406))) (q (q (w 0x845318921128a 0x88403c8026803b 0x9c40ae8ab504ee 0x273a013c2170682) (w 0x744b1802704fe 0x298c4908945021e 0x7653185050042 0x9fc531402185ba)) (q (w 0x10b40528a7e804f 0x4d466482950082 0x170c0ef8b310032 0x2cbc08181171456) (w 0x8401389628073 0x86490801d0072 0x321406a82750705 0x2c3c173803d0342))))) (q (q (q (q (w 0x1ad40e581cd038e 0x2ad41f484431992 0xd0401089cf0e2e 0x760658d7b003a) (w 0x6c522833b0229 0x2b8c5e48e548043 0x19c5274027965a 0x21640358af10642)) (q (w 0x279c14685c3139e 0xe600d8a450ad2 0xf240ef802f0859 0x2cbc2e18b0d0e96) (w 0x58c31a89ce805f 0x53c6aa827d149e 0x2c342dc85bf1722 0x1e9c3c586ad05de))) (q (q (w 0xf6291807102fa 0xcec12d862f139d 0x291454b8c3d0672 0x5f43d687db007a) (w 0x66c3bf403d80e2 0x6c40e081c50462 0x1ea459683930f6a 0x1da020c10f02fa)) (q (w 0x3214165824d014e 0x2fc5c880d90d96 0x148c35686e3161a 0x6a2021c3370e2e) (w 0x19a41c581eb068a 0x1041d18043148a 0x13fc27d850311f6 0x9fc30489cf09f2)))) (q (q (q (w 0x298c01e89630bbe 0x1ea45018a55000a 0x1ec443f87ad0fb6 0x43c103807102fa) (w 0x3634259403d8e7a 0x14dc52284030de6 0xf451584f703d2 0x1ea45718b2d000a)) (q (w 0x43c103807102fa 0x42201eca1b1af6 0x37cc6428421004a 0x2bc2dc8b9101e2) (w 0x387c01089cf0e2e 0x7449085230ad2 0x1ea47254021928a 0x28ac39f8a45004e))) (q (q (w 0x43c10380050042 0x744a289e7007a 0x861448d7b1242 0x40c52281ff0155) (w 0xbc2e18b0d12c6 0x8400e892105ba 0x1572012cd7b13ce 0x1bdc380827d058e)) (q (w 0xbbc5868ccf0dd2 0x29146bd802f8d5a 0x94515858509ee 0x7450d802113ce) (w 0x35ea012c2891242 0x1ea433740398072 0x1cfc4b18a45004e 0x45c4f3800505ba))))))) (q (q (q (q (q (q (w 0x8401280391456 0xa246bd8921003a 0x102c054800e803b 0x174c6c88140801f) (w 0x9609c82ae8043 0x1efc0f982370169 0xddc401880714ea 0x9e410f825b11f6)) (q (w 0xe5c20180350326 0x196c0568c57002a 0x29142ef83c70736 0x4400c89631722) (w 0x29541a082a100b6 0x279c50d89451406 0x28ac6cc85230676 0x562a7801d02e2))) (q (q (w 0x291200cc05b0039 0x16fc0358545084a 0x157c0db86e2804f 0x40413e8aa5063e) (w 0x9417786ad0736 0x296c6538a4500aa 0x244400c8963078e 0x25144588015004e)) (q (w 0x148c52789cf13ce 0x740b88a2b1b32 0xfc200ac5050a9e 0x21fa00cc341043e) (w 0x23ec2818609131a 0x7ec2ef83c70032 0x279c002805b12c6 0x9600e89450676)))) (q (q (q (w 0x2734321843507ed 0x2e6c20584050dde 0x22543fe8b3f0a76 0xcec06e829b1006) (w 0xc241f44027823a 0x209426286e30d9e 0xbbc3568b0d1ca2 0xd41d88a60806b)) (q (w 0x98c3318a45004e 0x54297802501ee 0x286c4a28a55000a 0x298c52789cf13ce) (w 0x1b940db8324802b 0x445c886c708a6 0x4610b83411456 0x1824522831310e9))) (q (q (w 0x44297811d057e 0x23ec40d85df0a06 0x1402d801912c6 0x279c531801d128a) (w 0x82008ca630a0a 0x5c46cc85231722 0x7c46540198a9e 0x38441b88803165a)) (q (w 0x258c20181fb078e 0xc941ce8c570b9a 0x291400c84530736 0x53c1588a6302aa) (w 0x28ac2918d991162 0x251400e81710a9e 0x291200cc33b1436 0x14bc08e82bf04ae))))) (q (q (q (q (w 0x279c50d89450032 0x273c00a80111af6 0xec2f740119436 0x560b8854f1b32) (w 0x28ac05c863b12c5 0x741b58a1b002a 0x35ec5c88cc8802b 0x153c2918d991be6)) (q (w 0x54607871702e2 0x258a00cc01d02ae 0x6451580b91a62 0x55c00a8c0f065a) (w 0x286c00e801106d6 0x17d2008c7b313ce 0x1c145401589f6 0x85439f83e904b2))) (q (q (w 0x8ec13d875f14c2 0x24453181810682 0xfa00cc01d0022 0x55c38b8241044a) (w 0xd0413d823b0032 0x7400880910302 0x6b44b1401993ce 0x1ac52d8b91078e)) (q (w 0x7400d8a45194e 0x7e4e78011128a 0x28ac08e880d0f85 0x279c0088945003e) (w 0x644e78a4f14c6 0x281200fca630a0a 0x15c401d83b70092 0x252010c71702ae)))) (q (q (q (w 0x15c44c18a6d088e 0x524662402582ae 0x82c5e38379050e 0x1c5c2b8863b004a) (w 0x279c00c801f0042 0x298c282801d0022 0x93c1ab40198512 0xd04048823b04f6)) (q (w 0x224147401f8cee 0x5440638aed09be 0x860a387130ae2 0xd3429180e11409) (w 0x2d7472b4025828e 0x28ac15f811d148a 0xf1c3af8a61004a 0x258c4a289cf0676))) (q (q (w 0x279c00f8a630042 0x7e00e80110032 0xe3c24087050c71 0x1134389857102ae) (w 0x943b3801e804b 0x4400c802114c6 0x49402c4011803a 0x1f200cc191031a)) (q (w 0x640a6810100b2 0x7415a80108033 0x4410d8018803f 0x7c4f34019803a) (w 0x1bdc38080ce803f 0x1ab46678d551222 0x865978b8d05de 0x9600882dd13cd)))))) (q (q (q (q (q (w 0x291453082ef07e1 0x258c05c80f70ebe 0x293c2b68a2b004a 0x444f3821b1436) (w 0x1412012c01f003a 0xbc53040279c46 0x28ac07b8a450ebe 0x940a989cf004e)) (q (w 0x286c5278011003a 0xa24531801f13ce 0x6600c89e6804b 0xbb416883bf0585) (w 0x3a6432e822d002e 0x388c515802f148a 0x273c0da8a5514c2 0x7400889e702a6))) (q (q (w 0x293c531875f0032 0x1ecc00e80250ae2 0x66144801e802f 0x214119812711f5) (w 0x2e340108911148a 0x5c0088005165e 0x388c515801d02a2 0x298c2828011003a)) (q (w 0x7e06580191436 0xf1c33480d71969 0x273c5318a450676 0x388c55a8a2b057e) (w 0x4410d8017000a 0x258c4f38d7b003a 0x1ecc50d8019003e 0x212436882968033)))) (q (q (q (w 0x184c26f85bd0e96 0x15c47118b2f057e 0x29840658677089a 0x5c0088a630ebe) (w 0x1742008c01d0032 0x1e8430485190876 0x2b8c41a887f0a6e 0x10143d487ad0f62)) (q (w 0x3c0388d0302fa 0xc1437785b6801f 0x13ec5718b4b0a6e 0x3c23187a90f4e) (w 0x3e0388d0302fa 0x24f200bcb1b138d 0x4200cc95d05ba 0x43c54b401d82ce))) (q (q (w 0x117200fc061127e 0x294c51f801f053e 0x1a040af8c7b0486 0x43c1b9401f8676) (w 0x291c038829f127a 0x7419d815f1232 0x12240af40218022 0xa7c029402584c6)) (q (w 0x31ec01080251246 0x8600e82630022 0x393c012c2630911 0x57c00f80210a72) (w 0x7e00e80110d02 0x8651f84f71449 0xdca013cc7b0486 0x24645118071022e))))) (q (q (q (q (w 0x28ba01ac2630676 0x245201cc4f7054e 0xd401c892501ee 0x7400f8035804e) (w 0x7e008868102be 0x20f201ccd0b0021 0x3c0ff8207041a 0x27e45248a2305ee)) (q (w 0x1f6c61e400f9232 0x103416887ad1d4e 0x6c46c0817d152e 0xee03882330146) (w 0x23bc2ef85031a91 0x39ac16e81f112b2 0x27c455a81f50076 0x13dc4e18a2f09ee))) (q (q (w 0xf60af826f001e 0x7bc05d81f1059d 0xf448a890b012e 0x9c007c00f0466) (w 0x1a0400f826f0072 0x74002854f0cae 0x31b200fc01102be 0x57c01a803d8e1e)) (q (w 0x198c00740359756 0xd41378c6d004e 0x142a7801f1756 0x440af801d0e1e) (w 0x78c149815a800b 0x144f5801d0072 0xbd414940058022 0x358c4e8400f9bae)))) (q (q (q (w 0x7e3b38004803b 0x274c4a4800d1155 0x29240388025040a 0x31ec00f8a53143e) (w 0x140088167001e 0x28bc27b8a48801b 0x3c006801f143e 0x185c008800502ce)) (q (w 0x2df40088853000a 0x3606280058022 0x3e281820d00c5 0x2cb454380c306b5) (w 0x460bc87a90f4e 0x7e4f5802d1249 0x96491802d13d1 0x9e48a802d13b5))) (q (q (w 0x28ea01ac06f122d 0x2c6c26e40398232 0x12fc507857f063a 0xe40398a2d18f6) (w 0x20406a402d805a 0x9a4529403f8116 0x10e0ec8a2e8083 0x340028baf0071)) (q (w 0x4ec230857e808b 0x77c49f404982be 0x13e2eb8a7a809b 0x14e46f806d041a) (w 0x1402ac16113d1 0x77c4b24059801a 0x1640c780bd0dee 0x52c087800d00a6)))))))) (q (q (q (q (q (q (q (w 0x152029c045086e 0x16e006800516fe 0x16c49380d312a5 0x10dc0a58053047a) (w 0x4ea029c10f008a 0x2a4c4e4405b8afe 0x1fb453c406198f6 0x11403084371526)) (q (w 0x2942030c3b5001a 0x77c497404d809a 0x43c026805313a2 0xfa437b81f500c2) (w 0x31ec1a0818f07e2 0x154006809319fa 0xaa026c005001a 0x8ec13b833b00ae))) (q (q (w 0x299400489d3011a 0xae00680930682 0x14e006800502c1 0x24c67e802b00b1) (w 0x5c4230805b009a 0x152015c005001a 0x34002802b02be 0x259a026c75f0057)) (q (w 0x15c4a48a7d017a 0x274c21b823b025a 0xd040c78e3f0012 0x27ac022800d0126) (w 0xac006809319fa 0x57c4f5402b809a 0x34026802b00ab 0x5c400280488057)))) (q (q (q (w 0x1ca024c52f001a 0xac024804510da 0x112024c7670057 0xae024802b01da) (w 0x31ec00281610061 0x1d7c022802b001a 0x276c00d89de8093 0x27844dd81d904c2)) (q (w 0x31ec024815f13b2 0x1d9c0158045001a 0x1360b5800c8093 0xc744e940578092) (w 0x124015804500ae 0x57c02489ea80b3 0x292202dc00d00b2 0x274a030ca1f0036))) (q (q (w 0x164024806104c2 0x11202bc0570056 0x10e02b80490086 0x1402184dd0039) (w 0x117200ec05700b6 0x10e0068c7b00a6 0x1260388437009d 0x7402481f51569)) (q (w 0x14c0ad80450056 0x143400540438086 0x10e3b380428093 0x743888a1913b1) (w 0x1d9c006804302be 0x31ec6f18020809f 0x8600e802b001a 0x114027855513b5))))) (q (q (q (q (w 0x1d9c006804302be 0x13e6f18a408087 0x42026c0430099 0x46022802b00e2) (w 0x3adc3628c690fed 0xf5c19c88a907e6 0x96c12f826506fe 0x34e40088a490386)) (q (w 0x1c441b589eb1bc6 0x198c0388043003a 0xac02680c1086e 0x2922008c00d008a) (w 0x74006803b1bc6 0xee01586630086 0x14e0fa8ab513d5 0xec4f5808d14c9))) (q (q (w 0x11840b4804300a6 0x134002800d003a 0x27ac6f180188077 0x10c00e800d0033) (w 0x97c6ad8cbe80a7 0x3c02982330386 0x30421b866300e2 0x3e022802b009a)) (q (w 0x41c00c8d0d0385 0xe941d7800f0226 0x10c01d80110762 0x304006801d00e2) (w 0x3e022802b009a 0x10dc0078413009d 0xac022800d009a 0x10c505400f803a)))) (q (q (q (w 0x28644ed400f801e 0x1c44007815f13b2 0x82007c00d003a 0x114297802b09ea) (w 0x10c0068055001e 0x92007c04508b6 0x3400f875f02c2 0xd422d8005001e)) (q (w 0x7a002c005001e 0x8c002400d8ed6 0x3e0e78394800b 0x6ca008c5bf0141) (w 0x2df4065401980be 0x75a00ec0050006 0x1400e82090002 0x147c09980d48003))) (q (q (w 0x86413b823b008e 0x141a382030682 0x1054007401d93d2 0x14014400f8d5a) (w 0x298200fc005068e 0x5fa010c02305ea 0x7c065856b0e1e 0xbd4065401f8042)) (q (w 0x159c6c38962804b 0x1b8c13181b703b6 0xb2c18a86cb139e 0x81c1c280b70496) (w 0x251437b86ff04fa 0x1d145878a4f0022 0x2c3453185c5017e 0x148c356800f05de)))))) (q (q (q (q (q (w 0x1400d8a1b00e2 0x8401180011242 0x66858025003e 0x3e0118a6101d2) (w 0xc200ecdd70039 0x6c3408a1d19fa 0x4007803918f6 0x40b0401d803a)) (q (w 0x298a000c01d001e 0x14097400f8046 0x8c6588000803b 0x86402380d4803f) (w 0x80c1a0823b04ee 0x760028347003a 0x45d782f5003d 0x963b580008043))) (q (q (w 0x94000801d10d9 0x125418e8dfa803b 0x400d8681003a 0x6e0108025003e) (w 0x600d8bc30001 0x60008de3003d 0x8c490800313cd 0xba00dc0050512)) (q (w 0x4141873f0b0a 0x5c414489e71af6 0x293a00ec0230036 0xafc115834705aa) (w 0x7e00280010b26 0xa244f3873f1af5 0x7c6bd40218046 0xa244f380211436)))) (q (q (q (w 0x744a287f5040e 0x4515801b02e2 0x245200dc023139e 0x383c01a401d988e) (w 0x1a1c0d3801d00e6 0x140e9871b0002 0x74c0008292803b 0x7600d8005003a)) (q (w 0x7e000876b004d 0x7400f85550019 0x6c3408c4d03ae 0x24943af801c801b) (w 0x1d9c04f400d801a 0x44ed8a2d0e4e 0xe200ec46102be 0x6c00e80730e4e))) (q (q (w 0x41498a2c803b 0x1cc7058038803f 0x6c00e8681003e 0x74197801a803b) (w 0x1c8c3878dea803b 0x5c4340801d003f 0x36000801b001a 0xd8200dc0730071)) (q (w 0x14289401d800a 0x9600283628043 0x50a013c00506d1 0x141a44029800a) (w 0xbe00285328057 0x156201ac0050a79 0x142bd403b800a 0x4e00280128087))))) (q (q (q (q (w 0x1712022c005082d 0x142e44047800a 0x13e00285d4809b 0x162a029c0050685) (w 0x140254055800a 0xce00280328097 0x160a02bc00503a5 0x140584059800a)) (q (w 0x17e002812a80b7 0x4f2030c0050b29 0x140d74063800a 0xe002800280cf) (w 0x8fa035c005026d 0x140ea406d800a 0x1de002807a80e7 0x352002c00500c9))) (q (q (w 0x6c141406380c6 0x1dc00640658aae 0x38c284804880ef 0xf601e82888093) (w 0xcc529816f14c5 0x417c8077001a 0x40cc85568067 0xd4a03bc761007a)) (q (w 0x378c01e80770066 0x59401d4033801a 0x28e402587170042 0xcc006802313ce) (w 0x28ac3af80648043 0x842a780010046 0x60068de3001e 0x3602a804501a9)))) (q (q (q (w 0x354010c06d004d 0x204122809c804f 0xac002800c8067 0x3540148020800b) (w 0x93c04e400d80aa 0x2c3c00e40218102 0xc5c45380730d6a 0xa602f8062803b)) (q (w 0x2c03685070871 0x2cbc3c0823b01e2 0x13c01f83410302 0x8bc245403b8002) (w 0x20422780210066 0x40c08341000e 0xce01185048043 0x2d2c41a865b04b9))) (q (q (w 0x1e9c3d68a4f14ea 0x1bdc0ba86550f52 0x21242f28bc70d96 0x168c65288590e8e) (w 0x295450185a10b56 0x7d439e80031242 0x2cbc00584d500b2 0x452284090f02)) (q (w 0x196c04d8474807b 0x1ec4021883302ea 0x182443f887510ee 0x248401b8455007a) (w 0x135402c81f50006 0x140c3c08b2f0016 0x291420482a311f6 0x451c80471456))))))) (q (q (q (q (q (w 0x2c01480268017 0x258c04c8a1b0bbe 0x13c16e82a30076 0x8c4908a39008e) (w 0x2e06580330006 0x16fc2dc850910dd 0xb9402440118022 0x1d1c3a583070e6e)) (q (w 0x1c03c801110b2 0xd04002800d02e6 0x39a002c01d062e 0x84373806d01a2) (w 0x23c28780870dca 0x390a003c3410302 0x136c0cd819709fe 0x774304805d00d2))) (q (q (w 0x1f0443a817503c2 0x331c42d8ae30f62 0x16bc3fa80071436 0x8842ef80051456) (w 0x7402c83b512c6 0x2c4a28207062e 0x28e45228a551406 0x32c00180231242)) (q (w 0x248400980010066 0x406580030046 0xe2003c167000b 0x1e00380050ebe) (w 0x45be80131739 0x12005c005000e 0x2d1403a400d9a16 0x29d402182810b42)))) (q (q (q (w 0x102446e8e871062 0x246448d82a30cba 0xc0af8c7b122a 0x4600080130002) (w 0x2efc6be811b07ed 0x1a9c140888f167e 0x182427c84ff0dc6 0x1af45bf89030bbe)) (q (w 0x3a1c00c865311ba 0x21dc4188895002a 0x16c035804303ea 0x24743af805700b2) (w 0xc48c84090cba 0x15a00ac0010b5e 0xadc11040198ebe 0x242c0308051156a))) (q (q (w 0x245448d8901002a 0x44001815f18f6 0x14003800d0016 0x2e00080070026) (w 0x1c6c0378013122d 0x4002800b000e 0x582003c1a5000b 0x3044002800b8a9e)) (q (w 0x2ea2006c75f000e 0x2c00c40118d1a 0x2e8c29f80248017 0x24c08f8d4a802b) (w 0x183432d8e690682 0x291c5288031086e 0xdac63d854f02c2 0x57c00285d70002))))) (q (q (q (q (w 0x663af800d000e 0x1bf4388801513a1 0x560c7813b0126 0x271c15c853f005d) (w 0x5e0008a47002e 0xbc633810318e1 0x3340fa83d312ca 0xc40158711156a)) (q (w 0x153c00b816114a2 0x540388c7b0bae 0x1472005c00b02be 0x153c00d800b005a) (w 0x1c0af84610006 0x1d7c00c8005001a 0x63a003c00f000b 0x140048007009a))) (q (q (w 0x2c0b3801a8017 0x144f5876b000e 0x341a78006801b 0x1c049801e802b) (w 0x14bc00a800d0006 0x2fec507400b8016 0x3a006c2f9122a 0x144928a1f0022)) (q (w 0x57c0ac400d801a 0x34009802314c6 0x3600080050016 0x8c531857900cd) (w 0x14004892500a6 0x4422d80128023 0x3a008c0010016 0x2494009804118f6)))) (q (q (w 0x274c00889eb0006 0x2c002800108c2 0x140068009006a 0xc0028a2e8007) (w 0x4c5be89248007 0x400580050a9e 0x141358009800e 0x28f2005c00513d6)) (q (w 0x287a004c0050012 0xe002800301fa 0x294a006cc7b000d 0x340048a490006) (w 0x1c1a78001000a 0x16 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h28 h44 h48 h58 h59 h64 h81 h92 h94 h112 h120 h122 h127
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755963 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u48 Z786 48),Z4091,(R u48 Z786 48),(R u48 Z786 48)⟩,(R u101 (R u65 Z1704 65) 101),(R u64 (R u48 Z2449 48) 64)⟩,⟨⟨Z177,Z3767,Z177,Z177⟩,Z981,Z1858,(R u120 Z2684 120)⟩,⟨⟨Z455,Z3918,Z455,Z455⟩,(R u85 Z1159 85),(R u48 Z2026 48),(R u121 Z2940 121)⟩,⟨⟨Z596,Z4013,Z596,Z596⟩,(R Z1390 u92 92),(R Z2272 u112 112),Z3329⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z825 u112 112),Z4114,(R Z825 u112 112),(R Z825 u112 112)⟩,Z1753,(R Z2565 u58 58)⟩,⟨⟨Z264,Z3811,Z264,Z264⟩,(R Z1015 u28 28),(R u37 Z1882 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z480,Z3937,Z480,Z480⟩,(R u120 Z1217 120),Z2086,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R Z643 u5 5),Z4034,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1501,Z2329,Z3403⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3666,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z921,Z4142,Z921,Z921⟩,Z1787,(R Z2616 u59 59)⟩,⟨⟨Z332,Z3861,Z332,Z332⟩,(R u21 Z1057 21),(R u37 Z1913 37),Z2824⟩,⟨⟨Z504,Z3955,Z504,Z504⟩,(R u57 Z1248 57),Z2158,Z3192⟩,⟨⟨Z694,Z4053,Z694,Z694⟩,Z1569,Z2373,Z3467⟩⟩,⟨⟨⟨Z152,Z3719,Z152,Z152⟩,⟨Z944,Z4165,Z944,Z944⟩,Z1818,Z2656⟩,⟨⟨Z400,Z3897,Z400,Z400⟩,(R u85 Z1108 85),(R u37 Z1971 37),(R u120 Z2908 120)⟩,⟨⟨Z556,Z3976,Z556,Z556⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2219,(R u64 Z3268 64)⟩,⟨⟨(R Z749 u11 11),Z4072,(R Z749 u11 11),(R Z749 u11 11)⟩,Z1609,Z2394,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u48 Z792 48),Z4100,(R u48 Z792 48),(R u48 Z792 48)⟩,Z1726,(R u48 (R Z2457 u44 44) 48)⟩,⟨⟨Z182,Z3776,Z182,Z182⟩,(R Z985 u81 81),Z1866,Z2688⟩,⟨⟨Z463,Z3923,Z463,Z463⟩,(R u85 Z1170 85),(R u120 Z2047 120),(R u121 Z2944 121)⟩,⟨⟨Z609,Z4019,Z609,Z609⟩,Z1447,(R u37 Z2285 37),Z3335⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3644,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4119,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1758,Z2583⟩,⟨⟨Z287,Z3820,Z287,Z287⟩,Z1031,(R u101 Z1890 101),Z2770⟩,⟨⟨Z489,Z3941,Z489,Z489⟩,(R u120 Z1221 120),(R u121 Z2102 121),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z648,Z4038,Z648,Z648⟩,Z1512,Z2335,Z3433⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3690,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z925,(R Z4147 u127 127),Z925,Z925⟩,Z1797,Z2639⟩,⟨⟨Z336,Z3866,Z336,Z336⟩,(R u85 Z1066 85),(R u101 Z1936 101),(R u120 Z2839 120)⟩,⟨⟨Z510,(R Z3960 u127 127),Z510,Z510⟩,(R u121 Z1265 121),(R Z2167 u122 122),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z706,Z4058,Z706,Z706⟩,Z1575,(R Z2377 u112 112),Z3493⟩⟩,⟨⟨⟨Z156,Z3733,Z156,Z156⟩,Z956,Z1824,Z2663⟩,⟨⟨Z405,Z3903,Z405,Z405⟩,Z1129,(R u101 Z1986 101),(R u57 Z2923 57)⟩,⟨⟨Z560,Z3981,Z560,Z560⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2251,(R u64 (R u48 Z3276 48) 64)⟩,⟨⟨Z759,Z4077,Z759,Z759⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2408,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3606,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z805,Z4104,Z805,Z805⟩,Z1730,(R u121 Z2516 121)⟩,⟨⟨Z187,Z3783,Z187,Z187⟩,Z992,Z1870,(R u120 Z2692 120)⟩,⟨⟨Z472,Z3927,Z472,Z472⟩,Z1187,(R Z2059 u112 112),(R u121 Z3029 121)⟩,⟨⟨(R Z616 u92 92),Z4023,(R Z616 u92 92),(R Z616 u92 92)⟩,(R u21 Z1461 21),(R u101 Z2304 101),Z3351⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3653,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z897,Z4125,Z897,Z897⟩,Z1765,(R Z2591 u122 122)⟩,⟨⟨(R Z296 u69 69),Z3830,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1039 u92 92),(R u101 Z1898 101),(R u120 Z2792 120)⟩,⟨⟨Z496,Z3946,Z496,Z496⟩,Z1225,Z2135,(R u57 Z3112 57)⟩,⟨⟨(R Z669 u69 69),Z4043,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1519,(R u48 Z2344 48),Z3439⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3707,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z930 u81 81),Z4152,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1801,Z2644⟩,⟨⟨(R Z352 u69 69),Z3880,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1078 21),(R u101 Z1940 101),(R u120 Z2888 120)⟩,⟨⟨Z545,Z3965,Z545,Z545⟩,(R u121 Z1277 121),(R (R Z2191 u44 44) u59 59),(R u64 Z3219 64)⟩,⟨⟨(R Z720 u94 94),Z4063,(R Z720 u94 94),(R Z720 u94 94)⟩,Z1584,(R u48 Z2385 48),Z3501⟩⟩,⟨⟨⟨Z161,Z3756,Z161,Z161⟩,Z967,Z1834,Z2676⟩,⟨⟨(R u1 Z415 1),Z3908,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1133 21),(R u101 Z1998 101),(R u57 Z2927 57)⟩,⟨⟨Z565,Z3990,Z565,Z565⟩,(R (R (R Z1364 u11 11) u28 28) u59 59),Z2258,Z3318⟩,⟨⟨Z772,Z4081,Z772,Z772⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z2432 u112 112) u127 127),Z3548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3612,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z814,Z4109,Z814,Z814⟩,Z1735,Z2557⟩,⟨⟨Z258,Z3789,Z258,Z258⟩,(R Z1010 u28 28),(R u37 Z1876 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z476,Z3932,Z476,Z476⟩,(R Z1206 u56 56),(R u57 Z2074 57),(R Z3050 u127 127)⟩,⟨⟨Z621,Z4028,Z621,Z621⟩,(R u85 Z1487 85),(R u101 Z2317 101),Z3388⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3660,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z903,Z4130,Z903,Z903⟩,Z1774,Z2598⟩,⟨⟨Z309,Z3841,Z309,Z309⟩,(R u21 Z1048 21),(R u37 Z1908 37),Z2797⟩,⟨⟨Z500,Z3950,Z500,Z500⟩,Z1235,(R (R Z2141 u44 44) u58 58),(R u121 Z3138 121)⟩,⟨⟨Z678,(R Z4049 u127 127),Z678,Z678⟩,Z1558,Z2361,Z3458⟩⟩,⟨⟨⟨Z147,Z3713,Z147,Z147⟩,⟨(R Z934 u81 81),Z4158,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1812,Z2649⟩,⟨⟨Z375,Z3885,Z375,Z375⟩,(R u21 Z1085 21),(R u37 Z1961 37),(R u120 Z2898 120)⟩,⟨⟨Z550,Z3970,Z550,Z550⟩,(R (R Z1310 u28 28) u58 58),Z2205,Z3231⟩,⟨⟨Z734,Z4067,Z734,Z734⟩,Z1596,(R u48 Z2389 48),Z3510⟩⟩,⟨⟨⟨Z173,Z3761,Z173,Z173⟩,Z971,(R Z1843 u44 44),(R u120 Z2680 120)⟩,⟨⟨(R u65 Z437 65),Z3913,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1144 21),Z2011,(R u121 Z2936 121)⟩,⟨⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z4001,(R (R (R Z589 u11 11) u28 28) u44 44),(R (R (R Z589 u11 11) u28 28) u44 44)⟩,Z1378,Z2265,Z3323⟩,⟨⟨Z779,Z4087,Z779,Z779⟩,(R u37 (R u1 Z1678 1) 37),(R u48 Z2439 48),Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3574,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z788,Z4097,Z788,Z788⟩,Z1712,(R u48 Z2450 48)⟩,⟨⟨Z179,Z3773,Z179,Z179⟩,Z982,Z1859,(R u120 Z2685 120)⟩,⟨⟨Z459,Z3919,Z459,Z459⟩,(R u85 Z1166 85),(R u48 Z2029 48),(R u121 Z2941 121)⟩,⟨⟨Z598,(R Z4015 u127 127),Z598,Z598⟩,(R Z1391 u92 92),(R Z2274 u112 112),Z3331⟩⟩,⟨⟨⟨Z61,Z3635,Z61,Z61⟩,⟨(R u21 (R u1 Z836 1) 21),Z4116,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1754,(R Z2567 u58 58)⟩,⟨⟨(R Z270 u5 5),Z3813,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1018,(R u37 Z1885 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z484,Z3938,Z484,Z484⟩,(R u120 Z1218 120),(R u121 Z2093 121),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨(R Z644 u5 5),Z4035,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1506,(R u48 Z2330 48),Z3412⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3668,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z922,Z4143,Z922,Z922⟩,Z1788,(R Z2618 u59 59)⟩,⟨⟨Z333,Z3862,Z333,Z333⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1932 101),(R Z2829 u56 56)⟩,⟨⟨Z505,Z3956,Z505,Z505⟩,(R u57 Z1251 57),Z2161,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z695,Z4054,Z695,Z695⟩,Z1570,Z2374,Z3488⟩⟩,⟨⟨⟨Z153,Z3721,Z153,Z153⟩,⟨Z945,(R Z4166 u127 127),Z945,Z945⟩,Z1819,Z2657⟩,⟨⟨Z402,Z3900,Z402,Z402⟩,(R u85 Z1109 85),(R u37 Z1972 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z557,Z3978,Z557,Z557⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2220,(R u64 (R u48 Z3270 48) 64)⟩,⟨⟨Z751,Z4073,Z751,Z751⟩,(R u64 Z1610 64),Z2395,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u48 Z793 48),(R Z4101 u127 127),(R u48 Z793 48),(R u48 Z793 48)⟩,Z1727,Z2488⟩,⟨⟨Z183,Z3778,Z183,Z183⟩,(R Z988 u81 81),Z1867,Z2689⟩,⟨⟨Z465,Z3924,Z465,Z465⟩,(R u85 Z1171 85),(R u120 Z2049 120),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z613,Z4020,Z613,Z613⟩,(R u21 Z1449 21),(R u37 Z2287 37),Z3337⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3645,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z883,Z4121,Z883,Z883⟩,Z1760,Z2586⟩,⟨⟨Z288,Z3823,Z288,Z288⟩,(R Z1036 u92 92),(R u101 Z1891 101),(R Z2777 u56 56)⟩,⟨⟨Z491,Z3943,Z491,Z491⟩,Z1222,(R u121 Z2106 121),Z3105⟩,⟨⟨Z654,Z4039,Z654,Z654⟩,Z1513,(R u48 Z2340 48),Z3434⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3691,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z927,Z4148,Z927,Z927⟩,Z1798,Z2641⟩,⟨⟨Z344,Z3868,Z344,Z344⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1937 101),(R u120 Z2842 120)⟩,⟨⟨Z541,Z3961,Z541,Z541⟩,(R u121 Z1268 121),(R Z2168 u122 122),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨Z710,Z4059,Z710,Z710⟩,Z1577,(R Z2379 u112 112),Z3495⟩⟩,⟨⟨⟨Z158,Z3746,Z158,Z158⟩,Z957,Z1825,Z2667⟩,⟨⟨Z406,Z3904,Z406,Z406⟩,(R u21 Z1130 21),(R u101 Z1987 101),(R u57 Z2924 57)⟩,⟨⟨Z561,Z3983,Z561,Z561⟩,Z1341,Z2252,(R u64 (R u48 Z3280 48) 64)⟩,⟨⟨Z761,(R Z4078 u127 127),Z761,Z761⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2421,Z3545⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3608,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z806,Z4106,Z806,Z806⟩,Z1731,(R Z2537 u81 81)⟩,⟨⟨Z188,Z3784,Z188,Z188⟩,Z993,(R u37 Z1873 37),Z2693⟩,⟨⟨Z473,Z3928,Z473,Z473⟩,Z1188,Z2064,(R u121 Z3039 121)⟩,⟨⟨(R Z617 u92 92),Z4024,(R Z617 u92 92),(R Z617 u92 92)⟩,(R u21 Z1462 21),(R u101 Z2311 101),Z3372⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3654,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z898,Z4126,Z898,Z898⟩,Z1770,(R Z2592 u122 122)⟩,⟨⟨(R Z298 u69 69),Z3833,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1040 u92 92),(R u101 (R Z1904 u69 69) 101),(R u120 Z2793 120)⟩,⟨⟨Z497,Z3947,Z497,Z497⟩,(R u120 Z1226 120),(R (R Z2138 u44 44) u58 58),(R u57 Z3124 57)⟩,⟨⟨(R Z670 u69 69),Z4044,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1524,(R u48 Z2345 48),Z3445⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3708,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z931 u81 81),(R Z4153 u127 127),(R Z931 u81 81),(R Z931 u81 81)⟩,Z1808,Z2645⟩,⟨⟨Z353,Z3881,Z353,Z353⟩,(R u21 Z1080 21),(R u101 Z1941 101),(R u120 Z2889 120)⟩,⟨⟨Z546,Z3966,Z546,Z546⟩,Z1288,(R (R (R Z2193 u11 11) u44 44) u59 59),(R u64 Z3220 64)⟩,⟨⟨(R Z722 u94 94),(R Z4064 u127 127),(R Z722 u94 94),(R Z722 u94 94)⟩,Z1585,(R u48 Z2386 48),Z3505⟩⟩,⟨⟨⟨Z163,Z3758,Z163,Z163⟩,Z968,(R Z1839 u44 44),Z2677⟩,⟨⟨(R u1 Z424 1),Z3910,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u21 Z1140 21),(R u101 Z1999 101),(R u57 Z2928 57)⟩,⟨⟨Z576,Z3993,Z576,Z576⟩,(R (R (R Z1365 u11 11) u28 28) u59 59),Z2259,Z3319⟩,⟨⟨Z775,Z4082,Z775,Z775⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2433 u112 112) u127 127),Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3613,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z815,Z4111,Z815,Z815⟩,Z1749,Z2560⟩,⟨⟨Z259,Z3791,Z259,Z259⟩,(R Z1011 u28 28),(R u37 Z1878 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z477,Z3933,Z477,Z477⟩,Z1213,(R u57 Z2076 57),Z3052⟩,⟨⟨Z622,Z4031,Z622,Z622⟩,(R u85 Z1488 85),(R u101 Z2320 101),Z3390⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3661,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z906,Z4131,Z906,Z906⟩,Z1775,Z2601⟩,⟨⟨(R Z323 u5 5),Z3854,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1049 21),(R u37 Z1910 37),Z2804⟩,⟨⟨Z501,Z3951,Z501,Z501⟩,(R u57 Z1239 57),(R (R Z2143 u44 44) u58 58),(R u121 Z3150 121)⟩,⟨⟨Z681,Z4050,Z681,Z681⟩,Z1560,Z2362,Z3460⟩⟩,⟨⟨⟨Z149,Z3715,Z149,Z149⟩,⟨Z936,Z4159,Z936,Z936⟩,Z1813,Z2650⟩,⟨⟨Z377,Z3886,Z377,Z377⟩,(R u21 Z1086 21),(R u37 Z1962 37),(R u120 Z2901 120)⟩,⟨⟨Z551,Z3971,Z551,Z551⟩,(R (R Z1311 u28 28) u58 58),Z2206,(R Z3237 u59 59)⟩,⟨⟨(R Z746 u11 11),Z4068,(R Z746 u11 11),(R Z746 u11 11)⟩,(R Z1603 u127 127),(R u48 Z2390 48),Z3512⟩⟩,⟨⟨⟨Z174,Z3762,Z174,Z174⟩,Z972,(R Z1844 u44 44),Z2681⟩,⟨⟨(R u65 Z440 65),Z3915,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1145 21),(R u48 Z2016 48),(R u121 Z2937 121)⟩,⟨⟨(R (R (R Z590 u11 11) u28 28) u44 44),Z4003,(R (R (R Z590 u11 11) u28 28) u44 44),(R (R (R Z590 u11 11) u28 28) u44 44)⟩,Z1384,Z2269,Z3325⟩,⟨⟨(R u48 Z781 48),Z4088,(R u48 Z781 48),(R u48 Z781 48)⟩,(R u101 (R u65 Z1692 65) 101),(R u64 (R u48 Z2443 48) 64),Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3577,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z789,Z4098,Z789,Z789⟩,Z1723,(R u64 (R u48 Z2451 48) 64)⟩,⟨⟨Z180,Z3774,Z180,Z180⟩,(R Z983 u81 81),Z1862,(R u120 Z2686 120)⟩,⟨⟨Z460,Z3920,Z460,Z460⟩,(R u85 Z1168 85),(R Z2034 u56 56),(R u121 Z2942 121)⟩,⟨⟨Z602,Z4017,Z602,Z602⟩,(R Z1392 u92 92),(R Z2275 u112 112),Z3333⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4117,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1755,Z2579⟩,⟨⟨Z284,Z3816,Z284,Z284⟩,Z1019,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z486,(R Z3939 u127 127),Z486,Z486⟩,Z1219,(R u121 Z2096 121),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨Z645,Z4036,Z645,Z645⟩,Z1507,(R u48 Z2332 48),Z3417⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3670,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z923,Z4145,Z923,Z923⟩,Z1791,(R Z2619 u59 59)⟩,⟨⟨Z334,Z3863,Z334,Z334⟩,(R u85 Z1060 85),(R u101 Z1933 101),(R Z2830 u56 56)⟩,⟨⟨Z506,Z3958,Z506,Z506⟩,(R u57 Z1254 57),(R Z2164 u122 122),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨Z697,Z4055,Z697,Z697⟩,Z1571,Z2375,Z3489⟩⟩,⟨⟨⟨Z154,Z3722,Z154,Z154⟩,⟨Z946,(R Z4167 u127 127),Z946,Z946⟩,Z1821,Z2661⟩,⟨⟨Z403,Z3901,Z403,Z403⟩,(R u85 Z1112 85),(R u37 Z1974 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z558,Z3979,Z558,Z558⟩,(R (R Z1338 u92 92) u122 122),Z2221,(R u64 Z3271 64)⟩,⟨⟨Z755,Z4074,Z755,Z755⟩,Z1640,Z2399,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3598,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u48 Z795 48),(R Z4102 u127 127),(R u48 Z795 48),(R u48 Z795 48)⟩,Z1728,(R u57 Z2490 57)⟩,⟨⟨Z184,Z3780,Z184,Z184⟩,Z989,Z1868,(R u120 Z2690 120)⟩,⟨⟨Z469,Z3925,Z469,Z469⟩,Z1180,(R u120 Z2053 120),(R u121 Z3027 121)⟩,⟨⟨(R Z614 u92 92),Z4021,(R Z614 u92 92),(R Z614 u92 92)⟩,(R u21 Z1452 21),(R u37 Z2291 37),Z3339⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z894,Z4122,Z894,Z894⟩,Z1761,(R Z2588 u122 122)⟩,⟨⟨Z289,Z3824,Z289,Z289⟩,(R Z1037 u92 92),(R u101 Z1894 101),(R u120 Z2790 120)⟩,⟨⟨Z492,Z3944,Z492,Z492⟩,(R u120 Z1223 120),(R u121 Z2109 121),(R u57 Z3106 57)⟩,⟨⟨(R Z666 u69 69),Z4040,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1517,(R u48 Z2341 48),Z3436⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3696,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z928,Z4149,Z928,Z928⟩,Z1799,Z2642⟩,⟨⟨Z345,Z3871,Z345,Z345⟩,Z1076,(R u101 Z1938 101),Z2851⟩,⟨⟨Z542,Z3963,Z542,Z542⟩,(R u121 Z1271 121),(R Z2169 u122 122),(R u64 Z3213 64)⟩,⟨⟨Z712,Z4060,Z712,Z712⟩,Z1580,Z2382,Z3496⟩⟩,⟨⟨⟨Z159,Z3752,Z159,Z159⟩,Z959,Z1828,(R u120 Z2674 120)⟩,⟨⟨(R u1 Z411 1),Z3906,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1131 21),(R u101 Z1995 101),(R u57 Z2925 57)⟩,⟨⟨Z563,Z3985,Z563,Z563⟩,Z1352,Z2253,(R u64 (R u48 Z3283 48) 64)⟩,⟨⟨Z765,Z4079,Z765,Z765⟩,(R (R Z1656 u94 94) u128 128),Z2426,Z3546⟩⟩⟩,⟨⟨⟨⟨Z35,Z3609,Z35,Z35⟩,⟨Z809,Z4107,Z809,Z809⟩,Z1732,Z2541⟩,⟨⟨Z190,Z3786,Z190,Z190⟩,Z995,(R u37 Z1874 37),Z2697⟩,⟨⟨Z474,Z3929,Z474,Z474⟩,Z1193,(R u57 Z2067 57),(R u121 Z3040 121)⟩,⟨⟨Z618,Z4026,Z618,Z618⟩,Z1470,(R u101 Z2313 101),Z3380⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3656,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z899,Z4127,Z899,Z899⟩,Z1771,(R Z2593 u122 122)⟩,⟨⟨Z305,Z3835,Z305,Z305⟩,(R Z1041 u92 92),(R u37 Z1906 37),(R u120 Z2794 120)⟩,⟨⟨Z498,Z3948,Z498,Z498⟩,(R u120 Z1227 120),(R Z2139 u44 44),Z3129⟩,⟨⟨Z671,Z4047,Z671,Z671⟩,Z1553,Z2348,Z3452⟩⟩,⟨⟨⟨Z139,Z3710,Z139,Z139⟩,⟨(R Z932 u81 81),Z4156,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1809,Z2646⟩,⟨⟨Z370,Z3882,Z370,Z370⟩,(R u21 Z1081 21),Z1958,(R u120 Z2895 120)⟩,⟨⟨Z547,Z3968,Z547,Z547⟩,Z1296,(R (R (R Z2194 u11 11) u44 44) u59 59),(R u64 Z3221 64)⟩,⟨⟨(R Z723 u94 94),Z4065,(R Z723 u94 94),(R Z723 u94 94)⟩,Z1587,(R u48 Z2387 48),Z3508⟩⟩,⟨⟨⟨Z164,Z3759,Z164,Z164⟩,Z969,(R Z1840 u44 44),(R u120 Z2678 120)⟩,⟨⟨(R Z429 u11 11),Z3911,(R Z429 u11 11),(R Z429 u11 11)⟩,(R u21 Z1142 21),(R u101 Z2000 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R (R Z587 u11 11) u44 44),Z3995,(R (R Z587 u11 11) u44 44),(R (R Z587 u11 11) u44 44)⟩,(R (R (R Z1366 u11 11) u28 28) u59 59),Z2263,Z3321⟩,⟨⟨Z777,Z4083,Z777,Z777⟩,(R u37 (R u1 Z1672 1) 37),(R u48 Z2437 48),Z3559⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3620,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z817,Z4112,Z817,Z817⟩,Z1750,(R Z2562 u58 58)⟩,⟨⟨Z261,Z3792,Z261,Z261⟩,(R Z1013 u28 28),(R u37 Z1879 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z478,Z3934,Z478,Z478⟩,(R u120 Z1215 120),(R u57 Z2080 57),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z625,Z4032,Z625,Z625⟩,(R u85 Z1493 85),(R u101 Z2322 101),Z3395⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3663,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z908,(R Z4132 u127 127),Z908,Z908⟩,Z1782,Z2604⟩,⟨⟨(R Z326 u5 5),Z3858,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1050 21),(R u37 Z1911 37),Z2806⟩,⟨⟨Z502,Z3953,Z502,Z502⟩,(R u57 Z1242 57),Z2154,Z3158⟩,⟨⟨Z687,Z4051,Z687,Z687⟩,Z1565,Z2365,Z3463⟩⟩,⟨⟨⟨Z150,Z3716,Z150,Z150⟩,⟨Z941,(R Z4160 u127 127),Z941,Z941⟩,Z1814,Z2651⟩,⟨⟨Z378,Z3895,Z378,Z378⟩,(R u85 Z1103 85),(R u37 Z1969 37),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z554,Z3973,Z554,Z554⟩,(R (R Z1312 u28 28) u58 58),Z2217,(R u64 Z3265 64)⟩,⟨⟨(R Z747 u11 11),Z4069,(R Z747 u11 11),(R Z747 u11 11)⟩,(R Z1605 u127 127),(R u48 Z2391 48),Z3515⟩⟩,⟨⟨⟨Z175,Z3763,Z175,Z175⟩,Z979,Z1851,Z2682⟩,⟨⟨(R u65 Z441 65),Z3916,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1156 85),(R u48 Z2020 48),(R u121 Z2938 121)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4006,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R Z1388 u92 92),(R Z2270 u112 112),Z3327⟩,⟨⟨Z782,Z4089,Z782,Z782⟩,(R u101 (R u65 Z1698 65) 101),(R u48 Z2444 48),Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3578,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u48 Z790 48),Z4099,(R u48 Z790 48),(R u48 Z790 48)⟩,Z1724,(R u64 (R u48 Z2455 48) 64)⟩,⟨⟨Z181,Z3775,Z181,Z181⟩,(R Z984 u81 81),Z1865,Z2687⟩,⟨⟨Z462,Z3922,Z462,Z462⟩,(R u85 Z1169 85),(R u120 Z2043 120),(R u121 Z2943 121)⟩,⟨⟨Z604,Z4018,Z604,Z604⟩,Z1393,(R u37 Z2278 37),Z3334⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4118,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1757,Z2580⟩,⟨⟨Z285,Z3817,Z285,Z285⟩,Z1028,(R u101 Z1889 101),Z2753⟩,⟨⟨Z488,Z3940,Z488,Z488⟩,Z1220,(R u121 Z2100 121),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z647,Z4037,Z647,Z647⟩,Z1511,(R u48 Z2333 48),Z3432⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3689,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z924,Z4146,Z924,Z924⟩,Z1796,Z2630⟩,⟨⟨Z335,Z3864,Z335,Z335⟩,(R u85 Z1062 85),(R u101 Z1934 101),(R u120 Z2838 120)⟩,⟨⟨Z507,Z3959,Z507,Z507⟩,Z1256,(R Z2166 u122 122),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨Z701,Z4057,Z701,Z701⟩,Z1572,(R Z2376 u112 112),Z3491⟩⟩,⟨⟨⟨Z155,Z3724,Z155,Z155⟩,Z954,Z1822,Z2662⟩,⟨⟨Z404,Z3902,Z404,Z404⟩,(R Z1128 u94 94),(R u101 Z1985 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z559,(R Z3980 u127 127),Z559,Z559⟩,(R (R Z1339 u94 94) u122 122),Z2222,(R u64 (R u48 Z3274 48) 64)⟩,⟨⟨Z757,Z4076,Z757,Z757⟩,(R (R Z1653 u92 92) u94 94),Z2401,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3602,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u48 Z796 48),Z4103,(R u48 Z796 48),(R u48 Z796 48)⟩,Z1729,Z2511⟩,⟨⟨Z186,Z3782,Z186,Z186⟩,Z990,Z1869,(R u120 Z2691 120)⟩,⟨⟨Z471,Z3926,Z471,Z471⟩,Z1182,(R u120 Z2056 120),(R u121 Z3028 121)⟩,⟨⟨(R Z615 u92 92),Z4022,(R Z615 u92 92),(R Z615 u92 92)⟩,(R u21 Z1456 21),Z2299,Z3341⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3652,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z896,(R Z4123 u127 127),Z896,Z896⟩,Z1763,(R Z2589 u122 122)⟩,⟨⟨(R Z295 u69 69),Z3825,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1038,(R u101 Z1895 101),(R u120 Z2791 120)⟩,⟨⟨Z495,Z3945,Z495,Z495⟩,(R u120 Z1224 120),Z2117,(R u57 Z3111 57)⟩,⟨⟨(R Z668 u69 69),Z4042,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1518,(R u48 Z2342 48),Z3437⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3703,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z929,Z4151,Z929,Z929⟩,Z1800,Z2643⟩,⟨⟨Z346,Z3875,Z346,Z346⟩,(R u21 Z1077 21),(R u101 Z1939 101),(R Z2858 u127 127)⟩,⟨⟨Z543,Z3964,Z543,Z543⟩,(R u121 Z1274 121),Z2170,(R u64 Z3214 64)⟩,⟨⟨(R Z718 u94 94),Z4062,(R Z718 u94 94),(R Z718 u94 94)⟩,Z1582,(R u48 Z2383 48),Z3500⟩⟩,⟨⟨⟨Z160,Z3754,Z160,Z160⟩,Z962,Z1830,Z2675⟩,⟨⟨(R u1 Z414 1),Z3907,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u21 Z1132 21),(R u101 Z1996 101),(R u57 Z2926 57)⟩,⟨⟨Z564,Z3987,Z564,Z564⟩,(R (R Z1363 u28 28) u59 59),Z2257,Z3317⟩,⟨⟨Z771,Z4080,Z771,Z771⟩,(R (R Z1657 u92 92) u128 128),(R (R Z2431 u112 112) u127 127),Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3610,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z811,Z4108,Z811,Z811⟩,Z1734,Z2551⟩,⟨⟨Z191,Z3787,Z191,Z191⟩,Z1001,(R u37 Z1875 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z475,Z3930,Z475,Z475⟩,Z1194,(R u57 Z2070 57),(R u121 Z3041 121)⟩,⟨⟨Z619,Z4027,Z619,Z619⟩,(R u85 Z1484 85),(R u101 Z2316 101),Z3384⟩⟩,⟨⟨⟨Z88,Z3658,Z88,Z88⟩,⟨Z901,Z4128,Z901,Z901⟩,Z1773,Z2594⟩,⟨⟨Z308,Z3840,Z308,Z308⟩,(R u21 Z1046 21),(R u37 Z1907 37),(R u120 Z2795 120)⟩,⟨⟨Z499,Z3949,Z499,Z499⟩,(R u120 Z1228 120),(R (R Z2140 u44 44) u58 58),(R u121 Z3137 121)⟩,⟨⟨Z677,Z4048,Z677,Z677⟩,Z1554,Z2354,Z3454⟩⟩,⟨⟨⟨Z141,Z3712,Z141,Z141⟩,⟨(R Z933 u81 81),Z4157,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1811,Z2647⟩,⟨⟨Z374,Z3883,Z374,Z374⟩,(R u21 Z1083 21),(R u37 Z1959 37),(R u120 Z2897 120)⟩,⟨⟨Z548,Z3969,Z548,Z548⟩,Z1305,(R (R (R Z2195 u11 11) u44 44) u59 59),Z3227⟩,⟨⟨Z724,Z4066,Z724,Z724⟩,Z1591,(R u48 Z2388 48),Z3509⟩⟩,⟨⟨⟨Z172,Z3760,Z172,Z172⟩,Z970,(R Z1842 u44 44),(R u120 Z2679 120)⟩,⟨⟨(R u65 Z434 65),Z3912,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1143 21),Z2009,(R u121 Z2935 121)⟩,⟨⟨(R (R (R Z588 u11 11) u28 28) u44 44),Z3997,(R (R (R Z588 u11 11) u28 28) u44 44),(R (R (R Z588 u11 11) u28 28) u44 44)⟩,(R (R Z1367 u11 11) u59 59),Z2264,Z3322⟩,⟨⟨Z778,Z4084,Z778,Z778⟩,(R u37 (R u1 Z1677 1) 37),(R u64 (R u48 Z2438 48) 64),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3632,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z820,(R Z4113 u127 127),Z820,Z820⟩,Z1752,(R Z2563 u58 58)⟩,⟨⟨Z262,Z3810,Z262,Z262⟩,(R Z1014 u28 28),(R u37 Z1880 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z479,Z3935,Z479,Z479⟩,Z1216,(R u57 Z2083 57),Z3086⟩,⟨⟨Z630,(R Z4033 u127 127),Z630,Z630⟩,(R Z1496 u94 94),Z2325,Z3399⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3665,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z920,Z4141,Z920,Z920⟩,Z1785,(R Z2615 u59 59)⟩,⟨⟨Z331,Z3859,Z331,Z331⟩,(R u21 Z1052 21),(R u37 Z1912 37),Z2823⟩,⟨⟨Z503,Z3954,Z503,Z503⟩,(R u57 Z1245 57),Z2156,(R u64 Z3172 64)⟩,⟨⟨Z693,Z4052,Z693,Z693⟩,Z1566,Z2372,Z3465⟩⟩,⟨⟨⟨Z151,Z3718,Z151,Z151⟩,⟨Z943,(R Z4161 u127 127),Z943,Z943⟩,Z1817,Z2655⟩,⟨⟨Z397,Z3896,Z397,Z397⟩,(R u85 Z1106 85),(R u37 Z1970 37),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z555,Z3974,Z555,Z555⟩,(R (R Z1314 u28 28) u58 58),Z2218,(R u64 (R u48 Z3267 48) 64)⟩,⟨⟨Z748,Z4071,Z748,Z748⟩,Z1606,(R u48 Z2392 48),Z3517⟩⟩,⟨⟨⟨Z176,Z3764,Z176,Z176⟩,Z980,Z1855,Z2683⟩,⟨⟨(R u65 Z443 65),(R Z3917 u127 127),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1157 85),(R u48 Z2022 48),(R u121 Z2939 121)⟩,⟨⟨Z592,Z4011,Z592,Z592⟩,(R Z1389 u92 92),(R Z2271 u112 112),Z3328⟩,⟨⟨(R u48 Z784 48),Z4090,(R u48 Z784 48),(R u48 Z784 48)⟩,(R u101 (R u65 Z1703 65) 101),(R u64 (R u48 Z2445 48) 64),Z3570⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
