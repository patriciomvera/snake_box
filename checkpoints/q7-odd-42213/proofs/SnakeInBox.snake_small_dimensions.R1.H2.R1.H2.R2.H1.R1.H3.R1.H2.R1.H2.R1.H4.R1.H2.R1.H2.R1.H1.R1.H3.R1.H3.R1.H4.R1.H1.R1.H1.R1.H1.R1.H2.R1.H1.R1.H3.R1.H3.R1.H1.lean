import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2544196 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 97318457409704) (lf 140752589553824) (lf 126456051843126)) (node (lf 7674638247921714299016) (lf 69823216672815) (lf 1657385142991847472) (lf 7674638247921714299016)) (node (lf 1261025489527685128) (lf 1794255) (lf 3350935) (lf 1261025489527685128)) (node (lf 1368103) (lf 188022797295686) (lf 3539297) (lf 1368103))) (node (node (lf 2617319431) (lf 828761849185206420) (lf 127008828350631) (lf 136354475212896)) (node (lf 29138736029701) (lf 13758963909) (lf 17181909176) (lf 29138736029701)) (node (lf 981886983818403986) (lf 6376005711) (lf 3309863) (lf 981886983818403986)) (node (lf 819750800968704134) (lf 14967070875) (lf 3449251) (lf 819750800968704134))) (node (node (lf 40133852209157) (lf 855784546461073558) (lf 15638257865) (lf 40133852209157)) (node (lf 47830433718291) (lf 12027736546106405347334) (lf 139105000063164) (lf 47830433718291)) (node (lf 8191210140627843104910) (lf 53331750395977) (lf 3350935) (lf 8191210140627843104910)) (node (lf 1532077) (lf 69825364451415) (lf 126453501706256) (lf 1532077))) (node (node (lf 92919001391241) (lf 16845873339) (lf 138554371571884) (lf 92919001391241)) (node (lf 118207768879239) (lf 44535120453641) (lf 1148555359906676926) (lf 118207768879239)) (node (lf 123705863954577) (lf 941365585509941392) (lf 3359055) (lf 123705863954577)) (node (lf 11879702695) (lf 122609976598687) (lf 109961766567966) (lf 11879702695)))) (node (node (node (lf 1089541) (lf 12550856883) (lf 15906414757) (lf 1753174)) (node (lf 10134659219) (lf 140200551866551) (lf 2056371) (lf 10134659219)) (node (lf 101715094446217) (lf 6241787981) (lf 3383707) (lf 101715094446217)) (node (lf 56628540203047) (lf 122609976631495) (lf 3309933) (lf 56628540203047))) (node (node (lf 11208302727) (lf 170428463505446) (lf 1071984270166769830) (lf 139653412798566)) (node (lf 10537312403) (lf 13490495621) (lf 16980599003) (lf 10537312403)) (node (lf 88521223397525) (lf 14966989007) (lf 3506473) (lf 88521223397525)) (node (lf 10920940888539839889416) (lf 53332555702301) (lf 3187075) (lf 10920940888539839889416))) (node (node (lf 40134926016521) (lf 101717107875993) (lf 16712016073) (lf 40134926016521)) (node (lf 47830433718279) (lf 113812943986823) (lf 210015244632126) (lf 47830433718279)) (node (lf 53328528793629) (lf 53331750363153) (lf 3342663) (lf 53328528793629)) (node (lf 7315267629) (lf 123710025195735) (lf 1245208) (lf 7315267629))) (node (node (lf 95117487743109) (lf 9224227824150620029082) (lf 8523735119) (lf 95117487743109)) (node (lf 118209782145171) (lf 12101532530700077023240) (lf 141304224751841) (lf 118209782145171)) (node (lf 1351717) (lf 1794259) (lf 3473751) (lf 1351717)) (node (lf 11745419407) (lf 8265145767599913156766) (lf 139648580960286) (lf 11745419407)))) (node (node (node (lf 9463472261) (lf 1482805) (lf 129757540286628) (lf 2064508)) (node (lf 14161207443) (lf 140200551833759) (lf 137454121795762) (lf 14161207443)) (node (lf 828746454143238280) (lf 7315628109) (lf 3424537) (lf 828746454143238280)) (node (lf 96218610196615) (lf 118211594469526) (lf 3342703) (lf 96218610196615))) (node (node (lf 13355901063) (lf 101717107957927) (lf 7047274569) (lf 13355901063)) (node (lf 99516071190661) (lf 1613957) (lf 1144052860663316666) (lf 99516071190661)) (node (lf 52231030448159) (lf 13893165199) (lf 3309867) (lf 52231030448159)) (node (lf 8560118009301034123428) (lf 53332690034775) (lf 3441023) (lf 8560118009301034123428))) (node (node (lf 110510650499207) (lf 136901614280873) (lf 1117020816129196200) (lf 110510650499207)) (node (lf 47830836371463) (lf 127008023109831) (lf 141304358985967) (lf 47830836371463)) (node (lf 53328528777233) (lf 123709085573321) (lf 3490121) (lf 53328528777233)) (node (lf 12684992677) (lf 140202833862871) (lf 98966515908636) (lf 12684992677))) (node (node (lf 87420906365063) (lf 103915996946589) (lf 140203773452463) (lf 87420906365063)) (node (lf 118209782145159) (lf 936859236700815496) (lf 3162371) (lf 118209782145159)) (node (lf 99517413531813) (lf 14161584277) (lf 3277149) (lf 99517413531813)) (node (lf 8781505959783715618958) (lf 1585320401457348640) (lf 136350717116456) (lf 8781505959783715618958)))) (node (node (node (lf 11074183301) (lf 103916265447573) (lf 1612349146718330918) (lf 139651399532616)) (node (lf 15944596496403) (lf 1144019321196232862) (lf 2039929) (lf 15944596496403)) (node (lf 102815008792731) (lf 15906480325) (lf 3211553) (lf 102815008792731)) (node (lf 127004935774343) (lf 6376104027) (lf 3482023) (lf 127004935774343))) (node (node (lf 22541666164743) (lf 855785096552530086) (lf 8121032745) (lf 22541666164743)) (node (lf 12147990677) (lf 56630687899719) (lf 141304224653501) (lf 12147990677)) (node (lf 105014031999119) (lf 1712209) (lf 3424567) (lf 105014031999119)) (node (lf 8560118009301034107016) (lf 53332690001951) (lf 100065222246416) (lf 8560118009301034107016))) (node (node (lf 84122371432581) (lf 1116994424628740264) (lf 16980484301) (lf 84122371432581)) (node (lf 87421443301511) (lf 1035945575865450695) (lf 1153061709118554334) (lf 87421443301511)) (node (lf 88521357631633) (lf 114912724066449) (lf 3244363) (lf 88521357631633)) (node (lf 1433647) (lf 140202699612375) (lf 123155772080156) (lf 1433647))) (node (node (lf 96217938911367) (lf 851282596235411612) (lf 131407076245678) (lf 96217938911367)) (node (lf 13745439023113) (lf 647245) (lf 3252619) (lf 13745439023113)) (node (lf 11342749829) (lf 14094467220) (lf 3440993) (lf 11342749829)) (node (lf 3288670225) (lf 123709957996704) (lf 139650057355316) (lf 3288670225))))) (node (node (node (node (lf 1106053) (lf 12282405043) (lf 1892579) (lf 138550679928886)) (node (lf 7674638256168252850316) (lf 69823216672799) (lf 1657384043480219696) (lf 7674638256168252850316)) (node (lf 1261025489527668744) (lf 14631420108) (lf 3449251) (lf 1261025489527668744)) (node (lf 30239724216359) (lf 188022797295638) (lf 3359079) (lf 30239724216359))) (node (node (lf 4764803079) (lf 846776247694688404) (lf 1071984270166999238) (lf 138553498501216)) (node (lf 10182836931262867980292) (lf 112713432342661) (lf 16712007864) (lf 10182836931262867980292)) (node (lf 1286173) (lf 5302181903) (lf 3375401) (lf 1286173)) (node (lf 1035923583082487942) (lf 16846119067) (lf 3473785) (lf 1035923583082487942))) (node (node (lf 40134925950981) (lf 101717107974313) (lf 15638257833) (lf 40134925950981)) (node (lf 30238650343447) (lf 12027736550504854511622) (lf 140754468831420) (lf 30238650343447)) (node (lf 8191210140627843072142) (lf 6510223437) (lf 3178821) (lf 8191210140627843072142)) (node (lf 1532079) (lf 69825364418639) (lf 136349106503696) (lf 1532079))) (node (node (lf 110511187435657) (lf 12819325083) (lf 1957999) (lf 110511187435657)) (node (lf 118209782161559) (lf 12101532530700077023300) (lf 141304359002361) (lf 118209782161559)) (node (lf 88521223381137) (lf 1008921229322158224) (lf 3211601) (lf 88521223381137)) (node (lf 12819243183) (lf 140202699579551) (lf 123155906297886) (lf 12819243183)))) (node (node (node (lf 1409359877) (lf 12282388627) (lf 129757943185604) (lf 1835104)) (node (lf 10403094675) (lf 140200551866527) (lf 1859795) (lf 10403094675)) (node (lf 6789122479188201341064) (lf 7315529805) (lf 3211529) (lf 6789122479188201341064)) (node (lf 10847144907794660253702) (lf 122609976631447) (lf 3211631) (lf 10847144907794660253702))) (node (node (lf 13355786375) (lf 170428463505430) (lf 1071983720075411622) (lf 138555109113976)) (node (lf 12147925139) (lf 1679557) (lf 16980598971) (lf 12147925139)) (node (lf 103914654638229) (lf 16040730831) (lf 3522857) (lf 103914654638229)) (node (lf 10920940892388331929608) (lf 68725987057693) (lf 3219847) (lf 10920940892388331929608))) (node (node (lf 40134926082057) (lf 136901614297257) (lf 16712016041) (lf 40134926082057)) (node (lf 47832447000599) (lf 127008023060679) (lf 210015244501054) (lf 47832447000599)) (node (lf 53328528793625) (lf 5436416017) (lf 3375433) (lf 53328528793625)) (node (lf 7315234853) (lf 140202833862875) (lf 126454038577176) (lf 7315234853))) (node (node (lf 95118293082253) (lf 103916399665309) (lf 8523735087) (lf 95118293082253)) (node (lf 100615985488007) (lf 12101532530700077006856) (lf 141304291885280) (lf 100615985488007)) (node (lf 29140078370853) (lf 1728659) (lf 3490135) (lf 29140078370853)) (node (lf 16040452263) (lf 1843297) (lf 98967321215016) (lf 16040452263)))) (node (node (node (lf 13221568645) (lf 103916265447603) (lf 129757942939812) (lf 2080894)) (node (lf 14161240211) (lf 140200551768223) (lf 1024121) (lf 14161240211)) (node (lf 828750302635278472) (lf 14027432133) (lf 3473689) (lf 828750302635278472)) (node (lf 127005338443943) (lf 122060220711062) (lf 3375473) (lf 127005338443943))) (node (node (lf 13356032135) (lf 101717107957911) (lf 7047274537) (lf 13356032135)) (node (lf 10268876933) (lf 1630279) (lf 2072701) (lf 10268876933)) (node (lf 52231030431767) (lf 16040845519) (lf 3178801) (lf 52231030431767)) (node (lf 8560081976655523119240) (lf 69825498701915) (lf 3539327) (lf 8560081976655523119240))) (node (node (lf 92919001325703) (lf 136901614280857) (lf 1941613) (lf 92919001325703)) (node (lf 47832447049751) (lf 118211393151111) (lf 141304358887615) (lf 47832447049751)) (node (lf 53328528744465) (lf 114912858284177) (lf 3539273) (lf 53328528744465)) (node (lf 11611185293) (lf 123710025162911) (lf 100066027552796) (lf 11611185293))) (node (node (lf 113809185431687) (lf 139100905971885) (lf 131407143362735) (lf 113809185431687)) (node (lf 7895918115861830975622) (lf 1044945627757707400) (lf 3187075) (lf 7895918115861830975622)) (node (lf 11611218085) (lf 1720516) (lf 3211615) (lf 11611218085)) (node (lf 1450033) (lf 1585320401457250336) (lf 1474612) (lf 1450033)))) (node (node (node (lf 13221666949) (lf 101716973625493) (lf 1612345848116068390) (lf 123159664394326)) (node (lf 29138736029715) (lf 1613893) (lf 25233924200) (lf 29138736029715)) (node (lf 120407194837147) (lf 13758931085) (lf 3326241) (lf 120407194837147)) (node (lf 127005875364007) (lf 1558297154291458074) (lf 3252619) (lf 127005875364007))) (node (node (lf 40133852209159) (lf 855785096552530070) (lf 7047028777) (lf 40133852209159)) (node (lf 12147925125) (lf 47833655336967) (lf 140754468946156) (lf 12147925125)) (node (lf 7010483411371519295630) (lf 53331750412361) (lf 3473719) (lf 7010483411371519295630)) (node (lf 385069) (lf 69825498701903) (lf 1179664) (lf 385069))) (node (node (lf 92918464454789) (lf 1116994424628641944) (lf 16980484269) (lf 92918464454789)) (node (lf 100615985504407) (lf 963883583378350214) (lf 1153061709118554302) (lf 100615985504407)) (node (lf 123705863954589) (lf 123709085556881) (lf 3260747) (lf 123705863954589)) (node (lf 3288719399) (lf 122610245099679) (lf 126454307012636) (lf 3288719399))) (node (node (lf 113811198828687) (lf 1135011022429847708) (lf 139654017433774) (lf 113811198828687)) (node (lf 18143619751945) (lf 181425459019852) (lf 3260675) (lf 18143619751945)) (node (lf 12148121765) (lf 1605780) (lf 3473761) (lf 12148121765)) (node (lf 11215841098488869093392) (lf 140752589668512) (lf 1490998) (lf 11215841098488869093392))))) (node (node (node (node (lf 1204359) (lf 12550840499) (lf 15906709701) (lf 139650191573046)) (node (lf 7674638256168252850312) (lf 69823216607263) (lf 2056419) (lf 7674638256168252850312)) (node (lf 101715631349911) (lf 1679437) (lf 3482023) (lf 101715631349911)) (node (lf 30239321546759) (lf 188022327394326) (lf 3424615) (lf 30239321546759))) (node (node (lf 4764917767) (lf 846777897163456660) (lf 1071984270166999206) (lf 139653010145376)) (node (lf 99516071190675) (lf 1646789) (lf 140754200363192) (lf 99516071190675)) (node (lf 18143888236565) (lf 100949364644900102929432590) (lf 3424553) (lf 18143888236565)) (node (lf 1384489) (lf 1126021967331868826) (lf 3506553) (lf 1384489))) (node (node (lf 22541666230281) (lf 101717107974297) (lf 136904835915977) (lf 22541666230281)) (node (lf 47830836387863) (lf 118211393167559) (lf 2089087) (lf 47830836387863)) (node (lf 1318945) (lf 53331750395921) (lf 3342661) (lf 1318945)) (node (lf 12483674284) (lf 69825364418591) (lf 139647641436176) (lf 12483674284))) (node (node (lf 110512261177481) (lf 12550824091) (lf 8523735143) (lf 110512261177481)) (node (lf 100615985488019) (lf 12101424440460528091144) (lf 141304359002337) (lf 100615985488019)) (node (lf 123705863938201) (lf 1008921229187940496) (lf 3359063) (lf 123705863938201)) (node (lf 16040468655) (lf 140202699514015) (lf 126454441230366) (lf 16040468655)))) (node (node (node (lf 4630585349) (lf 12550824083) (lf 129757943185572) (lf 1884262)) (node (lf 12013707411) (lf 105015642808479) (lf 1859763) (lf 12013707411)) (node (lf 720660063086346376) (lf 6241755205) (lf 3277077) (lf 720660063086346376)) (node (lf 10847144912193109417990) (lf 122060220809414) (lf 3244399) (lf 10847144912193109417990))) (node (node (lf 13355835527) (lf 170427993604118) (lf 1908841) (lf 139654620758136)) (node (lf 99516339658901) (lf 13758931077) (lf 17114816731) (lf 99516339658901)) (node (lf 846764701413228692) (lf 14966972615) (lf 3162411) (lf 846764701413228692)) (node (lf 10920940892388331913224) (lf 12839492372788972978204) (lf 3359103) (lf 10920940892388331913224))) (node (node (lf 79791760605864921497911300) (lf 136901614297241) (lf 15638012073) (lf 79791760605864921497911300)) (node (lf 47830836371475) (lf 118210990497927) (lf 1720444884026638398) (lf 47830836371475)) (node (lf 18143888220177) (lf 6510223377) (lf 3424585) (lf 18143888220177)) (node (lf 11879686309) (lf 123710025195679) (lf 139648178307096) (lf 11879686309))) (node (node (lf 112710479126669) (lf 139100906021045) (lf 13503584176538181550126) (lf 112710479126669)) (node (lf 118208171532423) (lf 114912455614661) (lf 141304291852512) (lf 118208171532423)) (node (lf 29139809902597) (lf 14698602707) (lf 3539287) (lf 29139809902597)) (node (lf 16040583343) (lf 53332689952801) (lf 1376296) (lf 16040583343)))) (node (node (node (lf 11074117765) (lf 101716973740181) (lf 1892455) (lf 123158724870216)) (node (lf 7748434236364146507923) (lf 860289795624386718) (lf 991285) (lf 7748434236364146507923)) (node (lf 828750302635262088) (lf 15906513101) (lf 3490073) (lf 828750302635262088)) (node (lf 100616656707719) (lf 999917328870719638) (lf 3441009) (lf 100616656707719))) (node (node (lf 7305658333200028598407) (lf 105015777091751) (lf 57731273269289) (lf 7305658333200028598407)) (node (lf 12147957909) (lf 47834058006599) (lf 141304224768237) (lf 12147957909)) (node (lf 88521357582479) (lf 16040714383) (lf 3244337) (lf 88521357582479)) (node (lf 8560118005452542083208) (lf 53332690001999) (lf 85771570872336) (lf 8560118005452542083208))) (node (node (lf 110511187370119) (lf 136901614182553) (lf 8389500973) (lf 110511187370119)) (node (lf 87421443301523) (lf 127007486173319) (lf 140204578824415) (lf 87421443301523)) (node (lf 10625473221738958618640) (lf 123709085573265) (lf 3162443) (lf 10625473221738958618640)) (node (lf 15906218149) (lf 140202833862863) (lf 1277980) (lf 15906218149))) (node (node (lf 96217938927759) (lf 139100905971869) (lf 140203773255855) (lf 96217938927759)) (node (lf 1253401) (lf 1044949476249747592) (lf 3195139) (lf 1253401)) (node (lf 99517145063557) (lf 1720468) (lf 3318163) (lf 99517145063557)) (node (lf 3288719401) (lf 1585320401323032608) (lf 109963242962996) (lf 3288719401)))) (node (node (node (lf 13221798021) (lf 846777897163571364) (lf 13208364209916567142438) (lf 138552827412566)) (node (lf 15944596496389) (lf 178125984538628) (lf 17181909224) (lf 15944596496389)) (node (lf 102815008776339) (lf 1062963875027648652) (lf 3178789) (lf 102815008776339)) (node (lf 127005338427527) (lf 14967070931) (lf 3375481) (lf 127005338427527))) (node (node (lf 40134925950983) (lf 828762948696850582) (lf 66527500509225) (lf 40134925950983)) (node (lf 1237015) (lf 56630687948871) (lf 1153060609606910140) (lf 1237015)) (node (lf 8191075032088930599054) (lf 5436465225) (lf 3506487) (lf 8191075032088930599054)) (node (lf 163831125229612) (lf 53332689936415) (lf 109960827043856) (lf 163831125229612))) (node (node (lf 110510650499205) (lf 12819341499) (lf 15906480301) (lf 110510650499205)) (node (lf 118208171548823) (lf 1035941177416278150) (lf 1153061709118423230) (lf 118208171548823)) (node (lf 88521357598865) (lf 123709085524113) (lf 3293515) (lf 88521357598865)) (node (lf 4228259887) (lf 140202699612319) (lf 139648446742556) (lf 4228259887))) (node (node (lf 6493974569610265067656) (lf 1564735) (lf 1657385143260479568) (lf 6493974569610265067656)) (node (lf 1261025489527685140) (lf 1695949) (lf 3293443) (lf 1261025489527685140)) (node (lf 12148056197) (lf 1761367) (lf 3490145) (lf 12148056197)) (node (lf 97318524493969) (lf 1153045214564843680) (lf 109963377180726) (lf 97318524493969))))) (node (node (node (node (lf 9798992004) (lf 12148170899) (lf 15637979301) (lf 1638472)) (node (lf 7674638256168252833928) (lf 105015911309471) (lf 2056403) (lf 7674638256168252833928)) (node (lf 101715631349909) (lf 5436448837) (lf 3547567) (lf 101715631349909)) (node (lf 56628540153895) (lf 1540282755446259734) (lf 3457383) (lf 56628540153895))) (node (node (lf 10134560903) (lf 1499191) (lf 1044962122311188646) (lf 136354877866086)) (node (lf 10268876947) (lf 13490495621) (lf 17114833147) (lf 10268876947)) (node (lf 51129505521685) (lf 14027448519) (lf 3457321) (lf 51129505521685)) (node (lf 26940786663433) (lf 53332555816989) (lf 3539321) (lf 26940786663433))) (node (node (lf 40133852274697) (lf 136901614297269) (lf 136904835915945) (lf 40133852274697)) (node (lf 30238247673863) (lf 127007486189767) (lf 210015244632158) (lf 30238247673863)) (node (lf 18144022470681) (lf 6510223433) (lf 3227975) (lf 18144022470681)) (node (lf 1417261) (lf 105785658223678075989245982) (lf 85772107743256) (lf 1417261))) (node (node (lf 110512261243017) (lf 16845856923) (lf 7449927759) (lf 110512261243017)) (node (lf 118208171532435) (lf 12101532526851584983048) (lf 141304358969569) (lf 118208171532435)) (node (lf 123705863938193) (lf 1761491) (lf 3424599) (lf 123705863938193)) (node (lf 12819226791) (lf 9371954918371161194702) (lf 138549069316126) (lf 12819226791)))) (node (node (node (lf 4630814725) (lf 837769598330101906) (lf 127558517031076) (lf 2031736)) (node (lf 14161191059) (lf 140200551833775) (lf 1728691) (lf 14161191059)) (node (lf 828750302635278484) (lf 7315497029) (lf 3375385) (lf 828750302635278484)) (node (lf 100617059377319) (lf 122060220809366) (lf 3285391) (lf 100617059377319))) (node (node (lf 11208417415) (lf 1396149973036613654) (lf 8121032807) (lf 11208417415)) (node (lf 10537345173) (lf 13758931077) (lf 17114816699) (lf 10537345173)) (node (lf 846764701413179532) (lf 16040714439) (lf 3244331) (lf 846764701413179532)) (node (lf 101716168335525) (lf 1826911) (lf 3383707) (lf 101716168335525))) (node (node (lf 84122371432583) (lf 101716973658265) (lf 136904835670185) (lf 84122371432583)) (node (lf 47832446984211) (lf 127007083520135) (lf 1720444884026638398) (lf 47832446984211)) (node (lf 53328528777241) (lf 101553310987325458780586000) (lf 3457353) (lf 53328528777241)) (node (lf 12685025453) (lf 123710025162959) (lf 86871887822876) (lf 12685025453))) (node (node (lf 918828892453707908) (lf 139100906021021) (lf 140203773452495) (lf 918828892453707908)) (node (lf 118209782210711) (lf 1044949476249747652) (lf 141304157634784) (lf 118209782210711)) (node (lf 1315075283132653572) (lf 14430134419) (lf 3440987) (lf 1315075283132653572)) (node (lf 16040452239) (lf 1585320401457348688) (lf 109962437656616) (lf 16040452239)))) (node (node (node (lf 13221601413) (lf 103916265447589) (lf 1612349146718330950) (lf 126457259802696)) (node (lf 1220629) (lf 1144019321196298414) (lf 1024053) (lf 1220629)) (node (lf 87421711769747) (lf 14027432077) (lf 3522841) (lf 87421711769747)) (node (lf 127005875314855) (lf 1794139) (lf 3457393) (lf 127005875314855))) (node (node (lf 1122313) (lf 101717107859607) (lf 8121032777) (lf 1122313)) (node (lf 10537312389) (lf 56630151028807) (lf 141304224768189) (lf 10537312389)) (node (lf 105014166282391) (lf 8781650092566125265038) (lf 3359031) (lf 105014166282391)) (node (lf 8560118009301034123400) (lf 69825498701911) (lf 86871082516496) (lf 8560118009301034123400))) (node (node (lf 110512261111943) (lf 833265998702641304) (lf 1639378441399271468) (lf 110512261111943)) (node (lf 118207768879251) (lf 127008023044231) (lf 140204578824383) (lf 118207768879251)) (node (lf 88521357631641) (lf 123709085556937) (lf 3195211) (lf 88521357631641)) (node (lf 15906349229) (lf 140202833862815) (lf 109961632350236) (lf 15906349229))) (node (node (lf 113810124972175) (lf 139100905906333) (lf 139654017630414) (lf 113810124972175)) (node (lf 18143619768341) (lf 1044949476249731208) (lf 3227907) (lf 18143619768341)) (node (lf 12148088997) (lf 14094467220) (lf 3375457) (lf 12148088997)) (node (lf 3288703017) (lf 140752589668560) (lf 126455917625396) (lf 3288703017)))) (node (node (node (lf 1105927) (lf 846777897163571348) (lf 128108608413863) (lf 126458870415456)) (node (lf 29139004497941) (lf 13758963909) (lf 140754200363192) (lf 29139004497941)) (node (lf 837756402579759250) (lf 5436465223) (lf 3211559) (lf 837756402579759250)) (node (lf 127005875298439) (lf 16846151899) (lf 3424633) (lf 127005875298439))) (node (node (lf 22541666164741) (lf 855785096552431766) (lf 16712016103) (lf 22541666164741)) (node (lf 30238247673875) (lf 56630687883271) (lf 140754468946108) (lf 30238247673875)) (node (lf 8191210140627843104918) (lf 6510223439) (lf 3522871) (lf 8191210140627843104918)) (node (lf 1433773) (lf 69825498701855) (lf 123154966773776) (lf 1433773))) (node (node (lf 110511187370117) (lf 12685107355) (lf 139104127393965) (lf 110511187370117)) (node (lf 100615582834823) (lf 1646665) (lf 1153061708313116862) (lf 100615582834823)) (node (lf 123705863954585) (lf 1008921229322191048) (lf 3342667) (lf 123705863954585)) (node (lf 7449485359) (lf 140202699579599) (lf 1294366) (lf 7449485359))) (node (node (lf 7674566190327676371080) (lf 69823216705591) (lf 1657385143260479536) (lf 7674566190327676371080)) (node (lf 1261021641035644936) (lf 1794253) (lf 3326211) (lf 1261021641035644936)) (node (lf 810742502202318980) (lf 52232641372183) (lf 3514795) (lf 810742502202318980)) (node (lf 97318390276241) (lf 1153045214564843680) (lf 123157516910646) (lf 97318390276241))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a317c2b90701 0xfa2318c04f00b2 0x123c1ce82410716 0x14442d085788717) (w 0xfa6101823a873b 0xe1a288c2830995 0x40428785090aca 0xf7c1c646338772)) (q (w 0x18de2d785648c6b 0x15a428285870835 0x15a62d785368a0b 0x8a231cc3bf0a21) (w 0x5bc0de82810306 0x13cc27c851d0a5e 0x5be00084f109ee 0x13220c1c48d0849))) (q (q (w 0x5dc11144f188ca 0x202279c48f06e2 0x1ce181806f00e6 0x47a28ec48709b1) (w 0x143a045c1290116 0x132a08fc3830c6e 0x4a62b385030b62 0xdd400d80a9000d)) (q (w 0x121c1ba450386e6 0x12ea31ec4bb0c77 0x16bc2d6463f894e 0x2ec15383768c83) (w 0x82c10481208c87 0x95612a85ec8c8b 0x138c31f46478c1e 0x192e12884a28c93)))) (q (q (q (w 0x193630884e90c15 0xdd2327c24f0bd9 0x138c3084651816a 0x155a32ac6130ca7) (w 0x129c25f46578b56 0x196e2d785768cb3 0x12fa2d6c3f30b5a 0x197627284a704e6)) (q (w 0x120232fc4e30939 0x19543074661885e 0x1996148823a8cc7 0x17ea333c44d0815) (w 0x1592124c5ed0492 0x65c213465b8cb6 0x15f62bf857c8cd3 0x1722335c6470b91))) (q (q (w 0xa7c1b9466d8c9e 0x12f625384bc8cdf 0x1742338c4e50cb1 0xa7c1bd45d1816a) (w 0x19d622984c08ce7 0x17ca33bc0b50be9 0x2d42fc464f8c9e 0x19ee2bb83f28cf3)) (q (w 0xbec29885750ab9 0x2ac003467d837a 0xc8e19183808cff 0x12fa340c36706e9) (w 0x2bc2e8468384ea 0xa2614481c48ba3 0x88c342c48f06f1 0x127a343c177054a))))) (q (q (q (q (w 0x16842cf468989c6 0x57e0af83fa8b3f 0x6f2345c5af0b05 0xa440a145318a62) (w 0x14242b283828d1b 0x1a4615880068d1f 0xc0a349c0bb0cfd 0x641bd46958556)) (q (w 0xda433983028d2f 0x1a66349867386ea 0x1a34dc2a506ed 0x19cc34ec0b3014e) (w 0x1a7e031810c8ce7 0x1a8619c803705ed 0xdd2351c367071d 0xdca352c3670d3a))) (q (q (w 0xe841f346a78556 0xe860a1813b065a 0xf9e01982c70ce5 0x1a339c2a5081d) (w 0x140c1b5837b016e 0x1aae04480068d53 0xdcc1ba838f0036 0x1abe1b385028d5b)) (q (w 0xe042d885a10acd 0x15962b283808acf 0x16842a646b18a12 0xba435ac5790d67) (w 0x129c26c46b787e6 0x16c42d085388d73 0x15961db85648a73 0x88235dc2730389)))) (q (q (q (w 0x168429246858d0a 0x9b435d45258b2a 0x1af610182208d77 0xe9235fc3b70701) (w 0x1164205411b8236 0x83425584908d83 0xabc0b98007038a 0xabe22c840b081a)) (q (w 0x1b0e13782770389 0x50c09e8263052d 0x98e28084fe827b 0x71214bc2070129) (w 0x88410f828703a2 0x15aa27fc20307d2 0x132a280c53d0afe 0x8240e244cb84fa))) (q (q (w 0x15ae25484908a7b 0xfd2362c34707e5 0x107c24e46c7868e 0x1b2e25781c48d93) (w 0xe1c280c5010459 0xe842ef46cd8196 0x1b3e1f581450296 0x1542319c0c50c65)) (q (w 0xba429485518afe 0x1b461a385298356 0x145a366c6cd0bf5 0xd341f945178a0e) (w 0x13e427b80008da7 0x4fe08c813e89ef 0x3f227cc0450201 0x14f411d46d5817a)))))) (q (q (q (q (q (w 0x80c10e453d8336 0x14ae283852a8daf 0x712283c5070a7d 0x10ec174453f8326) (w 0x1b6e02586d9868e 0x6f236ec34705c5 0x12c173452f8a5e 0x15662ac82fa8dbf)) (q (w 0x9ae138826b0389 0x15ec138c5990b2d 0x165e35a82e28af7 0x1b642a9852b0351) (w 0x181c2f6804b0876 0x1b860e8821e8aa7 0x144c2a7c5990a9d 0x1b9635a83f28dc7))) (q (q (w 0xfa2373c2470dad 0x116c20646e9848e 0x8be061822e8dd7 0x8ba376c14f0ba9) (w 0x1664293422f8506 0x5a420745278a26 0x1bc628083848ddf 0x402379c0bd070d)) (q (w 0x52c31946f5818e 0x1bde25384da8c67 0x1b961a386e50db1 0x1ab237cc3b70c11) (w 0x1be4356c03306ce 0x1a8c30446f9875e 0x1bee20f84a3046e 0x1b922b2c5090ac9)))) (q (q (q (w 0x17b430386cf0096 0xacc1be82db0662 0x1a9e35383028d9f 0xcb41c484910952) (w 0xcc36786fb0c12 0x1b2437c84e30842 0x8d411b81970b92 0x8d620f84a30462)) (q (w 0x25c08186a107e5 0x143c354837b0dda 0x18242b282a50aee 0xcc15982350596) (w 0x8d62e486f9083e 0xe26210841f0ce5 0x177c1ed82af0605 0x142429b822d0186))) (q (q (w 0xd9c35683f30aee 0x1824303834705a2 0xcc0c086ed0bf6 0x64c37c8421083e) (w 0x140c1b38608855f 0x6bc1c48033055e 0x95c366841f0946 0x107c0c082b30946)) (q (w 0x19542e482350df2 0x1a6211ac6c90966 0x1a42157c033058e 0x1a4c1ba837b06d6) (w 0x8d611a80330713 0x192a281c2470945 0xac42074509883e 0xdac2b2c0070a6f))))) (q (q (q (q (w 0x84c10b863b0922 0xcc3498421083e 0x88410385648427 0x5a42a9464b8d26) (w 0x60415982130c96 0x14242e48421083e 0x1a109c033055e 0xdac11182af803a)) (q (w 0x1a4c1ba837b091e 0x1382109c2130066 0x125c30844218522 0x154e08b812c8a13) (w 0x1422325c06b0105 0x196c1f94235846a 0x1a461db865b870e 0x124234cc6e30201))) (q (q (w 0x17ca350c36b0416 0x1382109c213046a 0x65c2f642358516 0x17ca356c5fb0d53) (w 0x93425146cd84a6 0x1b8e109841f0d9f 0x21403e831706bd 0x84c01986a48dcb)) (q (w 0x1a4406985de8d4b 0xdd2348c14502ba 0x42431886f986d6 0xc9c1598691010a) (w 0x7e436841098662 0x128c08485bb0092 0x181c2fd83470876 0xb6c15981810c12)))) (q (q (q (w 0xcc0d281a103c2 0x42432384a28213 0x1b8c109841f0932 0x195424e41098d4a) (w 0x84c1f3841f0212 0x9942484109892e 0x195c2b9426584ce 0x8d2133c3c705f6)) (q (w 0x19c08a4235895e 0xf9e12984a2878f 0x128c08486cd0425 0xf4c1fc4109883e) (w 0x107e14d837a8427 0xdda257c5250355 0x139c305452586ce 0x42436486130ae7))) (q (q (w 0xae41e283868c63 0x1a4603a80848caf 0x16c2352c465098d 0x70414c46c98b42) (w 0x100c21346d1837e 0x1ac09746e3887e 0x1bf623881c48df7 0xe4237fc3cf0719)) (q (w 0xe42380c0e906de 0xda4090470386ce 0x12c02285bc8243 0x1c1e22484a28e0b) (w 0x1c2601880330479 0x1092385c32f08f5 0x16842ca470d8806 0xa041e0867c8b2b))))))) (q (q (q (q (q (q (w 0xc84185845504fe 0x120423f84c9098e 0x16bc2d085930b62 0x61c20e85830b0a) (w 0xf14288445588ca 0x16842d884ce8a23 0x2d411044cf8b0a 0xf1426784188b07)) (q (w 0x1b242c244cf8506 0x161e2cc85868b0b 0x128a2ccc2b30855 0x16542a645a1887e) (w 0x16560cd82388a9b 0x9a22d8c6370b39 0xac21342698232 0x1b2605a83768cfb))) (q (q (w 0xbaa387c48d0439 0x123411047118696 0x1b261b386c88e27 0xe4a131c2630001) (w 0x124175471587a2 0x1c660fc85c48e2f 0x1072267c465099d 0x97414c471b8572)) (q (w 0xa2614782888533 0x88213dc1c304f5 0x118c26d471d82fa 0x136c0f582388e3f) (w 0x8f2147c4a7051e 0x1c8610183e903ce 0x88214cc3e90532 0x119423f46e18dc2)))) (q (q (q (w 0xfa614483e888ff 0x87c39084ff0531 0x1dc19b42998406 0x80c14786ba89ff) (w 0x1c8e0178238851f 0x12ea392c1f90b75 0xa2c26e4727880a 0x195a394c6cb038a)) (q (w 0xf0c1914657818a 0x115621984548647 0x227ec4fd0001 0x13ec00044f589ea) (w 0x6f629681bc8003 0xbea27dc55505f5 0x156c17d452d8aae 0x155e2ae82fa8aab))) (q (q (w 0xc9217dc55f05f5 0x15bc1cd43258ac2 0xc962d783248737 0x6f228ac57f0a29) (w 0x16a427d41bd8b52 0x13d62d584f489f7 0x151a296c5ab0a59 0x163c00045478b36)) (q (w 0x15562c785548003 0x155a27ec57509f9 0x150428d45578aea 0x14f629e823e8a37) (w 0x1a039c00300e5 0x141c1154541854e 0x34c14185110b66 0xf2c1ea83028a23))))) (q (q (q (q (w 0x15760eb84be8ab7 0x1a2afc2890475 0x7b414a45618166 0x15be25386b909ba) (w 0x80c2bac1750441 0x163e1b580068aff 0x121421584630991 0x16a605e83908b37)) (q (w 0xbaa2d5c0190439 0x129c26e45af868e 0x1cb605f84f68e57 0x1cbe23281870831) (w 0x1cc619f834305f5 0x40a399c4870721 0x19d42414735813a 0x1cde10282688ceb))) (q (q (w 0x2561b780e70129 0x115e2ab858908ad 0xfc205fc0bf0455 0x1dc04145898766) (w 0x6000850c8e73 0xd9c286c0b906e9 0x16261d385888e77 0xe3218dc31b00dd)) (q (w 0x5642ea473d8596 0xefc266473f8b76 0xb2417847418506 0x31e063872c8e87) (w 0x8aa396c0ef0bbd 0x77c26447458186 0x80c12d41dd83ba 0x1caa3a3c2250446)))) (q (q (q (w 0x7ac35d47498522 0x3c407480068e97 0x600080a28e9b 0x28e2ef83e30c25) (w 0x88a1f1c5170b4d 0xcec2ac474f8d76 0x15c404c83ac8ea3 0x1d4e2ac855509ee)) (q (w 0x1d561118489097d 0xba21f1c3e30935 0x66c12047578096 0x1bd601c86f48eb3) (w 0x16923adc29b0a49 0x124c308475d8aa2 0xfcc35a82ea8ebf 0x1d861b383948d6b))) (q (q (w 0x1cf23b1c48706e5 0x118c263473d86ce 0x21c09a80808ecb 0x8bc29c86388103) (w 0xeec1d98556810f 0xeec1d98558826b 0xece04b8680845f 0x4022d4c2b30b51)) (q (w 0x6ae0d585278a4e 0x18e605e82b30729 0x40c3b3c39d07e5 0x1dae16b83908ed3) (w 0x190a162c2c50605 0xa8c17b464386ce 0x7ac0d042a386b2 0xa8a3b6c4270846)))))) (q (q (q (q (q (w 0x2ac1bb405d80ba 0x16ae2d5821e8547 0x1a3b7c1ed08f1 0xa342ca477186de) (w 0x1dce195847a8b2b 0x8e21dec3bd07e5 0xf641c64775831e 0x108c31884248eef)) (q (w 0x15f42d24631898a 0x54c1a483f28ef3 0x1dee20483788693 0x20c042801100dd) (w 0x1be05e823e8023 0x12823bec4e90941 0xebc1c0477f89ce 0x19f6014867c8f03))) (q (q (w 0xa611e80290221 0x4523bcc77907e5 0x154003405980b2 0x57406c81128f07) (w 0xadc20b404f809e 0x119426642b788ce 0x1e1622d84c088cf 0x17aa3c3c36906f1)) (q (w 0x118c11a45eb892a 0x108c0848424846b 0x10fc201840a8213 0x1e2e07580068f13) (w 0xa941bd478d81ca 0x1e460cf86e28f1f 0x1c8e10187230dd1 0x129c271828f097d)))) (q (q (q (w 0x10fc20181088f27 0xad419183248f2b 0xdca191c63708d2 0xd9c1b943258536) (w 0x1e5e152837288d3 0xe12388c0470e21 0x152c17447998c6e 0x1e762c284c88f37)) (q (w 0x8f23cfc0f10e05 0xe123d0c18101d6 0x100c24847a38196 0xdcc00d83748f4b) (w 0x2dc153837a8037 0x1e8c2d8849a816f 0x1e9e25384e08b63 0x892163c2c70845))) (q (q (w 0xb9a3d4c24f02ee 0x7540bf475d8eba 0x1eb61b3801a8f57 0xe423d7c4490939) (w 0x1a7a196c38f065a 0x184085469f82ba 0x138c39547b182ba 0x1ed6273849c8f67)) (q (w 0x1d123dbc43f0939 0x5841ff47458506 0x1ee61b3838c87ff 0x1eee1c68031071d) (w 0xccc23d47bd86ce 0x1efe2138423033a 0xe4a3e0c0ed0729 0x109c01787150f7e))))) (q (q (q (q (w 0x101424e402f85ae 0x40231ec63d06f6 0x1dbc26e4715808e 0x112c251476f89b2) (w 0x1f1615285248f87 0x1b4a3e3c3670cdd 0xb4c1ca47c982a6 0x1f2e057837485a7)) (q (w 0x2d43c747cd86ce 0x1f461b5869a8f9f 0xe923e9c403081d 0x137a3eac3cb095a) (w 0x12ea3ebc3290656 0xc543ecc373090e 0x94c25043138626 0x1f6e1b687ba84a7))) (q (q (w 0x1e5a3eec4470945 0x2f411547df86ce 0x1f8e19784d88fc3 0x1a023f2c2dd0719) (w 0xdb41c747e7816a 0x1fae07186a28fd3 0x122c20787ab0815 0x1f4605387d08f57)) (q (w 0x15606f80550225 0x18fa014c0df0051 0x29411040df89ca 0x74c0bf40a582ee) (w 0x1fb6121821e83a7 0x1fbe12181770d79 0x1dc239bc28b0e6d 0x1dc61c9838f05ae)))) (q (q (q (w 0x8760bb82050439 0x17523f8c01d02fd 0x100c33447f384ea 0x13fe1a984fe8cd3) (w 0x126a15bc431056d 0x2ac14b47f5886e 0x1e140e247f786d6 0x1e1614682870d76)) (q (w 0xd5e1a883570605 0x8aa3fcc2890ded 0x9740e247fb8196 0x1ff625f84bb03ae) (w 0x19a23bbc36d0eed 0xcd423c46698886 0xedc1c147ff83de 0x200e12384a09003))) (q (q (w 0x18ce02582b90c65 0xfa22bac0bb0ae9 0x80c2ba43e98dc2 0xebc1c148058486) (w 0x1c360cd870c900f 0x1062404c0450205 0x88229dc53b0b0e 0x2d43d84587891e)) (q (w 0x202e29c84c88f63 0xa5a406c3af0d49 0xb6a08bc36b022e 0x2046212880f865e) (w 0x128a409c46308f9 0x9343be48158496 0x2066274849c902f 0x18603081fd0d21)))))))) (q (q (q (q (q (q (q (w 0xeb2348c3290801 0x824134481b8612 0x207605e838284d3 0x1c8a40fc5850d49) (w 0x90c2bf4723848e 0x29612780a48aff 0x1e4a397c4330e5d 0xf0c1914793848e)) (q (w 0xd9417e83628647 0x29610380a486c7 0xc8a1b2c4e30cb1 0x121c3bd4323867a) (w 0xf0e25f84c30eaa 0x1a0e05c863b0d05 0x1ae2396c72d0bf5 0x3041c2475589ca))) (q (q (w 0x77c20c48218572 0x105e15c841683bf 0x3fa358c6b10b39 0x1a4c1ba48238196) (w 0x209e067822c904b 0x6a02cc0b100b1 0x12422bac575091e 0x11c4270482989a2)) (q (w 0x20b606983829057 0x34c417c3c50705 0x20ce24783749063 0xfea37ec6fd0855) (w 0x72422b46918d22 0x1a9241ac47d0902 0x80c3f645ad8b5a 0x20de1e084c68fdb)))) (q (q (q (w 0xb02417c0c5105d 0x13943a448398a92 0x20f624583789077 0xc261f9830907e1) (w 0x62a41fc44b1029 0x15c20c5c4fd0a42 0x148640d84fd8aaa 0x10922aac4471029)) (q (w 0x15c620181970886 0xbea40ac3470901 0x24c090481b84c6 0x48615a83808127) (w 0x21060df81c304f1 0x109a421c2430dad 0x1562422c19905ae 0x1c72423c3b50762))) (q (q (w 0xdea058c0b1048a 0xde2424c2a70166 0x604215484b8176 0x15642a382c0909b) (w 0x151e16b87c08583 0x45608980890229 0x1f92114c1870451 0x20e23e0c7bd06ce)) (q (w 0xacc379483984c6 0x102a379c42b0482 0x10423f8c40d0fe2 0x33c1c1484f8562) (w 0x80c1228582819f 0x214e31b862e90a3 0x1ba42ac24d0941 0xcc16e406f84fa))))) (q (q (q (q (w 0x19ee1a3867a90af 0x16b61df814b0b59 0x21661a383b707dd 0x159e15c85670d49) (w 0xa7242dc02d05b9 0xfd22a2c2630a8a 0x21761a082eb061a 0xd3a42fc31f0701)) (q (w 0x12c175434f808a 0x304064826290c3 0x2196159838090c7 0x3be07783d30d45) (w 0xf4e24081c908f9 0x8b2433c31108f9 0x1a92010c0cb0042 0xf5c41d48698c82))) (q (q (w 0x98c15f838487af 0xf5c309483b90c6 0xf5e30585fb0bbe 0x6a40d681db0319) (w 0x76e02281ac831b 0x17ec2ef87490c25 0x91410183e890d7 0x184c2ea85fb015a)) (q (w 0x67c21340ad8be6 0x5ae0b5816e87d3 0x14ba0b7c0710069 0x18420fbc1f703ea) (w 0x74a297c5f30e9e 0x182a00ac411002a 0x177a0e9c61309ca 0x1d3e25385fb0842)))) (q (q (q (w 0x1d262fd87490bbd 0x21b615d803d05cd 0x6a220ec1870839 0x209c131800f001a) (w 0x21be22d817e801b 0x11f423681f50905 0x21c606a800683eb 0x712439c0eb047d)) (q (w 0xa2426e48758526 0x1f4e22187d290ef 0x20aa43cc7ff0285 0x5742da482b8526) (w 0x58c2db415782ae 0x1f4a0abc1570b9e 0xa243ba45b582ee 0x1ac08c81c48b6f))) (q (q (w 0x466361812f025a 0x210a096c15b0bbd 0xa1c0e2412f82ee 0xf94181415b851a) (w 0x1e401a477587ba 0x74426140358322 0x210e22c83028323 0xd243dc33905d5)) (q (w 0x1e3411f403580a6 0x1fb435d818f051a 0x65443940538afe 0x1fb623584c88aff) (w 0x19a6334870b0ae1 0x4fe0ad813f0389 0x20462238811084d 0x1202439c70b0849)))))) (q (q (q (q (q (w 0x5cc375457b8af6 0x35406c800690fb 0x714365873681ab 0x141628287a281b3) (w 0x1cde19182b50f35 0x7123cdc45b0389 0x1aec10e870f0dd6 0x6e60da81b903c2)) (q (w 0x8760bb8067089a 0x1c3e206831908c1 0x7120dcc1770371 0x87c112820502e2) (w 0x1e8e23a84e0844b 0x13822a7c54f05d1 0x106243fc1430ffe 0x1c2400344198f3a))) (q (q (w 0x1e761db85668e13 0x22060a9834d07e9 0x206a441c28d0481 0x10aa15ec2bf057a) (w 0xa4c37b42bf85b6 0x116c25e481b88e2 0x221636184be897b 0x5b40b54887894e)) (q (w 0x5b6280838282d7 0x11cc19983350279 0x7bc1d086e2827b 0x140622485fc866b) (w 0x129c26d83330e55 0x1db6407876c89b7 0x11ec16d81eb0dc5 0x1ad402485ba901f)))) (q (q (q (w 0x13e60a984f89113 0x1b4c1ce81531011 0x1a94306480982a6 0x1e5423888869117) (w 0x1aec25e8728910f 0x4fa25ec72b0526 0x66c19a413f8666 0xcd409f847a866b)) (q (w 0x7440bf413f82b6 0xcd60f783a083a3 0x1ca6205886f081d 0x10922f7c4390bdd) (w 0x5e43e9472b88e2 0x21cc21342a98552 0x4ec1e686448fa7 0xcd4213413b8286))) (q (q (w 0x8241188183038a 0xf3629d822c866b 0x14ee0e2853f0e55 0x1092322c2a10d81) (w 0xc0c0e2853f08e6 0x872360c4a90956 0x8762f685c90cda 0x5fa134c2690389)) (q (w 0x734206466d8006 0xa2c43a41cd8fe2 0x1d660ad87588e57 0x14f223cc4790ded) (w 0x123419a453d82b6 0x44a19ac53d02b6 0x1e6a089c24d01b6 0x56c134453d8956))))) (q (q (q (q (w 0x12ea134c4c108b6 0x14e423346f788b2 0x1e5430042298452 0x402233c46308ca) (w 0x206c36145398072 0x14f4261486f897e 0x11e229ec6c3097e 0x97413c447989b6)) (q (w 0x21d60cd888290e7 0x90423980eb101d 0x10fc0cd828d0e1a 0x108c0cf82da9107) (w 0x1baa446c47b084a 0x10820c8c45b0322 0x36e14880db10f2 0xa841ac806d0639))) (q (q (w 0xcd43ac42a188b2 0x64620181910a7a 0xafa19ac2d5084d 0x1e603d807903de) (w 0x2c203dc0170635 0x10bc23f40b18406 0x36613580d883df 0x1e209ec46f0279)) (q (w 0x6240ef407983d2 0x77e19e87368313 0x217a0f4c4850d81 0x20cc10f42bf8642) (w 0x14a18dc2750172 0x1b0c13440538486 0xc86025882284d3 0x90219ec4bd0add)))) (q (q (q (w 0x138c19e44218912 0xf9414987a2867b 0x12f6344861888ff 0x17ba112c6bb0449) (w 0xb3c003456f886e 0x90413e84cc8bdf 0x109c214848d08c6 0x1afc1c182b3017a)) (q (w 0x10a61db86370c82 0x19a2246c485097d 0x10bc2fb44cd83da 0x1afe21786168cd3) (w 0x30408fc11f01f9 0x1ca400c878e8d83 0x220a375c2a50ce6 0x127c29e81910466))) (q (q (w 0x15ec1f94191887e 0x1a8400d85ee8467 0x66c2548369084e 0xcac1ac87730606) (w 0x1be229ec4450cbe 0x1440b7457b8152 0x12cc326849c82df 0xe761ce80fc8df3)) (q (w 0x1cde1dc80c507e6 0x1da41d783b710d5 0x221c0c847378e6e 0x5140a586ed0bbe) (w 0x17ec40c837d0e6e 0x10fc37c8607068e 0x1dcc0e687388323 0x6fc22d806b111a))))))) (q (q (q (q (q (q (w 0x11cc40741cd8806 0x4fc25a80eb04d2 0x1bb42ef81cd0fe2 0x1da42dd81450296) (w 0x194c32a83b71012 0x17ec02583470322 0x17b4259837d0c0e 0x1e5420186eb1032)) (q (w 0x4fe2e4843f0df2 0x64615886970a6d 0x40a09fc13f0c1d 0x736025843d07c6) (w 0x1576253855d0c7d 0x4fc34bc4950be5 0x67c167816e827f 0x100c220867282df))) (q (q (w 0x116415584108df3 0x4fc2aa860e8e6f 0x78e0f181c4827f 0x144a09fc13f0bf5) (w 0x111c40c45138a9e 0x100c0bc85368a9f 0x4fe34b813e8e73 0xe6a266c4cd0ae1)) (q (w 0x18dc400439b8782 0x2a605485528ae3 0x1a5c2a7c54f0c1d 0x1a3e065868e8aa7) (w 0x2044018802d0741 0x60420186e304fa 0x177c1c1816d0252 0x183c30583b70296)))) (q (q (q (w 0x3f40a284c506fa 0x182a016c2df0196 0xb428786371002 0x4fc34b80cb0aa6) (w 0x154e1d786c4805b 0x1bb40a5886f0bbd 0x154c26e46c5894e 0x15a42c087fb04fa)) (q (w 0x1b1407e850f0a2e 0x198c3058613094e 0x32c259802d0a9e 0x1b8a016c13f0d2e) (w 0x5b40c082a90bde 0xaa61db868e82db 0x3f4376857b02d9 0x198c1db82a90a1e))) (q (q (w 0x181c223860b093a 0x12cc016860f0a9e 0xb609f86970196 0x89c12b85a10c1d) (w 0xb634b802d027e 0x172209fc4e90f6d 0xa4c3fe402d805a 0x4b609685d482db)) (q (w 0x121424487650de5 0x121631b86410996 0xbaa265c4950c1d 0x20f22a7c339083e) (w 0x150c14e45538536 0x10ec20f85ae8ad3 0x132c2f9441f8096 0x1fd41a387788d1f))))) (q (q (q (q (w 0x14e606485388d8b 0x46a242c19b0909 0x200208dc4a906d2 0x15542fd46f38196) (w 0x15ec2a0837a8aab 0x15562aa868e8a83 0x1a3c3acc13f0c15 0x63421f86ee8ecb)) (q (w 0x160414d852b107a 0x10ec28f83f30d6a 0x17b430384f5068e 0x26c0508097082a) (w 0x3dc07c80c9076e 0x15042ea40c98ae2 0x3242228429033e 0x163a064c09f012e))) (q (q (w 0xbdc1ba82cf054e 0x151207cc44505ea 0x16bc42c82bb061a 0x152c025843b0db6) (w 0x19f407c418d8aee 0xa9c08480070a7a 0xdd41bd857b0916 0x16ec0c68607088a)) (q (w 0x25c2ea85ed09f2 0x143c04d80a1013e 0x19f4003418d8192 0xdec009848b06d6) (w 0x3e622280f906ea 0xce407c83470c0d 0x15dc0c680f707e6 0x17ec1db80970192)))) (q (q (q (w 0x1d942aa868f005a 0x20442a982e48193 0x8b40c5801f0576 0x64c379856d0a0e) (w 0x16ec2ef811903b2 0x51407d86ed0296 0x25c1be834707e6 0xd2416f854b0196)) (q (w 0x10540d282a90aee 0x7e04d80a1076e 0x108c18184730ee5 0xbb42458369053e) (w 0x181c07c837506f6 0x25c223801f01ef 0x7dc0d6401f898a 0x4a4283827f02d6))) (q (q (w 0xaec1c184f70ada 0x152c025843b0db6 0x2842b885ed0a46 0x7c06583b70136) (w 0x3dc2228606803f 0x131404b8765003e 0x17cc064802d0d1e 0x1d414981f0803f)) (q (w 0x464238819303fa 0x7c309409b82b2 0x2863b38100803f 0x138c3ca84711109) (w 0x7c2ea860b094e 0x132c016809f027e 0x122c322401f8be6 0x32612f8278805b)))))) (q (q (q (q (q (w 0x34627b80d10705 0x1d4207bc1590231 0x3e618483f30b12 0x1a5207dc01f0b91) (w 0x4a6254859b05aa 0x4fe30983c50bbd 0x71203fc07100fd 0x1e43cd416b90ea)) (q (w 0x1084104813b0982 0x5aa09dc4030482 0x12fc22d84890956 0xda41b9416b8986) (w 0x53c04f811e8317 0x214c2a5411f8196 0x64e4298576831b 0xa520ecc3690921))) (q (q (w 0x5b20f8c1bf0382 0x144c081416d894e 0x9e634c82e883ef 0xa5615c81870de1) (w 0x1a14fc14d0e29 0x322153c15b0afe 0xda43ea86510f96 0xae428240c98ce2)) (q (w 0x194443942e5830e 0x59419587d70a3a 0x5961ea869107ee 0x11cc0ce82d50855) (w 0xbd621b86be85db 0xf5c43b80c5100d 0x157425384c50bf6 0xd461a883f68693)))) (q (q (q (w 0xf5e25487270315 0x130c25f84050ec5 0x37c1ea88428843 0x1a5442187d887ab) (w 0x111e37b8302888b 0x185a210c4211031 0x1832265c43b0866 0xb92289c6070862)) (q (w 0x53c2e5451f886a 0xea41fa453d8bb6 0x1e0a1a0c3410a83 0x21241ba810d06d6) (w 0x436057884901aa 0x1d4a2a2c69b0c0d 0x32c37a80fd013a 0x137c14985de8aa7))) (q (q (w 0xbc22aac3af0772 0x136a2b6c06310ca 0xe2c34d458f8512 0x163c3ba82190e96) (w 0x21dc144828f0ff2 0x1f3c2e485530bf6 0x1a5c3f98607074e 0x129c2ae863f08b2)) (q (w 0xfc42d385170966 0xfcc19f86c50612 0x10e424d85a50afa 0xdfc1e6428f8c26) (w 0x18342318187083a 0x177c0e2881b0aaa 0x157434b826d0e92 0x10e424d859d0d16))))) (q (q (q (q (w 0xdfe30983b9075e 0xa3a1c5c7f30be5 0x62a147c5ed06fe 0xd1c409437f854a) (w 0x1dd40b6860709be 0x17242f985df0f9e 0x12541c5814f0292 0x9c431f845308b2)) (q (w 0x184c21c849b0b46 0x184c32c85ed051e 0x181c152856c851f 0x66c2208428879b) (w 0x1aec2fd86a50c1a 0xe2c2f985890aa6 0x16ec1e685c9092a 0xc243698339067e))) (q (q (w 0x19042be83f107e6 0x169430385170c6e 0x126c36285a70b3a 0x10a621c83b70966) (w 0x10c175884d0019 0x118c30684f70806 0xbec15982b90576 0xc8c35888350ab2)) (q (w 0xea41d387cf0c0e 0x169c295850707de 0x9c42d2857d0aa2 0x18dc1db80cf0b46) (w 0x207434f43238b3a 0x165430645538c0e 0x1ac410182450572 0x154c1a383230bf6)))) (q (q (q (w 0x17242dd85df016a 0x53c0a881490d76 0x18dc24a838b0be6 0xedc259849b0b3a) (w 0xa3c2f684290872 0x118c22082c6848b 0x1a9426383030c1a 0x12fc24684590952)) (q (w 0xb1e36286070986 0x17542a283470645 0x12542f98683016a 0x71430684850bf6) (w 0x116c24384ab0d4a 0xedc25984c3097e 0x10e424d859d0c82 0x1a0c07d888a8647))) (q (q (w 0xb1c19185c90dda 0xedc24d859d0c82 0xa3c12285ed0872 0xd0c2a042458c16) (w 0xe0c06680d0851f 0x34627e83ac819b 0xfba163c03f10c5 0x1cd2191c3430752)) (q (w 0x3ec306403f807e 0xeb61e685ba8753 0xe041c180250581 0x1b141a683ac804b) (w 0x167431b83f30672 0xb0624d85a50afa 0x1b6417180430539 0x6ec22b429d868e))))))))) (q (q (q (q (q (q (q (q (w 0xa7415c81f508da 0x13ec29685430b16 0x1a5a0ddc347106a 0x6ec303829d8f9e) (w 0x15442d18271076e 0xec4259849b0b4a 0x92160c2c1076a 0x1724060803f057a)) (q (w 0x169c28b83810706 0xfc41d3859d0c6e 0xcfc24d85a50afa 0x16942be83f3068e) (w 0x6ea012c2c10936 0x168c13885a50aa2 0x20ec41c40c18936 0x3f408080990072))) (q (q (w 0x167431b8863070a 0xbec2d38517007e 0xed41d885c90182 0x12cc1608025076e) (w 0x1cfc34640258936 0x177c2fd83e500ee 0xa8406280cb0606 0x181c2dd85c90baa)) (q (w 0xe0c05e83ad09da 0xcfc1a68521072e 0xfac24c84b30d8a 0x18dc1f883f30672) (w 0x126c2d2857d0b3a 0xfac12285ed004a 0x175408685de8073 0xd340ab810d8c0e)))) (q (q (q (w 0xec41da80d107ea 0x13fa0abc4b30772 0xacc07b808503ca 0x4041c28097006e) (w 0x18dc2d3851701fa 0x1d3a0ddc0770b3a 0x2f4065814309a6 0xa8418180770376)) (q (w 0xfd42dd873f0672 0x177c068811b1102 0x13b430385c90baa 0xec41dc80c102ae) (w 0xe41d783b7076a 0x91424c84b3004a 0x16942be85ed07d6 0x1d3c30940258936))) (q (q (w 0x7d42c584f5104e 0x21b402181a70572 0xebc17c885d05c6 0x118c241830d0772) (w 0xd0c1fa831108fa 0xdea01cc309076e 0x17541528077815e 0xd4c0dd40d18c0e)) (q (w 0x46c39f80cb0606 0x17542ef85bb0e9e 0x34427686070b92 0x11f40fc84630072) (w 0xa3c1fa83110906 0xc241d783b90686 0x15f41388025060a 0x16942d185070aa2))))) (q (q (q (q (w 0x91424c849b0b4e 0x17b421c85ed07d6 0xe9c09080c0804b 0xfbc2ce86370646) (w 0x126c2d2857d068e 0x104c20184508073 0xa6c22981690822 0x12438b8483035a)) (q (w 0x7d2068c2df03f2 0x3600685910836 0x1bf4004819d000d 0x14640df81c309ea) (w 0x33c2ef815501ee 0x262ea85bb01a6 0xdac00484950159 0x15442d7829b06f2))) (q (q (w 0x169435882bb0566 0xe0c05e862f0c1a 0x131401c85d5015e 0x167431b84b301ea) (w 0x45c2ef40ad8936 0x89c069800904b2 0x2605e85d50932 0x163428d80cd02a9)) (q (w 0x66c37e40cd8b22 0x130413b826f0d86 0x17ec06681f508a6 0xdc021810b0012) (w 0x183405e8403015a 0xe0c15982b50576 0x175405786b10c5e 0x34426284a70072)))) (q (q (q (w 0x1264259834709da 0x940a283eb048a 0x167431b85a70a56 0x168c13885a50aa2) (w 0x262f680f50936 0xf418781870019 0x36c36c82e30bf6 0x3630984150572)) (q (w 0x116c23e82350389 0xe6253882b08a6 0x12542f986bb0981 0x177c30984a71056) (w 0x129c006860d0072 0x17b41da83b10182 0x167434585a50aa2 0x5142d385070a56))) (q (q (w 0xedc30983b90bbe 0xebc01283ed0966 0x126c2d182710012 0xae405c83a88013) (w 0x172437686db083e 0x154401280090bda 0xc0a004c49b0b4a 0x17da006c35906a6)) (q (w 0xd642b64039892a 0x9640b780db0eea 0x2cc00380d5009e 0xa9424c8553016a) (w 0xf625386070fa2 0x1c40a1829104b1 0x1f3c00380d5009e 0xf41d787d11092)))))) (q (q (q (q (q (w 0x5440a485bb0bbe 0x91424c84ed028a 0x175201ec60707d6 0x181c152803d00ee) (w 0x126c2ce8637004a 0xedc434403d8012 0x1d3c23a826880e3 0xc0c25385df0bf6)) (q (w 0x13b42ef87750236 0xc6c34b40778542 0x16ec03b822704b6 0x17240a581530dda) (w 0x1264004803d0c0e 0x2601283eb048a 0x2600484390bd9 0xfcc1f883a70e61))) (q (q (w 0x2bc0308118804b 0x16ec06a87b0807b 0x6942ef864f0be6 0x15408a856080c3) (w 0x181c2fd8067078e 0x175a02ac1a50492 0x1a5a01ec5bd007a 0x177c2dd8553016a)) (q (w 0x167431b814902a2 0x15d403040778936 0x54424a864f0be6 0x240d286c50292) (w 0xe2c3d485f280c3 0x2403084950ba2 0x2b622682f680c3 0xce42ce86370759)))) (q (q (q (w 0x126c2d2857d07e6 0x19c05640c180c2 0xd3406040ad854a 0x126c2d2857d07e6) (w 0x1de03080770183 0x58c01e882d0bc1 0x2b42eb834d0b7a 0xf600483f30672)) (q (w 0xf40a2882d0219 0x15f42ce863700ee 0xf6030849b0b4a 0xf4060814500a9) (w 0x175201ec00900c2 0x35401a40558636 0x11fc158800705b2 0x129c11286851056))) (q (q (w 0x177c0bb80b5014a 0x69432785f30c26 0xebc004837d092a 0xb7c01e83b9076e) (w 0x181c10e85f2806b 0x3d400481a5092a 0xb841c34035806a 0xf61a0884707e6)) (q (w 0xe1c18f83a70ea5 0x1861f983f10612 0x18442383450a81 0x13d4285803d009a) (w 0xf6005809909ee 0x177c2ea809b0b75 0xee441080470c1a 0x181c34385f2809b))))) (q (q (q (q (w 0xe2c00080cf009a 0x25c0058021007a 0x69425980fd0202 0x13cc1bd40218196) (w 0x17542f980b90a1a 0x15f4010814f0716 0x169428385170c6e 0x172424d85a70b3a)) (q (w 0x8601a8009092a 0x184a01ac0350b91 0x18dc1c1803d876e 0xd4065849b0b3a) (w 0x11340dc40218042 0x9cc2db86ba809b 0x4bc030c2030486 0x136032804c80ef))) (q (q (w 0x1960cb84cd0471 0xc6a04dc57f0cfd 0x1dc2fd40a58486 0x30600486970042) (w 0x16ea066c0210bf5 0xd1c1a68607009a 0x334004824307e6 0x21a4309404d8d2e)) (q (w 0x136060804d0aee 0x201402982910135 0x184c2ef85fb0486 0x26e226867280a7) (w 0x1341db83b900a5 0x13634b80210012 0x8e2029c0b901ed 0x183435681710512)))) (q (q (q (w 0x90c0d280610dae 0x13430640618406 0x134010806100ca 0x1a5c10180090486) (w 0x2943764021819a 0xd401080cd0d2e 0xd621780218012 0xbca026c0fb0b95)) (q (w 0x19c3e882a50bde 0x125433440618e72 0x18421b85f480cb 0xd40268039092a) (w 0xd6010842d0012 0xd407a801f00c9 0x10bc306401f8042 0x1be421b8606806b))) (q (q (w 0x24026c03502ee 0x172a004c01f0042 0x13cc248401f885e 0x129c29d826d040a) (w 0xc0c016866e8043 0x2b40c582f3064e 0x7c016c2a500ce 0xdd200fc42d05ea)) (q (w 0x1242030c36b0156 0xae436f406586e2 0x296345841680cf 0x292060c0090c15) (w 0x29624d859d08ca 0x3260b280c90605 0x37c338855d08b2 0xebc0af813e819b))))))) (q (q (q (q (q (q (w 0x33606686130ace 0xb9405283490c25 0x167431b80cd0b92 0x15bc00486070936) (w 0xe62f580c10072 0x74c30680a50c0d 0x15bc0048039019f 0x21dc1e583d48073)) (q (w 0x177a068c4a70cba 0x159c32b83af07fe 0xd2c2dd80d10c26 0xb943ab85fb0672) (w 0x18dc2a880cd0b92 0xae424d859d0b4a 0x15bc2f6860d0c0e 0x2406780390182))) (q (q (w 0x122c1b940398ade 0x33e05987aa819b 0x72c2b1834f0359 0xc2c15f84570a5a) (w 0x169c29581ef0902 0x20dc2d182710c6e 0x126c2ce864108ca 0xce440683f681a3)) (q (w 0x168c320827108fa 0x184c232849b0b3a 0x3de14e85c881b7 0x62c1ea83510605) (w 0x121c25d8459054a 0x12ec22980db0f2e 0x36e3cb8487085e 0x5841fc83af10d1)))) (q (q (q (w 0x177c0fc85bb06ba 0x36c0e9882f01a2 0x3dc24d859d0c6e 0x10bc16f80090966) (w 0x36e33c85cc81a3 0xe42f680d10181 0x113401640398c1a 0x19c427280c8805b)) (q (w 0x32606f845b08b2 0xdd40bb824f0b0d 0x36e06d85f901a3 0x2942fa867701a1) (w 0x125401680c901b6 0x7e01c80c1003e 0xb63cb848b0135 0x16c200fc01f0b91))) (q (q (w 0xb42fd86070572 0x17cc309817700ee 0x1de01c801f092a 0x2ac13982a70bbd) (w 0x20140978243078a 0x17cc2fd85670fde 0x29624a82b90b62 0x17cc30381770059)) (q (w 0x125403b80a5005b 0x183401a8039003e 0x3140a38100803f 0xe60fc81da806b) (w 0x1de0d98217036d 0x1224247877b0981 0x3262048222814b 0x243b240d18982))))) (q (q (q (q (w 0x102426040db803e 0xc0c17686bb0a5e 0xda415582b1000e 0xdec243848f06d6) (w 0x100c25980b50ca2 0xa6c3c340df8422 0xd6c1aa88610606 0xe0c1d783fd0672)) (q (w 0x40414f81450b76 0x169428b86370aa2 0x32c24d85a70b3a 0x17b42e4843d0096) (w 0x7c06080db01be 0x7942cc82e681ef 0x1044008829b03c2 0x1562085c4030e6e))) (q (q (w 0x61400884f7060a 0x5a40d681a903e6 0x12e435d80750216 0x29410f401184e6) (w 0x16ec1cd80110e8e 0x177c0a28127024a 0xa7c2a78099013a 0x154419080350202)) (q (w 0x16942cf85170a56 0x32c24d81df0b4e 0x172412d856f0096 0x48c07b81d30bda) (w 0x36c06f80090932 0x152008c227003e 0x37c24c801104b6 0x46113801f01b6)))) (q (q (q (w 0x172421e83e30641 0x37c00880970bda 0x502008c01f01b6 0xde40498383075e) (w 0x40400381450562 0xa3405e80e501d6 0xd42ef807910ea 0x169c2ce85170c6e)) (q (w 0x10f402582030936 0x1aec3f985ed0bf6 0xdf434183c304da 0x7c06f85c90806) (w 0x1a02ac0db0022 0x16540758217109e 0x1a8401a85df10ea 0x12e425b86bb0fe6))) (q (q (w 0x24e101801f0806 0x56c0b0878d0275 0xdf409180350bbe 0x2a43c58874814b) (w 0x59c41785df00a6 0x16ec0c080a50baa 0x5ec0be80390352 0x18dc049822302d2)) (q (w 0x169c2ce85170a56 0x15bc02582030936 0x1540e985ed0bf6 0x36c06f80090b92) (w 0xe6008801f0182 0x2f443a86bb02d5 0x80c01a80ff0bbe 0x17242fd85d50096)))))) (q (q (q (q (q (w 0x10f424d85a70a2e 0x104201ac0970bda 0x9f43c28129096a 0x190411e82410436) (w 0x126c2ef859d01d6 0x734101819f028e 0x17ec00385d50ade 0xd40e985ed0b92)) (q (w 0x25c05580bb0172 0x37c20180090072 0x181c008801f01b6 0x1a540cc83348013) (w 0xdec1b58369000e 0x110c39c840306ea 0xdc43d4011816a 0x58403a80770106))) (q (q (w 0x1ec14f85bb03fa 0x9d43f986bb0a7e 0x6ca01ac29b04da 0x71433e818303ca) (w 0x81c10280070a7e 0x20c401a85de8073 0x169428b86370aa2 0x32c3fa85a70b3a)) (q (w 0x21f43f780d10bf6 0x1942da84030886 0x172401086130072 0x21f439c804d03d2) (w 0x100c0bb87370b6a 0x2406d80110886 0x844016801f0182 0xbba004c00901b6)))) (q (q (q (w 0x2ac0038357059e 0x5f4060878f0316 0x1be4152844101b6 0x181a004c01f0012) (w 0x461db860d0ace 0x9200fc1bd0a65 0x2ec38e402184c6 0xd642b823e805b)) (q (w 0xe6098813301f9 0xf24026c69508d1 0x33c1b94053879e 0x10ec40a405586f6) (w 0xe441f082dc80cb 0xc041b04075871e 0xfdc1b4879705fe 0x182203bc3fb02c2))) (q (q (w 0x97c045407b8012 0x12a41b48375074a 0x1dc1fd84a9097e 0x40431c82e880ef) (w 0x169c2d285170aa2 0x1de1e480768107 0x22e23782d10845 0x24e080800b01f9)) (q (w 0x130c26084a709d9 0x100c21f8422814b 0x5f438985368153 0x33e21f840e8183) (w 0xc0a068c08901e5 0x196a06dc3df07b2 0xb7206fc2b9068e 0x1bc3cc40eb864e))))) (q (q (q (q (w 0x13ba037c64109e2 0x7ea079c4df0f4e 0x9fc264401f803e 0x42e141822881ef) (w 0x1b8c21287b50e15 0x7ac23d410d887e 0x1a9208ac4270846 0x1f7208bc5070b66)) (q (w 0xf243dd411984a2 0x12441d183028237 0x762090c40305a2 0x14403f4125895a) (w 0x49e203837680ff 0x6b2094c40706f5 0x12c05041318a4e 0x4ce10d878e8143))) (q (q (w 0xd9c00e801906ed 0xf841ed86a68033 0xe3200ec3670d46 0xe4a09dc4230666) (w 0x20a09fc32f0666 0xb4437f41418096 0x5561b582a2828f 0x33a0abc3c90fd1)) (q (w 0xf6c34a40cf8806 0x123c094858282b7 0xb12094c4a306ea 0x1f1c152838d0316) (w 0xc9c1c9415f86ce 0xf3c34883f7020a 0x58e36685a0820b 0x45e0c381170459)))) (q (q (q (w 0x9e20b2c81f0e5d 0x1a8c1c680bd0566 0x16a435b416786ce 0x59e0b383af0142) (w 0x54c27c834d0ecd 0x56e1f0815a82d7 0x2341c7839f0921 0x100c1b383750112)) (q (w 0x5be1ce83f4811b 0x46c1ba801b0d55 0xd9c0a386a702ae 0x23604686948237) (w 0x51e3bb87db05b9 0x60e020803b09ed 0x100c22081eb084d 0x61623b847b0596))) (q (q (w 0xb0a02fc05f0f05 0x65e17182eb0046 0x69e20184431089 0x6b610580e90479) (w 0x1a9a0d9c2b10a49 0x1a8a0dbc3c9079e 0x2520dcc7bd0d56 0x54c38a4095823a)) (q (w 0x3e611780f8823b 0x13743fe81ed0d71 0x6e434041bb894e 0xef20dec3670036) (w 0x7b423d41cb8676 0x100c221887c839b 0x9740e781e283a7 0x1fe1ac807e839f)))))))) (q (q (q (q (q (q (q (w 0xc720ecc43d0935 0x8dc14b4015802a 0x9020edc203043e 0x7860cd870d03da) (w 0xdac24886cb0fa5 0x7040e184030406 0x78c05581da83c7 0xdac248826504c2)) (q (w 0x88a0edc2030806 0x10340eb81e38156 0x100c0cd81c502f6 0x7320cdc1db0406) (w 0x23c120849109ae 0x109c19782030112 0x226201819b084a 0x5ec20681d70445))) (q (q (w 0x7840488824811f 0x76c044808f038a 0x2261018403000a 0x246003817d0ac9) (w 0x2242018425033e 0x23c1b8840e82fb 0x135c144849102f6 0xc40f082410e16)) (q (w 0x100c048819f084e 0x2260be80890406 0x12c21e875d03b1 0x66e16b83e882fb) (w 0x1d7a0ebc36d0ad5 0x10fc0edc60f00f6 0xaac1bc41e18112 0x1c07487f70242)))) (q (q (q (w 0xb5c1b386930366 0x1c04090c20303c2 0xccc26a81cc83c3 0x67c1ca842b0482) (w 0x2ec0d941cd81e2 0x6cc0f080068367 0x100c1b38491039a 0x88a090c1210406)) (q (w 0xc0423d41b3824e 0x4840ed41cd8962 0xc0a044c089087e 0xa62090c46f024a) (w 0x49610186e10abe 0x102a0edc4970c55 0x79622e81e18d2a 0x1ce20f4c4e71005))) (q (q (w 0x83404a41eb8886 0x7be274863c812b 0x3020fac4e90841 0xb4409d40c18176) (w 0x19e21a80668277 0x9ea086c4030219 0x1b403f41fd837e 0x1fe05a812880db)) (q (w 0x6f2094c3d10f75 0xc41d0420580a6 0xcbc03c81ed05b6 0xedc08b40318e16) (w 0xf7426e40798196 0x80c11e4117895a 0x3f4163810283db 0x8760c38418842f))))) (q (q (q (q (w 0x7a10fc33b07e5 0x7e23e84810392 0x17ca0e4c33110b5 0xee40504223892e) (w 0x3843b542258296 0x8b612985f28453 0x10fc201870f019d 0x78642181e0845f)) (q (w 0x4ce2d081330df1 0x64621f84030321 0x8d620186a1000e 0xd7a11bc4610fe1) (w 0xdbc3d2423d8656 0x100c0cd82af0416 0x88c3084241887e 0x88e04480f501f6))) (q (q (w 0x1b2c25681e50605 0x88c36785c883cb 0x153436d4223887e 0xacc1a3843b08fa) (w 0x61408a84530c0e 0x6fc23884730fe2 0x6162f684630806 0x61423d81e50469)) (q (w 0x17241b3883f0276 0x88c304819b0d9e 0x100c08485fb0112 0x13a403b4109887e) (w 0x75400c817e80ef 0x660448789019e 0x61600c82b10e99 0x1a540eb815709d5)))) (q (q (q (w 0x643db85a10462 0xb443188425030a 0x66e201843f0846 0x6fc39984d10e15) (w 0x100c20687f10482 0x75e3db8089087e 0x8dc08a81bf0e15 0xc6430584e90f6a)) (q (w 0x66c3db813f03ae 0x10fc2018019030a 0x662fd81090112 0x1c2c0e687910469) (w 0x8dc09fc1bf0382 0x22421f840309d2 0x3ec27541858f6e 0xc640c2419b8c36))) (q (q (w 0x61409f87f0830b 0x1edc201819b09d2 0x15cc044843f0d9e 0x6440bf413f8f6e) (w 0x33c044878903aa 0x3ec274861a830b 0x704258823481f7 0xb6c17e8301046e)) (q (w 0xa9421f80890806 0x108c318819f030a 0x3ec0c2813f084a 0x10fc20186cf0f6e) (w 0x70425840898112 0x6404440fb8f4a 0x17ec41f85fb0212 0x22628b86d48033)))))) (q (q (q (q (q (w 0x1a084c3170479 0x172209fc0b70af6 0x12c0b34185849a 0x3141124167868e) (w 0x18c0ae81128323 0xc6018811480c7 0x6aa089c20703c5 0x21c40874045808a)) (q (w 0x69424c866a821f 0x8343d2419b8fba 0x384003419f8956 0x17cc366807e8357) (w 0x17243ac8611092e 0x6ae0d5877080ff 0x6c0538229000d 0x22220e0c3670d02))) (q (q (w 0xc20e6c14502ba 0xa6c06a81cd027a 0xc28887290bbe 0x181c3b683470876) (w 0x89c30483b70dd6 0x66c2f683eb0032 0x1fc3ca843f0806 0x197c1f386630382)) (q (w 0x1264308843f0f6e 0xc24b81628007 0x6ac06b87708007 0xe00185c88063) (w 0x5740278059021d 0x16605a85f2809f 0x1a03fc4e30375 0x17ca02ec05d00da)))) (q (q (q (w 0x12d4275406d8266 0x86c41487a5081a 0x128c24e8375042a 0xdc406440b58806) (w 0x86c06740c9891e 0x32426040cf86f6 0x4840e284eb04da 0x33c1b882ab011e)) (q (w 0x67405a8487091e 0x127420180a90dc6 0x3561c4843f0946 0xda42d08695019d) (w 0x35e1c480d505aa 0x100c21f80b50849 0xe2406a803301ae 0xdd410d822e816b))) (q (q (w 0x1a540868369037e 0x100c04882d50066 0x20642d080cf00c2 0x3ec1174033887e) (w 0x16841ba821b042a 0x10ec0fc813081ab 0x17b430385bb0e0a 0x1ce03986090196)) (q (w 0x48c30485110259 0x804117816900e6 0x3542478371011e 0xbb419583f9028a) (w 0x45405487bf0602 0x20643da86130066 0x33c155802f0cfa 0x100c21f80910b42))))) (q (q (q (q (w 0x46403080030032 0xbe03685f3016a 0x136428e84890365 0x18605c85f28067) (w 0x1b8c0d7866d0341 0x64113832f08e6 0x1e92036c02f0422 0x83c0f083690952)) (q (w 0x23e1b5819e80e7 0x2a62d985070e89 0x236234808d000d 0x1914036818b0605) (w 0x10fc20186f9054a 0x1ca036c1d30b42 0x11ec16d81c3000a 0x1a039c403022a))) (q (q (w 0x1f4c0e28199011e 0x64113807308e6 0x10fc201802f0422 0x1b603681eb03a6) (w 0xd9c09d81a70119 0x1e5412b81eb00da 0x138c201843f0b42 0x6411387590f6e)) (q (w 0xbc108800301ea 0xc284802e8007 0x6627d85688007 0x17ca017c7e30edd) (w 0x3b4003406d84a2 0x19ac250407381ce 0x23e0548740811b 0xf7c31a832f0d71)))) (q (q (q (w 0x2d62d585f28153 0x3aa05cc7e70d2d 0x1ac325807d0056 0xa9402a406b8392) (w 0x33e39d85f280ab 0x51a06ac6e90be5 0x165a06bc30107b2 0x81c2f940eb868e)) (q (w 0xa6126802881f7 0x43623581dd0901 0x17ca087c1710be5 0x91c2f941158442) (w 0x2ae05585f28233 0x17ca090c2190be5 0x86c2f940bb8176 0x4b60ba85f28247))) (q (q (w 0x17ca098c2430be5 0x5dc2f941338406 0x4f60bd85f28277 0x5fa0a3c21104ad) (w 0x9d42f941638422 0x5c613985f282d3 0x17ca0bac6d70be5 0x9ac2f941778dce)) (q (w 0x5fe36485f282f7 0x17ca0ccc6bb0be5 0x14342f9419b8e42 0x67e34985f2833b) (w 0x17ca0d0c7230be5 0x1f3c2f941a78f26 0x6be3f385f28357 0x17ca0d9c6430be5))))))) (q (q (q (q (q (q (w 0x20942f941bf8d7a 0x70e34185f28383 0x17ca0e6c84b0be5 0x84442040b18162) (w 0x36606c85f283a7 0x17ca097c12f0be5 0xcf42f941d78636 0x786108887283bb)) (q (w 0x742060c0c10be5 0x5542f941d18422 0x78e0f485f282ab 0x17ca092c1250be5) (w 0x84400a40918122 0xb601685f2802b 0x17ca0f2c1ed0be5 0x140c2f941e990a2))) (q (q (w 0x44e08985f283d7 0x17ca027c04f0be5 0xcc2f940c98192 0x15610880548067) (w 0x3660bd86fb01b1 0x67c048848b0d35 0x55417782f70056 0x9e01387028123)) (q (w 0x122c05981d10821 0x1b02059c37306f6 0x12540ed417b8132 0x1874077860283a3) (w 0x1ea0f6c6230bce 0x182c2fd85df01de 0x2430840ef83da 0x3be142828101de)))) (q (q (q (w 0x11a419681570d29 0x334339415786ce 0x11243c787070246 0x7e411940cd854a) (w 0xb2434e878e8247 0xa943e8805f05e2 0x5422c81d083db 0x11240f683030356)) (q (w 0x122c15280ad05ee 0x563e8805f06d2 0x15602a844903b5 0x199c0b9831508c1) (w 0x5424582a50136 0xc9c181405580aa 0x15624a80548137 0x199c17983150135))) (q (q (w 0xda424582a5089a 0x2b600a87d100be 0x122c17986450135 0x2ce05984c08137) (w 0xda42438303062a 0x2ce24380b282e7 0x1c431686630d71 0x170c0fc84830b26)) (q (w 0x18242f886210c4e 0xca40598453092a 0x11040b9832b06a6 0x12cc04d842d0892) (w 0x17c1b382a500aa 0xda400a83570672 0x1e5c0d580ad0fa2 0x1441a98742802b))))) (q (q (q (q (w 0x6cc055800680a3 0x138c3d740558f8a 0x8e011826280bf 0x6f204dc0a90099) (w 0x4f40bb40a9836e 0x4640cd8199038a 0x1674320810c815b 0x12fa059c5a304e2)) (q (w 0x436253847903a6 0x17b209ec8450bd9 0x2c011412f825e 0x3e2005c2eb05c6) (w 0x3f41a08041018e 0x8e28a857d0206 0x129c26d8117088d 0x39406840c789c6))) (q (q (w 0x3460d080d5000e 0x1c0a07cc80b0455 0x4ec2f6402b8056 0x4ee0c384ce822f) (w 0x4ea0b9c7c30bd9 0x61c294413b8866 0x1a942c2841c82ef 0x17b20cdc4650866)) (q (w 0x3bc3f641ab836a 0x6ce00187c081df 0x772079c00301e5 0x56406c41b5834e) (w 0x1760ac805c81b3 0x17b20acc1ff0bd9 0x112c2f6410f821e 0x74622785ec836f)))) (q (q (q (w 0x17b20e9c4430bd9 0x92c2f641db889a 0x16e02d85ec83bb 0x17b202bc0570bd9) (w 0x4c42f6412d825a 0x63e0c785ec8263 0x17b20bcc1790bd9 0x1b42f64195832a)) (q (w 0x6c60d885ec80db 0x58a0d1c1a50345 0x69412d4163834a 0x51e0d2814683db) (w 0x102c20781d502c5 0x69612a84a282c7 0x128a0eac0150c0d 0x11c407941ff80da))) (q (q (w 0xc30642018526 0x1c0c19680348407 0x46c306403586ce 0x6960db81a48237) (w 0x128a103c06d02e5 0x38c01a420d83a2 0xdac0148006806b 0xd9c04d4029891e)) (q (w 0x100c0bc85368137 0xb3401340e383a6 0x5e60e881fe804f 0xebc1c882b30335) (w 0x66e1b387bd01da 0x3e614180c301f1 0x74e1c981c90285 0x1640f48029024d)))))) (q (q (q (q (q (w 0x1a014c0b103d6 0x832058c7090f3e 0x122c0b1412783ba 0xd9c015807482c7) (w 0x79c0d1402b8006 0x82c07481ad0476 0x8fc0c781c481d3 0x68e2af82890412)) (q (w 0x6c20dfc117037d 0xdca0d8c239039e 0x58e22482a502c6 0x73e1e881290fc9) (w 0xd9c3dc84df065e 0x42403e41e987a2 0x1ffc33081f3010a 0x43c0ba408588c6))) (q (q (w 0x5d609681148213 0x4c40ca80f103c9 0x4c40b8810881e3 0x5c602d80728213) (w 0x1834270887f010a 0x7fe0c0871a832b 0x8e405a818f0331 0x4242af82890e9a)) (q (w 0xa3a05ac1330262 0x52c2e44109829e 0xa4c06c40a38146 0x1f1c06d815e81b3) (w 0x63e07682d282bf 0x13843a9846310cd 0x129c259827d0072 0x99a01cc3af0732)))) (q (q (q (w 0x118c23e8311056e 0x8261cc834705ea 0x1d4c05f83410001 0x30c0e580fd0072) (w 0x1b1c1cc83470966 0x14d40c481fa8003 0x6640e381830cea 0x9f4149872b017e)) (q (w 0x42ef820909c2 0x20c023803b0082 0x131436286c7075e 0x1254253836706fa) (w 0x183424c84ef0bf6 0x141c3058607068e 0x167434585a70a2e 0x168c13885a50afa))) (q (q (w 0xbd405c85c90936 0x177c06c81948073 0x52c05185bb00c2 0xe40a281530dda) (w 0xd1c24d85a304e2 0x125430586070b92 0x131424c84ef094e 0x1d8201cc2f50172)) (q (w 0x6ec3af40418fc2 0x181c01c86c5075e 0x5c40a140478c16 0x183426f87ff010a) (w 0x20e3058607068e 0x1cac0ac806b0081 0x16ec2ef808304fa 0x54c376814b0146))))) (q (q (q (q (w 0x141c1388047028a 0x172424d85a70b46 0xbd401c860b0bf6 0xe60af80b9098a) (w 0x1d7c01c84950169 0x10607380068073 0x1d34099813102e9 0xcbc3aa875e808f)) (q (w 0xd9c01c81cf0f72 0x67c3ad86dc8073 0x125402a406b8566 0xe61b380390f76) (w 0x17241b3801b0061 0x43c0e240318072 0x20e05580950226 0x404362803b0001))) (q (q (w 0x141c061814b0126 0x16942be85a70a2e 0x624d85a304e2 0x7cc1af80810b75) (w 0xab400b8013023a 0x1c05e8483039a 0x294041839508a6 0x8042a3819900d6)) (q (w 0x182c1a380010bbe 0xd9c24c85fb0c0e 0x145c24a80390e7a 0x9c42d285510b4e) (w 0x1d7c018849b0b46 0x1a40ac807c8027 0xcdc003836300b6 0x4dc09c872b01ce)))) (q (q (q (w 0xb441ca846f031e 0x124c0008610802f 0x177c2fd86070c16 0x4c23780f3002e) (w 0x125401c873d06ce 0x2ec02340018062 0x3c40d681e5000e 0x702009c6a90262)) (q (w 0x1a00bc3670252 0x12b43d280fb027a 0x100c045840f0d2a 0x421680e3022e) (w 0xe424a8013002e 0x4b43a6400186ce 0x4cc0cf8125022a 0xe52009c0f10262))) (q (q (w 0x504159814b0e5a 0x16942a883470db6 0xacc14d86dc802f 0x154421e87b902fe) (w 0x172400081d90b4a 0xd1c0a04031892a 0x40ec843d06ce 0x1bb40eb86108073)) (q (w 0xc407a81ed0072 0x181c24c8001092a 0x172400b81d88063 0x10f43f5822706ce) (w 0x601886070002 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,77077212323185216298360929),(1,2040039),(4,16979533911),(5,1012734087889932559898323886098),(6,119860794826897),(8,1035937873981612119),(9,118209781334056),(10,1646745),(12,405366852517666820),(13,1720453),(14,14429708438),(15,911157118211362371818760765456),(16,871539107576165385276068249604),(17,8701468186055689696468287898198036),(18,15054128484548450975773),(19,118210989990023),(20,136901479833652),(21,9187446932589075677321),(22,101167016222772),(23,9445881521098660233415),(25,633902377916814773215571378228),(26,69521167628617264081068185),(30,139644487065687),(31,10330361346456203501573),(32,968361341193601156),(34,257506036793998641153001570321),(38,14631493838),(39,6789117975588439728180),(40,932355636938809479),(41,15101321431),(42,118210989965364),(43,110510113611816),(44,10268876852),(46,70125261608029659862286481),(47,140204713124041),(48,10537312308),(49,9187383872848443678865),(50,13577299087540454031401),(51,99135717629532080812924953),(54,136901613223976),(55,1022594089789682378350453776454),(56,1860056472005386327),(57,118208171532420),(58,69521167673658756234920070),(59,1139547610023682263),(60,38387195238940656766623769),(61,16980295801),(63,140204713124062),(67,4685909874125201203225),(68,1950141653927010324),(70,1153058401857896472),(71,4685968444011242053657),(72,1044949476249731124),(77,1153061709319717079),(80,240188780329932554224498057238),(81,8228216214365684899873),(84,15101255890),(86,9335173999871111905332),(88,7932928714643803881604),(89,1697926885487018031),(91,13490167941),(96,127555697942580),(99,1148557009912053919),(100,1067469123385524276),(102,16711753780),(103,14429691956),(104,616558824106055749874933071924),(106,1121500773102043188),(107,1148544363515273416),(109,140202699579596),(111,31133418946813199529541654),(116,69521167556555819269013545),(117,13023869743731403440196),(119,14093884497644615368751),(123,1720444884026351671),(124,572017629506822169),(130,9445746393866841825433),(132,1585320400315981849),(133,4685936917164583100447),(134,77380661434351021366411317),(139,11073388584),(140,136901614297140),(141,15101255782),(143,29319919505384022590332953),(144,103916265185332),(145,272378244293185373484192366609),(147,136902688038952),(148,1148541614467727495),(151,103366374359080),(153,12282388532),(154,1824027674583752780),(157,4685936913316292403231),(159,13490167942),(163,833265996822650921),(170,13154541620),(171,15101255830),(173,122609976516767),(177,1121506816992649257),(178,572013783833567273),(179,532377689335602942868663304217),(180,139100905775156),(181,3579091711206292111377),(182,1153061709319495839),(183,29319845686869884097708052),(185,16711614504),(187,2109625638609076444636702149255176),(188,136902686965800),(189,3468379716619109343251),(190,4464440867097980248089),(194,136901614297112),(197,1794244),(198,1481740908562669641),(200,29319661219451688064376857),(201,1589827299619561545),(203,6653437518339196800118881595760708),(204,139100905914420),(205,64985629476957533373915177),(206,14094147636),(207,10000318516),(208,1121500773101920308),(209,9408668240540165390376),(210,16711360552),(211,1148557009911996468),(213,8560118003803140194344),(215,14429659188),(216,574461306762619314506298589224),(217,1121518367436030152),(218,9408979025201693409332),(219,16712015912),(220,122060220309636),(222,1818839),(223,828762946682650664),(225,140754468184116),(228,126457260597391),(232,136904835670056),(233,569519521387264314457717989526),(234,1253448),(235,139100570230836),(237,15638011944),(238,136901614297128),(239,4685941416917530648584),(240,860291444220592181),(241,1148554809278128180),(244,77380661330765482835902654),(245,136904768413748),(247,139104932864148),(248,105015575683230),(250,139104932864188),(251,257515709381291294091886362632),(254,138551150108828),(255,108205022563483070654767177),(257,2039910),(258,1843415),(259,16710533160),(262,136902688047144),(265,1013428127618302111),(267,123622995624112820179902484),(270,38387453524891682654838825),(271,12986944728737727979552),(278,140754199715892),(312,3481969),(316,257515709381291294091886379016),(330,3800421132487614603286),(340,15237582615368918556697),(393,140754468610253),(402,1720389),(406,118211594543254),(416,12986944719391476154397),(427,123709689569481),(434,140204713124028),(447,1794249),(473,1761301),(489,1657385142991847469),(491,140754468806875),(524,4685968447862754230310),(546,140754468683982),(554,314474552710770677824434339881),(563,9187298273665976377398),(564,1761476),(599,13614165527149926465544),(606,76473745614119079718666312),(613,126457259827241),(640,1121524412534292534),(642,31435871731111196889497625),(644,2064437),(649,15436677225),(651,3547417),(655,3800421132487614603289),(664,222105241501740),(668,10330568516987066195975),(670,8486204919017993150497),(680,3514697),(683,222657145061452),(685,140202833862860),(686,140754603188397),(691,572013783833829449),(696,1860056471602651158),(701,1286291),(702,3514721),(708,12987079838376621506589),(726,4685936918815528181785),(793,31133418915280303409061913),(795,3383639),(797,2056340),(798,140754468937876),(800,3383679),(803,101715094208552),(804,140204713124076),(806,141303955292256),(809,141304358969468),(810,141303955308668),(815,140204713124072),(818,9408668240540568117398),(821,101712878960664),(823,14094541001),(829,1855536379099422752),(832,1761428),(836,1148557009912398008),(837,3383655),(840,140752589545632),(855,14429692038),(857,3449161),(866,544988887534608416),(867,1585320401322975264),(869,140204578291884),(870,136901614051380),(872,139650795937950),(878,12101532540045925859396),(882,554659404659050867546205044872),(886,85768416796697),(891,140754468946125),(897,14430027926),(899,16711753912),(904,12101532526851450413073),(908,1143993478645424169),(911,1153061709118161007),(914,9664077865),(917,140200551743647),(939,99135754491495030974652441),(958,139104932864184),(959,140204444491960),(960,188031454339142),(966,100615985488004),(972,227054990180374),(974,572013784035156041),(976,6789226075724130082855),(982,1761413),(983,17181909193),(985,1148557009912316094),(988,14899929286),(989,122060220809351),(996,1585320401456799761),(997,14094147737),(998,14429692057),(1007,1761481),(1035,1139547610023387289),(1036,139104932921569),(1066,140754199961753),(1076,227057674805342)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2544196,get4 s2544196 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2544196 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xd9c00087bb00a9 0x63058493092a 0x4a424a819f0d01 0x1b12000c00106ce) (w 0x13140d7860b0146 0x125400083d1075e 0x17540a485de802f 0x19bc00b86068063)) (q (w 0xf7c1ec830306ce 0x1bdc06d40018002 0xd1c07583f2802f 0x160404487028073) (w 0xd1c01c83f30566 0x43422f81e08073 0x1fc1b284e301b6 0x127a01dc0030c92))) (q (q (w 0x138c00b4047836e 0x3a200bc4a700fe 0x132002c003000a 0x1df4274810500ee) (w 0x1a636881e080b7 0x181c2ef83470b59 0x172430687df02b6 0x11a40de80030c16)) (q (w 0x5e00b861280d7 0x17a430c814b0071 0xaac0ad84cb01b6 0x6f41d780030fbe) (w 0x1a0404b84690536 0x1ac00b85088073 0x42a00bc2050c1e 0x694307406b877e)))) (q (q (q (w 0xd203ec01700ef 0x1ac26085fb00d2 0x101402685df0952 0x80c00184a302b6) (w 0xec3098469037a 0x38438182cd065a 0x29c1b3801b000e 0x1ac2ef401b8d02)) (q (w 0x6c12685fb02b6 0x6f4234803b0c26 0x80c2ea83ab0c22 0x1f400b860f0c16) (w 0x5e10280170f9a 0x11940c384af00c9 0xd602481f90876 0x1b7201dc1b70939))) (q (q (w 0x1acc38182b3064a 0x1b1c0b78579017a 0x72024c367068e 0x1bb42ef86af01da) (w 0x10c400b80490296 0x172430782030766 0x35c271809a802f 0x1260ee8172803b)) (q (w 0x182a00bc0170c0d 0x5c026c3670152 0x1424001801c802f 0x1a603b8016803b) (w 0xac38181c90dc9 0x21a42c9806503e6 0x5740e983af07c2 0x177c13e85bb01ba))))) (q (q (q (q (w 0x17ec035821d006a 0x183423284cb049a 0x1f2c00d402b8006 0xac1b384a109d6) (w 0x142200dc60b0c26 0x5c034801b00b6 0x181c307801d0c1e 0x7fc03740178fbe)) (q (w 0x6e15c84650d16 0x5da00ec19307e5 0x175a015c4350572 0xd62ed85dd0f3a) (w 0x182c02dc0110c25 0xc00b860900cb 0x1e7430640698c1e 0xebc00e406b8006))) (q (q (w 0x18241a3820300fe 0x43200ec0170c1e 0xebc03f406f8522 0x7600e806880ef) (w 0x7600e814f0b91 0x173a03bc07701bd 0x32c06285d300de 0x176c2e384e300ee)) (q (w 0x183c00b86090006 0x1a400e85c70dda 0x5b4063401d8c0e 0x1f6101860e80df) (w 0xa54069806f0bbd 0x182427184a10c8e 0x74034860f002e 0x7442a807d0bf6)))) (q (q (q (w 0x181c307806909c6 0x182200ec5090c16 0x47c2fd4069802e 0x1f60ea85c880df) (w 0x1a401e806f05be 0x194c3d7403d803a 0x74307803d00df 0x15dc10b8024807b)) (q (w 0x18341db80710a1e 0xc093809f0c26 0x61438340258c1e 0x183a012c60f004a) (w 0x16ea012c02500de 0x54401885c900c6 0x183c01e8025029e 0x175424b8069003a))) (q (q (w 0x193401d401d8c16 0x51c307801d07d6 0x74308877d01ea 0xfda012c4970c1e) (w 0x143c19c86370f02 0x1a440a2810303ee 0x12c15c83d7088a 0x181c289860d03ba)) (q (w 0x1844326877d093a 0x1a424b83eb0006 0x74012860f013e 0x156c0b28612804b) (w 0xfec20083af0626 0x19ac2fd85c9020e 0x1844326877d03de 0x125c307820307d6)))))) (q (q (q (q (q (w 0x1422018c01d004a 0xc430785c9102e 0x1eba012c01d004a 0x74307861109d2) (w 0x762ea8497004a 0x96304800300c9 0x177c23e872b0e3d 0x1dc3cc814b0b26)) (q (w 0xc625382b9068e 0x32c2fd81dd0345 0x114c0468031017a 0x184428986490aba) (w 0x94329860b0c0e 0x183c30480030406 0x1441814025802e 0x16ec02e82a50316))) (q (q (w 0x15c42ef85770f92 0x11942bd80cb011e 0x19ac1064031876e 0x197c09f86130062) (w 0x80c30586110bf6 0x7401281d1024e 0x9600b860f0c12 0xc615c818d0ead)) (q (w 0xc42e480af0c79 0xd1c32a807f075e 0x44306861100b6 0xc265860b0c0e) (w 0x5c3078609003a 0x2dc0b14011804a 0x94008860f003a 0x4ac34884448023)))) (q (q (q (w 0x206427481f507ae 0x183c008861103de 0x8a008c497003a 0x2c2a44017829e) (w 0xacc381400b832e 0xa6c07f817d017a 0x12c3408469012e 0x167432080ee803b)) (q (w 0x184c00086088047 0x4d410f8556804b 0x42018c3410b12 0x5440184011892a) (w 0xf600881ae8063 0x14600881690981 0xf402ec07b0c21 0xa6008802880c7))) (q (q (w 0x80c305879d0ca9 0x183c30381ef045a 0x5401e80630c12 0x5600880590c22) (w 0xbca031c3390425 0x1540ed82cd00ae 0x7a02bc011054a 0x3dc1e985310062)) (q (w 0x167432084650166 0x168c13885a50afa 0x542e44031868e 0x15e02b860680cb) (w 0x2641dd80190015 0xc42c486c5013a 0x17543768109002e 0x126427683470386))))) (q (q (q (q (w 0x16942be85510012 0x400883eb0936 0x18c00f4001886e 0x16ec01185df02c2) (w 0x119438880f901ee 0x182c234811b0536 0x15442ce86410002 0x126c2d182710b4a)) (q (w 0x19402b8611086e 0x63088009004a 0x42fd80110025 0x1f7c303400180ba) (w 0x169c28b801c8013 0x33a005c43d0936 0x2c03240138022 0x184403d80010012))) (q (q (w 0x2600882068003 0xb34224802705e5 0x2e00882a500aa 0x183a002c0050161) (w 0x183a00bc0010012 0x2c30340018002 0xd9c0ce86ed02ce 0x44001800b0996)) (q (w 0x5c0328001009a 0x76154867a802f 0xdd402880c906f5 0x18ec008806102d2) (w 0x6aa00fc01100c2 0x141413c8181006e 0x1df409081f48047 0x5e2012c01103de)))) (q (q (q (w 0x79c0d840278022 0x4bc0df80d10332 0x6dc03681170266 0x7430040318022) (w 0xedc01a814f0f3a 0x1934252401d898a 0x9c0188607003a 0x1b40db81d70182)) (q (w 0x18240328003002a 0x443088001002e 0x53c09185b8803b 0x62c19c85d3001a) (w 0xa940488433003e 0x7ac00885fd08ce 0xc60088079076e 0x5ec01f85390041))) (q (q (w 0xd42878577029e 0x112408c81d710d2 0xc03c80310a02 0x8600883b7098a) (w 0x34065816b0b81 0x2440f5818b0c02 0x8430b82a50892 0x860088003076e)) (q (w 0x16fc0a681f90089 0x17fc00680cb030e 0x7c0f5818b0bb2 0x10cc15284490122) (w 0xc01086150c3e 0x2b2010c011004a 0xb43c680d5050e 0x17fc2f181330232))))))) (q (q (q (q (q (w 0x187c2b3851f078a 0xc00e802100d6 0x9400b860900ca 0x7600886110002) (w 0x1b40db80270979 0x10cc02240218022 0x340a787190b8a 0x7c0c5865f0bba)) (q (w 0x4415284490122 0x8406581870c0e 0x7ac32f8604801b 0x17f200fc0110892) (w 0x4400f8619034e 0x189402f8614803f 0x17c3144021804a 0x7c010800d0c2e))) (q (q (w 0xd1c011400d8006 0x1a242ee814f0862 0x45c03681b703ae 0x4415c80cb0a3e) (w 0x184c0d385fa803f 0x19400e800d003e 0x400b86090c22 0x1b4023401f8022)) (q (w 0x138c0d385ff0a3e 0x34012801f0c4a 0x18243088065003a 0x7e0088001002e) (w 0xebc3d9828b0369 0xec0c880a10bca 0x70c300853d0196 0x187c27181a7068e)))) (q (q (q (w 0x74006801f0c52 0x1824308802500ca 0x5400b80010006 0x183c24980018022) (w 0x66c0208074801b 0x182401e85c8802b 0xcc0fe86ca802f 0x7a424e802f03e2)) (q (w 0xcbc00180cf09ce 0x7600881b30f72 0x32004c0090019 0x59a00fc011019a) (w 0x4c00a85cf029e 0xc2658367010e 0x3400587ad0c0e 0x542f14021830e))) (q (q (w 0x8423284190506 0x132c3d68367030e 0x5600680030016 0x187c0b380130a79) (w 0x132c1b380f5002a 0x3400586070006 0x177c14184188027 0x46c039818708ca)) (q (w 0x132c3d6801302ae 0x4e00680030016 0x5600980390019 0x184c0dc80730039) (w 0x4259805302ae 0x2e00687ad0016 0x4c00580150c15 0x18242fd8009002e))))) (q (q (q (q (w 0x2441bf83568017 0x4400682a50892 0x6a400782e68027 0x3e2a585230086) (w 0x5600681a50b91 0x44439280370055 0x172402c86cd009e 0x34c2ef80110406)) (q (w 0x1f41a38295017a 0x340058203002a 0x147c00f8606802b 0x56004800b002a) (w 0x183200bc7070019 0x560068003002a 0x11542ef804f0e49 0x1b343bf86130276))) (q (q (w 0xae400085c900b2 0x44006807d0406 0x182a000c60b0012 0x147c009c6070026) (w 0x54004800b0002 0x17ec00680030c1a 0x26024800c8003 0x12005c1a1000d)) (q (w 0x182400881190266 0x464099802d0012 0x16008800d0002 0xa4433280e50015) (w 0x2e00881190266 0x3408c80170c0d 0xa42e440158022 0x2c2ef401d801a)))) (q (q (w 0xc306805b0c66 0x5c0028015003a 0x3408c8133005a 0x2e00880010012) (w 0x6400387a1001d 0x1d5c14d830702aa 0xf042a585df00ce 0x159c0ef801b078a)) (q (w 0x4c30982b90096 0x80c00180170996 0xb400485c9000a 0xa400581190266) (w 0xe008800d0002 0x2c00181e30c15 0x8800d0002 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h32 h44 h56 h58 h59 h64 h96 h106 h108 h110 h114 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have good : Claims4 f s2544196 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1230 u96 96) u120 120),(R (R Z2487 u108 108) u110 110),Z4058⟩,⟨Z402,Z1571,(R (R u56 Z2884 56) u64 64),Z402⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z1895 101),Z3328,(R (R Z590 u28 28) u44 44)⟩,⟨Z936,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3764,Z936⟩⟩,⟨⟨(R u1 Z91 1),(R Z1338 u122 122),Z2636,Z4138⟩,⟨Z473,(R u114 Z1750 114),(R (R (R Z3101 u108 108) u122 122) u123 123),Z473⟩,⟨(R Z669 u69 69),(R u37 Z1960 37),Z3505,(R Z669 u69 69)⟩,⟨(R Z983 u81 81),(R u101 Z2317 101),Z3861,(R Z983 u81 81)⟩⟩,⟨⟨Z156,(R Z1393 u123 123),(R u114 Z2676 114),Z156⟩,⟨Z516,(R Z1788 u33 33),(R (R Z3209 u110 110) u122 122),Z516⟩,⟨Z774,Z2022,Z3613,Z774⟩,⟨(R u85 Z1062 85),Z2394,Z3911,(R u85 Z1062 85)⟩⟩,⟨⟨Z184,(R u85 Z1482 85),(R (R Z2803 u117 117) u120 120),Z184⟩,⟨Z547,Z1825,(R Z3263 u123 123),Z547⟩,⟨Z812,(R Z2060 u120 120),Z3680,Z812⟩,⟨(R u85 Z1156 85),Z2426,Z3969,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z1274 121),(R u114 Z2586 114),(R (R Z4069 u32 32) u96 96)⟩,⟨(R u65 Z434 65),Z1592,(R u121 Z2941 121),(R u65 Z434 65)⟩,⟨Z605,(R u37 Z1907 37),Z3341,Z605⟩,⟨Z954,Z2207,Z3816,Z954⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z2645 u123 123),Z4153⟩,⟨(R u106 Z492 106),(R u114 Z1754 114),(R u121 Z3137 121),(R u106 Z492 106)⟩,⟨Z698,(R u101 Z1986 101),Z3514,Z698⟩,⟨(R Z1013 u28 28),Z2344,Z3866,(R Z1013 u28 28)⟩⟩,⟨⟨Z160,Z1428,(R u114 Z2687 114),Z160⟩,⟨Z521,Z1798,(R (R (R Z3233 u59 59) u61 61) u64 64),Z521⟩,⟨Z781,Z2029,Z3651,Z781⟩,⟨(R u21 Z1080 21),Z2409,(R (R Z3925 u32 32) u96 96),(R u21 Z1080 21)⟩⟩,⟨⟨Z285,Z1496,(R u56 Z2814 56),Z285⟩,⟨Z554,(R Z1843 u44 44),Z3302,Z554⟩,⟨Z883,(R u121 (R u106 Z2096 106) 121),Z3721,Z883⟩,⟨(R u85 Z1167 85),Z2430,Z3980,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1288,(R (R u114 Z2592 114) u122 122),(R (R Z4077 u32 32) u96 96)⟩,⟨(R u65 Z447 65),Z1598,(R (R (R u121 Z2945 121) u122 122) u123 123),(R u65 Z447 65)⟩,⟨(R Z615 u108 108),(R u37 Z1913 37),Z3434,(R Z615 u108 108)⟩,⟨Z968,(R (R Z2220 u108 108) u123 123),Z3825,Z968⟩⟩,⟨⟨(R u65 Z129 65),Z1369,(R u56 Z2653 56),(R u65 Z129 65)⟩,⟨Z499,(R u114 (R u106 Z1758 106) 114),(R Z3155 u117 117),Z499⟩,⟨Z734,(R u101 Z1997 101),Z3524,Z734⟩,⟨Z1037,Z2383,Z3883,Z1037⟩⟩,⟨⟨Z174,Z1435,(R Z2698 u120 120),Z174⟩,⟨Z530,Z1808,Z3239,Z530⟩,⟨Z792,Z2042,Z3658,Z792⟩,⟨(R u85 Z1107 85),Z2414,Z3944,(R u85 Z1107 85)⟩⟩,⟨⟨Z331,Z1543,Z2850,Z331⟩,⟨Z558,(R Z1866 u108 108),Z3317,Z558⟩,⟨Z920,(R u106 Z2152 106),Z3746,Z920⟩,⟨Z1180,(R (R Z2458 u44 44) u64 64),Z4031,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1326,(R (R Z2616 u49 49) u59 59),Z4113⟩,⟨Z460,(R Z1603 u96 96),Z3052,Z460⟩,⟨Z647,(R u101 Z1937 101),Z3470,Z647⟩,⟨Z972,(R u37 Z2278 37),Z3830,Z972⟩⟩,⟨⟨Z149,(R Z1389 u123 123),(R u56 Z2665 56),Z149⟩,⟨(R u106 Z504 106),Z1773,Z3199,(R u106 Z504 106)⟩,⟨Z767,Z2011,Z3575,Z767⟩,⟨Z1041,Z2389,Z3902,Z1041⟩⟩,⟨⟨Z178,(R Z1442 u96 96),(R u114 Z2796 114),Z178⟩,⟨Z543,(R Z1812 u97 97),(R Z3258 u123 123),Z543⟩,⟨Z805,Z2050,Z3665,Z805⟩,⟨Z1129,Z2420,Z3952,Z1129⟩⟩,⟨⟨Z343,(R Z1547 u96 96),(R (R Z2855 u117 117) u120 120),Z343⟩,⟨Z567,(R u37 Z1873 37),Z3322,Z567⟩,⟨(R u114 Z925 114),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3760,(R u114 Z925 114)⟩,⟨(R u56 Z1201 56),(R (R Z2483 u108 108) u110 110),Z4049,(R u56 Z1201 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z1265 121),(R u121 (R u114 Z2516 114) 121),Z4063⟩,⟨Z403,Z1572,(R (R u56 Z2885 56) u64 64),Z403⟩,⟨(R (R Z591 u28 28) u44 44),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3333,(R (R Z591 u28 28) u44 44)⟩,⟨Z941,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3784,Z941⟩⟩,⟨⟨(R u1 Z92 1),(R Z1339 u122 122),(R Z2641 u123 123),Z4139⟩,⟨(R Z484 u42 42),Z1751,(R (R (R Z3102 u108 108) u122 122) u123 123),(R Z484 u42 42)⟩,⟨Z671,(R u37 Z1971 37),Z3508,Z671⟩,⟨(R Z985 u81 81),(R u101 Z2322 101),Z3862,(R Z985 u81 81)⟩⟩,⟨⟨Z157,Z1422,(R u114 Z2677 114),Z157⟩,⟨Z518,(R Z1791 u33 33),(R (R Z3210 u110 110) u122 122),Z518⟩,⟨Z775,(R u56 Z2025 56),Z3632,Z775⟩,⟨(R u85 Z1066 85),Z2399,Z3915,(R u85 Z1066 85)⟩⟩,⟨⟨Z185,(R u85 Z1487 85),Z2806,Z185⟩,⟨Z548,(R Z1839 u44 44),Z3291,Z548⟩,⟨Z814,(R Z2062 u120 120),Z3690,Z814⟩,⟨(R u85 Z1157 85),Z2427,Z3972,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1277 121),(R (R u114 Z2588 114) u122 122),(R (R Z4070 u32 32) u96 96)⟩,⟨(R u65 Z437 65),Z1595,(R u121 Z2942 121),(R u65 Z437 65)⟩,⟨Z612,(R u37 Z1908 37),Z3352,Z612⟩,⟨(R Z959 u17 17),Z2209,Z3820,(R Z959 u17 17)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z2646 u123 123),Z4165⟩,⟨(R u106 Z495 106),(R u114 (R u106 Z1755 106) 114),(R u121 Z3138 121),(R u106 Z495 106)⟩,⟨Z709,(R u101 Z1987 101),Z3515,Z709⟩,⟨(R Z1014 u28 28),Z2345,Z3868,(R Z1014 u28 28)⟩⟩,⟨⟨Z161,Z1429,(R u114 Z2688 114),Z161⟩,⟨Z522,Z1799,(R (R (R Z3234 u59 59) u61 61) u64 64),Z522⟩,⟨Z784,(R u56 Z2030 56),Z3652,Z784⟩,⟨(R u21 Z1083 21),Z2411,Z3933,(R u21 Z1083 21)⟩⟩,⟨⟨Z287,Z1532,(R u56 Z2815 56),Z287⟩,⟨Z555,(R Z1844 u44 44),(R (R Z3314 u96 96) u120 120),Z555⟩,⟨Z894,(R u121 (R u106 Z2100 106) 121),Z3722,Z894⟩,⟨(R u85 Z1168 85),Z2435,Z4017,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1315,(R (R u114 Z2593 114) u122 122),(R (R Z4078 u32 32) u96 96)⟩,⟨(R u65 Z450 65),Z1599,(R u58 (R u57 Z2947 57) 58),(R u65 Z450 65)⟩,⟨(R Z616 u108 108),(R u101 Z1932 101),Z3436,(R Z616 u108 108)⟩,⟨Z969,(R (R Z2221 u108 108) u123 123),Z3826,Z969⟩⟩,⟨⟨(R u65 Z130 65),Z1370,(R u56 Z2654 56),(R u65 Z130 65)⟩,⟨(R u106 Z500 106),Z1765,Z3158,(R u106 Z500 106)⟩,⟨Z743,(R u101 Z1998 101),Z3545,Z743⟩,⟨Z1038,Z2385,Z3886,Z1038⟩⟩,⟨⟨Z175,Z1436,Z2753,Z175⟩,⟨Z531,Z1809,Z3246,Z531⟩,⟨Z795,Z2044,Z3660,Z795⟩,⟨(R u85 Z1108 85),Z2415,Z3945,(R u85 Z1108 85)⟩⟩,⟨⟨Z333,Z1544,Z2851,Z333⟩,⟨Z560,(R Z1868 u108 108),Z3318,Z560⟩,⟨(R u114 Z922 114),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3752,(R u114 Z922 114)⟩,⟨Z1182,(R (R Z2460 u44 44) u64 64),(R (R Z4035 u32 32) u96 96),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1328,(R (R Z2618 u49 49) u59 59),Z4124⟩,⟨Z462,Z1712,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z462⟩,⟨Z648,(R u101 Z1938 101),Z3475,Z648⟩,⟨Z980,(R (R Z2299 u41 41) u61 61),Z3854,Z980⟩⟩,⟨⟨Z150,(R Z1390 u123 123),(R u56 Z2666 56),Z150⟩,⟨(R u106 Z505 106),Z1774,(R (R Z3205 u110 110) u122 122),(R u106 Z505 106)⟩,⟨Z771,Z2016,Z3577,Z771⟩,⟨(R u21 Z1044 21),Z2390,(R (R Z3903 u32 32) u96 96),(R u21 Z1044 21)⟩⟩,⟨⟨Z179,(R Z1445 u96 96),(R u114 Z2797 114),Z179⟩,⟨Z544,(R Z1813 u97 97),(R Z3259 u123 123),Z544⟩,⟨Z807,Z2052,Z3666,Z807⟩,⟨(R u21 Z1130 21),Z2421,Z3954,(R u21 Z1130 21)⟩⟩,⟨⟨Z346,(R Z1550 u96 96),(R (R Z2856 u117 117) u120 120),Z346⟩,⟨Z576,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3323,Z576⟩,⟨(R u114 Z927 114),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3761,(R u114 Z927 114)⟩,⟨(R Z1203 u32 32),(R (R Z2484 u108 108) u110 110),(R (R Z4050 u32 32) u96 96),(R Z1203 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z1268 121),(R u114 Z2579 114),Z4064⟩,⟨Z404,Z1573,(R u121 Z2939 121),Z404⟩,⟨Z597,Z1905,Z3335,Z597⟩,⟨Z944,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3787,Z944⟩⟩,⟨⟨(R u1 Z103 1),(R Z1340 u122 122),(R Z2642 u123 123),Z4140⟩,⟨Z488,(R u114 (R u106 Z1752 106) 114),(R (R Z3104 u108 108) u122 122),Z488⟩,⟨Z672,Z1983,Z3510,Z672⟩,⟨Z989,(R Z2325 u110 110),Z3863,Z989⟩⟩,⟨⟨Z158,Z1423,Z2681,Z158⟩,⟨Z519,Z1796,Z3211,Z519⟩,⟨Z777,Z2026,Z3641,Z777⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2401,Z3917,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z186,(R u85 Z1490 85),(R u56 Z2811 56),Z186⟩,⟨Z550,(R Z1840 u44 44),Z3293,Z550⟩,⟨Z816,(R Z2063 u120 120),Z3716,Z816⟩,⟨(R u85 Z1159 85),Z2428,Z3974,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1280 121),(R (R u114 Z2589 114) u122 122),(R (R Z4072 u32 32) u96 96)⟩,⟨(R u65 Z440 65),Z1596,(R u121 Z2943 121),(R u65 Z440 65)⟩,⟨(R Z613 u108 108),(R u37 Z1910 37),Z3417,(R Z613 u108 108)⟩,⟨(R Z962 u17 17),(R (R Z2217 u108 108) u123 123),Z3821,(R Z962 u17 17)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1365 u25 25) u28 28) u59 59),Z2647,Z4166⟩,⟨Z497,(R u106 Z1756 106),(R u121 Z3143 121),Z497⟩,⟨(R Z720 u110 110),(R u101 Z1995 101),Z3517,(R Z720 u110 110)⟩,⟨(R Z1015 u28 28),(R Z2354 u42 42),Z3880,(R Z1015 u28 28)⟩⟩,⟨⟨Z164,Z1430,(R u114 Z2689 114),Z164⟩,⟨Z525,Z1800,(R (R Z3236 u59 59) u64 64),Z525⟩,⟨Z788,(R u56 Z2031 56),Z3654,Z788⟩,⟨(R u85 Z1103 85),Z2412,Z3939,(R u85 Z1103 85)⟩⟩,⟨⟨Z288,Z1533,(R Z2832 u53 53),Z288⟩,⟨Z556,Z1845,(R (R Z3315 u96 96) u120 120),Z556⟩,⟨Z897,(R u121 Z2102 121),Z3724,Z897⟩,⟨(R u85 Z1170 85),Z2444,(R (R Z4019 u32 32) u96 96),(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1317,Z2594,Z4105⟩,⟨Z455,(R Z1600 u96 96),(R u58 (R u57 Z2950 57) 58),Z455⟩,⟨(R Z617 u108 108),(R u101 Z1934 101),Z3437,(R Z617 u108 108)⟩,⟨Z970,(R Z2222 u123 123),Z3828,Z970⟩⟩,⟨⟨Z139,Z1372,Z2657,Z139⟩,⟨(R u106 Z501 106),Z1770,Z3186,(R u106 Z501 106)⟩,⟨Z755,(R u101 Z2000 101),Z3547,Z755⟩,⟨Z1039,Z2387,Z3896,Z1039⟩⟩,⟨⟨Z176,Z1440,(R u56 Z2768 56),Z176⟩,⟨Z539,Z1810,Z3251,Z539⟩,⟨(R Z798 u32 32),Z2046,Z3661,(R Z798 u32 32)⟩,⟨(R u85 Z1109 85),Z2416,(R (R Z3946 u32 32) u96 96),(R u85 Z1109 85)⟩⟩,⟨⟨Z334,Z1545,Z2852,Z334⟩,⟨Z565,(R Z1869 u108 108),Z3319,Z565⟩,⟨Z923,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3756,Z923⟩,⟨(R u56 Z1189 56),(R (R Z2461 u44 44) u64 64),Z4038,(R u56 Z1189 56)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z1336 u122 122),(R Z2619 u59 59),Z4131⟩,⟨Z470,(R (R (R Z1737 u33 33) u42 42) u50 50),(R (R (R Z3099 u108 108) u122 122) u123 123),Z470⟩,⟨Z656,(R Z1957 u110 110),Z3488,Z656⟩,⟨Z981,(R u101 Z2313 101),Z3858,Z981⟩⟩,⟨⟨Z151,(R Z1391 u123 123),Z2667,Z151⟩,⟨Z512,Z1782,(R Z3206 u122 122),Z512⟩,⟨Z772,(R u56 Z2017 56),Z3578,Z772⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2391,Z3906,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z180,(R u85 Z1475 85),(R u114 Z2798 114),Z180⟩,⟨Z545,(R Z1814 u97 97),(R Z3260 u123 123),Z545⟩,⟨Z808,Z2055,Z3668,Z808⟩,⟨(R u21 Z1131 21),Z2424,Z3960,(R u21 Z1131 21)⟩⟩,⟨⟨Z400,Z1553,(R (R u56 Z2880 56) u64 64),Z400⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 Z1889 101),Z3325,(R (R Z588 u28 28) u44 44)⟩,⟨(R u114 Z929 114),Z2170,Z3762,(R u114 Z929 114)⟩,⟨Z1214,(R Z2485 u110 110),Z4053,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u121 Z1271 121),(R u114 Z2583 114),(R (R Z4067 u32 32) u96 96)⟩,⟨Z405,Z1591,(R u121 Z2940 121),Z405⟩,⟨Z603,(R u37 Z1906 37),Z3339,Z603⟩,⟨Z945,(R (R Z2195 u44 44) u59 59),Z3789,Z945⟩⟩,⟨⟨(R u65 Z116 65),Z1341,(R Z2644 u123 123),Z4151⟩,⟨(R u106 Z489 106),(R u106 Z1753 106),(R u121 Z3132 121),(R u106 Z489 106)⟩,⟨Z684,(R u101 Z1985 101),Z3512,Z684⟩,⟨Z995,Z2333,Z3864,Z995⟩⟩,⟨⟨Z159,Z1424,Z2682,Z159⟩,⟨Z520,Z1797,(R (R (R Z3232 u59 59) u61 61) u64 64),Z520⟩,⟨Z778,(R u56 Z2028 56),Z3645,Z778⟩,⟨Z1076,Z2408,Z3918,Z1076⟩⟩,⟨⟨Z187,(R u85 Z1493 85),(R u56 Z2812 56),Z187⟩,⟨Z551,(R Z1842 u44 44),Z3296,Z551⟩,⟨Z818,(R u121 (R u106 Z2093 106) 121),Z3719,Z818⟩,⟨(R u85 Z1166 85),Z2429,Z3979,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1282 u81 81),(R (R u114 Z2591 114) u122 122),(R (R Z4076 u32 32) u96 96)⟩,⟨(R u65 Z441 65),Z1597,(R u121 Z2944 121),(R u65 Z441 65)⟩,⟨(R Z614 u108 108),(R u37 Z1911 37),Z3432,(R Z614 u108 108)⟩,⟨Z967,(R (R Z2219 u108 108) u123 123),Z3823,Z967⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1366 u28 28) u59 59),(R u56 Z2652 56),(R u65 Z128 65)⟩,⟨(R u106 Z498 106),(R u114 Z1757 114),(R u121 Z3144 121),(R u106 Z498 106)⟩,⟨(R Z723 u110 110),(R u101 Z1996 101),Z3521,(R Z723 u110 110)⟩,⟨Z1017,Z2382,Z3881,Z1017⟩⟩,⟨⟨Z172,Z1434,Z2693,Z172⟩,⟨Z528,Z1801,(R (R Z3237 u59 59) u61 61),Z528⟩,⟨Z790,Z2033,Z3656,Z790⟩,⟨(R u85 Z1104 85),Z2413,Z3940,(R u85 Z1104 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1536,Z2849,(R Z298 u69 69)⟩,⟨Z557,(R Z1865 u108 108),(R (R Z3316 u96 96) u120 120),Z557⟩,⟨(R (R Z906 u17 17) u50 50),(R u121 Z2106 121),Z3737,(R (R Z906 u17 17) u50 50)⟩,⟨(R u85 Z1171 85),(R (R Z2456 u44 44) u64 64),Z4022,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1325,(R (R Z2615 u49 49) u59 59),Z4107⟩,⟨Z459,(R Z1601 u96 96),(R u58 (R u57 Z2953 57) 58),Z459⟩,⟨Z645,(R u101 Z1935 101),Z3439,Z645⟩,⟨Z971,Z2276,Z3829,Z971⟩⟩,⟨⟨Z141,Z1375,(R u56 Z2664 56),Z141⟩,⟨(R u106 Z503 106),Z1771,Z3188,(R u106 Z503 106)⟩,⟨Z756,Z2009,Z3572,Z756⟩,⟨Z1040,Z2388,Z3897,Z1040⟩⟩,⟨⟨Z177,(R Z1441 u96 96),(R (R Z2778 u50 50) u53 53),Z177⟩,⟨Z542,Z1811,Z3252,Z542⟩,⟨Z804,Z2048,Z3663,Z804⟩,⟨(R u85 Z1111 85),Z2418,Z3949,(R u85 Z1111 85)⟩⟩,⟨⟨Z335,Z1546,(R (R Z2853 u117 117) u120 120),Z335⟩,⟨Z566,(R Z1870 u108 108),Z3321,Z566⟩,⟨(R u114 Z924 114),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3758,(R u114 Z924 114)⟩,⟨(R u56 Z1195 56),(R (R Z2482 u108 108) u110 110),Z4043,(R u56 Z1195 56)⟩⟩⟩,⟨⟨⟨Z88,(R Z1337 u122 122),Z2630,Z4134⟩,⟨Z471,(R u106 Z1749 106),(R (R Z3100 u122 122) u123 123),Z471⟩,⟨(R Z665 u69 69),(R u37 Z1959 37),Z3500,(R Z665 u69 69)⟩,⟨Z982,(R u101 Z2316 101),Z3860,Z982⟩⟩,⟨⟨Z155,(R Z1392 u123 123),(R u114 Z2675 114),Z155⟩,⟨Z515,Z1785,(R (R Z3207 u110 110) u122 122),Z515⟩,⟨Z773,(R u56 Z2019 56),Z3579,Z773⟩,⟨(R u85 Z1060 85),Z2392,Z3909,(R u85 Z1060 85)⟩⟩,⟨⟨Z182,(R u85 Z1481 85),Z2799,Z182⟩,⟨Z546,Z1818,(R Z3262 u123 123),Z546⟩,⟨Z810,(R Z2058 u120 120),Z3670,Z810⟩,⟨(R u21 Z1133 21),Z2425,(R (R Z3966 u32 32) u96 96),(R u21 Z1133 21)⟩⟩,⟨⟨Z401,Z1566,(R (R u56 Z2881 56) u64 64),Z401⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1891 101),Z3327,(R (R Z589 u28 28) u44 44)⟩,⟨(R Z930 u81 81),Z2188,Z3763,(R Z930 u81 81)⟩,⟨Z1220,(R Z2486 u108 108),Z4056,Z1220⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
