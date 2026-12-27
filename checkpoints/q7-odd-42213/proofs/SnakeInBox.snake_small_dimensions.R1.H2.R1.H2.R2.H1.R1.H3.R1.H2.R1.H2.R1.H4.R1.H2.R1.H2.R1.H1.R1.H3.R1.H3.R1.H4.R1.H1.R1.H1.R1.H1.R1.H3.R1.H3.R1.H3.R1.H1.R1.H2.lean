import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s2730253 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15301697636) (lf 57349) (lf 57349)) (lf 1925293) (lf 6510223439) (lf 3440925)) (node (lf 112710479093893) (lf 132503030833297) (lf 193520556802128) (lf 3293515)) (node (lf 819742003734659206) (lf 68723839311925) (lf 68727060930605) (lf 131951059927056)) (node (lf 319523) (lf 6912860231) (lf 2072701) (lf 11275075624))) (node (node (node (lf 4630814725) (lf 16107110512) (lf 4630814725) (lf 4630814725)) (lf 12684992653) (lf 1810629) (lf 3457321)) (node (lf 113811198828687) (lf 169328817643540) (lf 1062975421309026468) (lf 3514795)) (node (lf 120409073901723) (lf 139101174472885) (lf 8855504637150434525356) (lf 1925144)) (node (lf 125906229469349) (lf 647245) (lf 17248936159) (lf 15772057652))) (node (node (lf 11208302727) (lf 16040452263) (lf 1126021967399051418) (lf 3522869)) (node (lf 10134659219) (lf 100617327796375) (lf 66528037642343) (lf 3457393)) (node (lf 121508719763613) (lf 34638576148511) (lf 1974385) (lf 10469965852)) (node (lf 88859811084653856798556166) (lf 6241787981) (lf 3252619) (lf 13087801408))) (node (node (lf 22541666230281) (lf 62125695639569) (lf 1826911) (lf 3547567)) (node (lf 12147990677) (lf 4094124059) (lf 132506789404901) (lf 3391869)) (node (lf 88521357615247) (lf 1153027619828400288) (lf 9445818463007429755056) (lf 12214255651)) (node (lf 10920940888539839889416) (lf 5436465223) (lf 3277077) (lf 1925187)))) (node (node (node (node (lf 1597573) (lf 138553766936676) (lf 1597573) (lf 1597573)) (lf 1417261) (lf 7583965261) (lf 3522847)) (node (lf 918828892453707908) (lf 132504104607889) (lf 59930430971941) (lf 3277149)) (node (lf 153933305774088) (lf 68723570810925) (lf 110016824881924623630434348) (lf 10603446296)) (node (lf 29139809902597) (lf 15503843527) (lf 208915598639164) (lf 15771959336))) (node (node (lf 13221568645) (lf 1433647) (lf 1826967) (lf 3195179)) (node (lf 10035389073414974177288) (lf 846777897163571364) (lf 13208364209916567142438) (lf 3457381)) (node (lf 1286173) (lf 103915996946589) (lf 62129856897103) (lf 86871887822876)) (node (lf 125905692565637) (lf 1695949) (lf 17181917406) (lf 105565330604086))) (node (node (lf 13355835527) (lf 35737416622121) (lf 68725987057741) (lf 3359035)) (node (lf 801725406134829203) (lf 101167352037526) (lf 66527500754985) (lf 3162487)) (node (lf 8117414155484147122316) (lf 1581121) (lf 13577312605488510992432) (lf 100066161770526)) (node (lf 127005338443943) (lf 7315497029) (lf 3326211) (lf 12885778496))) (node (node (lf 92918464454791) (lf 91882494649641645491191824) (lf 1827035) (lf 3342661)) (node (lf 17044108140563) (lf 16845873339) (lf 131957033582820) (lf 3539325)) (node (lf 8191075032088930599054) (lf 1614019) (lf 16779067570) (lf 786467)) (node (lf 128105521160359) (lf 7449731143) (lf 3277079) (lf 983107)))) (node (node (node (node (lf 106662426886276) (lf 15436021862) (lf 106662426886276) (lf 106662426886276)) (lf 7315267629) (lf 7583965201) (lf 3326245)) (node (lf 9961593105863934074886) (lf 12148170899) (lf 1603338648727093284) (lf 3211615)) (node (lf 10404368998033204142098) (lf 106115557187765) (lf 139104396091597) (lf 12214255640)) (node (lf 55528894275589) (lf 5436399625) (lf 139105067180221) (lf 100067638165556))) (node (node (lf 13221798021) (lf 7449485359) (lf 1794139) (lf 3326251)) (node (lf 7674638247921714299016) (lf 846777897163456660) (lf 131407143297191) (lf 3244397)) (node (lf 10478164998020038557708) (lf 7084401006900703232156) (lf 132507192058031) (lf 100066027552796)) (node (lf 1026919682362613892) (lf 1695939) (lf 17249050817) (lf 125356540198966))) (node (node (lf 7305658333200028598407) (lf 62126769446959) (lf 16980353243) (lf 3277119)) (node (lf 15944596496389) (lf 106115288719529) (lf 62129454227497) (lf 3408249)) (node (lf 52231030431771) (lf 175926223028272) (lf 141303419363561) (lf 125354929586206)) (node (lf 100617059360903) (lf 15906513101) (lf 3178765) (lf 138551351017536))) (node (node (lf 9887797121271134789636) (lf 106114751783057) (lf 14966972575) (lf 3424585)) (node (lf 30238247673863) (lf 1548349) (lf 909419) (lf 92368640737296)) (node (lf 88521357631633) (lf 6778626117) (lf 205616728293430) (lf 16107044899)) (node (lf 8560118005452542083208) (lf 14027448463) (lf 3424537) (lf 15301640288)))) (node (node (node (node (lf 4630585349) (lf 983147) (lf 4630585349) (lf 4630585349)) (lf 15906250925) (lf 131955422773452) (lf 3260711)) (node (lf 113810124972175) (lf 837769598330101906) (lf 130307497435301) (lf 3408225)) (node (lf 120407194837147) (lf 139100906021045) (lf 139104127590573) (lf 786456)) (node (lf 99517413531813) (lf 1477224662940811272) (lf 1153060609606779068) (lf 12080382004))) (node (node (lf 4764803079) (lf 11879702695) (lf 14967087323) (lf 3391797)) (node (lf 1204243) (lf 1396149973036613654) (lf 1071984270166769830) (lf 3285391)) (node (lf 103914386186389) (lf 35738356244511) (lf 16040911055) (lf 125354795368476)) (node (lf 56628003282983) (lf 1925339) (lf 3162371) (lf 131953610063926))) (node (node (lf 2751537159) (lf 35737416605713) (lf 14832738461) (lf 3440961)) (node (lf 99516339626131) (lf 105565532897448) (lf 8121098345) (lf 3506553)) (node (lf 10551960965571011592206) (lf 869298094524989600) (lf 9445818464107210014896) (lf 10604183582)) (node (lf 1384489) (lf 15906611405) (lf 3457297) (lf 15302418532))) (node (node (lf 95118293082253) (lf 97318390276241) (lf 1585320401457348688) (lf 3162443)) (node (lf 12282159251) (lf 68723570860085) (lf 2056427) (lf 13087408144)) (node (lf 88521290514576) (lf 13758931077) (lf 16980598971) (lf 100066832859176)) (node (lf 876603) (lf 14966972559) (lf 3244315) (lf 16107044960))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15772450916) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1532079) (lf 7583965263) (lf 3522845)) (node (lf 112711552835717) (lf 106114751733905) (lf 15504023779) (lf 3342667)) (node (lf 153933305790484) (lf 35738221912093) (lf 68726792429645) (lf 9664659472)) (node (lf 1351717) (lf 5302181895) (lf 68726792364093) (lf 125355600674856))) (node (node (node (lf 9463472261) (lf 138554572243056) (lf 9463472261) (lf 9463472261)) (lf 15906349229) (lf 1810581) (lf 3506473)) (node (lf 927837190414786694) (lf 169328347742228) (lf 1062977070777794724) (lf 3539297)) (node (lf 981886983952629915) (lf 106115557073053) (lf 9298240007368015970476) (lf 16107044888)) (node (lf 125905424130181) (lf 745549) (lf 16846282975) (lf 131953475846196))) (node (node (lf 13355786375) (lf 16040452239) (lf 1810525) (lf 3359031)) (node (lf 12013707411) (lf 101167352135846) (lf 7584161895) (lf 3482023)) (node (lf 8117288054694580748428) (lf 34638307647519) (lf 62129722695729) (lf 138548935098396)) (node (lf 88859811120685952352403462) (lf 7315529805) (lf 3260675) (lf 12885688384))) (node (node (lf 1677860873) (lf 62126769446929) (lf 53332690034719) (lf 3178821)) (node (lf 12147925125) (lf 4228341787) (lf 128108608659625) (lf 3416479)) (node (lf 122606352326807) (lf 1597507) (lf 2056419) (lf 12885426211)) (node (lf 10920940892388331929608) (lf 6376005711) (lf 3293461) (lf 1597547)))) (node (node (node (node (lf 1204359) (lf 15435915366) (lf 1204359) (lf 1204359)) (lf 3288703013) (lf 62128917192781) (lf 3178789)) (node (lf 1171471) (lf 8855301943827497320616) (lf 59930162274341) (lf 3293533)) (node (lf 1269787) (lf 68723570810909) (lf 139104396091621) (lf 286744)) (node (lf 55528894308389) (lf 13893165191) (lf 1711436585126035516) (lf 131952670539816))) (node (node (lf 11074117765) (lf 3288719399) (lf 1630359) (lf 3244331)) (node (lf 10035389090457605750792) (lf 846777897163571348) (lf 131407277777095) (lf 3359079)) (node (lf 51131384569883) (lf 139100905971885) (lf 13503516619794991923246) (lf 10469269532)) (node (lf 125906229436549) (lf 1679555) (lf 17181819102) (lf 12214362166))) (node (node (lf 11208417415) (lf 26941189333009) (lf 53332555702301) (lf 3178813)) (node (lf 1220629) (lf 100617260679318) (lf 7047274537) (lf 3252619)) (node (lf 8117414157133615890572) (lf 35738356260913) (lf 13577312605488510795824) (lf 105563719991326)) (node (lf 100616656707719) (lf 7315628109) (lf 3350935) (lf 15772155968))) (node (node (lf 92918464454789) (lf 106114751783081) (lf 14967070879) (lf 3211591)) (node (lf 30238247673875) (lf 12550824091) (lf 128108541542568) (lf 3383707)) (node (lf 999887088878043286) (lf 1630403) (lf 991335) (lf 15301640227)) (node (lf 6789194545579406164104) (lf 7449862223) (lf 3293463) (lf 1597560)))) (node (node (node (node (lf 1089541) (lf 138553901154406) (lf 1089541) (lf 1089541)) (lf 4094009381) (lf 62128917192721) (lf 3162407)) (node (lf 87420906365063) (lf 12550856883) (lf 13134568226422339960868) (lf 3277151)) (node (lf 10404369013426366930962) (lf 106115557187741) (lf 139104396091565) (lf 12885426200)) (node (lf 88253503491431971867082756) (lf 5436383241) (lf 139104127525053) (lf 105565196386356))) (node (node (lf 7231862348606289805445) (lf 4228243495) (lf 6376104027) (lf 3178801)) (node (lf 7674638256168252850316) (lf 1499191) (lf 1071984270166999238) (lf 3309933)) (node (lf 88521223397525) (lf 9298023808194401632412) (lf 16175194319) (lf 105563585773596)) (node (lf 1026919682631049348) (lf 1794255) (lf 17248952513) (lf 126456051843126))) (node (node (lf 1122313) (lf 35737416605737) (lf 14832853149) (lf 3350935)) (node (lf 29139004497941) (lf 106115288703145) (lf 8121032805) (lf 3424633)) (node (lf 52228882882575) (lf 175926223011888) (lf 141303419363505) (lf 126454441230366)) (node (lf 127005875364007) (lf 14027432077) (lf 3244301) (lf 786499))) (node (node (lf 86321394720901) (lf 132504104607919) (lf 1826975) (lf 3457353)) (node (lf 10256632915856606773254) (lf 35738222026805) (lf 1941739) (lf 98965710602256)) (node (lf 106113677910173) (lf 6778560517) (lf 25233924200) (lf 983075)) (node (lf 8560118009301034107016) (lf 16040714439) (lf 3473689) (lf 15435874400)))) (node (node (node (node (lf 1409392645) (lf 1925240) (lf 1409392645) (lf 1409392645)) (lf 12684992677) (lf 114912791199888) (lf 3309863)) (node (lf 113811198713999) (lf 1482805) (lf 1062977070778040516) (lf 3440993)) (node (lf 120407060603027) (lf 139100906021021) (lf 130307497500845) (lf 15301640216)) (node (lf 95119098552453) (lf 1477237857080344584) (lf 1139548160517701820) (lf 125356405981236))) (node (node (lf 2617434119) (lf 11879702671) (lf 16846135515) (lf 3424565)) (node (lf 1543675923) (lf 101717107957927) (lf 1071983720075411622) (lf 3342703)) (node (lf 103914386186381) (lf 35738356211759) (lf 16040911023) (lf 126454307012636)) (node (lf 30239321546759) (lf 1053962173398220994) (lf 3187075) (lf 12214796342))) (node (node (lf 13745036271621) (lf 62126769446957) (lf 16980353181) (lf 3473729)) (node (lf 10537312403) (lf 105565532881064) (lf 66528037642281) (lf 3539321)) (node (lf 10551960982613777399830) (lf 1153027620096901296) (lf 8892402629997261095088) (lf 138549069316126)) (node (lf 26940786647049) (lf 15906480269) (lf 3522833) (lf 15435874371))) (node (node (lf 112710479126669) (lf 132503030833321) (lf 1585320401457348688) (lf 3195211)) (node (lf 10671546503) (lf 68723570860061) (lf 1941613) (lf 9664462864)) (node (lf 105563922088092) (lf 15369543813) (lf 2056411) (lf 105564391079976)) (node (lf 10994736881380318609442) (lf 16040714383) (lf 3277083) (lf 983136))))) (node (node (node (node (node (lf 1106053) (lf 131956697071716) (lf 1106053) (lf 1106053)) (lf 1925295) (lf 62128917192783) (lf 3359007)) (node (lf 112711552966797) (lf 132504104607913) (lf 1053968771944571074) (lf 3391835)) (node (lf 1261021641035644936) (lf 68723839311917) (lf 68726792429613) (lf 138548129792016)) (node (lf 29140078370853) (lf 6912794631) (lf 208915598770268) (lf 126455112319016))) (node (node (node (lf 10000343173) (lf 16912449656) (lf 10000343173) (lf 10000343173)) (lf 15906218125) (lf 14765555860) (lf 3522857)) (node (lf 927837191354310790) (lf 1387141674136010772) (lf 1892455) (lf 3391845)) (node (lf 981886983818403986) (lf 139101174472877) (lf 9298226494919463764140) (lf 983064)) (node (lf 99517413499013) (lf 745551) (lf 140754267521246) (lf 12080578612))) (node (node (lf 10134610055) (lf 1071953480082833550) (lf 68725987057755) (lf 3506487)) (node (lf 10403111059) (lf 101167352135830) (lf 62129454243881) (lf 3506545)) (node (lf 8117414157133615939732) (lf 11732417495893935570990) (lf 62129722499121) (lf 92369580261406)) (node (lf 100617059377319) (lf 5436448781) (lf 3293443) (lf 125357211287616))) (node (node (lf 2751602697) (lf 91880723694654925561987088) (lf 53332689936415) (lf 3227973)) (node (lf 810733704834072708) (lf 1414164371881811994) (lf 132506789404841) (lf 3441021)) (node (lf 122606218043535) (lf 565315) (lf 2056371) (lf 548899)) (node (lf 10920940892388331913224) (lf 5436465167) (lf 3326229) (lf 16107044931)))) (node (node (node (node (lf 1597575) (lf 15772467302) (lf 1597575) (lf 1597575)) (lf 4094042157) (lf 7584096337) (lf 3227941)) (node (lf 17043571204103) (lf 12282405043) (lf 1603340847951945796) (lf 3342685)) (node (lf 50031738740763) (lf 95507501207548606221221916) (lf 132507057823949) (lf 11274616856)) (node (lf 55528088969221) (lf 15503777927) (lf 1711436585126035516) (lf 11275272232))) (node (node (lf 13221601413) (lf 4228259887) (lf 14966907031) (lf 3260715)) (node (lf 6493974569610265067656) (lf 828761849185206420) (lf 128108608413863) (lf 3178861)) (node (lf 10478164998020038606868) (lf 139100905971869) (lf 16175194343) (lf 92369446043676)) (node (lf 810742502202318980) (lf 1794253) (lf 16779165918) (lf 13087719478))) (node (node (lf 13355901063) (lf 62125695688745) (lf 68725987057693) (lf 3309885)) (node (lf 15944596496403) (lf 106115288719541) (lf 66528037642341) (lf 3309943)) (node (lf 1302559) (lf 1441187619047702576) (lf 13577312605488242360368) (lf 10603749406)) (node (lf 127005875314855) (lf 14027432133) (lf 3416479) (lf 131954281152576))) (node (node (lf 92368171745412) (lf 97318524493969) (lf 14967070879) (lf 3227975)) (node (lf 17044108140551) (lf 16845856923) (lf 131957033566376) (lf 9663873040)) (node (lf 999887088878010510) (lf 1859779) (lf 991287) (lf 15435874339)) (node (lf 8560118009301034123428) (lf 14027448519) (lf 3375385) (lf 16912449603)))) (node (node (node (node (lf 872488965) (lf 16107044971) (lf 872488965) (lf 872488965)) (lf 7315234853) (lf 132505178595473) (lf 3211559)) (node (lf 96216999387271) (lf 12282388627) (lf 130307497681093) (lf 3293535)) (node (lf 87421711769747) (lf 139101174472891) (lf 132507057627309) (lf 548888)) (node (lf 88255274378863047984037892) (lf 7047094281) (lf 1153060609606910172) (lf 12080144436))) (node (node (lf 1105927) (lf 3154436111) (lf 6376087579) (lf 3211569)) (node (lf 7674638256168252850312) (lf 34638307581975) (lf 1071984270166999206) (lf 3211631)) (node (lf 88521223397517) (lf 9298010295745849426076) (lf 16175194287) (lf 13087506460)) (node (lf 1368103) (lf 1925327) (lf 141304224686273) (lf 12214689846))) (node (node (lf 22541666164743) (lf 26941055115281) (lf 139103053766813) (lf 3375425)) (node (lf 29138736029701) (lf 105565532897460) (lf 66527500738601) (lf 3449251)) (node (lf 52231030431767) (lf 141300197728441) (lf 141303419314353) (lf 10604077086)) (node (lf 127005875298439) (lf 15906480325) (lf 3326221) (lf 1597536))) (node (node (lf 95117487743109) (lf 132503030849681) (lf 14966972575) (lf 3490121)) (node (lf 100615985488019) (lf 35738222026781) (lf 1958123) (lf 100065222246416)) (node (lf 106113677910161) (lf 11953940561512599404548) (lf 2072827) (lf 16912449571)) (node (lf 483373) (lf 13893165199) (lf 3490073) (lf 876640)))) (node (node (node (node (lf 2483200005) (lf 16912449643) (lf 2483200005) (lf 2483200005)) (lf 11611185293) (lf 131955422773392) (lf 3408169)) (node (lf 96217938911367) (lf 33538661720085) (lf 1062977070778040484) (lf 3473761)) (node (lf 120409073885339) (lf 106115557138605) (lf 139104127393965) (lf 15435874328)) (node (lf 125905692598437) (lf 1477237857751449608) (lf 1153060608667254972) (lf 126455917625396))) (node (node (lf 4764917767) (lf 16040468655) (lf 14967070875) (lf 3473717)) (node (lf 1812111379) (lf 101717107957911) (lf 1908841) (lf 3408241)) (node (lf 121506572230797) (lf 35738356211743) (lf 16040714415) (lf 10469859356)) (node (lf 56628540153895) (lf 1679437) (lf 3195139) (lf 138550679928886))) (node (node (lf 22541666164741) (lf 35737416572945) (lf 139103053652125) (lf 3506497)) (node (lf 12147925139) (lf 1531963) (lf 7584161833) (lf 3187075)) (node (lf 10551960982613777399822) (lf 1153027620096901280) (lf 9445818464107209818288) (lf 11274616867)) (node (lf 57727649128457) (lf 8707854109071898083468) (lf 3178773) (lf 15436636262))) (node (node (lf 112711552868493) (lf 106114751766673) (lf 193520556818524) (lf 3244363)) (node (lf 12282224791) (lf 35738221977645) (lf 68727060930661) (lf 126453501706256)) (node (lf 105563922071696) (lf 1026932878448541828) (lf 2056379) (lf 11274838056)) (node (lf 1433773) (lf 8781650092566125265038) (lf 3293467) (lf 16912449632))))) (node (node (node (node (node (lf 1204357) (lf 15301804132) (lf 1204357) (lf 1204357)) (lf 128655344124076) (lf 6510223437) (lf 3490079)) (node (lf 918828891648401540) (lf 132503030800529) (lf 1876069) (lf 3178845)) (node (lf 153933305790472) (lf 68723839311901) (lf 110016382146554406048989228) (lf 10469212184)) (node (lf 55528357437477) (lf 12027736546106338197510) (lf 208915598770236) (lf 11275165736))) (node (node (lf 11074084997) (lf 8707709976289488437388) (lf 1827015) (lf 3162411)) (node (lf 1187857) (lf 103916265447573) (lf 61029808136231) (lf 3424613)) (node (lf 981886983952621714) (lf 139101174472861) (lf 1957999) (lf 16912449560)) (node (lf 125906229502117) (lf 12175328519692063703106) (lf 17181917422) (lf 138550545711156))) (node (node (lf 11208351879) (lf 1450033) (lf 53332555816989) (lf 3522871)) (node (lf 12013756563) (lf 828762948696850582) (lf 8121032807) (lf 3539313)) (node (lf 8117414157133615939724) (lf 11732412989545260630046) (lf 13577312605488510992464) (lf 98966650126366)) (node (lf 96218610196615) (lf 6241755205) (lf 3318163) (lf 126456722931776))) (node (node (lf 2751668233) (lf 91882494582086001678942224) (lf 1576312102422429726) (lf 3293509)) (node (lf 1237015) (lf 12685107355) (lf 132506789388457) (lf 3506557)) (node (lf 720663361889681550) (lf 581699) (lf 1859763) (lf 1597475)) (node (lf 128104984289447) (lf 6375989319) (lf 3162391) (lf 16107724912)))) (node (node (node (node (lf 1597587) (lf 131956831289446) (lf 1597587) (lf 1597587)) (lf 3288702989) (lf 6510223377) (lf 3309861)) (node (lf 25840603766799) (lf 12550840499) (lf 1603340847951945764) (lf 3162463)) (node (lf 10404224882845128286226) (lf 95509714816837451367415836) (lf 132507057823917) (lf 12080021528)) (node (lf 55528894341157) (lf 1035941177349128326) (lf 139105067180253) (lf 138549740404776))) (node (node (lf 11074183301) (lf 3288719375) (lf 14899789974) (lf 3309867)) (node (lf 7674566190327676371080) (lf 846776247694688404) (lf 131407143526599) (lf 3195245)) (node (lf 10478164998020038606860) (lf 139100905906333) (lf 132507192058063) (lf 98966515908636)) (node (lf 1026915284316102788) (lf 1925325) (lf 17249050865) (lf 12214599734))) (node (node (lf 13356032135) (lf 35737416622097) (lf 12839492372788972978204) (lf 3211583)) (node (lf 29138736029715) (lf 101717107974313) (lf 7584161893) (lf 3375481)) (node (lf 34636696870935) (lf 175926223028284) (lf 13577312604388730732592) (lf 10603986974)) (node (lf 127004935774343) (lf 14832771277) (lf 3547567) (lf 12885884992))) (node (node (lf 9887797121270329483268) (lf 132503030849705) (lf 1827023) (lf 3408201)) (node (lf 30238650343447) (lf 1126003273486450842) (lf 893035) (lf 86871082516496)) (node (lf 999886538786652302) (lf 1613893) (lf 843831) (lf 1925155)) (node (lf 8560081976655523119240) (lf 16040730831) (lf 3408153) (lf 16913031292)))) (node (node (node (node (lf 1409359877) (lf 16108052592) (lf 1409359877) (lf 1409359877)) (lf 11879686309) (lf 132505178579089) (lf 3227943)) (node (lf 96217938927759) (lf 12550824083) (lf 125909316706469) (lf 3318163)) (node (lf 102815008792731) (lf 103916399665309) (lf 139104127590605) (lf 1597464)) (node (lf 88255274414894044026257412) (lf 1477237857751449668) (lf 1153060609606910140) (lf 13087703092))) (node (node (lf 1543577607) (lf 7449468967) (lf 1558297154291458074) (lf 3326257)) (node (lf 7674638256168252833928) (lf 4228309015) (lf 1044962122311188646) (lf 3260783)) (node (lf 103914654638235) (lf 35738356244535) (lf 132507191861423) (lf 10469769244)) (node (lf 30239724216359) (lf 1794243) (lf 141304157569216) (lf 15772074038))) (node (node (lf 1677795335) (lf 62125695672361) (lf 16980353229) (lf 3408193)) (node (lf 10182836931262867980292) (lf 101717040857256) (lf 7047258153) (lf 3473785)) (node (lf 10551816850382935736334) (lf 106115557105825) (lf 9445818464107210014928) (lf 131951999451166)) (node (lf 1035923583082487942) (lf 13758931085) (lf 3326223) (lf 15301640259))) (node (node (lf 112709673787525) (lf 106114751766697) (lf 53332690051153) (lf 3539273)) (node (lf 10671546515) (lf 68723839311931) (lf 1925347) (lf 9664225296)) (node (lf 106113677893777) (lf 15369609413) (lf 16980599003) (lf 98967321215016)) (node (lf 876589) (lf 16040845519) (lf 3522841) (lf 1925216)))) (node (node (node (node (lf 4630683653) (lf 16913358972) (lf 4630683653) (lf 4630683653)) (lf 15906218149) (lf 131955422757008) (lf 3424553)) (node (lf 113810124955783) (lf 169328817643556) (lf 1044961022799544484) (lf 3490145)) (node (lf 102815008776339) (lf 106115557138589) (lf 9298240007368016167084) (lf 876568)) (node (lf 99517145063557) (lf 1477237857751433224) (lf 17249034463) (lf 12080472116))) (node (node (lf 9597689991) (lf 11745419407) (lf 16846119067) (lf 3506485)) (node (lf 1812127763) (lf 101717107859607) (lf 7047274597) (lf 3441009)) (node (lf 103914654638229) (lf 35738356146207) (lf 8855513644349823500462) (lf 131951865233436)) (node (lf 56627600613383) (lf 5436448837) (lf 3227907) (lf 12885450816))) (node (node (lf 1677795333) (lf 62126769446953) (lf 1135028616763637916) (lf 3522881)) (node (lf 10537312389) (lf 4228358203) (lf 8121032745) (lf 3219847)) (node (lf 10551960982613777367054) (lf 1153027620096835744) (lf 9445818464106941382832) (lf 12080021539)) (node (lf 10920940892388331929636) (lf 1695823) (lf 3195157) (lf 876611))) (node (node (lf 95118293049477) (lf 132504104607917) (lf 193520556818512) (lf 3260747)) (node (lf 12282159239) (lf 35738221977629) (lf 68727060930637) (lf 15771762704)) (node (lf 303139) (lf 1630279) (lf 16846119099) (lf 13087604776)) (node (lf 1532077) (lf 1712209) (lf 3326235) (lf 126459138850916))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d02413c33d069d 0xbc417f859b08b6 0x17c436a869a9053 0xb12416c47d1057) (w 0x1b8c352482f851a 0x21a418c6bd0d4b 0x1bac321408787ae 0x1b82419c5ed0c87)) (q (w 0x20de34c88358dc6 0x17400148398b0a 0x159c25a483b80aa 0x52c1738126907b) (w 0x15d42ca42e78286 0x210606982a0907f 0x166230cc6b90c31 0x1802421c5750b62))) (q (q (w 0x195a300c63b0daa 0x1b7c33d48458dc6 0x21262ba8598908f 0x18ea425c3211085) (w 0x13042a6463b8daa 0x20942d887ce909b 0x15d429685a6909f 0x1d4c3ad875710a3)) (q (w 0x2156285849a90a7 0x1c4438682d10e25 0x21660e684b690af 0x197434fc6a10d3d) (w 0x18e242ec47f10b7 0x18e4151485f908a 0x15d42cb48618b9a 0x219613b820690c7)))) (q (q (q (w 0x219e22184fb0b35 0x17aa434c50b0b39 0x1a5c34045c78b8e 0x17ae0fd83a70c5e) (w 0x21ae27a8535040d 0xaaa436c1cb058d 0x42437c0dd0522 0x172c318487181ba)) (q (w 0xa54162463183f6 0x21d6371863890e7 0x16723f5c7eb0021 0x18fa43bc45d0a22) (w 0x217c1a948798d42 0x21f636a86d290f7 0x1bac355487f8cb2 0x22062bb84408d57))) (q (q (w 0x155a317c62f03f5 0x46c220488387aa 0x18ee31d86e48237 0xc2c442c5890542) (w 0x1b92443c0d3089a 0x38c43848898daa 0x222e226858890e3 0x1b82446c85f0541)) (q (w 0x223e1a78845908a 0x196231dc63b053d 0x15a2448c61f0daa 0xdbc1cb48938afe) (w 0x225e36a8670912b 0x226e1ce88998d36 0x15d42d2489d88fe 0x228636585be913f))))) (q (q (q (q (w 0x81a451c0030c56 0x1b5430f432b8656 0x1092452c6bf0c3f 0xc6419548a78886) (w 0xc450867c8633 0x13ec2c3432b874e 0x22a634f847e9143 0x22ae2e686e10b11)) (q (w 0x1204456c8370b11 0x22c6180829e915f 0x1b862e686e10b0d 0x1102459c28d0559) (w 0x127245ac11908aa 0xcbc10348b78a2e 0x172c2e4431b8636 0x172e14880c88b93))) (q (q (w 0x15fc45cc2930ad1 0x20de41b84808aff 0x162245dc85b069d 0x217c1a7488f911e) (w 0x120245ec2a110bf 0x14541dd48bf881a 0xdac2af855907da 0x230e456847c9183)) (q (w 0x14942af82190aad 0x15f410348c58aae 0x23264228586918f 0x19d2465c5010b0d) (w 0x233631186758d42 0x137420681e3073a 0x173c2fb48cf84be 0x41a468c1090bef)))) (q (q (q (w 0x16fc00148d381ce 0x20b408448d58b82 0x235e26b839a905b 0x41a46cc11702d5) (w 0x19c46b48db80c2 0x23761e4858491af 0x189246fc28d0551 0x173c32346258b9e)) (q (w 0x23860e482068c8f 0x238e20684dd0739 0x45c0a348e580ce 0x173e2e78640828f) (w 0x1202320c8a303f5 0xdbc24f48a39132 0xa5c2b448e78306 0x10341cb48e98afa))) (q (q (w 0x18ae31581fa91d7 0x81a33ec67d074d 0xc5c10343118622 0x21142c648ed8652) (w 0x1034033878a91df 0x1b0636186c091e3 0x12042a788f38d3a 0x23de2bc88b891eb)) (q (w 0x15ec23681190881 0x18e437185ee91f3 0x23f6352866e91f7 0xaaa013c02700d9) (w 0x1b0c33948ff8436 0xa62480c5f30ce7 0x1e411340c7818e 0x241648081089207)))))) (q (q (q (q (q (w 0x241e03380630de1 0x2416033890511c5 0x424484c82b0901 0x17042df883a9217) (w 0x170628c849c8b7f 0xa41dc833020d 0x5aa2dcc5bb0b72 0x1b0c31045bb822a)) (q (w 0x231a486c5f30c43 0x22ac32b48c789f2 0x3c4083490f86a6 0x17c636a85f09223) (w 0x15d42d349138cb2 0x245e47d82a2922b 0xa8248cc05f0211 0x127a2e6c5cd0c72))) (q (q (w 0x244c083463986f6 0x247603383531237 0xcca48fc067020d 0x422490c22305d2) (w 0x135c0f0492381aa 0x4540a249258316 0x24a603c80b2924f 0x40c2fa88790541)) (q (w 0x2406480810690f3 0xa7a495c0cf0205 0x32c212492d8306 0x24c60338924925f) (w 0x322499c2950ad1 0x1a8a49ac0db022a 0x216c24048d191a2 0x2b41e98418926f)))) (q (q (q (w 0x217c14f4939816a 0x24ee18588c290bf 0x24f617682eb0ad1 0x24fe28083090b0d) (w 0x119c1d388470d21 0x211e2be85ac8d23 0xd4a051c23f0145 0xc74188494184ba)) (q (w 0x250e18083528623 0x15624a2c30706a5 0x2924a3c55f07a2 0x24340844949847e) (w 0x252e03384dd03c6 0x13744a6c06703c5 0x2546208839c929f 0x81a4a9c0970169))) (q (q (w 0x222435349558a76 0xc8c0a449578b0e 0x20e0ff8083024e 0xc424acc0f90fd5) (w 0x81a4adc321103e 0x12824aec3130646 0x6bc154495f86de 0x1faa4b0c1ff051e)) (q (w 0xaac46f80c1005e 0xdac4384963851a 0x259624184b490e3 0x1a9a4b3c6d50d7d) (w 0x13f42c346a78daa 0x1aa636186a88dab 0x153c338c9670ce1 0x10444b5c39f12d3))))) (q (q (q (q (w 0x74c161496d80ca 0x222644486d292df 0x165a177c11705dd 0x10c25b49718a16) (w 0x25d6014849e92e7 0x25de25d85630b4d 0xe7a4bcc36f073d 0x8f42d3497b8822)) (q (w 0x25fe1ed808892fb 0xc422e4c5c90005 0x25c0b6498184e6 0x14d429681d69307) (w 0xcca4c2c5a70586 0x6ac15649878406 0x262e12082c29313 0xab24c6c5750b4e))) (q (q (w 0x259c36948ff91fe 0x259e29385ac8da7 0x5b232fc6610cbd 0x10442a7498f847e) (w 0xa344c683189323 0x264e46385a6931b 0x265602080470159 0x81a4cbc04b0585)) (q (w 0xcd24ccc325062a 0x169a19ac1fd0406 0x120c259499b8aca 0x18263308608933b) (w 0x16ac2d48535118d 0xd844c0835c933f 0x26862b184a09303 0x876015821d035d)))) (q (q (q (w 0x2522043c02d010d 0x11c0514949808e 0x14fe27a853e8147 0x12121c7c36b071d) (w 0xda41be448586da 0x1486279852086fb 0x147a291c4f30a45 0x13cc292451f89e6)) (q (w 0x31e17580c68a4b 0x20ba175c5911241 0x13bc2844921859a 0x141e27785068a13) (w 0x7020e1c1810385 0xd941ba41c18302 0xe1e1b3838686eb 0x14aa0c9c17f0325))) (q (q (w 0x5fc0ca452b89e2 0x65e0bf8196832b 0x24ea460c2011181 0xeb4041493b889a) (w 0x25b6130896c8107 0xa2e2c5c50005 0x170c00145bd8b7a 0x170e31381fa8007)) (q (w 0x7ea313c62903f5 0x192417241fb8c5a 0x18a633c83a685cb 0xe9a316c67b074d) (w 0x1a041d346498cfe 0xe9e34183a68cf3 0x15c221bc685086d 0x1b242b8467b8d9a))))))) (q (q (q (q (q (q (w 0x181637586048ae3 0x10da172c6eb05c9 0x1b0c2ec44378dc6 0x17d635085f48bb3) (w 0x180a303c6a10c0d 0x19842ed46038cc2 0x179e36e85e68bb7 0x1a3a309c6dd0c25)) (q (w 0x1b742e146618dba 0x18a636e86288b87 0x177a2b8c6dd0ae1 0x1b7c35745df8dbe) (w 0x16f636f85bc8cff 0x18b2313c6df0c4d 0x1b2c306462d8dbe 0x185e36586168c1b))) (q (q (w 0x19b2332c6cb0cc9 0x1ae435b466d8d96 0xe35c80028d03 0x19220fdc6b903f5) (w 0x1a5c2f146498d72 0x17f634b85fc8bc7 0x1a2a333c6970ccd 0x1a5c34a46838d2e)) (q (w 0x171634b85c48d0b 0x175a33cc6970cf1 0x194c30845d78ca6 0x17fe32985fe8c23) (w 0x17522f2c6530bc9 0x194c31b45d58ca6 0xec61d880108c6f 0x421b4c3690021)))) (q (q (q (w 0x1f8c00846538ece 0xd8e1b180108d17 0x421b5c36b0021 0xeac008436d86da) (w 0xede1db80108757 0x42347c77f0021 0x1f0400846958fb2 0x1a863f780108d2f)) (q (w 0x42357c7e70021 0x1f7400846b78f5a 0x1b0e38b80108d73 0x42364c7d50021) (w 0x1be400846cb8f2e 0x4639a80108d9b 0xeea007c00f0775 0x341dd40098012))) (q (q (w 0x20e0038082801b 0xa8a1ddc4dd12d9 0x62c14f46dd8316 0x1faa371c8750dbf) (w 0x206c004800d001e 0x1be6352848e8dd7 0x62c27e863b0b0d 0x1c5e11185988c77)) (q (w 0xccc15547358a42 0x1d9e2b2857d11fe 0x26423bfc87f069d 0x15623cbc26309fa) (w 0x16a23d6c4e50a5a 0x67c15647c18aea 0x1f6626987508fab 0x16523eec4d30f61))))) (q (q (q (q (w 0x134c3cd47358e6a 0x1f9e26988088fc7 0x1fbe29684e51079 0x14b44b6c1cd0969) (w 0x268e27384831323 0x1d62452c8a50a9d 0x21ec14f49a581de 0x269e22d859890f7)) (q (w 0xaa24d4c36f0849 0x258414782a9805e 0x26ae10e814a92c3 0xe7a4d6c40d073d) (w 0x87c29048a39146 0x118421749af87b2 0x6e40df86409363 0xa3c4b082aa8373))) (q (q (w 0x9f413882068c83 0x258607588d484fb 0x153a4d9c0d10211 0x11f2433c48110ce) (w 0xa3c17749b588c6 0x41c15a81e285df 0x26e612f8352936f 0x26ee27784f10a91)) (q (w 0x26f60c0817f03bd 0x15de2bb846b1169 0xa4445ac0f70191 0x26da06cc0d9022a) (w 0x17a24dbc6250bee 0x26fe07985e98006 0x3f416249c18076 0x271614682cd1387)))) (q (q (q (w 0x15cc4e3c6210dad 0x136c26888069393 0x123427d88629397 0x40a4e6c3650fae) (w 0x11a437549cf81d2 0x24543e083f713a3 0x32c0c182ae93a7 0x275e049816c93ab)) (q (w 0x17c408489d503c9 0xc2f049d98c3e 0x2261eb808893b7 0x27024eec0ef020d) (w 0x41c0f180cd01a2 0x270631285f70212 0xf54157803106f9 0x16642ce84250aca))) (q (q (w 0x40a4efc45b01c2 0x18aa4f0c0eb019a 0xcdc19d89b70b7e 0x197c1a9830306a2) (w 0x17dc4f08625137a 0x15d420688668b7f 0x1b5c36086d90d3e 0xd8a4f0c9cb0ae6)) (q (w 0x26da4f1c0dd01c6 0xf642cc49e580ce 0x15d443189d313cf 0x27a6338839e93a7) (w 0x109427d836f12d5 0x27ae22d80e10b36 0x16fc4f6c84f13a5 0x27be3f488190b02)))))) (q (q (q (q (q (w 0x27bc35186c710cd 0x19c20689eb0e82 0x1baa4f5c9cb0aea 0x219a4f7c47108d6) (w 0x10344ec869b0d7e 0x1eec146857500ce 0x27864f089cb13d6 0x1a5a4f5c0cd0b89)) (q (w 0x27c6004800d001e 0x7944f9c48b0a9d 0x27d6033840d073e 0x19d436083530f8a) (w 0x1b6436b865f0c4a 0xbc44e585730db6 0x27d24fbc9e10642 0x225c36088071396))) (q (q (w 0xd4c32c865b0c3e 0xbc419089f70f9e 0x1cc05b49e193c2 0x27de2d887c093eb) (w 0x12024ebc0fb13ad 0x3b408349f98816 0x123c3b549fb80aa 0x3c44b049fd82fe)) (q (w 0x27fe22188be92c3 0x229a500c0fd0e95 0x12041b788a78196 0x19c206839f0212) (w 0x1b6433a8a038d3e 0x28162b986db0bee 0x5cc3774a079396 0x18240ad4a0982ee)))) (q (q (q (w 0x1f3c19089ec9417 0x16044f0825f140e 0x1fb427e848c93c3 0x20724f6c3650fae) (w 0x89a506c4ef0b0e 0x15b43de4a0f834a 0x284e2b588129423 0x10941eb802d06f9)) (q (w 0x162250ac0e10296 0x60c24742fb85f6 0x286618f8a14942f 0x1b9c2fb88971405) (w 0x272c2c286e90dca 0x2784412880709fa 0x5dc50c46e7940e 0x1b9c221844d0e82))) (q (q (w 0x98412f87030f9e 0x280e4f08a07104a 0x286607b80fb0fd5 0x25aa4acc0ff12b1) (w 0x10941b78067081a 0x110c226874101c2 0x209427e8a030dce 0x272c4f08a07100e)) (q (w 0x25ae2d888628dcf 0x1f02195c0ed0655 0x32c08449cb8b6a 0xabc14682d893c3) (w 0xec0f04a038562 0x18942fb8055020e 0x286e2d787c0940f 0x9a4284867f0c69))))) (q (q (q (q (w 0x18a435685088cff 0x287e1088a1d89de 0x18ca510c5b306bd 0x28961348a238b86) (w 0x1422513c01f0925 0xb341554a298422 0x16bc44f4a2b851a 0x1ee43d9852d145b)) (q (w 0x28c600f8108945f 0x4224e5c9cb0f71 0x28d60658a3380ce 0x1b6c2fb89cb1456) (w 0x235a51bc32108c2 0x28da51cc36706ca 0x1b6434f847d0ada 0x14b42424a378ae6))) (q (q (w 0x16bc44f828d0ad2 0x122c46b4a3b8aea 0x179c0798a07007a 0x142450e86ad08c6) (w 0x1b6433a8a390422 0x19c08381090176 0x2052284c6db0bee 0x287623086911436)) (q (w 0x1f343e58a3b0f51 0xbc450b8a029477 0x285e50e8155069e 0x124c07983730bd1) (w 0x28e436886a5140e 0x42405d86d90cea 0x1b6c2fb8067020e 0x287650d87b88bd3)))) (q (q (q (w 0x28f627a82410631 0x28f451fc5750b59 0x280c50e828d0596 0x285c23185e90306) (w 0x39c28489fd1476 0x28e408481070196 0x1b9c0ec8067080e 0x1a9436d85f70cbe)) (q (w 0x15cc36c86750da2 0x28dc2b683e308c2 0x1a7c240847d0dce 0x267a50ec5730db2) (w 0x16cc166835b063a 0x29061238a11146f 0x156a195c32b0d21 0x12b42d688ed05d6))) (q (q (w 0x15ac409852d03a6 0x17a40c182cb1406 0x235c1b9832b08c6 0x2ec073842f06fe) (w 0x42408385090196 0x1ef41468067080e 0x1b6c2fb824703b2 0xf8c1ff86d90cea)) (q (w 0x207c3f68775103a 0x15cc23088231482 0x120423e8a1d0ada 0x15cc36c869f0dce) (w 0x142631b83a685d7 0x17a6116822b0571 0x78250ec0fd085d 0x13bc2c24a41831a)))))))) (q (q (q (q (q (q (q (w 0x6040bf81e09487 0x2916106858c8303 0xbdc2c44a478a0a 0x42b680f29493) (w 0x2ec06b846301e7 0x28e408481070c5a 0x179c2c2850300ce 0x18d431982fb0bbe)) (q (w 0x1b6c2fb8269144a 0x20d45238a430cea 0x1a7c24083e30da2 0x235a17dc5730db2) (w 0x63424589bf007a 0x42408381e10176 0x19d436d86250bee 0x1614033856d0db2))) (q (q (w 0x177e2b986d1106a 0x1d3418881751441 0x1f843f287bf0dee 0x63446a45df8bbe) (w 0x41c0f080e901da 0x15722f3c67d00ce 0x16cc3ed84fb0a5a 0x1f943df84a9091a)) (q (w 0x1b44352836706ca 0x179a254c6cf0d56 0x18942fb85df08c6 0x1b4441a8a430db6) (w 0x12041ff84a907c6 0x12a62b986d90d3e 0x12a22efc5030b09 0xbec11482310456)))) (q (q (q (w 0x20d42ef82470536 0x60217dc5730da2 0x189417d818180ce 0x35a17dc5730db6) (w 0x118c2c4830701e6 0x42408385eb0176 0x178c2e380671472 0x19d436d85f70c5e)) (q (w 0x12042ef83e31486 0x20d452486d90d3e 0x9240c085730da2 0x1b6c312829b05f6) (w 0x15cc3688835148e 0xbee4ed80d681e7 0x3ca254c1731441 0x1a7c3738481081e))) (q (q (w 0x3ce2b982eb0db2 0x280a175c4730e95 0x3cc23e45c78306 0x3ce2b986d90d3e) (w 0x214a2f3ca2f0f79 0x1f043e846ab938a 0xac2367c5e70d56 0x1dd237bc2cd12b6)) (q (w 0x17451847e18f82 0x41c05d85c890a7 0x256e0ed818d0212 0x28aa4e2ca3b0fa1) (w 0x28dc41149db8642 0x28be2fb86da9443 0x1d2c2ba84730b51 0x11cc3ad4a318fa2))))) (q (q (q (q (w 0x157e296855e9477 0xaba513c18d144d 0x1bdc3e887cb0632 0xc844e646f7851a) (w 0x237a4e6c7ed0f7e 0x256a46fc2cd0642 0x14d448a495b93f6 0x24843e887cd148f)) (q (w 0x3c35b46f78dee 0xf642378009001a 0x210c43189cb0872 0x1ef43d487b70642) (w 0x292e14682ca9397 0xb8c0fd86510689 0x1ee21a2c15f02b2 0x29363de87a90b6a))) (q (q (w 0x293e1e383cb0925 0x235434480cd089d 0x1efa528c67d0c92 0x294e3f687e50b6a) (w 0x166233fc2110cfd 0x287a52ac2af0aca 0x111c06b4a1f8796 0x207442587c894af)) (q (w 0x16bc2d887cc94b3 0x179c49089c494b7 0x119a4e2c56d0ad6 0x35c07685dd0cc2) (w 0x10cc1d0844b05f6 0x11844e245dd8176 0x17dc0ed810701ce 0xcaa330c5730db6)))) (q (q (q (w 0x2ec2198a1f144e 0x27161f3839c8657 0x293c08381090656 0x29444e785c894bb) (w 0x297e2198691074e 0x179c52d8a210fa1 0x19fc24746cf8d9e 0x110c52c8a5d00c2)) (q (w 0x1b6433a85f708ee 0x1a943308a4f0db6 0x1b3a510c5730da2 0x297c232856b0ada) (w 0x288411581e100ba 0x91c3308a07149e 0x17dc230844314b2 0x1b4435286db0c4a))) (q (q (w 0x296c3f046618ae6 0x294c4e646cf8eea 0x1b4435286cf0cc2 0x1f42330c4610ae6) (w 0x1b3e52d88230b66 0x1b3c4e586ab1461 0x1664153898c8d57 0x24843e887cb0aea)) (q (w 0x1bde36789cb0dee 0x1f86116822f02bd 0x15ca4c6c3cb0919 0x288608389cd945e) (w 0x110c37b8a3181ce 0x294e29685aa8def 0x296e41188131476 0x60c0ed856d0ded)))))) (q (q (q (q (q (w 0x2340e181e08def 0xd1433f861300c2 0x84451487e10d5a 0x293c2b5848f0d56) (w 0x17cc35286050c42 0x110c52c85ef0bda 0x27240f04345923e 0x39c52581b500ce)) (q (w 0x1bdc1a286cf1396 0x1b9c079856d0cc2 0x1dd44258762868b 0xd160798443068a) (w 0xcac50f8a171039 0x424065834903b2 0x11dc4e28433020e 0x1a9432f80f30dce))) (q (q (w 0x76c36c86750da2 0xd142b986db0bee 0xf44d488d68657 0x19d422189bf0c27) (w 0x2ec06585730db2 0x20742d788148cc3 0xc2f08a57074e 0xa6c33089fb12b6)) (q (w 0x41c08480bb031a 0x15cc36d85f703b6 0x19fe23987488cc3 0x28f448a45e78bce) (w 0x1aae1468a550596 0x39c2b585e714b6 0x207435587b48bcf 0xc2f08a57074e)))) (q (q (q (w 0x19842f389fb12b6 0x6340c184430536 0x42405d80cb01ce 0x1b6c2fb81db020e) (w 0xb840ae45e18ae6 0x23543158339069e 0x10042f0415d93f6 0x3cc373832b08fe)) (q (w 0xb862b986d90d3e 0xb841e085dd08fd 0x76c0c681070212 0x1b6c2fb80f30536) (w 0xb862b986d90d3e 0x15cc36d85f7123d 0x17762b581c28657 0x42405d85bd0c2a))) (q (q (w 0x18942fb806703c2 0xcac2b986db140e 0x214c248432b8492 0x17dc170832b0bc3) (w 0x15cc36886a50db6 0x1652170c56d068a 0xcae2d7857509f6 0xd163ba877113fa)) (q (w 0x1fb43f2832b0919 0x1a941a282e106ca 0x110c37385730da2 0x19c1ce42e181e6) (w 0xd16277848e8657 0x836282820d0b0d 0x12442f3c0e11351 0xbea330c17f0e56))))) (q (q (q (q (w 0x42406580bb0c26 0xa6c0ed818d020e 0x1a9433086db0bee 0x1b6433a8a390da2) (w 0x76e221844d0ae6 0x11fa309c0bb05f5 0xe9c232815d07ca 0xda20aec5c9137e)) (q (w 0x184c51943e58062 0x28e42fb829b0bc2 0x1a9433086d90cea 0x281c221844d0da2) (w 0xd3a330c5730db6 0x247a355c2f70672 0x15cc36d85f70cc2 0xad42c1834e8cc3))) (q (q (w 0xb840ed86608def 0x8bc0ab40f381e6 0x103c1cf41db845a 0x6f452587b0845f) (w 0x741c381e1036a 0x39c01e86130cda 0x100408381090cfa 0xdbc033839f0736)) (q (w 0x17dc3128675084a 0x1ce436d86d901c2 0x1124222844d0ae6 0x1f5c3b588010536) (w 0x277a170c44301e6 0xb2a330c32d0b5e 0x3440ae49c583a6 0x200403381090176)))) (q (q (q (w 0x18a20aec7d70ed6 0x65c1ce860b0802 0x402a803d140e 0x111c225891f02ba) (w 0x19d434f86610e72 0x1b6432f85f70c12 0x92412985730db6 0x5763eb88010536)) (q (w 0xbc2ce8513035d 0xc8446f89db0b6a 0x7643d8815d0f8a 0x4220aec56d0886) (w 0x17dc02a8a0713aa 0x237e02a89108cc3 0x2014170815d1011 0xdd20aec6e701e6))) (q (q (w 0x19c203839b10a6 0x247a170c42f06fe 0x281c2e4491181ce 0x42442980bb032e) (w 0x19c1cd8611020e 0x10bc170837f0cd2 0x1f5c3b5829b1222 0x19d436d82530bee)) (q (w 0x120423085730db2 0x15cc36c869f08fa 0x2446488892085c3 0x1ec42b986db0bee) (w 0x574170856d0f8a 0x84452240f381e6 0xb860aa834682bb 0x193c170840108fd))))))) (q (q (q (q (q (q (w 0x1b6434f85eb0c4e 0xd4416f8625137a 0x15cc36d865f06a6 0x16b429685b685c3) (w 0x8cc4a649d58b52 0xd4431282e113b7 0x247c2b986db0cbe 0x197c1a983050bee)) (q (w 0x1232170c5730db6 0x160c170873d0bce 0x110c2248445089a 0x197c1a986d10d4a) (w 0x1772170c5730db6 0x18640c381df140e 0x26f432786510c4e 0xd4c16f83470c4a))) (q (q (w 0x15cc36d865f06a2 0x63402e81e483bf 0x19d451c82e08bbb 0x273a170c5730db2) (w 0x192c2e2830f019a 0x792187c5c30c5e 0xc3c0c385e780ce 0x26f42fb81df13f6)) (q (w 0x197c1a9835105be 0x15cc36d86250bba 0x60c51a8a0283bf 0x276a187c1d9068a) (w 0x1b6c32f83510c4a 0x28e40ef46198ae6 0xa6c170830f0c32 0x1b4435285f70692)))) (q (q (q (w 0xd4c17886d90cea 0x15b42b986db0cbe 0xec30941df81e6 0x26f40f181070212) (w 0x28e4187c06705c3 0x17dc31286750bba 0x11342b986db0db2 0x38c35046198536)) (q (w 0x273e4e681028c97 0xb2c0da89c903c5 0x272a4edca31051a 0x271c0f249cb949a) (w 0x19d436c49c78ae6 0x27ee2b9839f13bf 0x18644e5806713b5 0x77e0ef80f30dce))) (q (q (w 0x26a230cc52d0971 0x15b40ef49cb8196 0x79406585c683bf 0x5cc09345c78212) (w 0x281e070842493b7 0x15ca4d5c9ab1405 0xb8243fc35310fe 0x3f41654a178bba)) (q (w 0x26dc0aa89c0943f 0x41c4de8a3908fa 0x189433a869f06a2 0x1b6c36c865f0bee) (w 0x171a514c0670ae6 0x171e0ec85f70c4a 0x174c21a806f025d 0x103c46a85c9074e))))) (q (q (q (q (w 0x2ec0c384070802 0x78c240847d0076 0x41c08485dd03ca 0x17dc31286030d3e) (w 0x19c2b986db0db2 0x174e3e589f0830f 0xd424f8c37f085d 0x1f240c34a31867e)) (q (w 0x171c17082f11452 0x77c14d80671472 0x26f436c86750bee 0x15cc36d86250bba) (w 0x15b44e0418781e6 0x1b644de86751472 0x15cc36d862500ce 0x24843da83a69383))) (q (q (w 0x17244e0846301de 0xb84073803b0176 0x101c083810903c6 0xf8c0c380671472) (w 0x26f42ee848108fa 0x17dc31286750d3e 0xa6c2b986db0db2 0x1ea20c3c1df01e6)) (q (w 0x190410341df8ada 0x2ca320c28104ea 0x11c420a8169027a 0x4f607d8093001a) (w 0x5a604c84150165 0xb2a424c5af1091 0x171a4dec0e7036a 0x1b6c43f82f100ce)))) (q (q (q (w 0x61c3e280f30ae6 0x267c13f835e81e7 0x1ec22e3c5b302e6 0x1b6c2fb856d1222) (w 0x1acc28349118ae6 0x244407949c18cf2 0x41a079c4df030e 0x14d418c41879056)) (q (w 0x924129862e9223 0x14c40e984b49453 0x28dc13f899e9467 0x60c2f04a358b66) (w 0xa6c3308a0305f6 0x2ec33786a503b2 0x19dc2fb81070212 0x74c1ef838e946f))) (q (q (w 0x554165869103a2 0x28dc17888ed069e 0x17dc08380e7085e 0x11dc1cf86770cbe) (w 0x1124226828d08c2 0x2c251cc067088a 0x2c0368a3d814a 0xeb43818171024e)) (q (w 0x7f40ff82170752 0x6bc1be83ff081e 0x874018839f0292 0x7644d58a03146e) (w 0xa3440387e90ee6 0x19c503836f0f76 0x110c226874101c2 0x22641cf41af81e6)))))) (q (q (q (q (q (w 0x26f40f0421788fe 0x17c430f810712b6 0x260a44cc6ab0cb2 0x1d6423980fd02e2) (w 0x94c38185eb1132 0xe9c114877304ba 0x285a44cc7e91032 0xd4c32c85f10c3e)) (q (w 0x2264200821692b7 0x206c40c87731472 0x1eec14687cf0fd2 0x281c1b784450892) (w 0x11343a080e100ce 0xbc4476895b0886 0x11343a08067035e 0x201c3f4881b0536))) (q (q (w 0x35a0d7c0f30f9e 0x41c08488530176 0xa6c09480671146 0x28a42f186a30bee) (w 0x120434c88351492 0x1622429c7731032 0x20d44298741060e 0x1aaa429c4810d32)) (q (w 0x17ac3488a49108a 0x2dc4ca8026908b 0x14541134899843a 0x226410386eb00f2) (w 0x5b408b80970132 0x3f40b8816b0596 0x211421884630eb2 0x20643b981d9080e)))) (q (q (q (w 0x1b9c41087e91036 0x9241238461051a 0x3cc12e870304a6 0x28a244cc3e307fe) (w 0x54417184670d0a 0x197c301834f025e 0x140c1e2858d0dd2 0x54618383e30746)) (q (w 0x2ec0688661137d 0x1ba42fb81070212 0x2114231858900ce 0x22643a0830702a2) (w 0x924129885307c6 0x201c3f488190ee6 0x54607987bb051a 0xd4c2ee8307061d))) (q (q (w 0x197c2fb8625061f 0x1fa414d84810d46 0xf1632883468747 0x1cc28a8281141d) (w 0x45c3f586eb040e 0x5ac04980970132 0x3f40b8843102da 0x20643ac869101b2)) (q (w 0x140e23087e91036 0x27642f586591461 0xa6c4ad82f7060a 0x118c3f488190ee6) (w 0xf8c14681290a06 0x1962281c7bb0746 0x1d04183835313b2 0x101c20787030a06))))) (q (q (q (q (w 0x201c0a883a300ce 0x1eec14686e71042 0x214c1d1415181e6 0x23b40b8898e8747) (w 0x174425285708a07 0x4bc1d4806f071e 0x10bc281874108be 0xf41cd836f084a)) (q (w 0x7840c689bf006a 0x41c08481b50176 0x180c44b82cb054e 0x3f416285f70c4a) (w 0x16243ac86e90dca 0x21142188463086a 0x94c3818067080e 0x20643b9825d0492))) (q (q (w 0xa342c087e91036 0xf8c17884610f76 0x544178890f0746 0x1782037c0f3100e) (w 0x42405d80d7031a 0x230c1838067020e 0x1dcc14d8a290bc6 0x1a9435185f71032)) (q (w 0x11f434c88351492 0xc3c079880700de 0x1a8c32f85f70c4a 0x1fa414d806f08fa) (w 0x78a037c0f3100e 0x1ba097c3511122 0x1be07987cf035e 0x63451386f703c1)))) (q (q (q (w 0x237c08381090c26 0x197c2fb86250d4a 0x19c1cf86770cde 0x11dc3a08a0706de) (w 0x1dcc14d8443089a 0xc1c45641518fd2 0x18ac52088d4831b 0x41c19b80eb056a)) (q (w 0x17dc312834f11be 0x6be2c486e90cbe 0x4f410e8027016d 0x3844d58a0308b2) (w 0xc1c3a0813d82e2 0x118c3ac81af05e2 0xf8c20388450862 0x1c0c033885307fe))) (q (q (w 0x91c12e824904a6 0x1fa440d88190ee6 0x5440ec86e71042 0x3cc40387cf00de) (w 0x18942df82e0835f 0x228c35183730bee 0x4ba153c0670902 0x4f215ac1b70676)) (q (w 0x10c423187590c82 0xc143a082b5108a 0x243c38182f1060e 0xffc1f18407081e) (w 0x5440d78067054e 0x206c40c87730536 0x201c37388210fd2 0x1bc15982d90f9e))))))))) (q (q (q (q (q (q (q (q (w 0x44209ec0f303b2 0x17c408380ef01d6 0xd3c32a865905ca 0x18ba088c2f7066e) (w 0x28a415a895b060a 0x19e41d385ff0222 0xdbc03382170802 0x11143a080e1084a)) (q (w 0xa6c221844d0892 0x4463f488190ee6 0x3bc075810f086d 0x19c20081070cf2) (w 0x28a40c685df0bfa 0x1fa440c877310a6 0x20d452486a30bee 0x43e088847d0d32))) (q (q (w 0x197c08789e506a1 0x4f4088847d0d46 0x1bc07987cf100e 0x43e2b185ac80df) (w 0xae2088c4d7100d 0x1a8c19e80ef0c8e 0x3cc088806e827b 0x44644d848080df)) (q (w 0x16bc48a891113a5 0x10920a8c8251036 0x1a8c1b785f713c2 0x20820c6c47f042e) (w 0x3cc03786e702a2 0x54629a85a680df 0x6be2f88659069d 0x1baa153c9130211)))) (q (q (q (w 0x166a15ac45d08aa 0x13ac4a342e18af2 0x258c188835703a6 0x11bc4c286eb0b46) (w 0x260416180ff08d2 0xa341668921146a 0x2042172c5b31036 0xd5e296830f8ade)) (q (w 0x10d62d983a38b56 0x1eea21bc5b3133d 0x11840ec82e5086a 0x1b9c079882100de) (w 0x17cc339839e886b 0x140e083840f08bb 0x1d640bb80ef0e06 0x281c2548a1506de))) (q (q (w 0x110c2268741063e 0x844105848e8953 0x43431645718d4a 0x9a41a0863502b6) (w 0x10042038571144a 0x1a6c3f0847b081e 0x17bc2f685f10c0a 0xe8a086c0ef020e)) (q (w 0x12a4086875908e6 0x1fa440c8773048e 0x19c40384d70692 0x208417287bb0b66) (w 0x9cc4c9410d83b2 0x12ea0adc5b304fe 0x158c2bd86eb0712 0x16cc21b85a50a2a))))) (q (q (q (q (w 0x9a4213897684d3 0x6f41ff88110aba 0x1a6c0f1847b036a 0x16cc2f985f10c42) (w 0x9a626b835702b6 0x3bc3ac84730b55 0x56c2548269020e 0x201c26b810d06ae)) (q (w 0xb943dd85b300ce 0x274a086c1d91042 0x10d408688250642 0x1b9c07988210b66) (w 0xdcc1cd406f80de 0xc7c0708a2a81e7 0x9a622b86ea821b 0xdf2172c83b0571))) (q (q (w 0xc1c44743418012 0x23241a74357889a 0xe8e41982b886e7 0xb9221ac43308cd) (w 0x11f2172c33d01de 0x11cc3a6446790b6 0x12a6486810688f7 0x13f42a7457183c6)) (q (w 0x197c4db83508af3 0x16fe12f847f0d46 0x11f22e8c3ed0831 0x9cc10345dd889a) (w 0x39c4f845df84fe 0x17b6415847e8bc3 0x17fe06585fd8212 0x181607080e30021)))) (q (q (q (w 0xd4a320c6a50919 0x1946182850111de 0x1212302c0dd0c09 0xaa4155448589ee) (w 0x198603d814a8553 0x14462888457107d 0x1a1607088ed0555 0x230a373c0930159)) (q (w 0x142413346e988c2 0x8be031822e8a13 0x10041cb83e708fd 0x1d361278a308def) (w 0x1aca419c3d506f9 0x288c13346678cce 0x2d401180b28d67 0x20ee296855a8047))) (q (q (w 0x11fa12cc25906a5 0x8540c9484588ca 0x223e272899090a7 0x2266077833d0571) (w 0xe3a44dc3010b0d 0x49a464c4ab07e6 0x1a7c36c40c5818a 0x2436207847e91df)) (q (w 0x1161fc80450149 0xd7418a85df06c1 0x10444f4879686bb 0x1a9e353848c87f3) (w 0x25ca0adc52d02b5 0x12c40eb40418082 0x24523cbc04f0482 0x16d41ae490f8b62)))))) (q (q (q (q (q (w 0x59e04b816686bb 0x23d6131841311e9 0x1632488c4c70f09 0x1e405b4837906e) (w 0x143c0d3849c92b7 0x25ce26c878a92c7 0xb0a4c2c4830939 0x13f441c498f9336)) (q (w 0xc9c22d88429323 0x152612385489327 0x231a4cac21906b5 0x262e2d585a91316) (w 0xc140aec15d06a5 0x26ae24185689337 0xac4155829107c9 0x274e0698102937b))) (q (q (w 0xc7c4dec9bd0849 0x14d42d549d981c2 0xd9c26c88ea93c3 0x15b43f449e586ca) (w 0x283e29685a493d3 0xe6a50bc9df0735 0xd961b2836709be 0x15ca1b3c3270b31)) (q (w 0x137c1b28a2393be 0x15ac3ed436580ce 0x289e22d859a944b 0x4b22cbc3250b2d) (w 0x1482300c2a10c02 0xcf41a84a2b87aa 0x28de07d842e9463 0x20c624688310a8d)))) (q (q (q (w 0x288a51cc063020d 0xa824f2c9e509b2 0xe2c2174a2385fe 0x291629985aa9483) (w 0x148a04fc09f02d9 0xc144654a4b844a 0x98c208854c9197 0x293e1118522949b)) (q (w 0x2da52ac25f0a99 0x296620b8a5780f6 0x1ace3ef87650d65 0x13aa3b2c9e90f55) (w 0xbfc1a744eb83b2 0x1a9436885728f57 0x296e0e682c693d3 0x70a4cac99510c5))) (q (q (w 0xd9438a46178c2e 0x29764f287d286cb 0x16b252fc301069d 0x158c25c8a61884e) (w 0x1df40e6888f09ca 0x1f94296876506ca 0x29762b587db14ba 0x81c46388ed05dd)) (q (w 0x2192531c28104ea 0x10cc1d3486584d6 0x120c42c4a658796 0xc9c2da859c90b3) (w 0x81c18d82e094cf 0x29a626c857285c3 0x24006800f0d85 0x3742e54a6b8e42))))) (q (q (q (q (w 0x131c26c880e8b97 0x34c22d873e94db 0x29c6185888a94df 0x216228dc51b0941) (w 0x8542c6485989c6 0x90c1fd853e94e7 0xc24539829e94eb 0x22c2539c83510ea)) (q (w 0xc1c46148b182fe 0x6bc0814a77889a 0x29e614682c2835f 0x1f5253dc40d0221) (w 0x3fc43647d581c6 0x194c07c882e90db 0x21b6167828d10da 0x60253ec56b0ed9))) (q (q (w 0x1f5443641819392 0x1dca3eac28d059e 0x74c4b2486d8ae6 0x1f5426f875c92cb) (w 0x60438549c98ee6 0x1f543ae89c90ee6 0x272603081088fab 0x24006800f0ca5)) (q (w 0x1d842b687728ca7 0xbc42cd47d58faa 0x153c43f844309f6 0x29fe13184130902) (w 0x2a062b484af085d 0x2a0e073837f1361 0x1202542c44d0901 0x13f44fe4a87881e)))) (q (q (q (w 0x149c2a34a898ed6 0x1f54458875e9517 0x116422986529163 0x133454446538ede) (w 0xa4c1614a898ed6 0xf6c1128520951b 0x2a4629a8998951f 0x13363b584cd13f9)) (q (w 0x1dd2432c29310c9 0x29a43b949fd9162 0x2a5653e87729527 0x1dcc2b588510ed9) (w 0xa7c17889a6952f 0x269e3ea875f02fe 0x13ec26688510ee1 0x14ec4b244cd8ee6))) (q (q (w 0x1664266831b12cb 0x1d843b7845b0b2a 0x1aa42b5876d0ada 0x1dcc2ba89a70c7a) (w 0x1676289859c899b 0x1dc231ec9a30ed5 0x21d43688a93152e 0x1cac069817f0546)) (q (w 0x1c2c3ea875f099a 0x21d4368886c899b 0x1f543af817f0546 0x1daa354c4cd097a) (w 0x1a943ae849109c6 0xdbc43686d10302 0x34c395845b084a 0x5fc35480cb0e16))))))) (q (q (q (q (q (q (w 0x12f43ea875f0ee6 0x21da266ca95099a 0x13343ba46a9864e 0x169c2968a7c899b) (w 0x137c0c0486d8ee6 0x1db4447875d0303 0x1dcc2b6856b0ec2 0x1c2c4368563134f)) (q (w 0x21d43688a9290db 0x1dca436c86d0ee2 0x21941614a7d8302 0x1d7416881cd06b6) (w 0xa7c3b182f114fa 0x1d843b6886d1162 0x5fc3b7856d0ad6 0x1dcc26687d50ebe))) (q (q (w 0x103426c8894899b 0xdfc1c48653084a 0x1c2a329c77310b2 0x18f43b844cd899a) (w 0x136426987610eda 0x1dcc2b9856d0ad6 0x1dac24189a68c7b 0x131c26987710eda)) (q (w 0x1d8a3b5c77309b2 0x173c2d985af13fa 0x6043ae863d0db6 0x1db2266c4cd0ee6) (w 0x15b42b587610ca6 0x1b4435287751512 0x1cac06586d90cea 0x1b6c2e782a301a6)))) (q (q (q (w 0x1dcc0c0875d0c7a 0x1da43ea875f02fe 0x11844b346538ee2 0x289c27d847f0a8e) (w 0x1b6434f86530aea 0xa7c17886d70d82 0x173c15180d30e56 0x6043ae863d0db6)) (q (w 0x1f543af817f0ee6 0x13343b48771081a 0x1120bfc70b0ed6 0xf6c525404582ca) (w 0x6062d7885082cb 0x29921edc5b50d51 0x15d43b344cd89de 0x194e2d989808c7b))) (q (q (w 0xfe2328c25b0ca1 0xea420e43f9899e 0x3444f5441d883e 0x137c488441f82fe) (w 0x1c2e50087a88d53 0x7820c8c1910545 0x20da02ac1bf00aa 0x15a2395c40d09fa)) (q (w 0x1be434c475d8aea 0x65a37cc4fd117e 0x134c40241978416 0x14ec2d6475f89b2) (w 0x12ec27a89548ec3 0x2400786cc8ec7 0x1532366c6ff001a 0x11f23b3c22b046e))))) (q (q (q (q (w 0x6e23b4c47f0782 0x5fc2dc41b982fe 0xe0bf80028b73 0x17222dec17f0b79) (w 0x5fc46a45c982fe 0x17160bf85c48ed7 0x18c2317c17f0c5d 0x5fc315463182fe)) (q (w 0x170e0bf85c28c57 0x7ea313c17f0c4d 0x5fc4df41fb82fe 0x17ae0bf85ea8edb) (w 0x29423b7c17f1451 0x5fc17d477182fe 0x184e0bf861285f7 0x17aa0bfc17f12c1))) (q (q (w 0x36c34747738802 0x171430d81c08eeb 0x192632486888c37 0x1c12344c5c50c5d) (w 0x49c0a447d5881e 0xae003802f0056 0x20160ca85c50c1d 0x1b2241bc40d0a99)) (q (w 0x1fdc0078009001a 0x21662e483a690a3 0xd3c1a983370edd 0x10e41fb8a6a90cb) (w 0xf642d8890f0f82 0x10e6190896b1096 0x1c42436c17706bd 0x2a4448748958ada)))) (q (q (q (w 0xa8400e88049163 0x6a42514805853e 0x7f410183308353 0x73c1c684b691ab) (w 0x255607184249223 0x1e224b0c1cd0975 0x137c26c8817050a 0x15b44b687b69303)) (q (w 0x12d24d3c4f709ea 0x62c0f249bf89c2 0x12d402784b293d7 0x28062b6881a93fb) (w 0x2032514c38d146d 0x60c4af4a378ad6 0x292e2b5881a92bf 0x1bfa280c5010bd5))) (q (q (w 0xe743c480630506 0x1bfe40d89810656 0x1bfa4bcc06712f1 0x13e42d34a518822) (w 0x1b3253ec4f514cb 0xed41d7828314a2 0x257c1cd4a518772 0x13cc276806703ca)) (q (w 0x29443c484bd09ee 0x13d412384bb06fe 0x18942aa881709ee 0x15cc36c86750db6) (w 0x29ac40d84bd14fa 0x20341d783b50772 0x253c3c4495f9496 0x91c4af81b503ce)))))) (q (q (q (q (q (w 0x1b6c3128555102e 0x206c25e8a7d0ae6 0xebc1da83b914d6 0x1bfc1bf84b283cf) (w 0xa1436688170822 0x79c27b84f50506 0x26042b986d90cea 0x29ac40d8a4b101a)) (q (w 0x15561d783b50772 0x19c0f181b50969 0x1b6c31285550f12 0x13d412389810ae6) (w 0xee4535881b09ee 0x292c40683af076a 0x13e42ca41e783ce 0xdec25043af89e6))) (q (q (w 0x13d427c8a60876b 0x13e423085ac8773 0x13d425944f989ea 0x271a2aac3b909ee) (w 0x91c03787a10316 0x1fdc39080671006 0x206c27084bd0f12 0x79c100828b0aaa)) (q (w 0x13d44b641e7840a 0x13d44b0420189ee 0x28043db420589ee 0xee40f382050517) (w 0xbf431841e7946e 0x19c097420585e6 0xee618285ea825f 0xe3a2aac6310d75)))) (q (q (q (w 0xa741a94595809e 0x79e0f3881a8d77 0x1b3624688fd072d 0xd4a233c46706a5) (w 0x22440f246ff854e 0x234445f47b786a6 0x2346024838e9123 0x1f2c27a85b314c9)) (q (w 0x214c24647cb902e 0x33c42c48538922 0x23f600f861290b3 0x253e2e4866906e9) (w 0x257e40d84e5134d 0xffc4b0c37f0655 0x13cc27a855b0966 0x206c26f81e709ee))) (q (q (w 0x173c18086de89ef 0x206c26f85730db6 0x156c03787a08ab7 0x19d427b84e11006) (w 0x1e2426f85730db2 0x205c525880d12be 0x13de390881b0f96 0x1ab22adc20d0d11)) (q (w 0x1dbc1a946df8b86 0x13de27b87f68e43 0x3d614a80f51269 0x205c27b85af103d) (w 0xe7c1e384808f43 0x110c1d747cb880e 0x15cc36c869f0902 0x157425e83ff0fee))))) (q (q (q (q (w 0x13cc27a87a10ab2 0x207c40d881703ce 0x263424041e789ee 0x18d21b8c40706e2) (w 0x99c02f80570b7a 0x13ce033839e875f 0x13d631581bb0ed5 0x11fa27bc4330b09)) (q (w 0x18d636c869f081a 0x1e2426d87a18ae6 0x13e40f3881b0fee 0x200e17c85868f13) (w 0x203240bc48b053d 0x206c25e84c10402 0xd32100c78903ce 0x1306182834d84b6))) (q (q (w 0x1e262a682110a8d 0x206c3fb87a103cd 0x151a0f3c28b0402 0x9442f542018796) (w 0x79e27c81e68517 0xe5a27cc6270c29 0xdbc3d0c3e307ce 0x70627c81c08fef)) (q (w 0x15ca27cc20b053d 0x10b425d477f8efe 0x206e021842e901b 0x153240fc4430901) (w 0x70a49ac3eb07c6 0x70e0f081e50456 0x2052030c06103c9 0x98c2a7495f8a8e)))) (q (q (q (w 0x171c191899e92db 0x260617b85868b8f 0x18aa4c6c25f1375 0x10e439349a78c2e) (w 0x740f244398e1e 0x18540e149bb802e 0xf841f48546938f 0x92e125862a87c3)) (q (w 0x26721f4c09300a1 0x18aa500c4e10a5a 0x92a12bc257049a 0xbe414f424b84aa) (w 0xce419f862a84ab 0x292e4fb87c4946f 0x26fe241852d137d 0x126a528c2f110cd))) (q (q (w 0x26fc3d14a6589c2 0x26fa535c79b0f3a 0x120c5324a7d836a 0x81e0f3820694cb) (w 0x23b218dc1e70635 0x79c18848ed83ce 0x25760f3895c8623 0x2662462c1e71189)) (q (w 0x79c18c499983ce 0x260f380088633 0x3213ec1e704f9 0x79c007400d83ce) (w 0xd060f38340801f 0x177a342c1e70d09 0x79c32945df83ce 0xd760f3835c8ca7)))))))) (q (q (q (q (q (q (q (w 0xb82531c1e714c5 0x79c47042e183ce 0x79e0f388b091c3 0x151c295824d0a9d) (w 0x22c600486ca849b 0x18ba544c25f0a9d 0x28d43884a918676 0x2400786b69527)) (q (w 0x2a5e00786a0952b 0x2a663e681730e7d 0x22c6007800d1161 0x2a6e004800f0d1d) (w 0x2a5e004800d152d 0x2a7617982fd0c5d 0x16aa54fc3070e59 0x20454a4aa18a4e))) (q (q (w 0x25c0564a958d6e 0x1e408b82069547 0x51618d814b028a 0x42552c4390e25) (w 0x2a9e004800f001a 0x2a4055820f00e1 0x83e0068a9a80e3 0x81a52dc28d14b5)) (q (w 0xf041cb4a9b91b2 0x2aa610485ea8783 0xbba298c5310969 0x1572177c207118e) (w 0x139c24e45378a6e 0x5dc1ac4aab8a16 0x1b1e32f86c6955b 0x1712557c4fd0d99)))) (q (q (q (w 0x13fc2804ab1806a 0x18c44b897a8a03 0x1b1c1a846bf8d7e 0x2ace128835092f7) (w 0x2ad623a853d0b59 0x41222ec45d020d 0x29d42d64ab780ae 0x216c1a94ab982da)) (q (w 0xb441644abb8902 0x1b7e36f8506957b 0x28da55fc4130901 0x98c37f4ac18ed6) (w 0xa9c1a74ac380c6 0x2b1608c8142854f 0xd42563c2f10da9 0x19c42a3426384c6))) (q (q (w 0x9e413682069593 0x2b3612d83529597 0x1a2619b833b0d11 0x2452548c3371521) (w 0x103c1ce4acf8a76 0x2b4e18d859895a3 0x23ce2a388f308fd 0x1f0256ac3271085)) (q (w 0xfde2ba85a707ee 0xb2256bc6c1106d 0x86c0d64ad98482 0x2b6e04e82068437) (w 0x2b7640384cf1041 0x12d2487c53b121d 0x243c4cc4adf8a76 0x2b8647d82a4921f))))) (q (q (q (q (w 0x238610388e115bd 0xc6a4a9c27512a5 0x13844c24a47948e 0x1bfe03386fe95bf) (w 0x26b2571c2511539 0x233600b89bb119a 0x28da572c5390b59 0x185e19e833f0c2e)) (q (w 0x49a42ec85d06a5 0x1640f14127887a 0x226016808880b3 0x296a0f1c469085d) (w 0x136c4c6443d859e 0x296e2398a1a931b 0x291a177c8ed05dd 0x13bc2804a478b5e))) (q (q (w 0x1be626786f88a03 0x12644de80051065 0xaac2b2859b084a 0xcb407082b108b6) (w 0x171e2d985c68933 0x4224dec1a11555 0x15941654aab80c6 0x260e4c18a9a95cf)) (q (w 0x14aa431c9e710c5 0x4640b545558aaa 0x104c49b82628233 0x96c12886308827) (w 0x137c269878293cf 0x25ce26f89729537 0x1ffe26984c70ffd 0x34007800906d9)))) (q (q (q (w 0x7d4179880495d3 0x17bc43a86dc900b 0x83a36ec0670212 0x40a575c45108ae) (w 0x243c4214aed9056 0x19c20685fc9087 0x27364e68108921f 0x20fa577c06709be)) (q (w 0xd4238bc5750e2e 0x52a571c34f15c6 0xf12578c07301be 0x114413441fb83f6) (w 0xf162fb892284d3 0x116c2288457154d 0x120c0d18638954f 0x2bd609d80ac95e7))) (q (q (w 0x2bde17a83030c5d 0x249a57cc0db0d95 0x82c1a9492781b6 0x2b4a105c2fd054a) (w 0x3c1b44ad388b6 0x2bee1bd8377001a 0x271a1a0c3410849 0x198c1ba49c78b7a)) (q (w 0x18d631a8a6895fb 0xeea35dc6bb03c9 0x2b3c56943bb86de 0x46c0074acf8aea) (w 0x21de523887695a7 0x1aee32f86250d75 0x22fa2f6c5ed020d 0x51257fca6911de)))))) (q (q (q (q (q (w 0x7c466414582e2 0x112c2f548cd89ba 0x103412f885c9603 0x2c0e2b587c690bb) (w 0x1c0a582c56d0f71 0x1c4194b0780c6 0x109406182989613 0x34c43c42998ad2)) (q (w 0x2b8657081089617 0x2c3e17f8b0d81a6 0xe721b3c45b06cd 0xbfc58549019202) (w 0x26642ef85369617 0x2540284537862a 0x276e4ed81489623 0x5b2587c18b161d))) (q (q (w 0x19e43b74b138092 0x219657b8864962b 0x101c58bc44b0901 0xcec12483509633) (w 0x9d4103486590ca 0x97c26d887e84eb 0xd3c12d8a909637 0x102c58b4b1d86a6)) (q (w 0x1926324844e8817 0x248a4d9c05d1365 0x263440a4b1780ba 0x2c7e0c0880a931b) (w 0x2c7457b833b1565 0x257a590c6791567 0x2c724afc4ef09e2 0x641ba4af795ee)))) (q (q (q (w 0x15ca591c39d072e 0xf2c32448ef91de 0x33c2e44b258a8e 0x1202594c0d5164f) (w 0x1b0436c869f164a 0x13643dc4b258dae 0xf441e6849a9657 0x131c3e34b2d8832)) (q (w 0x2cc60698a22965f 0x1c72599c4c70f39 0x17c0794b35898e 0x2cde00f839a81e7) (w 0x912030c26100c1 0x24642e24b39848e 0xb3c53c4919883e 0x6ac1da4a79839a))) (q (q (w 0x2cee2da87ce876b 0x2cf613385c30c65 0x26b4544848b03c9 0x19cc310840d04be) (w 0xfcc29f4a898d82 0x10bc12084b1167f 0x2d062d485ab15ce 0x28cc25988c1040d)) (q (w 0x169c2b1857b0afa 0x23062d9852d02b6 0x2304519c4d91029 0x10343fa4b43897a) (w 0x15cc36b86c112be 0x202c5a18b45902a 0x11341864b478f6a 0x123c5068a430316))))) (q (q (q (q (w 0x15cc36886a5106a 0x139440087870fea 0x2c7c460881d09c2 0x13bc1a48b43168e) (w 0x202c3da81f703f2 0x1bc53e81e083ef 0x280c38f818300ce 0x1cf453c80e10f0e)) (q (w 0x226c17883070f3e 0x13bc58f881d141a 0x18940fcc7c91016 0x257a186c5730db6) (w 0xc3439ec815081a 0xc362b986d70d82 0x28cc4d184df0f0d 0x20542698800902b))) (q (q (w 0x15cc444830c902b 0x20543da81f70fea 0x202c3da864d0cf6 0x33c02b85c483ef) (w 0x1b6c2fb8103020e 0xc3600987df0ae6 0x41c53c80670f0d 0x1e7c2b986db0bee)) (q (w 0x3fc38f868b061a 0x20540fb80e701f2 0x26320fbc7b51016 0x189441a86c103f2) (w 0x15cc36d86d10dae 0x1f243c381f98fea 0xc364058921087a 0xd120fcc1f90f91)))) (q (q (q (w 0x1384400818b13d2 0x202c0fc8b471182 0x1fbc5a241f98f6a 0x1ed43c381cd0596) (w 0x7dc186879f03f2 0x206440587b5102a 0x7e6071898883ef 0x7de40c856b03ed)) (q (w 0xc363cf889b0f91 0x40a1a2c52f1339 0xcf41ab443d82aa 0x13d60db84f486af) (w 0x1caa1e4c3c90a0d 0x1b1c2a5464d889a 0x41c2f0839c8a97 0x1b6c36c85f70cea))) (q (q (w 0x3a407685c88cf7 0x13c16546c7874e 0x1f264e282068f6b 0x19c492822b03c9) (w 0x1408047df8316 0x61e03381868fdf 0x12ca400c45311f1 0xda2405c5390712)) (q (w 0x210240ac0ff01f2 0x5c08148418616 0xc143db4017820e 0x292431547b784a6) (w 0x15d42cd48899336 0x280402789be92bf 0x263622283a69313 0x32614a80f90191))))))) (q (q (q (q (q (q (w 0x22724cec56d0d6d 0xc0415049a3881e 0x11bc23488b0938b 0x28362858ade93d3) (w 0x2c8a1e0c3c70781 0x25c22a2c4fd0a8a 0x22f24b8c5750b5e 0xfd42174a33867a)) (q (w 0x10345424a7982da 0x2a161c7842e94fb 0xe3a58fc5ab0a66 0x119423c43ed87da) (w 0x20de4bd883688f3 0x25ee2d58a3f0b6d 0x161251fc101085d 0x22842504585888a))) (q (q (w 0x2d162b586b89687 0x26c25a3c0fd1305 0x32c4e7863501ce 0x27fc1b58369084a) (w 0x21442b986d90d3e 0x1bac1db83ab0762 0xedc1d583b10d86 0x26c426c87ea9363)) (q (w 0x27fe146875c9363 0x1092340c6810d25 0x1a4e221844d0c0a 0x13b25a4c28d0ad1) (w 0x13b625d84b3039a 0x23f608388fd0211 0xb2a49ec93d0b95 0x20825a5c4b7009a)))) (q (q (q (w 0x265c4904b4d89ba 0x16f24cbc28d059a 0x8b41a345bd819e 0x2bde48c8af6868f) (w 0x12020f2c4a903c9 0x17b25a7c4070892 0xe241a245ed80ce 0x2dc1f880ac868b)) (q (w 0x22fa5a8c17707e3 0xc0442f4b53915a 0x103c49b894090bf 0xb141498206926f) (w 0xa540e682ca96ab 0xec0834b5781f2 0x19c33d4b5980ae 0x19c254892496b7))) (q (q (w 0x116422980088953 0x2d7617c84f4924b 0x179a432c41f10c9 0x107c3b74b5f89be) (w 0xefe1df837496c3 0x17125b1c46b15f5 0x30c1b54b65819e 0xecc22f40c3805e)) (q (w 0x90c0524b678752 0x17cc33983988487 0x103c4848aaa96d3 0x39600280e49213) (w 0x171a5b5c41108b9 0xdfc0f14b6d88e6 0x29962868a6496df 0x2bb42404b7195f6))))) (q (q (q (q (w 0x2dce2b5879c95db 0x2d5c5bac56d0f21 0x2d5e4888af30d96 0x137c3bb84bd0906) (w 0x23823f1c7e31666 0x28143bb48e191d2 0x1e8c3cc870f0fc6 0x2816230863491d3)) (q (w 0x31c2204b338f46 0x2bec2bd85691266 0x23840ce849f0842 0x120c40584e30906) (w 0x1b2c3cc8b3309c6 0x138c241891115e6 0x13845ab442191d2 0xe6a470c4830842))) (q (q (w 0x189433a81e111ce 0x19c2b986db0db2 0x29ac50081b506fe 0x150424184a5090e) (w 0x1084470877709c2 0x238638784218fc6 0x1daa121c3fb0485 0x239e02f83fb80ae)) (q (w 0x23bc24048e98cf6 0x2bce2d98a0e94d7 0x16c054801b0211 0x15cc36985468037) (w 0xeb41d9841880b7 0x210c3ce40a98a82 0xfda369c7a50ad6 0xb0421743f78b62)))) (q (q (q (w 0x21b6144886c8583 0x28b2599c56d0f49 0xd125abc53308de 0x16bc288434589c2) (w 0xe7c01c83868a23 0x5c45a34039872e 0x27d603589f4968f 0x1e942b68abd0f21)) (q (w 0x19d447e822e957b 0x18c01a87950bea 0xa5407c82c691fb 0x2de623185ea96ef) (w 0x22d257cc0df15f1 0x2c072411f823e 0x13940e681ee81cb 0x2b162298ac4916b))) (q (q (w 0x51a1fdc3fb0cf9 0x51e138827d12ba 0x110c22686d30f4d 0x149c02d42718e5e) (w 0x1e8c20684fd0b5a 0x9f63d285b300b7 0x1092369c0f916e9 0x9f43cd4b7b86f6)) (q (w 0x16a436986cb16f6 0x1e944c987a70fc6 0x52213ecaf90f32 0x1a9c06286e5158e) (w 0x1f8c5ba84fd01fa 0x2be43658b7b0f36 0x1e8c2d98a44818b 0x1e94365802d018a)))))) (q (q (q (q (q (w 0x22c42be89930f4e 0x9f4212836f0af6 0x3163d286d315f2 0x1e9413ec38916e5) (w 0x22c42bd811a8d4f 0x1a9e062842f0d4e 0x15ec1c78af300b5 0x264c3d387e30766)) (q (w 0x2dec3cd87990f4a 0x9f4458405b95f2 0x10bc35386cb00b6 0x2dd202dc7a5018a) (w 0x9f63d280c581fe 0x9f4217838d16e5 0x16e3d2805b0d4f 0x2af2353c6a70f49))) (q (q (w 0x1e942b68791039a 0x29162d98a528da7 0x1e8c20689a9155d 0xe3c210879b148a) (w 0x1e9438787e306fe 0xf72529c3a90f32 0xb9c28f8177083a 0x1b2c04083790106)) (q (w 0x264c50e80f9148a 0x10bc3538af9075a 0x2dd43d2870f0842 0x1a9c57c8a530f4a) (w 0x2dcc4c987a700b6 0xa543e4405b8f4a 0xb9c189832301f2 0x2060bb807b0296)))) (q (q (q (w 0x20437988ef1219 0x27a4234856b0f3a 0x1f8c3cc846108e6 0x1b4c3bb40818f4a) (w 0x32c57c8aef01fe 0x1c3c2b5879d0102 0x9c402d8b750f4a 0x16e22187a50f32)) (q (w 0xee2040cb330f21 0x1aac1a88353067e 0x9c621386188107 0x1e8c04081cd09ca) (w 0x20c3b787770c6a 0x1a7c23f84010cf2 0x1e541de84610db2 0x197c355879f088a))) (q (q (w 0x1f8c4f485730db6 0x1e4c3cc84730e8e 0x1e945b9805b0f4a 0x18d428887a28103) (w 0x1e6404087a70f4a 0x10f2040c46113d2 0xee621986910ee2 0x2a0425880c303dd)) (q (w 0x2354072853f1192 0x5c409c816a8187 0x273c073842f0186 0xdbc3a384250196) (w 0x1dfc1dc87a108ca 0x13ec123895f05e2 0x16b429385470a9a 0x19c02f80570eee))))) (q (q (q (q (w 0x18d433d86f300a6 0x1e7c3ca840d14fe 0xea404087930886 0x14443d18575077a) (w 0x1a7c33a86db0bee 0x15cc36b86c10db2 0x1f8c38787a700b6 0x1d1a061c7990f4a)) (q (w 0x2b40658171087a 0x238457d8a75084a 0x13f42c1879b0efe 0x15f42938acb0a8e) (w 0xeb41d485a90b56 0x1b5c36086db0bee 0x19c3bb80530c6a 0x19ec03186f300f6))) (q (q (w 0x1e8c2b98081081a 0x110c02d87930fc6 0x30c226872f0e1e 0x30c2c087990b6e) (w 0x2c209cc05b0f4a 0x10bc20b807b0092 0x39c02986f3050e 0x273c4e68aab0eee)) (q (w 0x1cbc0658af915de 0x15cc36d85f7089a 0x1f8c061870f0f32 0x1dda1dcc0810f4a) (w 0x12446b80b1050e 0x10ba1eec37f0086 0x8bc37983dd018a 0x2043d287e30e1e)))) (q (q (q (w 0x41c2f0839a818b 0x1b2c05c83dd91ce 0x1bdc3cd867d018a 0xddc1bc83d7079a) (w 0x1a7c1dc842506de 0x1b6c36c85f70cea 0x4e43cc84450ae6 0x1c3c3f1879f0f2a)) (q (w 0x110c04087a5077a 0x2a2c2d240c38186 0x1e8c3cc85b7081a 0x3162c087a309fa) (w 0x211209cc0810d4d 0x90c2d643b98802 0xa1c4fa80b102e2 0x235c1cb877707fe))) (q (q (w 0x22d45b9441d86fe 0x5a445841018202 0xa1c080880102e2 0x10bc073891f0eee) (w 0x1c01486f3083a 0xdf4018802d045e 0x17dc061842506de 0x15cc36c86750db6)) (q (w 0x2043d287e30e1e 0x4e457c84870886 0xa1c080441d8f32 0x247c1fe87770132) (w 0x1b6c2fb80e70856 0x19d411786f3082a 0x40638785730db2 0x235c0588acb0eed)))))))))) (q (q (w 0x404217837f07ea 0x1c01486f3082a 0xc40168533045e 0x1094458836f06fa) (w 0x30c20e857b0afa 0x1c3c2b986d90cea 0x110c04087a50fc6 0x1e6409c8af9090e)) (q (w 0x1bdc1ee867c8203 0x1094365836f0172 0x1e7c3ca8af916f6 0x1a7c33a86db0bee) (w 0x1f8c38785730db2 0x4e622180810f4a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(11,153933305790469),(13,84634842762101855451463685),(17,7674638256168252850309),(19,92370050818182),(21,544759510679549850211432243333),(28,99143944953966092662456388),(32,1044962122310688903),(34,122607224676495),(42,89464348038143194538647559),(44,10920940892388331929607),(45,106114952437812),(48,89464680084040120937947153),(55,1026920227352682521),(56,5517478972235631742642921981149188),(64,122607626854452),(65,53171655395067583412431608611286155295),(67,108313439240333),(68,108313439338637),(79,8191286701821508370567),(81,113260906021007),(84,14698553457),(97,112712022204468),(98,61149559002785364395512696420344569908),(99,100067639189659),(100,100615649919123),(108,99516473909395),(114,98966516703367),(121,12101532542244747419653),(122,100615985537171),(128,8892141377779372105780),(134,106115154485405),(135,15973769438),(136,3837359667078345834504),(140,8191340745017036873878),(141,9224371956933029240979),(143,842270997524676755),(147,1004404982089474194),(151,31434469665959508711882777),(156,4645117505105657848169130682318900),(158,13023694080253842677785),(162,76472675441731484377055377),(163,544751954487231792268566470796),(168,140754267545775),(173,132506654875825),(174,114859759342597481028878381),(178,138554573168781),(179,6457081089160232747153),(180,72845418376549429549342860),(191,14647012062339038109700),(192,16980517095),(195,194066553970710),(198,66494757438472782465933320),(200,1387164214124249093),(201,10773132750418941878276),(202,10773348923201055662084),(203,10773348927599706152964),(212,8707908163811694452869),(215,2398355985746165415956),(220,2150190453584585897409895756611588),(224,262474118076930293647676858374),(225,6004321182859828938078344638955526),(237,10551758312384208519190),(239,105565331071040),(241,14698463382),(242,31433842382078812268707848),(243,139104395731133),(251,876598),(252,1031425481885761669),(253,32038858770779428822024222),(256,111225344864159682288812109),(258,15089914069593136472110),(259,12483674284),(261,11807303351597028188180),(262,1711436584655921197),(263,981897982156013608),(267,3837359668177857445896),(269,851279296895164548),(270,125355601207437),(279,12101532540045589946385),(289,131402243891334),(293,14610298719827592028177),(294,7464832940408710983637451789680681),(298,1387177408666705956),(299,14610330271413866733609),(300,1441187618913361937),(305,1441214007528112145),(308,139103053660280),(312,1085495069049086118),(314,1085469776657350801),(318,98966181044276),(325,18777495598732707710884520403124232236),(332,75566202645135322781237428),(339,2398355985746165399560),(340,846777897163571333),(346,1139532215585316984),(352,999907981209788583),(368,9335115471767049961629),(370,2398324448454548594696),(371,544759509646406076895413289100),(373,122608431923230),(375,815247201609703581),(381,19949194611137382822494212),(390,14020390286112150356075),(391,15436021815),(392,106115557138606),(396,139100905971886),(397,139100905914525),(405,12101532530699875459097),(410,1135011022027219100),(416,8412706209390170570900),(418,132506655170767),(419,11732412989545260654622),(422,11806425149670295044141),(427,4612122903329061986333),(430,1139543209829400736),(433,80273342496835),(434,8120721449),(435,1153060609606557853),(436,108311694327940),(437,109411205955716),(438,124804368744580),(440,13135667104731418599501),(441,563009331411796028),(442,1459221259950268420),(446,125358017388676),(451,1468229558850871302),(455,126457663250566),(465,1265545583842869270),(467,15053020595190753755202),(469,112709740839044),(471,18610530701354691351287750754771795977),(472,113809252466820),(474,1062975421308903557),(475,120406322233476),(476,193520556695583),(477,887271256247050257),(479,1459221260285812740),(480,1477237858623922246),(482,1950087777387347973),(484,13429734148748914237484),(493,1139543210634780829),(496,13577312604388730724423),(498,108312969494662),(500,59847953106111429574983815),(502,126457864577158),(504,7637744768020833730696),(507,16980238529),(508,37783101282018770190213128),(509,2150158270771006118223683747127300),(517,1585329197751574557),(521,4169401060404111065105),(527,14942159953224739758086),(538,1576312102623756318),(539,132506050896044),(540,106111194005528),(542,10330604557878645956628),(558,3837283092686849622024),(563,3579091739246523285552),(572,12986944727638283509791),(573,14965825566),(578,15436906723),(588,139100570427549),(596,3726481016212118773782),(608,11806479219254303899693),(614,15053034108739421585474),(629,128108541542441),(630,72544330867513709645316279),(633,12101532530699741241369),(634,2150098843603716459575852614696964),(635,1711436585126060123),(636,1387141674136117293),(640,309519165997544756919495245870),(641,31435650284589178228449288),(643,13429734148748914294828),(644,152464114477134587713712420648475194359824),(648,16980517069),(653,8449626711987856973988),(656,1080994217999302828),(657,1135039063399170220),(658,1135037413527748780),(661,1648378493358686254),(664,8892375605650314879142),(667,633901773564598933446817489085),(671,1080995317645164718),(674,6653432572926306143540192211419185),(676,13577600837514064396392),(677,11843318662559812943920),(682,33551602663459632861003820),(685,517249969057446105599272303691146228449284),(687,9445818460808339390640),(696,31433842382079911780335624),(699,139102919057565),(700,111225787599528250737033264),(703,124259512311991),(706,1711436585126076507),(714,126457663250599),(715,9445872513899807908013),(718,9445872508950931800237),(732,1751936540138848260),(733,8191075032089131925651),(734,118779396986059571631013892),(735,18777455051249496808386898365258080264),(736,9335097462319832473764),(737,1751958533056086060),(738,1823994134176776196),(739,1085489568940286109),(740,1842008532686258180),(741,99516138307731),(742,229252201357332),(743,3547445),(744,131955422757063),(745,981897982156210240),(746,3350797),(747,3350799),(748,3481873),(749,3547409),(750,1585335794821480477),(751,132504104681649),(752,14898749463),(753,3318037),(754,3350805),(755,10920940892388331913241),(756,1396146124343336982),(757,262470492037476332793191841836),(758,3579091732647842619414),(760,3449113),(762,3514649),(763,3547417),(766,3579091732646768836616),(767,5497566634811716739080),(768,3394471154679204233236),(769,3547421),(770,99515802632220),(771,3514655),(772,3547423),(774,3252517),(776,3350821),(777,19949194611138482535448580),(779,262474118335261271873208705030),(780,1085495069048881318),(781,252559716987521837668862312452),(783,3449129),(784,3481897),(786,3547433),(787,1769972931565568044),(788,14352044320389790793794),(789,1783483730447679532),(790,14499618272979467206722),(791,1819512527466643500),(792,1842030525603495980),(794,66528037576798),(795,3350833),(796,1044961022799282309),(797,4612194980714644938793),(798,9261130317297867784340),(800,1878060425221546052),(801,3383607),(803,3547447),(804,307041169708493860410606764060),(805,9297974246605583335548),(806,4612194980717128024093),(808,563012082002829357),(809,1085473625417883808),(815,3547457),(816,66498484090639526938181777),(818,3252549),(819,2990405),(822,3252551),(824,3023177),(825,3481929),(826,3514697),(828,14942340130748496445506),(829,13909844887874251726856),(830,14610298737421724516418),(831,122607760752670),(832,3006815),(833,3318109),(834,828761849185288349),(836,2150098845719631841347876782391300),(837,80273342496875),(839,756685010740740136),(840,32040039506528530462162974),(841,7231938902102366756957),(842,1026900988382969956),(843,864771401797632064),(847,3514721),(848,1134987379439861884),(850,3416421),(852,126455112474729),(853,1441220604597854239),(855,1080944183911415920),(857,277318820447446740839849852944),(859,819735405523927094),(860,1035908187637710950),(861,1072087508490764745174706987016),(863,13614206090334710210577),(864,3481969),(865,80273342496792),(867,2150158270771006118226982751887364),(868,80273342496864),(870,3984965149813216165956),(871,141295566585920),(874,1711436585461653564),(878,454892702174224404),(879,277331515939669825596911108140),(880,229256563884092),(881,1878056573977665577),(883,53198639737299335484866695),(884,1004371442890670140),(885,119860593524856),(891,12987985065750416711748),(892,4612194980717128286244),(895,2398346971950914674708),(901,864774145878442014),(907,140754468700333),(912,122113314174702019414540329),(917,4612194980717128286268),(922,77380587633869427754893516),(926,1657456611449176161),(934,1441187618040832017),(942,16980394162),(943,131956697145449),(944,137454457438383),(945,8523413684433733386406),(946,1491011),(947,13577312602188096593959),(948,193520556818509),(949,1787965337157812228),(950,19949268407121976427069444),(951,14905446628855839596585),(952,168797668150216573936684183442075429158916),(953,2150175605558518084890695901233196),(954,6198813155830516449320),(959,544992733879058492),(964,13577312605488242360365),(971,131404995559591),(976,1477237858758156356),(981,1441187619047645213),(982,9445818463007362384041),(986,896316943107276935),(987,37782769078483210838769672),(992,17181941982),(997,12987985065750416695304),(1002,1134986279256858705),(1004,1026907584580100126),(1006,1026920778719633462),(1007,89464348029142593092001817),(1008,10551960975468025602070),(1009,98964167532596),(1011,1135032458745421929),(1013,80273342496888),(1015,819742003734659205),(1019,1477288986652958799),(1023,126459139006569),(1024,14698143901),(1025,1711436585125765173),(1026,6247229765882245932743214602797062),(1029,127558852821199),(1030,8781690634859449729175),(1034,108314177495172),(1035,11363685297294435385397),(1037,122055858135175),(1039,193528878342224),(1043,1441187618913443871),(1044,76473782525577637195653173),(1045,2892057),(1046,3579091739243838603272),(1047,101167352160406),(1048,34156213174255431426113604),(1049,130307430326404),(1050,3416445),(1051,34156213156237182209867824),(1052,194072191795292),(1053,8892393620598915989680),(1054,1071984270166614182),(1055,140754468831452),(1056,1387177408263856153),(1057,139103724863681),(1058,1585320400517718047),(1059,15973728443),(1060,139104395952316),(1061,139102986444981),(1062,111225640025578959729721392),(1063,141295566651456),(1064,119860593524832),(1065,881501563393400291938766487556),(1066,9335137996365948010692),(1067,833201119059836952),(1068,17614096554156082120614521895129235460),(1069,2892097),(1070,4169401061503622676521),(1071,562985691710398500),(1072,229251731456020),(1073,1153060609606656188),(1074,53171269930242354252782666467992838150),(1075,61151627840759840220177423281523654704),(1076,9445872508951536042172),(1077,132507191689388),(1078,9445818439364976550033),(1079,103366442524819),(1080,109413554888838),(1081,101167351906451),(1082,3416373),(1083,1153060609002676381),(1084,270245116378267668),(1085,292766964685078564),(1086,3449209),(1087,544992733879042096),(1088,1139532766281162906),(1089,77380144857964063808397509),(1090,563000534983155732),(1091,563003283292266521),(1092,980563370873363782899528638510),(1093,1711436584387575837),(1094,176475643224084),(1095,1085494518957400233),(1096,4169401060401426366472),(1097,124259512311986),(1098,12214804504),(1099,3449161),(1100,11437274089914821238809),(1101,1711436585125814325),(1102,3837359668177857462280),(1103,140754468847838),(1104,208923115102268),(1105,3837359667078345818120),(1106,10957874945921974403120),(1107,13154099221),(1108,235851754487888),(1109,229256563753020),(1110,194072191664188),(1111,563003285909930044),(1112,981897982156111924),(1113,828762948898160788),(1115,9335097462319832735908),(1116,137454121607351),(1117,194068164886588),(1118,292768064666509332),(1119,193521630584924),(1120,1085495069048840375),(1121,563003286044246076),(1122,633901471333153050184327495884),(1123,16845750444),(1125,1711436585461358637),(1126,4169401036213244305413),(1127,34155733387751284634075144),(1128,126457663250575),(1129,153941761531912),(1130,864795044384989340),(1132,8191196629828961018006),(1133,1261030437330010129),(1134,1711436584052170821),(1135,1261038134985170951),(1136,1040457420084551732),(1137,12101573072442370629640),(1138,12101573072442370629657),(1139,1787965337627672585),(1140,983038340641913404142802640914),(1141,12101573076292473503812),(1142,103915996954781),(1143,23690420328),(1144,8855193813449732988937),(1145,34156213174255431157792848),(1146,34156139369260889183625233),(1147,139103389049015),(1148,120960977199261),(1149,2531609),(1150,8701599419185793120411153756004369),(1151,828761849185280148),(1152,3837283093786361249800),(1153,71333560125763489279221905),(1154,4169401048307872243732),(1155,92368640614409),(1156,436899743067701265),(1157,3579082725447514095624),(1158,193520556818449),(1159,4169401061502011777044),(1160,1044962122310951047),(1161,2629913),(1162,17181941998),(1163,154484940767252),(1164,122414069709916001290829830),(1165,176473294159880),(1166,2398346971950914674710),(1167,153934379556886),(1168,106115154485398),(1169,1261037034399662085),(1170,121509860581509),(1171,8117414157133750182035),(1172,62870636653085369849487502),(1173,1261037034399776787),(1174,169335864131637),(1175,14765555733),(1176,10920927384338228887577),(1177,137454121574547),(1178,13577312602189103489072),(1179,3579082717203525869585),(1180,72543150028157623897014408),(1181,563003286043926557),(1182,1017916332270862483),(1183,1711436585461260333),(1184,1441187618913329169),(1185,1441220604597805104),(1186,1441220604597764125),(1187,9445818464106941358256),(1188,113260906135695),(1189,4169180355983011160084),(1190,10920940892388331929625),(1191,30225949706249592599789572),(1192,12101573076290661130248),(1193,72845455265533977341075592),(1194,120959433875589),(1195,196271215050812),(1196,100615448461432),(1197,62870636653085369849487496),(1198,106115557081245),(1199,139104060407996),(1200,12101960385859286278169),(1201,8892375604550803300525),(1202,1044962122512392367),(1203,16779034735),(1204,12138466566639385706544),(1205,139104060186812),(1206,111225344855152482161532945),(1207,1040432681274720431),(1208,139104396026044),(1209,131952670613609),(1210,8560320698771720708229),(1211,1153052361994322086),(1212,12101951378660031537177),(1213,131957369061568),(1214,140754267021487),(1215,1067447680156934276),(1216,1711436585125814331),(1217,67101729389236637372956817),(1218,1062977070912282788),(1219,9298023808193663434908),(1220,132506655170695),(1221,9445732866023918813356),(1222,1010196854899879905402200621122),(1223,1153052358840082598),(1224,1589839395522650204),(1225,16980123805),(1226,9445872482560505217197),(1227,106115154485383),(1228,139101174472878),(1229,14020966716625669070893),(1230,819735405523927161),(1231,140753663410348),(1232,1130533264211607716),(1233,3837359668177185939464),(1234,711634715513397271),(1235,262474118076966323544475885574),(1236,14765162565),(1237,137454457495730),(1238,12101573076292473487368),(1239,1080994217999442085),(1240,80273342496881),(1241,1261030437598470149),(1242,1585320401323122719),(1243,1072087508416986776079123554312),(1244,1441214007528095785),(1245,10920940892388331790341),(1246,9335137994716478873769),(1247,132506655170726),(1248,2271899778577775274351287710793772),(1249,101167352135839),(1250,1387177409069359124),(1251,402911604467305548626650698080924291088388),(1252,1261030437329993745),(1253,14764515349),(1254,544992731194359816),(1255,544992731194376212),(1256,122609372594296),(1257,1261037034668236822),(1258,1135044560554803392),(1259,999887088877969543),(1260,8117436688327502962822),(1261,36558191927280464109599749622318907532),(1262,1261038134314082312),(1263,3088713),(1264,140753663410351),(1265,99515802632259),(1266,66528037576771),(1267,15089945617330784911409),(1269,89464348029142593159110664),(1270,13135216812939207835715),(1271,122609238007928),(1272,14899396679),(1273,911158024905821670478988050469),(1275,16980361409),(1276,1585329197751697485),(1277,544992734885740552),(1278,1071984270166999175),(1279,139103389016245),(1280,132506655170758),(1281,7084396500551491420308),(1282,122603667595361),(1283,120959433875613),(1284,869283249304879120),(1285,15975303740284385574934),(1286,1139543212379906212),(1287,1153058959735447774),(1288,138550679928953),(1289,138553901154425),(1290,8412706192895818072221),(1291,1697914238821498888),(1292,87421308928120),(1293,16980517086),(1294,122059079737503),(1295,100617260679327),(1296,544992731194376200),(1297,1387144422915022868),(1298,15436030019),(1299,1139548160517439645),(1300,127008492478599),(1301,1080994217999245484),(1302,139104396099806),(1303,3088665),(1304,1441187618577842207),(1305,2398346975800010727444),(1306,1085489568940482741),(1307,14610298723676822274079),(1308,153933305790481),(1309,138553431392286),(1310,4219251282054889266484086431613062),(1311,8191246181519422800006),(1312,122059683446919),(1313,208915598762076),(1314,132506655113409),(1315,139104395698333),(1316,1711436584052072507),(1317,1139536064949289024),(1318,13577312605488242237457),(1319,1135039063399170237),(1320,61151627840759837453125275979012874288),(1322,111225344864159681416273961),(1323,62871706577752443885592712),(1324,72845344589573134576918664),(1325,16980517023),(1326,991299),(1327,1441220604597878837),(1328,16779165895),(1329,8892145892378008592529),(1330,1085494519158907076),(1331,9335137998564367016093),(1332,25233924209),(1333,544992736026787920),(1334,131956831363177),(1335,76473413523137769741950997),(1336,1711436584387518493),(1337,1878069770264682541),(1338,131957436235919),(1339,563003286044024861),(1340,999912927468445846),(1341,4169432588352093732872),(1342,1585335795895246877),(1343,61151627840759837748313717404443615249),(1345,6375923735),(1346,1035949973911552134),(1347,193520556802065),(1348,1052283189384355031163068555272),(1350,102816686727334),(1351,131957302001805),(1352,14905446628856175190060),(1353,8892330548760299356184),(1354,539804123523457941504101761078),(1355,1135026966690889852),(1356,8855162322339282550812),(1357,125355600846953),(1358,14905446628856040955950),(1359,6198808639032118452264),(1360,17181687919),(1361,53199193144132843315757192),(1362,68174016315416),(1363,139103053660188),(1364,428359293447726618612752400430),(1365,153933305774097),(1366,7121289990348714778769),(1367,37783101295547712021250116),(1368,1824032070549258244),(1369,122113314206249757130022941),(1370,137452846440607),(1371,1261021641035644935),(1372,75566719199019674828529814),(1373,3579082725450198777904),(1375,1585329197751697425),(1376,2150098845719631791801134055735300),(1377,4169256927621164466193),(1378,8080394567646874599564),(1380,12138466567739165966416),(1381,102266461036689),(1382,1441214007528095789),(1383,140754468790429),(1384,12101532540045724098568),(1385,75566055071188231870718099),(1386,139102986444957),(1387,15680241429891131383856),(1388,1076461478293659798),(1389,837764099362381959),(1390,131956697137257),(1391,1085497268072390820),(1392,2213847999418284015624),(1393,122113314206249757130080309),(1394,137454457438415),(1395,138000991568022),(1396,124809201172684),(1397,1139532215585407016),(1398,3579082725447514112020),(1399,66523205148692),(1400,8117414157133615865989),(1401,1126032413497737409),(1402,467994533489602041545992814728),(1403,3568500366793346693032449944603238202729447430),(1404,810734254589788212),(1405,125908712800453),(1406,1747451636101980164),(1407,66528037576796),(1408,17614238568165740544017971682778382365),(1409,126456723087424),(1410,131953610137712),(1411,79172890468361),(1412,130307430326419),(1413,292763114783580182),(1414,2213847999418552492040),(1415,30527775260712291088408584),(1416,59848285179029953738506375),(1417,8191250673024489406599),(1418,2150158270771006118245676664365097),(1419,1261037035473543173),(1420,193520556679197),(1421,544997681681367081),(1422,122113314206249757130063927),(1423,9445818459708223307910),(1424,53171412006152339592386521244270780445),(1425,99143871166988698312605766),(1426,4203859268754592015650423095596728113984716828),(1427,123615100264518088329838596),(1428,15089733919008555704326),(1429,1080963974248079414),(1430,8855482116403384426702),(1431,1035933475532513344),(1432,1387144422915022873),(1434,126451958226968),(1435,12101532525199028715525),(1436,1071952929722843185),(1437,1157564208629350464),(1438,277330607474187983474303238160),(1439,1080995317645107374),(1440,1153053460901847190),(1441,114856402490096809503858748),(1442,1035908187637710969),(1443,8191178622027521302673),(1444,137454121574581),(1445,70126220951324678992216199),(1446,131949449257001),(1447,193522435891277),(1448,62569032400989367489888392),(1449,563012082338594876),(1450,828762948428464278),(1451,16980517071),(1452,153934245339143),(1453,13909844887874251857945),(1454,170158797070203461017491916287379673071620),(1455,10921017453581997211673),(1456,17613609744133712665672854680073576454),(1457,1031446924040380575),(1458,122406174444903459155132420),(1459,138553297854620),(1460,1265555480454397960),(1461,34155991633139125805260808),(1462,132504104460445),(1463,14698070087),(1464,8892371100950639263949),(1465,126455917781044),(1466,100067638714420),(1467,101167352037523),(1468,17614238573113873849913672600012554271),(1469,125908846542981)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2730253,get4 s2730253 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2730253 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xffc09989a9072d 0x16b21eec0b1015a 0xa041ee441d90d6 0x110408e841d00f2) (w 0x10c02488b10af6 0x9f4217837f0716 0x1e6c09c88fd0de6 0x19d422484450202)) (q (w 0x1f8c3cc85730db2 0x1c3c3d281290186 0x110c0408a1b0f4e 0x3144b38b248203) (w 0x2be44d88b7b0f36 0x1b04094879f0f2a 0x119408d84310dae 0x29a43cc840d0c6a))) (q (q (w 0x1e943f181010f46 0x20402d88010e8e 0x4d405a41398886 0x9f421780490162) (w 0x1bcc3bb8acb0272 0x19ec029806300ce 0x2a408e8799081a 0x1c3c53487e30882)) (q (w 0x2043d281010f46 0x9f452040a98886 0xdc4324411d8102 0x2dec3cd80c5026b) (w 0x273c17d80b91362 0x4a43cf879501ce 0x1b6434f86d10d4a 0x10cc1ef86d70d82)))) (q (q (q (w 0x19ec02b805f0c6a 0x4043d18a69081a 0x47457c805b0fc6 0x30c05488b10f32) (w 0x1c3c22180810f4a 0x19242c085b6818b 0xdfc1f983c10b4a 0x18d421980c5085e)) (q (w 0x1f8c3cf87950f32 0x29a436c86750252 0x1e9402d81010f46 0x2a445883df0102) (w 0xa2c04140a98186 0x18d446586910d56 0x1e641ef8449088a 0x15ec2ba88b10f4e))) (q (q (w 0x1b4432f88350152 0x4043d18a690db6 0x1e943c9879f0f2a 0x273a054c0c300b6) (w 0x1a443b888e901d2 0x19ec02b805f0cfa 0x58405b40c58ae6 0x257c19882210162)) (q (w 0x91c22084fb0242 0x22c420c87470a8e 0xf7c23283eb126a 0x19ec3798053018a) (w 0x1e8c206863514fe 0x15d450d869f0d82 0x15cc3d386d90dae 0x1e6422684470896))))) (q (q (q (q (w 0x1e943f1879f0f2a 0x1cbc06184430102 0x16c3c9870f0152 0x2a6473867c8103) (w 0x133c2a386e10d79 0x3542de40c389fa 0x16b42b282c2818b 0x47626f85728203)) (q (w 0x12e4090c42d0595 0x4e627281cd107a 0x122c1e48667077d 0x2b0210ac021042a) (w 0x94c13ec0e901da 0x197c2fb8353020e 0x137c08e877f0db6 0x3a4076876a8517))) (q (q (w 0xcfc19c85c28663 0xa3446385688717 0xf260ff82030906 0x88c1eec0dd055d) (w 0x74c10381a7093a 0x10861e4828d0906 0x108414680c10595 0x127411182ae8183)) (q (w 0x25941034223834e 0x120c1e480c10446 0x18e41b440c1851a 0xdac0d58223893e) (w 0x120c25a84b303aa 0x26c435743c98182 0x88e11181ab0843 0x120c11181d51695)))) (q (q (q (w 0xf2429680c1051a 0xdac29684b28183 0x137c50b811c8447 0x246c4dc43c980ce) (w 0x147e16682c28967 0xed421d83d90011 0x3e4165443b96f6 0x21c42b4843b06d6)) (q (w 0x120c256838d0712 0x48a21dc0c1051a 0xddc212845908e6 0x11bc0074123887e) (w 0x24f4217843f0246 0x15a421d80f90b96 0x293a091c483051a 0xed4157858f07b2))) (q (q (w 0x12ea256cb7b0356 0x3fc0ea842f0b46 0x12b607184ac83ab 0x12b421080dd0245) (w 0xa34241856903aa 0x30621d80c109c2 0x126a091c1a70a35 0x2d343c641d595f6)) (q (w 0x13dc2f5443b92e6 0xb2414682da895b 0xf0c2f544f78596 0xd4c1a7858d045a) (w 0x26c21e1c99b1492 0xac40d582ab0522 0x11fc22287728a37 0x17aa2a6c76908fa)))))) (q (q (q (q (q (w 0x38457c458d969e 0x47e14b811e8b1f 0x260a14bc47514f1 0x16d429b45bd82e2) (w 0x51e0bb81468a6f 0x2daa2e5c4d9155d 0x135c544466780c6 0x1abe52188888d4f)) (q (w 0xa2a2a1c5430a89 0x290c1e1428b80ce 0x2bc11d80a48787 0x131c40940af816e) (w 0x1b2e26387b28a8b 0x962186c4ef0619 0x220c4624259860a 0x1b86263873a8da7))) (q (q (w 0x1082379c4d91045 0x7f44c3472f8012 0x1dce21985888e8f 0x80e101853f0b59) (w 0x1e7600580f91509 0x289a3e4c8e70c55 0x61c45f486b8636 0xe741df839a830f)) (q (w 0x220e26b89ea877f 0x157a0c4c1890b91 0xa34163455f8b66 0x222622d8a06858f) (w 0x2532192c3251329 0x298227ac76f09ea 0xbdc25648b18f2e 0x28b410a87a70b16)))) (q (q (q (w 0x1e8c0f082530492 0xf24033894d0f96 0x10bc1bf879711ca 0x29ac23e846107c6) (w 0x1e543cf81b50102 0x1b4441a86db0c4a 0x15cc36c869f0cea 0xb243d281d90fc6)) (q (w 0x39c1a481d905b6 0x3c42e284f4895b 0x7c05d84ad0f22 0x10bc1bf83c915de) (w 0x266c524847d08c2 0x197c31288350d3e 0x15cc36d86d10db2 0x1e543cf87a50fc6))) (q (q (w 0x20b2256c08101ce 0x23bc3d244f580ce 0x1e56230847c8f23 0x1e8c3d28a4516e5) (w 0x1e4402d8795117e 0x1e6402dc7a50fc6 0x1a9c033870e8f23 0x1e9426885730dae)) (q (w 0x13463c887930f32 0x1e62353c36f0791 0x1e463d2808115fe 0x2aea13ac28104e9) (w 0x16b23cbc307089a 0x20b629f879f918e 0x16b23c8c7910f45 0x223c29685630272))))) (q (q (q (q (w 0x138446041398f22 0x81c46388b88f23 0x1e4c256891e911f 0x16e387879900b6) (w 0x1e9402d8a2f0239 0x10bc25885ac80b7 0x28b402d87a6895b 0x15cc36c869f0f2a)) (q (w 0x1e8c29680810fc6 0x1e94470879b09a2 0x2dcc09c87990eee 0xf0c240405b8f4a) (w 0x4e622683070103 0x24604880bd02b1 0x170a258c5651161 0x256c10344d18676))) (q (q (w 0x896112897e8e1f 0x157e14284e50abd 0x2dd23bbc0f1156d 0x234202dc7a500b6) (w 0xc4402d43f587ea 0x1e4e1e388dc8623 0x258a325c0dd0c95 0x16a23cac48309c2)) (q (w 0x51c55147998af6 0xba4103414792ba 0x4ec0b3895c85d3 0x22ec45f413b82e2) (w 0x1e6e52e87e882cf 0x27423d1c0730161 0x2dc42e947a588de 0x18f631e805a8f4f)))) (q (q (q (w 0x1f8e06f80db0841 0xac2458c2f90541 0xc844b5884b135e 0x203e2b5880e8643) (w 0x16a417c82f00b5 0x3e421048b5859a 0xf6429248b981fe 0x149651a805a87b3)) (q (w 0x276a45dc10d00b5 0x10fc17684251612 0x25412241498292 0x118c1d341d183a2) (w 0xd6c17888c285db 0x11840b181790512 0x16cc3298a351242 0x152c1a94163859a))) (q (q (w 0x152e06a8858887f 0x46242cc3ef0831 0x133c53d411988da 0x2bc449389b088db) (w 0x9844528060899f 0x9861e9885880c3 0x1bfa42cc3050c61 0x6d425446ff84be)) (q (w 0x1be037805a914b 0x23160c589170209 0x23b40a548c980ce 0x14bc1c484b89197) (w 0x4e63b981388973 0x1d2a1eec29107b9 0x19740ae452f91f2 0xc142f785f5106a))))))) (q (q (q (q (q (q (w 0x1d941848b5c82bb 0x276c0a548d18566 0x23760c5885e91af 0x1e3a470c51703a9) (w 0x23be3bd88e9953e 0x1cbe007800d0e5d 0x19bc20183e1072d 0x11bc44f466f8d7a)) (q (w 0x103c38046bd8a72 0x23e6070805a913f 0x8de1158237106d 0x17c49188fb0321) (w 0x6ec254419181aa 0x115c39741bb81e2 0x210e421883788a2 0x17606a805d1189))) (q (q (w 0x6ec06787b70d11 0x135c36e818b11ba 0x644159876500ce 0x41c06788e68377) (w 0x12a406788d08d13 0x17bc37180ef1192 0x176077805d123e 0x186a254c8e7020d)) (q (w 0x18a457e46e396b2 0x134619b84d0918b 0x2b42464c2750045 0x1662468c6f1120e) (w 0x241c28148dd95d6 0xc7c02d45038de2 0x23f6234820e863f 0x1e2a29bc4150a6d)))) (q (q (q (w 0x295a48bc7830e56 0x16ea48dc1770512 0x5cc2ddc47301ee 0x258e1bc8424927b) (w 0x25fe221896b81be 0x2b2349c69300b5 0x15b43c649838486 0x1244bf868e930f)) (q (w 0x287414b816d041e 0x1cb407e85bb1002 0x1264fb878f089a 0x17242ddc3311255) (w 0x24ae23283a70cfa 0x113439681730091 0x1aa2024c9f70f1e 0x10ee25e843b1182))) (q (q (w 0x17c02b85f71255 0x1d142b9867b0db6 0x43402d870d0092 0x1e3c22684490e5a) (w 0x118423b843313ee 0x1de421d87870efa 0x22842ae40498f1a 0x21b4178895d0a6a)) (q (w 0xa242d9844d0e5a 0x22860f388dc821b 0x4343c7857507ee 0x11fc3c583ff0b66) (w 0x12448686f10c6a 0x1b6434f86d1106a 0x1e343bc843b0ae6 0x15d42d888a08093))))) (q (q (q (q (w 0x2286191886c821b 0x11842d9899f0de2 0x29ac23e878b081e 0x15cc36c869f117e) (w 0x1de421d80490f1a 0x18d43c5443b8f1a 0x27dc230810d1183 0x245a086c78d07ee)) (q (w 0xaa40fc82f102c6 0x265c14680f90d1e 0x221c02d82cd1242 0x1cb4086878f0e1a) (w 0x12602487790876 0x122086c2a900b5 0x3540824049930e 0x1243c0410580be))) (q (q (w 0x58e2b587848093 0xaa635483451535 0x8e05a802300d9 0x24a4056804307d9) (w 0x1a3a166c3f500f2 0x24221dcaf1124e 0x239c19881030fc2 0x1e3a048c05f00ae)) (q (w 0x10c4222820f0a22 0x281c495805a8fc3 0xe74079836f00ae 0x17dc23b8b23072e) (w 0x19d41e084430db6 0x7c19840f38db2 0x2441cd8109020e 0x20c2eb866301e6)))) (q (q (q (w 0x19241d386290cfa 0x1b6c30485f70cbe 0x4a436c86750782 0x10cc3f088c08123) (w 0x1e1c3be83b90122 0x19d446880a70d3e 0x1243bd85730db2 0x13e413340f386fe)) (q (w 0x16c22283a70c6e 0x25c18d88ed0f1e 0x11fc1ff84010046 0x29c3c3877d0c6a) (w 0x91c178874502e2 0x24bc1504023845a 0xe5c1b78a0700b6 0x21fc3bf802308ee))) (q (q (w 0x1d140b8843b05e2 0x1a7c36d85cf01e6 0xdfc1e0844311a2 0x1dec2b986d90cea) (w 0xe341c4878d0092 0x21c4511805a8047 0x286c47840f38196 0xdbc213839b072e)) (q (w 0x1b6c2e780f3084a 0x1b6433a837f0886 0x1e34024877b0ae6 0x1cb4226878f071a) (w 0x2b141a040238046 0x1cc2128b7b06f2 0x1c3a079c171124a 0x1b408f895304ea)))))) (q (q (q (q (q (w 0xf0a1a0c1710d1e 0x3cc1a0443b8ee6 0xd061ff8389071a 0xd0427cc0df0ee9) (w 0xdfc33a88d1071a 0x8c2408aff0f16 0x1e342b986d90d3e 0x4e452d878e8683)) (q (w 0x20d436d865f0efa 0x15cc36c869f0da2 0x296c47441398f1a 0x8c1a08aff0f16) (w 0x4e4024877b0f1a 0x1cb457f878b08fa 0x120420087450682 0x15cc36c869f0046))) (q (q (w 0x4e6024877b0f1a 0x304013821d0161 0x163c05287791406 0xc04114856d00b6) (w 0x17ac12382f111d2 0x29244cd80830786 0xe342968a2d0f1e 0x4e40a684630712)) (q (w 0xffc200840708c2 0x2bfc240847d0f16 0x19d434f88d10046 0x1b4436c865f106a) (w 0x1df43c685730db6 0x1243bd837f0f0e 0x286c28888fc8047 0x8c0b1402796ae)))) (q (q (q (w 0x4e6239899e8047 0x5b20b1c8e71245 0x83a099c16f0266 0xa4402d421d88e2) (w 0xa4622288c28453 0x82a070c0e11195 0x10241cf434181a6 0x542e2439f8f26)) (q (w 0x42409880f101d6 0x17dc3018b1d0206 0x53c0fd40158cbe 0xd3c081825105c6) (w 0x197c3288015128a 0xc1c301812d0bee 0x4c6194805a802b 0x16a0a7c1a500b5))) (q (q (w 0xab402d41998332 0xaae155805a834b 0x16a156c31d00b5 0xac402d42af855e) (w 0x37606e805a8563 0x16a071c0e300b5 0x67c02d42d385a6 0xb3e167805a833f)) (q (w 0x16a146c28d00b5 0xc5c02d428f851e 0x6860d0805a862f 0x16a0d3c1a700b5) (w 0xa6c16d41ab8356 0xb5e14d82d685b7 0x6b216ac29b05a9 0xa6c0d841ad8536))))) (q (q (q (q (w 0x6ce14d81b28363 0x16a18ec32d00b5 0xa6c063432991da 0xcb6490805a818f) (w 0x16a1e1c8ff00b5 0xa6c19a43198632 0x36606c805a866b 0x16a2c7ca0700b5)) (q (w 0x285402d45d79406 0x1946425805a8c6f 0x16a342c68500b5 0x194c02d46058c0a) (w 0x1c3e4f1805a8ca7 0x16a3bac9d900b5 0x298c02d47939166 0x212e438805a8fc3))) (q (q (w 0x2352438c95500b5 0x2a4c02d48b38536 0xbbe177805a9183 0x16a24cc49900b5) (w 0xa6c14c48c3937a 0xed61da805a8533 0x86a465cb4900b5 0x21bc02d421b8536)) (q (w 0x23464ff805a90df 0xc32060c0c100b5 0x48c02d430d8536 0x39614d80e48247) (w 0x16a14dc51b00b5 0x147c02d41f983f2 0xb1e163805a8a37 0x16a28fc88900b5)))) (q (q (q (w 0x192c02d43dd87ba 0x1e563ca805a8c97 0x16a190c32100b5 0x1164397405b81c2) (w 0x19c44840e188a6 0x15f414785689113 0xa3c18b82ae9123 0x216617b8858862f)) (q (w 0x23560fe82191479 0x169246ec56d0f65 0x19f22d2c57b08d2 0x23a606a876b0ed2) (w 0x1f32476c0c100dd 0x134c26c87c50f4e 0x18944e347a78f9e 0xc962d883248f8b))) (q (q (w 0x226c283c3cb0a0d 0xd6a478c3010b12 0x1d8a139c5b304e6 0x62c28348fd851e) (w 0x173c0fa82551006 0x7d636888350db6 0x2c02283c30b0b99 0x15bc3dd48ff888e)) (q (w 0x2ba428581d4922f 0x15ac39d445f88be 0x24a62b5871c9243 0x1eca495c56b0fe5) (w 0x14bc39947b38ad6 0x114422f452f8ba6 0x284103445188b6 0x14cc23a83fd108e)))))))) (q (q (q (q (q (q (q (w 0x13602687b488bf 0x54223ac533021d 0xd1c1a945d38b66 0xcb21a3c30114be) (w 0x2dc410747b59172 0xaa63548a9b0552 0x5a20d3c1a7055d 0x1e024a2c7e100e6)) (q (w 0x1243bd83011116 0x11141dc85ea92ab 0x226c2c482110892 0x1aac1a9834f045a) (w 0xc043c0877d0f0e 0x1a6432b80490ef6 0x261e154897292ff 0x25fc3a288010ae6))) (q (q (w 0x25564aa872d0da2 0x122427d89850f05 0xa7c44d87850306 0xc042b9856b097a) (w 0x255443a80490ef6 0xd4c108889a92ab 0xee426642118602 0x15b444d8589068e)) (q (w 0x18c4313864f0602 0x8b43be87870a9a 0x84452f830106a6 0xd1e024877b0f02) (w 0x270c50e84b109ed 0x1d143bc847301fa 0xd1c3bd86ab066e 0x197c34f82db14be)))) (q (q (q (w 0x1dec4aa86db0db2 0x11ac10e43478092 0x12c622c8660843b 0x1bc2266c0fb1481) (w 0xffc20783fd0132 0xaa4299802314d6 0x8743c08aff0f16 0x3ec04f44f7841e)) (q (w 0x13dc221858f07ca 0x23e4024870d0bae 0x83c10e834701b2 0xaa420a8502813f) (w 0x10ac2db836f08be 0x5b42d5858f01ce 0x1e0427b853d0886 0xca410780a1043a))) (q (q (w 0xd1c2c0809f0262 0x1bc204fc70d0092 0x91c33a80b3045e 0x15cc43f809d0db2) (w 0x2a6c347805b05e2 0xde41eb83cd0c6e 0x11642c7836f06ee 0x1c34024877b013e)) (q (w 0x16e1a380d90f02 0x241c2078a9b13f5 0x11642c7836f06ee 0x8ba04ec6f10f02) (w 0x261c04fc57313be 0x2863c0858f06de 0x274050844309ed 0xd1c02d81710de2))))) (q (q (q (q (w 0x8a02dc8010e1a 0xdf421780c10d52 0x121204ec00501fe 0x2741db8b7b13aa) (w 0x15ec2348ad31196 0x1c343c083b3075a 0x2ce204ec58f11f2 0x21fc04d853d057e)) (q (w 0x8c1788329085e 0x2a6c10785d7034a 0x1dec5bd83790062 0xa3447c87810e1a) (w 0x2054217421d8b1e 0x8c2c7821d0553 0x8763868781130e 0x41c076856b070d))) (q (q (w 0x24433e83910cda 0x11f43b4847f088a 0x1a7c1dc821d08c2 0x15cc36d86d90bee) (w 0xd1c2c0809d130e 0x16c3a2856d0ef2 0x1e0438680490ef6 0x16e05387870efa)) (q (w 0xca42eb814f0f3d 0x3e407f809b0d1e 0x14cc011842f07fa 0x261c3c5846f082a) (w 0x11642298aff041e 0x1de447c805b0886 0x1c3402483470ada 0x261c535405b8f02)))) (q (q (q (w 0x2463c0844308a6 0x103c048809d0141 0xd1c2c0805b0de2 0x1c34024856d0ef2) (w 0x23bc445405b8f02 0x1e04024805b0e5a 0x15ec4c3405b8b02 0x29dc3c2846113aa)) (q (w 0x15cc024856b0ef6 0x1b9443e85810f02 0x2dec347404980b6 0x15ec234811b09f2) (w 0x25cc4c3898908a6 0x15ac3c285731536 0x1b9443e80490e5a 0xdc43c1404980b6))) (q (q (w 0x15b43bc88b916f6 0x10941b787a10c92 0x1a7c07389cf0196 0x10cc21786a50cea) (w 0x8c23086d10db2 0x25cc31a8a6915fe 0x1df43c380270f16 0x1c3422d81290f02)) (q (w 0x10ba02dc0490f1e 0x1fdc212409181ce 0x15c08180cb0ee2 0x10bc33d80e700be) (w 0x111c23085f70cea 0x1b6c36c84430896 0x29a457f86350046 0x9c3c58973081a)))))) (q (q (q (q (q (w 0x1243c7877d0f0e 0x1c343c0805b0e5a 0x100c2a340238f1a 0x12607c842e804f) (w 0x16e1f183010875 0x1fba02cc4df00b1 0xbc443c409d800e 0x40c32085ee8143)) (q (w 0x53e28b872e8237 0x8a107c0eb1231 0x37c079421d9222 0x1f344a1882281e7) (w 0xd1e269871a857f 0xede2a683b916f1 0x17ca1fec4d10c15 0x252c08484a715ae))) (q (q (w 0x97c2628067120a 0x117e27d88f28877 0x25b2253c48b0a8d 0x197c04044118822) (w 0x1a7c36888350db6 0x15b43fd40818db2 0x7cc01144c58f5e 0x134618f82b083e7)) (q (w 0x8a27bc5670555 0x103444f41a18342 0x1f844ad82ee89f3 0x1594155450392a6) (w 0x81c4be835a8a9b 0x182e2b687ae8baf 0x8a313c56d061d 0x251c42841f183e2)))) (q (q (q (w 0x2bca318c34509c2 0x18de237880b0ac6 0x157c27283d110a2 0x16cc2d2815b0f5a) (w 0x11bc52243d18a5a 0xd6c4b783108abf 0x2c3438c4641916a 0x193e17883230e6e)) (q (w 0x89c0d8802b02f1 0x1bec032864f06be 0x15741e783d3082e 0x1fc4011818b0a2a) (w 0x74c40682ca8057 0x15f4320802b111e 0x169c26285630aca 0x157c428815b0c62))) (q (q (w 0x14b42d985a507a2 0x2142015ca4508e6 0x9fc11340658a22 0xf46289859686bf) (w 0x14d424288f7040d 0x136440841818302 0x15ac3a943d38986 0x2bbc068828a898b)) (q (w 0x157e2ba88628a27 0x15f6234846f0e5d 0xa422cbc4e710a9 0x6044ce46318ee6) (w 0x1fac0f3891512e2 0x10842da857507a2 0xdac21741818d42 0xe9c308885283cf))))) (q (q (q (q (w 0x11fc22384010726 0x2c640f3846108fa 0x39c02f86a50d3e 0x273c4e686d10db2) (w 0x230c34a84d30ae6 0xdb43458aef0046 0x108436187eb06c6 0xda428f80110d92)) (q (w 0x118450d40118d42 0x1b6434f81e788fa 0x1b2421087eb0ae6 0x4406584250886) (w 0x1a521c9c3690d42 0xe4c25e84d308a2 0xec400880cb084a 0xda435087eb0756))) (q (q (w 0x86c4b840118842 0x10842cb850b0942 0x109210dc36906da 0xe4e06580d3154e) (w 0xbc417f8aa71091 0x15cc36d85cf0542 0x1fac10d869509a6 0xe4c0c086970842)) (q (w 0x1a841d886c30022 0xea45b8401186d2 0x86e20b891a8303 0x146a1d5c4d70fbd) (w 0x13c42aa43b1851a 0x114627786de87a3 0x133a250c4ef1381 0x5d40a344cf82e2)))) (q (q (q (w 0x5d61198236828f 0x52a11bc4ff0a85 0xba42a641498292 0x8a0a5c5650786) (w 0x9e4011427784ee 0x9ee13d802284f3 0x8a0cdc19b0045 0x9ac01141998332)) (q (w 0xa0e141802284d7 0x8a142c2850045 0x138c01142e989ce 0x138e272802289af) (w 0x8a168c2d10045 0xa1c01142d385a6 0x9be1378022850f 0x8a136c26d0045))) (q (q (w 0x1a4011406b80d6 0x67e0cf802280d3 0x8a167c2cf0045 0x71401141e983d2) (w 0x71e0e38022838b 0x8a0e4c1c90045 0x73401141cf839e 0x6760ce8022839b)) (q (w 0x8a0d1c1a30045 0x7b401141cb8396 0x7ae0f5802283db 0x75a011c1ef0045) (w 0x7640d641d783b2 0x6c60ec81b0835b 0x1b20f7c1d905b1 0x76416d406d83b2))))))) (q (q (q (q (q (q (w 0x7660ec82d685b3 0x10ba16bc4451369 0x68424f42db88e6 0x127c10f81ac89cb) (w 0x73425b41ad8936 0x22ac45382a4843f 0xa940c18b42854b 0xba427242a5906a)) (q (w 0xdb411184208937 0x95401d855a8447 0x62c49883ab1106 0x6e435c43ab80ce) (w 0xbe414e84e103c2 0x1a5415281ad0612 0x2bbc48f80cf0756 0x1084345836300ce))) (q (q (w 0x173c312836d06d2 0x17dc58b86d1106a 0x4426f85730db6 0x88a008c6c30fd6) (w 0x2d140d6c42109c6 0xd82008c7eb0022 0x1dcc040422385a2 0x12041f186d1106a)) (q (w 0x6b2040c6d90d3e 0x1adc2b586b911da 0x1b0c00887eb0ada 0xdac10f43618d92) (w 0x87e21084e306da 0xd8e3f389bf0a89 0x1bca1b4c50f15bd 0x1ac05b436386c6)))) (q (q (q (w 0xd8a1b5c07504f2 0xd4c2b981dd039a 0x17d432b86d10212 0x288c409863f10ea) (w 0x77606982ff0ad6 0x1ff21b1cae713a9 0x159416282d911da 0x1c9c1b181cd095a)) (q (w 0xdb629d897a86c7 0x81a1f1c2d306b5 0x21a2137c27b04de 0x223458e44e79676) (w 0x13c62d7887689df 0xad61d482b512d5 0x142e0e682d10585 0x146e28683770945))) (q (q (w 0x150e3818b0712a1 0x9a049c09303ad 0x72c16140278a52 0x2dc01f80b28a53) (w 0x134647c84d08aab 0x6522adc02500d9 0x3fc1644597803a 0xbf41a645b58396)) (q (w 0x22dc0ce82e085fb 0x33c15142e18a2e 0x190620b80b0869b 0x135c24181a30c71) (w 0xae015892a8c9f 0xa4c16481c5040d 0x2b6c3f54661858a 0x5ac0b68115022e))))) (q (q (q (q (w 0x5ae0d08792822f 0x13fc12a8189074d 0x19941ba41898a02 0x1a2e06e836089ff) (w 0x9e403c80690dcd 0x5c407a85bd0fd6 0x1a5606782a08d1f 0x255c282818f091d)) (q (w 0x1fca0c7c3090a0a 0x12c0eb448f898e 0x177c13f8a8d16aa 0x14161ad8273050a) (w 0xec618881c50761 0x15d42af81510631 0x11a4507892a82a3 0x1ff45ab80650aea))) (q (q (w 0x157e168850480cb 0x16d22efc19b0045 0x116421245b585a2 0xf34497469795f6) (w 0x17d42ae8109079e 0x78446386230a2a 0x1c9c0da81d300ce 0x137c1968ae70316)) (q (w 0x169c3c8880902b6 0x229447641d38a5a 0x39c216872712ee 0x20242378a9703a6) (w 0x14b42d28791148a 0x263a0e9ca131422 0x9ca1e7c535038a 0xb40a44335866a)))) (q (q (q (w 0x138c0e485308293 0x11a40a7883e885b 0x53e1fb89f7106e 0x27dc19284290cc1) (w 0xc5414c432585a2 0x1cd441f859907aa 0x210a14cc5750ca2 0x1ac4c143158d7a)) (q (w 0x16744cf4531800a 0x1574275826e8b33 0x9ec2b044eb8aae 0x128a2abc2e90a1e) (w 0x2bec28682e90342 0x34004836085d3 0x25c0494009801e 0x3e0ce8368801b))) (q (q (w 0x91c05a82610159 0x24e2938a75109a 0x2b628c819d0939 0x2ae2130c19f0349) (w 0x1714571436988e6 0xdfc1e044a384fa 0x72c07f82c68a1b 0x3f45a04519859e)) (q (w 0x279c1d3455d88e6 0x1ac22cec0830ac3 0x222d3c1950c1a 0x207208cc2970232) (w 0x100423c46a1861a 0x1ff42d7806488f3 0x1c9c0ee874280cb 0xe3c5698a3e8d53)))))) (q (q (q (q (q (w 0xece1d983ad0af6 0x222d3c5a711e1 0xf3c4ae46b18132 0x1c4438386b78abe) (w 0x1ae62d9834910ae 0x1af62d983b10abd 0x2112361c5270f11 0x5c437e4405880a)) (q (w 0x11a422a85988d93 0x2d5c2788a470012 0x118c08944558b5e 0x7ea0abc15f02ae) (w 0x18cc133415f845a 0x4340e2831889e3 0xb3c16288b90586 0xa0c5564599851a))) (q (q (w 0x1b962b588dc8dbf 0x12d425b838d0485 0x2b444744b79292 0x1b9e26b89650906) (w 0x22378c9670a8d 0x14b42d985a50c6e 0x1bce29d89fc8c6f 0x16bc0a885a50011)) (q (w 0x9e405b415196ae 0x1d8205bc17100f2 0x18da2b1c42d0ac6 0x14b427185a5928e) (w 0xfa22d7c2850b66 0xe340e7806901f6 0x1bf6245834c87d3 0x10cc23284490ac1)))) (q (q (q (w 0x18d4535887f0672 0x1c3620684d90efe 0xa7c15086d50b2d 0x8443bf8a370c1a) (w 0x173c32f84d90602 0x29a436888350db6 0x14ac340843489b3 0x9b4122443587d6)) (q (w 0x72629d81c9012e 0xb3c122c1cd0585 0x2b642d6452b851a 0x16b459f82c08b2f) (w 0x162306c2c9058a 0x165c3064059837e 0x183627d86f0837f 0x28a340c565037d))) (q (q (w 0xa5c0b68ae7001a 0x75a006c0fd06d2 0x1342d682cb0482 0x90611f81d68147) (w 0x3f42b284ad0591 0x224410343699386 0x69e09881a6895b 0xeda396c28f1125)) (q (w 0x149c52a4745969e 0x1dce22489f88ed3 0x13543f980c10fe1 0x171c39844c98992) (w 0x13563d487490cfe 0xc622c4c2f90b11 0x171e4b881510a6a 0x19fe2bd8a650011))))) (q (q (q (q (w 0x1b1a3bcc339076d 0x17dc48f83b9169e 0x1b6434f82d70db6 0x1b6c03383c50d8f) (w 0x1dee1ef85ea878b 0x2ad418d84cd099d 0x16b23bec45b0aea 0x149c10046c38d86)) (q (w 0x160421e85ad0ee2 0x80623084330aea 0xcc4217850d0cf9 0x18344af443d81ce) (w 0xee4100877f05e2 0x7dc2ba87650e92 0x1a7c36d85f70886 0x15c36b86c10db2))) (q (q (w 0x18d4230867b00be 0x1ee420687a914d2 0x234c217450d8f5e 0xeba1c8c37f0722) (w 0xdbc2c743af80c6 0x1ac210460d8dee 0x1834394477180d2 0x1d6c5a7844d0d22)) (q (w 0x10cc221869f0cea 0x22e44f883c08c1b 0x7dc09480df0c92 0x2d9408147818566) (w 0x17c100843d15c6 0x1034219867b00ae 0x197c4f28635117e 0x1b0433a86db0bee)))) (q (q (q (w 0x1b6434f84050dae 0x15243d142018ae6 0x21ac3b888b909f6 0xfcc29e8049085e) (w 0x2c22a4c5270aea 0x14fc3b8807b047a 0x29d42a4879d0e5e 0xacc0fb8200847b)) (q (w 0x3922a4ca6d0b32 0xdbc47540e58266 0x2a140728783884a 0xdfc1fa83f3106e) (w 0x131407e8a1d0b5a 0x15cc36c86750a92 0x203c2cc857514da 0x2b8a072c9290dca))) (q (q (w 0x239c2e2825b146e 0x40c1e580cf0a9e 0x136421e81dd0c92 0x197c15981f7080a) (w 0x1b0433a86db0bee 0x18d421989e50dae 0x15c36c869f117e 0x15cc206867b00be)) (q (w 0x522a4c4c503bb 0x1c3c302864b089a 0x14644c583c30196 0x7dc2a4828d059e) (w 0x203c2b986db0566 0x1b9407285b70aba 0x203a00ac92914da 0x1aac2ce40e5940a))))))))) (q (q (q (q (q (q (q (q (w 0x5607280148787 0x273c072c0e90945 0x1b6c2e7865f0416 0x1b0c51b44a38ae6) (w 0x33c47385c515c6 0x19ec02b805f0946 0x1b5c36086db0cbe 0x17c25145498ae6)) (q (w 0x17dc4e7810901da 0x24aa251c5730db6 0x4200acb03002a 0x1a40358143022a) (w 0xa1c52c845900f6 0x177422680808b33 0x20636c869f060e 0x173c33d8695075d))) (q (q (w 0x2cda2cec4010db6 0x273433d86130722 0x19d436d85f7020e 0xb3c13046058db2) (w 0x402361c8b9051a 0x24c4ae870f838a 0x159421582c48f0b 0xfc23c3c3f30b5a)) (q (w 0x9ac416478980e6 0x4343da426b84ee 0x273a086c28d0762 0xb5c21e83a7164e) (w 0xe7400c88bf0ee6 0x1d2420688eb080a 0x1a7c33a81f70f5e 0x663b285730db2)))) (q (q (q (w 0x1cc21d8c1771271 0xfea3c5c7af110e 0x10140838773019e 0x1b6434f89cf05ae) (w 0x15cc36d85f7020a 0x1dc454a814687f7 0x3dc07d8801099e 0x28e437a83fb0e92)) (q (w 0x1b6c2fb81f70f5e 0x38407387650ae6 0xa0c3b887888f1b 0x19ec02f843c8f13) (w 0x19d41fd82d7117e 0x10342b986d90d3e 0x28e43c486f48f1f 0x24f414b842101ce))) (q (q (w 0x1e3c3a484cd02e6 0x17dc0fb87af0f16 0xf7c3b285730db6 0x24c4a48100899b) (w 0x1d0c02981770762 0x28e44e981070e0a 0x17dc3fe8813081a 0x15cc36b86c10db6)) (q (w 0x24aa049c9f714da 0xacc0fb8a6d07f6 0xd643b8878487f7 0x28e43948a090dde) (w 0x1d3c3a9840d110e 0x39c3cd809307f6 0x9ac1c78a85143a 0x1b0436d85f70f3a))))) (q (q (q (q (w 0x29b449485730dae 0x5437285b505a2 0x9ae0398b508127 0xfee00a89f71425) (w 0x1bbc141877104d5 0x10bc21080e71472 0x27943c787290092 0x1b6c2fb88870f0e)) (q (w 0xb4453689290ae6 0xacc0fb80150b6a 0xfec04983df0dca 0x9ae34082c48127) (w 0x9ac07e80931255 0x24e372801505a2 0xee40838b4f0151 0x1d5c4e780cf05ae))) (q (q (w 0x24c3f287f91046 0x1b6434f86db0bee 0x27dc53689290ae6 0x3f407382b303ee) (w 0x1b9400a82d104d6 0xdfc42587828127 0x436169810c84d7 0x24e00a80930dca)) (q (w 0xfee3a482010f51 0xe3421780fb0ada 0x1bd418d84ce8843 0x1ea41fd8a7f0ec2) (w 0x1b0436c869f0aea 0x1ea218dc5730dae 0x173c2b687311662 0xc6a1fdc5730db6)))) (q (q (q (w 0x116c2b687b90842 0x1b5c360873d07f6 0x182c04988950ae6 0x1a5436a88048637) (w 0x19ec128805703f6 0x297c180887f0422 0x1ef43d4840d09b2 0x173c32f87650f72)) (q (w 0x20d435088950db6 0x15b418d85730da2 0x2384397431b8c16 0x26ac063888107f7) (w 0x31e2418575106e 0xc6c210c56d1655 0xc562d883148637 0x640e4895d099d))) (q (q (w 0xe7403180570dea 0x384217837f071a 0x1034266878b0f1a 0xc543dc87110f7a) (w 0x1b6433a80930636 0x1084305856d0ae6 0xdbc06d84248033 0xdfc1c688eb043e)) (q (w 0x4d218dc8b9085e 0x101431a8a6b0866 0x4a418d80f30e12 0x103438a82b303ee) (w 0x20dc33a86d10d4a 0x29fc37686e70e36 0x1c9c36c869f0aea 0x1c8c2b986d70d82)))))) (q (q (q (q (q (w 0x87a18dc0190126 0x10bc165838d052a 0x24e21cec1cd1172 0x1e82210c17b0486) (w 0x10840a68691102e 0x151c1ce800500d6 0x21fc123897b0a4e 0x18d453582ff0866)) (q (w 0x1bb418d87070816 0x15d43738a7f0e36 0x1c5415981f70e4e 0x1b6c2e78723081a) (w 0x1b0436c869f0cea 0x1c6404985730dae 0x1c2218dc0190e26 0xc042db870d0aba))) (q (q (w 0x1c5415981f70b02 0x108638c87130e46 0xc6c266c53912f5 0xc6e00c80930842) (w 0x1d42210c39d0125 0x80445f86f7026a 0x1a7c33a86d10d4a 0x10c440085730db2)) (q (w 0x10941b783790e5e 0x1b9c15981f701be 0x1b6c2e780931662 0xc6c210879b0ae6) (w 0x16e2340c8370032 0x1a1c3d085470dfa 0x16b422786910a4e 0x19ec1b8843300ae)))) (q (q (q (w 0x103410088bf0c6a 0x4c3cd86810e72 0xacc0fb8b310842 0x1a9436d85cf0636) (w 0x1b6434f86750da2 0x15d42b986d70d82 0x80604980190dce 0x10c42028135117d)) (q (w 0x10941bc872f0a5e 0x1efc41b812901be 0x22fc202843c826b 0xfac253834c86e3) (w 0xe5c1b886910eda 0x15c073842f06fe 0x18d433d8103088e 0x1ccc069840b117e))) (q (q (w 0x10341ce8013026a 0x7dc10087bf1496 0x173c2fb831b0566 0x19d436886a50db6) (w 0x1b5c36086d90d3e 0x24c00c86e70ae6 0x19f4473839a826b 0x33c20184090722)) (q (w 0x20043a784a30a92 0xdbc1bc872f0862 0x1cdc1ce80df084a 0x4d43e987c31662) (w 0x7dc0498575106e 0x173c2fb831b0566 0x15cc36c86750db6 0x7743ad41358032))))) (q (q (q (q (w 0x16dc3fe87d10aba 0x4d618d8019026a 0x4dc4af88d51455 0x1c044008441015e) (w 0xa4117872f0832 0x10941b78379005a 0x20dc39f800501be 0x2cc421085750dce)) (q (w 0x4d43fc87cd1046 0x19d436d85cf0126 0x6418d85730db2 0x27b43868750815f) (w 0xc041ce864f0daa 0x1a9415981f70126 0x15742b986d1106a 0x4d600c85810b6e))) (q (q (w 0x1efc3a584050f1d 0x1a7c15981f7026a 0x157418d85730db2 0x4d600c85810b6e) (w 0x1aac0eec2110e89 0xafc3ab8a5f045a 0x7dc09a87e50f9a 0x20d436d865f0566)) (q (w 0x15cc36c869f0da2 0x642c085b70aba 0x1f0c26c874e826b 0x16dc2ae81350ff2) (w 0x6415981f70b02 0x4d426680ae826b 0x1cac38d40af8126 0x288438c87230e4e)))) (q (q (q (w 0x3840bc835905e2 0x9401484250886 0x66c0f580530ee2 0x14ec073888f04ee) (w 0xda42b3864f0a72 0xe745bb81010592 0x2bc16883150a16 0x9600c8093039a)) (q (w 0x943af864f0739 0x143200cc0930032 0x1b6434f88bf0ada 0x2c1430588950ae6) (w 0x151c1288434804b 0x22fc31a840d0a9e 0xf740cc8206815f 0x2c2080c0dd023e))) (q (q (w 0x2ba08fc36b02c2 0x1b5c36086d90d3e 0x104437d41358ae6 0x15cc36b86c1026a) (w 0x1c0411787f8826b 0x864220811f026a 0xdbc515872f0832 0x21c41bc802d0052)) (q (w 0x13ec08081ad0c9e 0xdb4514831912be 0x24c2528025029a 0x15cc36c86750032) (w 0x77c41b8575112a 0x1ef43b983c2804b 0x10cc306856d080a 0x197c3b288bf0c6a))))))) (q (q (q (q (q (q (w 0x15cc36c869f0db6 0x1b04305873d160a 0x6b2016c5730dae 0x1e8407b836f10e2) (w 0xf2c1358691085e 0x18d405784430866 0x19d400c84a5117e 0x28a40a686d90d3e)) (q (w 0x15cc36b86c10e7a 0xde439740af8126 0x2004070858f035a 0x2bc30540f781b2) (w 0x2be00c802d0eca 0x1cfc3fc80811045 0xb451480f7015e 0x15cc3b280190126))) (q (q (w 0x24c266802503be 0xdbc2e587b0804b 0x13442c783870342 0x113433e87310cda) (w 0x101445f87730886 0x7dc169876505ae 0x13dc47e402d881a 0xc7c47c81990556)) (q (w 0x2612057c2d309a2 0x1ec427d84d70342 0x113407bc9911072 0xe3401680af0e62) (w 0xb62528035039e 0x1cc2057c0f70901 0x2bc221844d0eea 0x1ef43a4840d005a)))) (q (q (q (w 0x23f2016c2d30f5e 0xaac27b81cf071a 0x23e407087750332 0x3de16984d1063e) (w 0x23e407b854d15c9 0x641698093063e 0x642b6802c81ef 0x2c140128093062a)) (q (w 0x10943fb86908203 0x110c2258675026b 0x18d453586d90866 0x20743a1864b0ae6) (w 0x2ba0b0c40d0eca 0x5842b68731089a 0x3dc18a8019081a 0x182c0498a29029a))) (q (q (w 0x9658280250202 0xb1c10f80e30d85 0x734167851916ee 0x8a410e81ac815f) (w 0x127c57d857b1356 0x193c0d084831016 0x2bc01284bd0ebe 0x49200cc0930032)) (q (w 0x10ac1c7816f0016 0x1a7c0ee400b87ea 0xce419f865f106a 0x1dfc36d86d10db2) (w 0x1ea43a483010ae6 0x15b4012c76503ee 0x642d78a1b1422 0x2842049c6e50c16))))) (q (q (q (q (w 0x243427840f79436 0x8b42ce86910c52 0x297c43f8631169e 0x15043d487110602) (w 0x1a7c36d865f0eca 0x1b4441a86a10db2 0x15b400c8a1b0ae6 0x8240a685af01ee)) (q (w 0x158c2968847040e 0x182c37280190126 0x43c21688c68127 0x16bc50d852d13aa) (w 0xabc2b289d48203 0x23e408081990262 0x1ea42b980810e62 0x286c2d78a110eca))) (q (q (w 0x15b437280190126 0x257448140938c16 0x106c59a88870dc2 0x155c2ac851b0a66) (w 0x12f43ff850f033a 0xa142478a1b0a8a 0x6421b81fd0b66 0x4962b687dc8203)) (q (w 0x27542bd8afb0cfd 0x24c50d87dd068a 0x15b437280190b5e 0x4c606f8b7a8127) (w 0x58600c8a1b1425 0x1dfc11687790989 0x1b6c32f821110fe 0x2d3c18086d1106a)))) (q (q (q (w 0x7dc2b986d90d3e 0x24c0b08a250566 0xb44191835a82df 0x1cec14285b3086e) (w 0x24a4443856b0f8e 0x640b0816f035b 0x1b220b7c92b0126 0x15ac38e873b013e)) (q (w 0x200c00e85a70916 0x8440fd82551162 0x8b432f85cf106a 0x21fc3bf86db0da2) (w 0xacc18085730102 0x642a081ad029a 0x5b43cd82b303ee 0x58407e8a1d07ea))) (q (q (w 0x27e049816f1256 0x4220b0c5b30445 0x43c25a416f853a 0x14b427181ad839a) (w 0x27e0498019013e 0x14cc14985950595 0x231a0e7c5ad083a 0x73e0e78ae7038a)) (q (w 0x43c16585330b29 0x143c0ce849d0ace 0x24920eec42f039e 0x68c5bd863908ea) (w 0x3e443c80cb0022 0x1b840ee80e701fe 0x2cd459788870602 0x151424787ff0202)))))) (q (q (q (q (q (w 0x12f404980191436 0x14b40d64101813e 0x6404f84bd0202 0x32c13040198126) (w 0x39c07c89cf06c2 0x27e28c82cf051a 0x3e41b080e304c1 0xa341678519105e)) (q (w 0x2c200cc0930032 0x10345ad409380d6 0x6b63dc87110203 0x6426f85730ada) (w 0x29520fdc60b03bb 0x1c4c2ba840d12ce 0x15cc36b86c10e4e 0x137c2b981010032))) (q (q (w 0x40439342018032 0x137c2b9820113ee 0x1a9c21242018032 0x2d6c0658a6f0722) (w 0x17dc411872315de 0x6426f85730db6 0x1aec57742018402 0x1f0c12f821d80ce)) (q (w 0x1c642b989f70db6 0x137c10087f90ffa 0x120c15242018032 0x13f42c1871b043f) (w 0x1ad401c824d06de 0x101433e862d0cda 0x1b443b98a6b05ae 0x1a7c33a86db0b9e)))) (q (q (q (w 0x15cc36b86c10db2 0x109201cc4a5081a 0x23ac070836f0fc6 0x10bc1bf838d0712) (w 0x7dc01c87088447 0x6426f83650566 0x29c438340399252 0x24a401c80fd0446)) (q (w 0x1b6433a86d1106a 0x40400c84df0ae6 0x137c0fd85730402 0x1de43ab40398032) (w 0x297c2ae8249169e 0x1f342db82bf0422 0x88e2c082b303ee 0x13e43f183550961))) (q (q (w 0x341958a2906d2 0x287454c811906fe 0xf143ab855d01fa 0x221c39f82230692) (w 0x19d434f80390e46 0x1b4436c865f106a 0x137c2b983650db6 0x7ec15981f70032)) (q (w 0xe6495800d8402 0x7ee3f180e10849 0x88e2178389071a 0xc2c31d821f0fe1) (w 0xf241b782230e6e 0x1c64100842f06fe 0x15cc36d85cf0da2 0x3400c87f909b6))))) (q (q (q (q (w 0x1c6403388d30072 0x136c2b986db0bee 0x3600680190ff2 0xeac27f403981ee) (w 0x33c20083c90cfa 0x2d6c1c88b4f0c62 0xc0448f8aef162e 0x173c31285f709be)) (q (w 0x1a7c36888350db6 0x3de00c811d0db2 0x1b4441a830d03be 0x77e3b28019023a) (w 0x1d941e2856d09a9 0x7da100c11d110e 0xd2400c82010ada 0x3401c889503be))) (q (q (w 0xcc4179862a8073 0xd412041df8516 0xb240b8816d06c6 0x94c0ef875b0eda) (w 0x39c06787d50492 0x2bbc58b8b5b043a 0x1f4416c86a9123e 0x1c9c1b282b303ee)) (q (w 0x47436d85f709be 0x16cc0e941df8032 0x286c00c81df0403 0x75a0efc039001a) (w 0xb242b2804f0b2e 0x1d2c3858a1d1386 0x7dc49480f7078a 0xb640ef83650566)))) (q (q (q (w 0x87601c8019023a 0x1aac5a78b1510fd 0xc0438483b905ae 0xacc0fb871306d2) (w 0x137c16c81df06ca 0x1b6434f86db0cbe 0x87401c8019023a 0xf141b4874a843f)) (q (w 0x47410e821f01ee 0x77c1b282b303ee 0x3de00c803905b2 0x2a10ec2cd1439) (w 0x10dc0ff8a1d16da 0x14cc52285a90af6 0x131210fc5b30b56 0x15cc1b28929078a))) (q (q (w 0x3dc522821f09be 0x7dc006801903be 0xa2a01cc0390566 0x1f4c3fa874f162e) (w 0x1c6408e86db0bee 0x165c1b481d681ef 0x270c1648565009e 0x3dc0efc0fd143a)) (q (w 0xc042b687af05b2 0x1ff400c802b0f86 0x360068a1b0072 0x97c43382f11635) (w 0x15d43918aa5081a 0x1a7c26f800d0e4e 0x47436b86c10db2 0x219430240398032)))))))) (q (q (q (q (q (q (w 0x197c26f8aef11be 0x19c08e86db0bee 0x4043e640f78032 0x1cf401c81ad01ee) (w 0x1b0426f8765001a 0xe600c811d0dae 0x20743e880f70f79 0x3401c8a1b0e4e)) (q (w 0x1b0452840398eca 0x1b6436b8b1b0d3e 0x15d408e840d04be 0x137c3938723154a) (w 0x474080880e81ef 0x6426f80f711da 0x1640cb805481ef 0x198c33485b90c22))) (q (q (w 0x2ec1e4801f06ea 0x17dc31281070722 0x2bbc5ad86db080e 0x23b408e84871026) (w 0x1c9c3f6806f00ce 0x6426f80f71436 0x208a00fc00d0072 0x27dc08e84df0202)) (q (w 0x27dc10080190872 0x7e006801f0032 0x18141e489b3129d 0x1f2c46f839101d6) (w 0x121c0338b5b123e 0x19d436d85f700de 0x642b986d90d3e 0x120c09184ac8073)))) (q (q (q (w 0xfd404b8afb0012 0x156217816d052e 0x163c348836f0ded 0x29ac23f8443088a) (w 0x1b6434f8b4f0cea 0x251407940598ae6 0x3ec40d409782e2 0x5c4281809706c2)) (q (w 0x3641ff840f0dda 0x35c2f2866881ef 0x2ec1c88001077e 0x2bbc5ad891f0c0a) (w 0x1d943d481018102 0x17dc037848700ce 0x15cc36c86750db6 0x1d9401c801909be))) (q (q (w 0x1b9201cc01909be 0x6403784370f2a 0x7c00688950072 0x3ec02a403983ba) (w 0x3640b8809706c2 0x1da42d540559002 0x137c39185b7081a 0xcfc42c40978e26)) (q (w 0x19e43b7887f06a2 0xb5c35583b9074e 0x2d3c36d865f09be 0x3ee08e86d90d3e) (w 0x3ec38480f700b1 0x1b5c38386c1012e 0x7dc389811d0102 0x1c5400c84df0566))))) (q (q (q (q (w 0x7c00685810072 0x1c6c4c8848080b3 0x1c1c0fc840d089a 0x22d445d87b50e46) (w 0xa3415980591182 0x166006801f0072 0x121c03384df0201 0x19d436d85f700de)) (q (w 0x20600c811d0db2 0xd9404088ed1605 0x7e43da40818032 0x1bc04088b50a4a) (w 0xe4146801900b2 0x182c00fc00d003e 0x2d6430b876c8073 0x2ec16f82130372))) (q (q (w 0x25345af83511376 0x97c57789b9020e 0x27dc50d87c30ff2 0x197c15987d30fea) (w 0x15cc36d86250bee 0x260202cc0670992 0x178c12f876f042a 0x35c1e4894d03c2)) (q (w 0x2ec1c880010076 0x2bbc5ad81070c0a 0x1fd439b88bb0f86 0x1b6c31285f70fa6) (w 0x13242b986d1106a 0x1c6402c87fd00ce 0x7c00c800d0072 0x161c10a81e08103)))) (q (q (q (w 0xe443b683c90076 0x26cc4dc85130176 0xc1c5778b5b020e 0x197c15987d30fea) (w 0x20d436d86250bee 0x19c26485730da2 0xe438c80590ffa 0x20400f8019001a)) (q (w 0x1f0c469832c8077 0x1b6c2fb80670076 0xe426487190ae6 0x3600f8019001a) (w 0x144400cc6350f71 0x2423087af0f7a 0x7e006846f08d2 0xc540a784850531))) (q (q (w 0xe628884570b62 0x1c8a00fc56d003d 0x1c5a01dc7190c6a 0xa4c27687630b42) (w 0x109c21482cb0ace 0x11a400484570a22 0x540e686e708de 0x11a40048511064a)) (q (w 0x109202cc00d08de 0x734138408195f6 0x18d44118a1309c6 0x7c02c87fd08c2) (w 0x2cac012401f801a 0x11cc00f856d0f5e 0x6043654059801a 0x15b43d780250fba)))))) (q (q (q (q (w 0x11a4004847300b2 0x9600f800d08de 0x3423080190f5d 0x16bc37240198ada) (w 0x32012c0250032 0x1c6402cc723140a 0x1a7c10883b6812f 0xcfc19c865f106a)) (q (w 0x1dfc36d86d10db2 0x223a06bc3010ae6 0x120c57d849f033a 0x3de25e875f12ca) (w 0x18d43f280d70f99 0x40450287568203 0x11cc230801501ee 0x11bc2348009077a))) (q (q (w 0x9415981f7003e 0x25245bb40f7801a 0x1ec0bb80b305ce 0x11fc38083ff0506) (w 0x15cc36c869f121a 0x3843f180810ebe 0x11cc23086350e7e 0x3423784690012)) (q (w 0x221c07b85b505a2 0x3de04b8025003e 0x4645c88730021 0xde40fd88410e6d) (w 0xb442da85cf0022 0x136453487c30db6 0x25c07b874f0ff2 0x11bc234800908e6)))) (q (q (q (w 0xacc0fb801f001a 0x6041a34097804a 0xef438980d7166a 0x3423784690012) (w 0x9415981f7003e 0x11cc3848715012e 0xcfc35940f7801a 0x1dfc43f86ab0422)) (q (w 0x1b6c32f830101ae 0x35e2b986d1106a 0xa4411684010a11 0x1dfc43f821108fe) (w 0xef423d82eb0602 0x7c23784690012 0x150401282b303ee 0x20d436d865f012e))) (q (q (w 0x1b6434f890d0da2 0x40600684610ae6 0x41c06780ed11d1 0x16ec473411d8212) (w 0x1efc33e811d00be 0x24341dc82d701ae 0x1b6c36c85f70d3e 0x84447840d78ae6)) (q (w 0x17bc2fa88350cba 0xe54314811d0d5a 0xa44269847f0772 0xcfc228411d8602) (w 0x297c35582111136 0x1a8c34c865f106a 0x247 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979735667294212),(4,14631420108),(5,569519521497971805447286677660),(6,1818745),(7,1085494519158644776),(8,8855265918326328557621),(10,1080990367292006440),(11,153933305790469),(12,16107618425),(13,84634842762101855451463685),(15,8322490408),(17,8560081975006121230376),(18,100063678734376),(19,13577312604388730921039),(21,132504104149088),(22,41875367581743160651003230925550420008),(28,139101979812022),(29,131949516275736),(32,1044962122310688903),(34,122607224676495),(36,122059079737491),(38,109413689344135),(42,72846230240453705738625076),(44,131949516300312),(45,7708107968795214563182757821292597),(46,309517050082054886406555426841),(48,279807093712908614959100010513),(50,132499473637472),(52,79723788034088),(53,79723788017704),(54,75325540171817),(55,1026874044844417049),(56,5517478972235631742642921981149188),(64,1031445275578318996),(65,53171655395067583412431608611286155295),(67,108313439240333),(68,108313439338637),(72,14899789847),(73,62870636526974683537514536),(75,131949515939880),(78,100066162565253),(79,55313927709072278033858585),(80,851209468309061652),(81,619039541068568664297255911465),(84,262470492037476332790977019913),(86,9335097462319832473640),(87,1080990916443275304),(91,62870525909568882736169000),(96,127008962437172),(97,4612194985665198948412),(98,14499438108649850052614),(99,5132043911068950564647526385238069),(100,100615649919123),(107,17539413609261020114258707948649279933199012847641),(108,87421711704116),(110,10000425012),(112,131956228079773),(113,10000310324),(114,3568273057008357710963401692832154461266821124),(121,927828944950009989),(122,100615985537171),(123,7084094713189250695192),(125,309521583738535040335841927199),(128,58032903921995729214963742),(130,1261037034399776773),(134,1080970025722347560),(135,15973769438),(136,3837359667078345834504),(139,549697367156626533359262138488),(140,918822295585398934),(141,32644834507263266741469204),(142,263409090417213843835273479421056457911964794947362841),(143,34563498022873369502708616679178412072),(144,1004412130592964774),(145,874023450799862505499972247583),(146,125356540371049),(147,1004404982089474194),(151,31434469665959508711882777),(152,125908846616709),(153,8191070527389523157134),(154,54502810323756646156592365689358532638),(156,140753663000735),(157,58337644381824382372290701),(158,13023694080253842677785),(162,76472675441731484377055377),(163,544751954929949145337651363976),(164,41709335863394957061346095107736240261),(165,1130504673217904692),(167,1153060608935764161),(168,139104396099636),(171,47525620728998080338900395145918824462),(173,132506654875825),(174,1265580220942393389),(175,32038858770779429023350814),(176,8892199938873212796968),(177,119996218070699937080950789),(178,138554573168781),(179,4169401060404111065148),(180,72845418376549429549342860),(181,8449437548705657290792),(183,10330451429994159874056),(186,4169432588350281605159),(191,14647012062339038109700),(192,1085494519159013581),(195,4169401060402500149270),(196,28135300469020532069232304747031250388287192449030),(198,66494757438472782465933320),(199,563007134804385837),(200,55528894177285),(201,10773132750418941878276),(202,10773348923201055662084),(204,95118829191208),(205,95118829854760),(207,90718635196456),(208,125905154768936),(209,125905155432488),(210,828760198978109492),(211,8449410521610939695156),(212,8707908163811694452869),(213,125905155432500),(215,2398355985746165415956),(216,1026911433608568873),(217,1026915284114505781),(220,2150190453584585897409895756611588),(221,309517050082099923503146147865),(223,75566719199019676439339158),(224,262474118076930293647676858374),(225,6004321182859828938078344638955526),(226,100617059360808),(227,96218475716648),(228,1040427731861512232),(229,100616522227752),(230,127005875298344),(231,596756620361431819348669022248),(232,8781474434586323853447),(233,633901471332950328820286365737),(234,8707908163813708087502),(235,1035923583015108649),(236,101717039816745),(237,10551758312384208519190),(239,999900284628230185),(241,14698463382),(242,31433842382078812268707848),(243,1585406173229359196),(244,128105521143848),(245,6789194543930004275240),(246,8560118009300832780328),(247,105565532897321),(248,8560118003803140194344),(249,8560118009300698333224),(250,933516806482952131245741875241),(251,876598),(252,1031425481684066356),(253,1080977173421203590),(257,9224453027224081776827),(258,15089914069593136472110),(259,12483674284),(261,11807303351597028188180),(262,1711436584655921197),(263,1002816059063748978364282757126),(264,14020966716623857033261),(267,3837359668177857445896),(269,8892253987565024190600),(270,4665503909532177186843860648829073),(271,1085489568940482719),(274,130302598029444),(276,12013690932),(279,12101532540045589946385),(283,99143871261571439259074609),(286,275393405170394471124918884915915726579054333897015336),(289,131402243891334),(290,1040432681274720296),(293,14610298719827592028177),(299,14610330271413866733609),(300,1441220604597739537),(305,1441214007528112145),(308,139103053660280),(310,97318524297256),(311,132503634845736),(313,1085473625686343855),(314,132503634845841),(315,106114751766568),(316,97318390079528),(317,132503030833192),(318,2150098845719631791801134525636612),(321,106114751537192),(322,132504104607784),(323,132503030603816),(325,2454434025279854992525379355484164),(326,12282388532),(327,12550823988),(333,69217939977452939333476404),(339,2398355985746165399560),(340,999907982149345412),(341,846777896961998900),(342,106115557072948),(343,846774597487591476),(344,846777896022474804),(346,1139523416203763832),(352,999907981209788583),(359,101717106917416),(360,106115288719400),(361,106115287646248),(362,105565532897333),(363,1585335794821455903),(364,105565531840553),(365,13288857750),(368,5132024103121443125869674379845672),(370,2398324448454548594696),(372,72846230222465148972859432),(374,1010191112170186327141122588703),(375,783720903834050612),(381,19949194611137382822494212),(382,11806425149670294986797),(391,15436021815),(392,106115557081140),(395,842263300809064500),(396,139100905914420),(398,139100905775156),(399,106115556941876),(400,76473413554707506146738228),(402,139101174423592),(404,103915527053364),(406,106115154231348),(408,14647012049144898576388),(410,76171218835661060907958325),(416,96725429056282854917644313),(418,132506655170767),(427,4612122903329061986333),(430,1139543209829400736),(431,72846488364282292471103628),(432,9798992004),(434,8120721449),(435,1153060609606557853),(437,7674624745369370665000),(438,1080990919061668015),(441,563009331411796028),(442,1459221259950268420),(446,125358017388676),(451,1468229558850871302),(453,14352044306644888551455),(455,126457663250566),(457,9334980350575967936533),(462,8855477608952580046888),(463,114860054490514207871180808),(465,1265545583842869270),(467,15053020595190753755202),(469,34714098604284611795312093153019641677493777350660),(471,2271793298505211346592743012057097),(472,594273485657928617661775855752),(473,569519521571817319189552799878),(474,1062975421308510260),(475,58488567378209362450399145763029745695),(476,193520556695583),(477,887271256247050257),(480,1477237858623922246),(482,7646777937626614280301526514917401),(487,9445818434416838828072),(488,4095636594410358423596),(489,15435964521),(492,1135037413527888044),(493,1139543210634780829),(494,103365100068916),(496,13577312604388730724423),(497,9445602263833277530152),(498,108312969494662),(500,1040418934828884008),(502,126457864577158),(504,7637744768020833730696),(506,15436669071),(507,16980238529),(508,37783101282018770190213128),(509,76473413572741698684666062),(510,10810269444492654731308),(514,1585329197751590943),(520,13577312604388730609681),(521,4169401060404111065105),(527,14942159953224739758086),(534,1085494518957334568),(539,132506050896044),(541,34155954870277359087591444),(543,34156213174242234870497328),(554,16980517021),(558,3837283092686849622024),(559,71633024271780577085734992),(563,3579091739246523285552),(566,4169419077553211621384),(572,1585320401323024415),(578,15436906723),(583,126451958227040),(588,139100570230836),(589,8892362092100639424552),(592,277331515718263861816842534956),(596,14647975838706609340434),(601,34154552751081375735660552),(603,8560329705973794193551),(604,1085495069048955046),(608,11806479219254303899693),(614,1080990919061790912),(615,66497856770734981546819697),(616,869295894159401012),(619,128108608659496),(625,132506789404712),(626,8560320698773867495464),(627,76473450452714096868393024),(629,633898146676459637213073375418),(631,1000289707807993885983922102292),(633,12101532530699741241369),(634,3579091739244912386068),(639,1787984032748314628),(640,309519165997544756919495245870),(642,77380144821913824970342583),(643,1878069767647240212),(645,1040437629077045288),(648,16980517069),(649,2454434025279854992525379355516953),(652,100614374064168),(655,139101375537204),(656,1080994217999302828),(657,1135039063399170220),(660,828762948696596520),(661,127005874356264),(664,591788537418144567137638850600),(667,76473450484232147770515601),(671,1080995317645164718),(673,99137230411186905348096025),(677,2150158270771006118239077379776518),(682,7674638256168252833927),(685,81922811281449),(686,140753595981983),(687,77380144821913824970334248),(688,2292174755704676234238833057022001),(689,1085494518688899112),(696,31433842382079911780335624),(699,139102919057565),(700,111225787599528250737033264),(702,16107954380),(703,124259512311991),(706,1711436585126076507),(708,1711436584052023349),(710,58488567378209362966962027421277470764),(711,120959433678900),(716,4888568318259059134431117915365416),(722,77380144857964065351803056),(727,132506654875688),(730,106115154108456),(734,8191129075284660371601),(735,18777455051249496808386898365258080264),(736,9335097462319832473764),(737,1751958533056086060),(738,1823994134176776196),(739,139104396025908),(740,1842008532686258180),(742,229252201357332),(743,3547445),(744,131955422757063),(745,137455128289455),(746,3350797),(747,77380476696671216616276140),(748,3481873),(749,3547409),(750,1585335794821480477),(751,70124191570776442023223336),(752,14898749463),(755,10920940892388331913241),(756,1396146124343336982),(757,262470492037476332793191841836),(758,3579091732647842619414),(760,3449113),(762,3514649),(763,3547417),(766,3579091732646768836616),(767,5497566634811716739080),(768,3394471154679204233236),(769,3547421),(771,3514655),(772,3547423),(777,19949194611138482535448580),(780,1085495069048881318),(781,252559716987521837668862312452),(783,3449129),(784,3481897),(786,3547433),(787,1884215),(788,14352044320389790793794),(789,1783483730447679532),(791,1819512527466643500),(792,1711436584387829820),(794,66528037576798),(795,1085495069048930497),(797,4612194980714644938793),(798,9261130317296189997108),(800,72845344589564887233036424),(801,3383607),(803,3547447),(804,307041169708493860410606764060),(806,4612194980717128024093),(807,127008962027560),(808,139102986444852),(809,1085473625417711668),(815,3547457),(816,828762948294066216),(818,3252549),(819,4169432572404678443025),(822,3252551),(823,15348200035464847679556),(824,3023177),(825,3481929),(826,3514697),(828,14942340130748496445506),(830,14610298737421724516418),(833,3318109),(834,828760199649271860),(836,119996218070699937080983573),(837,81922609938484),(839,4503148066125643566237224916680744),(840,32040039506528530462162974),(841,7231727227970198937652),(843,8449590683741197672596),(847,3514721),(848,1711506409751666741),(850,3416421),(853,1441220604597854239),(855,119697677108564913964982318),(856,981896879624298639),(859,633898146381118051957955862568),(860,72846267003279731750830104),(861,1072087508490764745174706987016),(862,8892366577557452521512),(863,13614206090334710210577),(864,3481969),(867,7646777937626614280294928774012932),(870,3984965149813216165956),(871,141295566585920),(873,633901471333153050184327495877),(878,454892702174224404),(879,7121289990347439611944),(881,5679327248739455240542899692257284),(882,15436529785),(884,1004371442890670140),(885,119860593524856),(888,111230399776443985780605008),(889,1044962122311000199),(891,12987985065750416711748),(892,4612194980717128286244),(895,4169256927622238248980),(903,8781650079370374930472),(912,122113314174702019414540329),(917,4612194980717128286268),(918,124259512311860),(919,131956026753228),(922,77380587633869427754893516),(926,1657456611449176161),(930,7139717697535322519705594347487263),(931,1135012671898640540),(934,1441187618040832017),(942,16980394162),(944,137454457438383),(946,1491011),(947,13577312602188096593959),(949,1787965337157812228),(950,19949268407121976427069444),(951,14905446628855839596585),(952,1080944184649654312),(955,1261038133911388167),(956,479138343962291097193669833625283051487263),(957,512539216119123464608542998572),(958,76472749377326566918463601),(959,544992733879058492),(960,3657648920521055248883875762756701083857961026),(968,1085494519158808759),(970,1085494519158644788),(971,4612122911576070422557),(972,17181688027),(974,1035949973911822483),(978,14966947960),(979,8523377660035163037760),(981,1441187619047645213),(985,126456051998774),(987,37782769078483210838769672),(992,17181941982),(994,589386341539979826604579982953533270966276),(996,262463237744553761984097697801),(997,12987985065750416695304),(1004,1026907584580100126),(1009,131951932645510),(1013,80273342496888),(1024,14698143901),(1025,1711436585125765173),(1029,127558852821199),(1039,193528878342224),(1043,1441187618913443871),(1044,76473782525577637195653173),(1045,2892057),(1047,101167351906356),(1048,34156213174255431426113604),(1049,130307430326404),(1050,3416445),(1051,139104328851662),(1053,8892393620598915989680),(1054,1071984270166614182),(1059,15973728443),(1061,109411407282228),(1063,141295566651456),(1069,2892097),(1070,4169401061503622676521),(1071,562985691710398500),(1072,229251731456020),(1077,1139548160517324957),(1078,9445818439364976550033),(1079,103366442246196),(1082,3416373),(1084,270245116378267668),(1085,292766964685078564),(1087,544992733879042096),(1088,1139532766281162906),(1090,563000534983155732),(1091,563003283292266521),(1092,4169401060402500149268),(1095,124257096286380),(1096,15168135220),(1098,12214804504),(1099,3449161),(1100,11437274089914821238809),(1102,3837359668177857462280),(1104,9445818439363969917073),(1105,3837359667078345818120),(1108,235851754487888),(1109,229256563753020),(1110,194072191664188),(1111,563003285909930044),(1113,864795044049289269),(1114,106115288719412),(1116,131953677492356),(1118,292768064666509332),(1119,193521630584924),(1122,262473514794756239832709087236),(1124,72845455315073572302602373),(1125,137454121574452),(1126,4169401036213244305413),(1127,34155733387751284634075144),(1128,139103389016116),(1131,4462669912998103529001676059066508),(1132,8191196629828961018006),(1133,1261030437330010129),(1137,12101573072442370629640),(1138,12101573072442370629657),(1139,1787965337627672585),(1141,12101573076292473503812),(1145,34156213174255431157792848),(1146,34156139369260889183625233),(1148,10537312308),(1149,2531609),(1151,2150175606465101724096830399414301),(1152,3837283093786361249800),(1154,4169401048307872243732),(1156,436899743067701265),(1157,3579082725447514095624),(1158,193520556818449),(1159,4169401061502011777044),(1161,2629913),(1163,12214796391),(1166,2398346971950914674710),(1167,153934379556886),(1168,126454307168284),(1169,1261037034399662085),(1171,8117414157133750182035),(1174,169335864131637),(1177,137454121574547),(1178,13577312602189103489072),(1179,3579082717203525869585),(1180,72543150028157623897014408),(1181,563003286043926557),(1182,106113543676051),(1183,1711436585461260333),(1184,1441187618913329169),(1187,9445818464106941358256),(1189,4169180355983011160084),(1190,10920940892388331929625),(1196,100615448461432),(1198,106115557081245),(1199,139104060407996),(1200,12101960385859286278169),(1201,120960037585029),(1202,1044962122512392367),(1203,16779034735),(1204,12138466566639385706544),(1205,120960037658757),(1210,8560320698771720708229),(1212,12101951378660031537177),(1216,1711436585125814331),(1222,1010196854899879905402200621122),(1224,1589839395522650204),(1225,16980123805),(1228,139101174472878),(1229,14020966716625669070893),(1232,1130533264211607716),(1233,3837359668177185939464),(1234,711634715513397271),(1235,262474118076966323544475885574),(1236,14765162565),(1237,137454457495730),(1238,12101573076292473487368),(1243,1072087508416986776079123554312),(1244,1441214007528095785),(1245,10920940892388331790341),(1250,1387177409069359124),(1251,402911604467305548626650698080924291088388),(1252,1261030437329993745),(1253,14764515349),(1259,999887088877969543),(1262,1261038134314082312),(1264,140753663410351),(1271,122609238007928),(1273,911158024905821670478988050469),(1280,132506655170758),(1285,15975303740284385574934),(1286,1139543212379906212),(1289,138553901154425),(1292,87421308928120),(1293,16980517086),(1294,122059079737503),(1295,100617260679327),(1299,1139548160517439645),(1300,127008492478599),(1301,1080994217999245484),(1304,1441187618577842207),(1305,2398346975800010727444),(1307,14610298723676822274079),(1308,153933305790481),(1309,138553431392286),(1318,13577312605488242237457),(1319,1135039063399170237),(1324,72845344589573134576918664),(1327,1441220604597878837),(1328,16779165895),(1331,9335137998564367016093),(1337,1878069770264682541),(1341,4169432588352093732872),(1342,1585335795895246877),(1345,6375923735),(1346,1035949973911552134),(1347,193520556802065),(1351,131957302001805),(1352,14905446628856175190060),(1358,14905446628856040955950),(1360,17181687919),(1364,428359293447726618612752400430),(1365,153933305774097),(1368,1824032070549258244),(1369,122113314206249757130022941),(1375,1585329197751697425),(1377,4169256927621164466193),(1380,12138466567739165966416),(1382,1441214007528095789),(1383,140754468790429),(1385,75566055071188231870718099),(1386,139102986444957),(1390,131956697137257),(1392,2213847999418284015624),(1393,122113314206249757130080309),(1394,137454457438415),(1395,138000991568022),(1398,3579082725447514112020),(1399,66523205148692),(1400,8117414157133615865989),(1402,467994533489602041545992814728),(1403,3568500366793346693032449944603238202729447430),(1405,125908712800453),(1411,79172890468361),(1413,292763114783580182),(1415,30527775260712291088408584),(1416,59848285179029953738506375),(1417,8191250673024489406599),(1418,2150158270771006118245676664365097),(1419,1261037035473543173),(1420,193520556679197),(1423,9445818459708223307910),(1424,53171412006152339592386521244270780445),(1428,15089733919008555704326),(1430,8855482116403384426702),(1431,1035933475532513344),(1437,1157564208629350464),(1438,277330607474187983474303238160),(1443,8191178622027521302673),(1447,193522435891277),(1448,62569032400989367489888392),(1449,563012082338594876),(1452,153934245339143),(1455,10921017453581997211673),(1456,17613609744133712665672854680073576454),(1457,1031446924040380575),(1459,138553297854620),(1460,1265555480454397960),(1462,132504104460445),(1463,14698070087),(1469,125908846542981)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2730253 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x65e3ed81810fad 0x47626981230239 0x65c08e87a7165d 0xef406b84c709a6) (w 0x1d4a06bc5410012 0x40426387d90302 0x11cc23080f701ae 0x3423784690012)) (q (w 0x9415981f7003e 0x35419840d7812e 0x18cc1338aab1472 0xd4c1088a370716) (w 0xcfc32f85f7106a 0x15cc3bf86db0da2 0x6043f840f78602 0x1c6407b848f09a6))) (q (q (w 0x35c3e9874f0f86 0x11bc234800908e6 0xacc0fb801f001a 0x35e04b8541004a) (w 0x248207bc93b0d71 0xf3c4ae80f7110e 0x16bc2d9835b0056 0x25c06b82d1050a)) (q (w 0x3423080250566 0x2bc00c4025803e 0x20ea00ac025002a 0x163c1ea87b309c6) (w 0x15b437a8731050e 0x177423784690012 0x11f4221847f07fe 0x11842b986d90d3e)))) (q (q (q (w 0x1b6434f890d001a 0x5400f84610ae6 0x49200cc00d004a 0x11bc234800905d2) (w 0x9400a8019001a 0x52c07183608033 0x167c41783cf01f2 0x146429584851196)) (q (w 0x541748019059e 0x3423784690012 0x27c4174015804a 0x1ebc167852b091e) (w 0x9400a87190ada 0x1ee401686e4802b 0x7c2c0800d08e6 0x15b400a8025021a))) (q (q (w 0x16bc35e86e48033 0x5601280150032 0x18d43ab80fb0f99 0x1b5c360873d06ca) (w 0x289a00cc4df0ae6 0x15d41c982f107aa 0x1d5c3e6828b0e7e 0x18d458b80d31046)) (q (w 0x1b6c2fb836515de 0x15cc36b86c10e7a 0x118401d801909be 0x11bc234800908e6) (w 0x20200fc015001a 0x64065882308ae 0xec0378aef0c6a 0x242398461003e))))) (q (q (q (q (w 0x54006846f08d2 0x208c4c9873e8033 0x7e577863501a6 0x7c1e286350ead) (w 0x1b5c360873d00b2 0x11cc230857306ca 0x6400a84df001a 0x2254214832c8033)) (q (w 0x32c2218080803f 0x11bc2308aef08fa 0x64037800d08d2 0x1642b986d90d3e) (w 0x74a00cc01509be 0x14442a087d10d9e 0x3423784690012 0x642888726804b))) (q (q (w 0x3423784690012 0xc043b7887e8057 0x19e435681f50e26 0x15041de86a10c52) (w 0x11a400480190a22 0x1b4441a871508de 0x11f4222847f0802 0x137c2b986d90d3e)) (q (w 0xac0068461002a 0x1b42ad8962805b 0x86c0bb807b0aaa 0xb438386ed0512) (w 0x24ec1ff840f0886 0x24230847f08fa 0x64006846f08d2 0x137c2b986d90d3e)))) (q (q (q (w 0x1c4a015c02b002a 0x7c38f871501f6 0x1c9c2398709002a 0x2400c85110056) (w 0x7e006846f08d2 0x3b40c584a5138d 0x28ec2b688091426 0x247c312836500ce)) (q (w 0x33c36d85f7162e 0x110c57780cb0102 0x118436c869f08fa 0x5426f801f0ae6) (w 0x11a400480190a22 0x1d42015c00d08de 0xac363802d8756 0x6428884730d42))) (q (q (w 0x173c31283650012 0x2c5c48f86d1106a 0x20406786db0bee 0x11f42218aef0196) (w 0x7c2b986d90d3e 0x11a4230801509be 0x7da015c00d08de 0xb201dc3c501de)) (q (w 0xd24012803b0eaa 0x33c22180810056 0x247c58b847d0196 0x11a4237846115de) (w 0xd9400c800d08e6 0x1b6c2e786250bee 0x1b6434f86d1106a 0x5426f801f0ae6)))))) (q (q (q (q (q (w 0x110c040806e8033 0x2bbc23e80190196 0x7c2b986d90d3e 0x34234846f08c2) (w 0x1c6400cc01509be 0x62c2b581c2803f 0x116430a80810fe2 0x3bc0768737018a)) (q (w 0x2bbc08380cb01a6 0x1f4c23784690012 0x17dc03384730e9e 0x7c2b986db0c4a) (w 0x3400c801509be 0x8cc0dc89a6804b 0xd444dd82df0426 0x97c4dc894d16be))) (q (q (w 0x1fc2015caef09be 0x2041b7801d0922 0x4a422c858f05f6 0xb606587d30012) (w 0xb439b83070a25 0x1f0c01587f900ca 0x3bc07687af065a 0x2bbc08380e70176)) (q (w 0x1f4c3fa846908de 0x197c03384730e9e 0x1a9436d86250bee 0x137c00f85730da2) (w 0x940068019002a 0x561928038801b 0x5c452c86b10169 0x6420a80088033)))) (q (q (q (w 0x266200fc28714b2 0x11c40b64025838a 0xae0b880fd0132 0x257c0df851d0f49) (w 0x19842ba82c9039a 0x45a016c661065e 0x82a01cc07300f2 0x7a01dc65f0b9e)) (q (w 0x424381805302e2 0xb84375401f9556 0x15d423985770ec2 0x1cba02cc4831016) (w 0x259417082070afe 0x196241880b015a 0x1e9203cc3a30205 0x63204bca1b0a22))) (q (q (w 0x27e3818b07081e 0xcf4202885b15c5 0x145c4198424815b 0x1cbc43587e3056a) (w 0x11cc400836d1452 0xd2418780ad0eb2 0xf7c2ba88211032 0x81456640ad8d06)) (q (w 0x197c571833f0716 0x2932057c4050d46 0x1a3c38185430ce2 0x3f450e852706fe) (w 0x15d405687bb0b5a 0x200439782b508e6 0x1a3434180af0eb2 0x206439288210d0e))))) (q (q (q (q (w 0x1641e940ad87be 0x1d6405684bd15ba 0x1a1c3468683015e 0x16042218649089e) (w 0x20843f488190252 0x3143354059812e 0x2b6366811b070e 0x2be241880b018d)) (q (w 0x2b440380b589ae 0x117402b856f1022 0x2b615987e901de 0x1df438186bf0821) (w 0x2b43ac88010e5e 0x2b63d288210e4a 0x12f456e80af07a5 0x1e9441082b3015a))) (q (q (w 0x10945bd82a8815b 0x110c1e0878106fe 0x259c41840af8742 0x1bc2062c575100e) (w 0x160405786750d8a 0xf2c2ba88210fd2 0x1e9406283bd0f4a 0xf1c1e580ad0f76)) (q (w 0x103402c83a1077a 0xf4a057c0971042 0x2bc25e8add00ca 0xf1c1e580ad0f76) (w 0x110c02c83a1077a 0x16604b8821081a 0x8a032c9171021 0x24cc3ae82bb0ee2)))) (q (q (q (w 0x13a424286610366 0x20a412385170a3a 0x2b62ba834f06a2 0x144435823b0045) (w 0x12441bf84fb0306 0x27ca028c8eb091a 0xe4c15082a30696 0xd8415d805106de)) (q (w 0x1214499875d0ee2 0x10342ba880709d2 0x1a449c40519042 0x1f8c09f826d012a) (w 0x145c040895f10d6 0x22e4056802d00a2 0x15d439283a9056a 0x16b41f7823c805b))) (q (q (w 0x19401687a50e5e 0x1a8c2e7865f0aea 0x1a6c44b86990d4a 0x103423f869d0d82) (w 0xb6392809f1042 0x20a412883d108bd 0xd3c1a882fd05e6 0x11fc351865f0aea)) (q (w 0x28a43f1814480a3 0x12ea056c4730392 0x16841658567084e 0x2be0e6839d1172) (w 0xad43d284cd0e5d 0xcf43dd8acf015e 0x129402880ad0eb2 0x1c941a4809f005a))))))) (q (q (q (q (q (q (w 0xfea016c821081a 0x2b741e984831016 0x10c4219802d097a 0x20842218059074a) (w 0x9f4081402d812e 0x197c2fb803b0f56 0x17f43ac86a300be 0x2064230847308fe)) (q (w 0x28ca028c0d30fd2 0x22a202cc0d305fe 0xa8443c863f02aa 0x103406982ff117a) (w 0x3ac07885c4818f 0xbfc58584ef0322 0x14844af40d781a6 0x2c0fe88b3075a))) (q (q (w 0x16b41f9853f0406 0x9e42ef40f78aea 0x12ac257888f00d6 0x3dc0e681c9015e) (w 0x35c3dd8a1d0b5a 0x1fa440c8349100e 0x34c56187030aea 0x103402887c105fe)) (q (w 0x19206bc7411042 0x35c2068051016a 0x1d0441080c70eb2 0x2c205ac0970e4a) (w 0x257c1d682250ba2 0x9b40058771000a 0x80c3ce8a851166 0xfcc07e83f50a7e)))) (q (q (q (w 0x2ba005c5750b5a 0x2d450e800b0c9e 0x1f04063875901ae 0x34c561870300a2) (w 0x1d0417f83490e4a 0x110c04b8821081a 0x23ec00f400b805a 0x7a4369402d938a)) (q (w 0xb1416585a30b3e 0x21e2028c2951266 0x297a057c8bd04fa 0x19f451b83b910b6) (w 0x82405780cf0ed6 0x25414982070322 0x1a40e580b10596 0xa1c02887eb006a))) (q (q (w 0x201c24284bf013e 0x109404083cd07ae 0x209418087e91032 0x11a43d284611022) (w 0xee4054405188de 0x3a42fa869f0212 0x32c15088790c7e 0x1e94214896b00a2)) (q (w 0x209418087e91032 0x1a240d740518eb2 0x3a40b18330812b 0x1a7c1dc867d012a) (w 0x297c32c865d0be2 0xf7c55440958602 0x27e2178a85039e 0xaf4160855303d5))))) (q (q (q (q (w 0x2a62b485a90b5a 0x15ec0c7877b0dd5 0x12fc04f842b0152 0x201c24280290062) (w 0x37c5bd896b084a 0x20443f48819000a 0x8c2e7892c8153 0x16b43bc85510d46)) (q (w 0x2b9c104827b0b52 0x27c02781cf0086 0xce40548959085e 0x1d640288095067e) (w 0x112418087e91032 0x11343928741088a 0x194221800b104a 0xd41ef8a848087))) (q (q (w 0x2434067876d0d22 0x1a7400f8a391246 0xe6433b86730bee 0x2c1c207842506de) (w 0x5b409981710e06 0x3f450e837f07ea 0x20640a6880108e6 0x19402182b30fd2)) (q (w 0x1c943a084450892 0x110c0058825089a 0x20f4090810e8087 0x1eec0e68619096a) (w 0x1fa440c8095067a 0x1bda028c52d09c6 0xdcc33e84890916 0x7b40da82b902fe)))) (q (q (q (w 0x60c32188970d3e 0x217c32a86590cba 0x27e0c8830114be 0xe0c1b78b69020d) (w 0x10940bf88e70802 0x2a4431585eb0b8a 0x33c04f833b066e 0xb5401681910196)) (q (w 0x1fa440c83490f76 0xb640084e3104a 0x73407e883d0595 0x8240078807005a) (w 0x211c2b1826f040e 0x14b4028875908e6 0x110c392804309c6 0x11343a084450892))) (q (q (w 0x8da007c00b104a 0x28dc1c080270cca 0x1b041a9825b0ac2 0x1a6c34e865f112e) (w 0x10fa013c3390d46 0x14042b084611542 0x9a016c40508fe 0x1fa440c881107a6)) (q (w 0x740678ab0804f 0xa7c150896b06c2 0x10a4165401d852a 0x763f487a5003a) (w 0x1e641ce896b0dd5 0xf7c01381cd003a 0xd4c12d85610c5e 0xb4351865f0b9e)))))) (q (q (q (q (q (w 0xcf419f83390f76 0xc043f48819012a 0x763928821081a 0x14e404080c3100d) (w 0x28a43f185ab0a4e 0x2004410840d0602 0x15743dd830f08e6 0xb626b849c804f)) (q (w 0x16dc00e80270eb1 0x11242228741001e 0xd242218825089a 0x33c0c4400b8016) (w 0x153c49a803d0ece 0x1b04471894d0212 0x21d444b861f0be2 0x217432b86590cb6))) (q (q (w 0x97c20684b31372 0x3e033830109ba 0x17dc2f68b1704f9 0x17ac351840108ca) (w 0x25419c833f0ef2 0x94c0c2887a803b 0x1fa440c8301003a 0x9e23981de803b)) (q (w 0x10e1a281810dd5 0x1eec0dd8807061e 0x743ac8801004e 0x3c410834905b2) (w 0x1d0439288190fd2 0x2c2268449088a 0x762388b62801f 0x243c23f86bb0d45)))) (q (q (q (w 0x137412f840d00ce 0x1184028c0971042 0x27e005800f104a 0xf1c1e5896909e5) (w 0x119426e825f0c92 0x144410847708c6 0x1fa440c800b1436 0x2a604f800f104a)) (q (w 0x109427d83bb0e05 0xdb43f1886b028a 0xd2450d85751042 0x27c05487591452) (w 0x209400584431022 0x25e2054c741001e 0x32c35d84250cee 0x208423b825f0876))) (q (q (w 0x20942218a1b00a2 0x2c2658067001e 0x2082028c0a9013e 0x17d4506865d1372) (w 0x2c3c0848183100e 0x34c17f806715c2 0x10ec04b8820813f 0x144069809f1022)) (q (w 0x1c9400788250016 0x3e239836c8017 0x1464e489131281 0x5c4235821d168d) (w 0x2e00587fa813f 0x2a61c083850a95 0x2be3f18b7b06c1 0x52010c02106e9))))) (q (q (q (q (w 0x1cd440380d30dba 0x15d404b814f0e82 0x1f3c221884f15aa 0x2d62c087250016) (w 0x30e514864f06c1 0x31e473817f020d 0x2bc4039806b028d 0x4ec0a140d782e6)) (q (w 0x5cc06d8115124e 0x1c0c58389a281b7 0xc4c093814281ef 0x1c0bb8af100e6) (w 0x2b242a140f981be 0x1a441f583e715ba 0x1fa440c814d01ae 0x2bc207dc1311042))) (q (q (w 0x2c1c59481770142 0x10bc1bf890100ae 0x27639287e9013a 0x1c3a050c9a90ccd) (w 0x2bc4039895d0a62 0x28438181770506 0x37c392809d05a2 0x276098882115ba)) (q (w 0x3ec58389a9042d 0x208420680df01ae 0x272050c13115ba 0x11941d3867d0662) (w 0x4c3f4881908c2 0x1c943ac8821081a 0x99405380f6813b 0x170c2f5863307c2)))) (q (q (q (w 0x200c2bc8231041a 0x1a6434e88350d82 0x28404e88f308fe 0x1fa440c800b0f9e) (w 0x13f422284490e4a 0x2b74410840d100e 0x209422687410262 0x27622187fb016a)) (q (w 0x28641b08b13085d 0x286239893d02e6 0xdd401080d50545 0x404680708043) (w 0x26b41cc84c3070e 0x21d42ec86730042 0x2c1c51c85ef0be6 0x82000c0ef0e06))) (q (q (w 0x17c2f7845d10ea 0x6544304071820a 0x21e408183090bde 0xdd422e80571652) (w 0x15ec569407180e2 0x1dc40b2807b03aa 0x12dc59683b10166 0x12f41e984831016)) (q (w 0x40bb828300e2 0x1d0441287e901de 0x17543fd87591042 0x16d40084001890e) (w 0x19b4000401185a2 0x18a433e860f0cc6 0x11842328679074e 0x10343ac87e91032)))))))) (q (q (q (q (q (q (q (w 0x562000c7fb1042 0x15ec220808b0216 0xf7c3d286eb0762 0x2ca421283a706ee) (w 0x14c02b80cb0506 0x28e408381030e06 0x11fc35185f70c12 0x1d043f488190002)) (q (w 0x2084206875901de 0x8c41db40018ff6 0x24fc40185790a8e 0x17dc41a86c10d46) (w 0x13f420685ef0be6 0x564401811280e3 0x1a640458609106a 0x119420283b10d46))) (q (q (w 0xc1d385fb07be 0x15c06782831652 0x41c081870300a6 0x13f40c880711472) (w 0x2064000880715ba 0x209441087410fd2 0x110c3ac80ef0ff6 0x443dd84450892)) (q (w 0x1d0404e80a10e4a 0x1fec05a8825089a 0x235a000c00b0f9e 0xc8c03f855f0766) (w 0x16bc5b6843703fe 0xe00280070b66 0x37c001896b0f49 0x2d4412844d0e82)))) (q (q (q (w 0x1f3c00084430ff6 0x157c48b40038016 0x16bc40885b30646 0xb444ac8660800f) (w 0xc003856f0f76 0x2d4412844d0e82 0x42d788110ff6 0x1c0a000c00b0f9e)) (q (w 0x18ec03082f1099e 0x4c440384fd0316 0x82001c0a1000a 0x17bc31488750cc6) (w 0x17b448f845d08ca 0x1603380ef00ba 0x17dc1d38b290211 0x227433b80ed08ca))) (q (q (w 0x137403388e51202 0x1c44034007881a 0x39c07f891f015e 0x1fa440c8049085e) (w 0x201a010c82109ba 0x173c41a80810756 0x32c06a80cf0c4a 0x243c2f686a30d32)) (q (w 0x1184234846f08fe 0x1eec003837f0042 0x10340018759000a 0x20843f4881909ba) (w 0x2c3e78443104a 0x11343a084450892 0x7641ad4003904a 0x13458f40058b66))))) (q (q (q (q (w 0x16a43c8842f0aca 0x16cc098800512b2 0x1621b827f0646 0x14544b581b106bd) (w 0x15ec29986eb010a 0xc8c00285a90b56 0x202002c5b3086e 0x1e22180670bfe)) (q (w 0x1a8c07680a90f89 0x19c23f85ed113a 0x1742fe80cf01aa 0x206400388070316) (w 0x19c22284490fd2 0x2c3e78b6d0eb2 0x1b2003c44d0e82 0x86c03d80b3007e))) (q (q (w 0x1c0c0bb828901f2 0x11bc00383ff081e 0x1423087a508d2 0xc00587cf16da) (w 0x11343a087250002 0x110c3fd80b5104a 0x18dc0ad8946800b 0x12f426588110a5a)) (q (w 0x400185b3000a 0x1fec3e78725016a 0x1a6445f40018016 0x53c39a40038a0e) (w 0xd244278575002a 0x400140058b02 0x2094410800381a6 0x1c943a087fb000a)))) (q (q (q (w 0x141fb8836800b 0x140018824800b 0x20843fd87250e82 0x1cc0358b508007) (w 0x5cc04c816d1432 0x264c00140058506 0x286406d8360800f 0x27bc002400b81ae)) (q (w 0xfa4005845901c2 0x17842a140058e06 0x5ba005c0a71472 0x1a8c39586f90bee) (w 0x30c0318abf100e 0x4239893d000a 0x55a002c8210e4a 0x18ac1a182b9046a))) (q (q (w 0x41c2c488e70bf2 0x17dc304883514e6 0x1a8c34c80cf0c8e 0x3bc20688bf15da) (w 0x206400080050eb2 0x1c9409488210fd2 0x1c4128003061e 0x11bc0fd40058ff6)) (q (w 0x1c0c117836f0016 0x1a6c36f85f7112e 0x2d4c45f82f10d46 0x20842da83d305a2) (w 0xa74576400b8002 0x201c206872b0df2 0x25d40f840158002 0x39c00a84d70346)))))) (q (q (q (q (q (w 0x4428582c90ace 0x2c0e682d11042 0x1c41280050f76 0xe3fd87250006) (w 0x16164802506b5 0x12003c2d101fa 0xd2459d828505a2 0x9a42c98536800b)) (q (w 0x7ac0178031084a 0xb441428999038a 0xd6c002895900d6 0xd2459d82d1050a) (w 0xd2459d800702f2 0x16168835d050a 0x24a003c473043d 0x11bc3f58417014a))) (q (q (w 0x2c7c14a82210f4a 0x2c2005c2c50cc2 0x1e94022841700ee 0x90c32086ea8023) (w 0x16ac2bd82210a66 0x1ac00885a9086e 0xcd40bc800b12b2 0x16cc0b085050b6a)) (q (w 0x141688285000e 0xc408856f0f76 0x2042002c0030b5e 0x1e001856f0b5e) (w 0x2e22c84530011 0x1c0c583840f1215 0xbe4184862a8023 0x16cc2d786b6802b)))) (q (q (q (w 0x1400387bb05a2 0x17dc57b40038006 0xcec07880eb0cbe 0x22fc0b38aed0d46) (w 0x417f80d3081a 0x208439287e91032 0x17145488ae2800b 0x4243bb80eb00be)) (q (w 0x197c2068aed0076 0x1e45f86a30bee 0x1c0c20982b71471 0x208445f86a30bee) (w 0x2b403240218f9e 0x944371402588b6 0xbe51888990ade 0x1d6415980250041))) (q (q (w 0x17dc06a80cf005e 0x22fc351865f0c8e 0x1fec3e78821000e 0x1e00088190fd2) (w 0x1c412830116a5 0x1fec3e788210002 0x1f3c39280050e82 0x1f22002c7fb0006)) (q (w 0x42411682e3017e 0xd04096835315da 0x1e17f80d3069e 0x46434782b50b6d) (w 0x8623981710aba 0x17c01080e50eb1 0xec08480e7006e 0x1c3a0801115da))))) (q (q (q (q (w 0x197c2fb85cf0c06 0x208420688bf0d46 0x20643f487fb0f9e 0x193c3f540258002) (w 0x29ec07a880707a6 0x3b401e875908da 0xbe01a8057020e 0x1db40108a390e05)) (q (w 0x1eec3f4814d01fa 0x28dc54e8acc8043 0x2b8c0108759067e 0x33c01785c50ed6) (w 0x1d043dd802501aa 0x17dc2e78603000e 0x103445f86a30cbe 0x1fa43fd87cf1042))) (q (q (w 0xc00280011032 0x221441240058e4a 0x1643ac84731436 0x34c3e782ff0002) (w 0x1802003c7250e82 0x2092010c76d017e 0x17dc28386a303ce 0x82012c0010bde)) (q (w 0xbb2010c7e90002 0xbe23e8b1908f2 0x197c01d827d069d 0x3a42e4802f0d46) (w 0x42401b805f0042 0x206400080250206 0x1f3c06982ff0fd2 0x1c940018741000e)))) (q (q (q (w 0x7a003c0050ff6 0x28cc2f787591002 0x120200fc3010b9a 0x1974351847d00b6) (w 0x17bc2fa85f7106a 0x286401c81688043 0x642cc806b0012 0x66143880102e2)) (q (w 0x1d6419e84630129 0x1c0c23083ff0032 0x2a1c23e8481169e 0x20943f488190002) (w 0x7c06588ad012e 0x404b88250602 0x2d1a00fc7fb0f9e 0x11841ff8759016e))) (q (q (w 0x297c23e848102aa 0x42432b869900a6 0xc0400885cd0206 0xbe00087e90042) (w 0x120438183ff0031 0x662398001150e 0xd4c2c4899b02bd 0x1a6432f883514be)) (q (w 0x40a680190d46 0x115441283011032 0x19f40aa84a88033 0x2d3c23c82d7012a) (w 0x41a018c02108fa 0x266c19f83af04fa 0x197c41a8a5f06a6 0x1d6401886a30d32))))))) (q (q (q (q (q (q (w 0x32c06a80cf0032 0x20941808021005e 0x1fa440c800108aa 0x1eec2a087fb0f9e) (w 0xc0028007003e 0x34c44440038e4a 0x1fec39280010e82 0x228a002c8210006)) (q (w 0x103403388891396 0x1c94000845b09ba 0x95a003c0030ff6 0x1be42f3839f09fe) (w 0xa743128835112e 0x1a8c34c869b05f2 0x22fc45188af01aa 0x103403388191112))) (q (q (w 0x4003882509ba 0x1fec00288210006 0x9408440058e4a 0x1fec002800300ce) (w 0x1e3a0872501a6 0x118421b85b31141 0x1c94000801109ea 0x1c00280030ff6)) (q (w 0x25c41240118f9e 0x403381090042 0x1fec39280110fd2 0x1f3a008c0050006) (w 0x5241be401996da 0x139c533842506ce 0xf6c22d8b3b064e 0x23c00a88aa803f)))) (q (q (q (w 0x1624198824b0156 0x17dc2ed8835123e 0x103c24086a30d32 0x278200ac06701aa) (w 0x21b4178895d0dd2 0x20942d980150e06 0x400c8759003e 0x1f3c06587e91032)) (q (w 0x1a5c00440158ff6 0x6ec0b488070033 0xe446c87bb04ea 0x5c44008473004e) (w 0x247c49b80e70e06 0x25c41280210602 0x7e3f488190002 0x197c2e286ab0e41))) (q (q (w 0xc448f86a301da 0x25c41280210602 0x2064000801f0eb2 0x541a482d90fd2) (w 0x4406580d5019e 0xc3fd8725000e 0xfd450e4001800a 0x1692002c16d0007)) (q (w 0x1e0ad85b30a5a 0x16f2002c0fd0009 0x46235809f0502 0x243200ac4830059) (w 0x236a00fca391056 0x2502010c9411226 0x1062012c90d10b6 0x66c1f8803306f2))))) (q (q (q (q (w 0x9e13c836b00ea 0x7cc24e82770a45 0xbe20b8008805b 0x2018c1c50585) (w 0x11244c64001801a 0x418e8a268067 0x81c000872c806f 0xd14216849b15f6)) (q (w 0xe600084830f2a 0x30401580110031 0xd82008c00101fa 0x293c016886f0082) (w 0x5432784e507aa 0xb4c0d0848309ae 0x16444d540198002 0xae000822907ba))) (q (q (w 0x14640b581f90d15 0xb6000828d059e 0x8e404480b102f9 0xd8403681d701b2) (w 0x14001804d07da 0x287c1bd801d143a 0x2092001c001051a 0xb40324005801a)) (q (w 0x1bcc3f5401d801a 0x22442e0802b040e 0x120c26b80150c9e 0x684002800d003a) (w 0x34392401d8002 0x42e380048057 0x7bc24a88d0805b 0x15d424c851f006e)))) (q (q (q (w 0x2a0c2b8403b8002 0x19c0de85bf119e 0xf620684dd04be 0x188c221869f117d) (w 0x60c24b85e7084a 0x10ba01fc4dd04be 0x247423080e70146 0xfc15782f110ba)) (q (w 0xf43dd828d0eba 0x97c408843b0196 0x79201fc0010aea 0xa6c0c1838d0122) (w 0x23fa020c0010562 0xbd418183e7036e 0x1bfc482894b1216 0x103403385bf04be))) (q (q (w 0x3c4d2404589ba 0xbc418c8049923a 0x118402280cb0082 0x3043dd81ef0b7e) (w 0x103401d8741007e 0xb4410825f09ba 0x1f3c3f48819000a 0xac00e800d00ce)) (q (w 0x7600687fb0002 0x53a016c0010b8d 0x14006802d109e 0x1c92002c01d0692) (w 0x3740d2401d8ada 0xb4c268402d8452 0xe4187403b8002 0xe62b688210ada)))))) (q (q (q (q (q (w 0xf5457d857d0f31 0x135c00a880b09ca 0x189c00081a10906 0x15042c083490b6e) (w 0xc3a00ac039000a 0x150400a87cf0032 0x15b400285810072 0x66000802c802b)) (q (w 0x39c33b8961085d 0x9742b8812f136e 0x11cc02a8703081e 0x6f426582e50eb2) (w 0x743fd801500ce 0x2982016c0010ada 0x10c500852d0af6 0x15b401688110073))) (q (q (w 0x20442708006805b 0x1d0401687cf0ade 0x12419440078ada 0xf4408804105e2) (w 0x97c2df81ef08c2 0x23e403382b30692 0x103400a84dd003a 0x1d043fd80071042)) (q (w 0x163a016c0010ada 0x17dc1b786a3103e 0x4077810708ba 0x2c2b28ae4807b) (w 0x11cc0d58b7b055e 0x204401e87590142 0xb43e7831f0ade 0x1c41084dd081a)))) (q (q (q (w 0x19c3a088f90ff6 0x400e80150ada 0x39c16d8758800f 0xdfc2fb810713ba) (w 0x137445f8a7b0d46 0x15bc40880391042 0x540338005089a 0x1fec2b68007003a)) (q (w 0x14a43f540078ada 0x684167801903f2 0x3400387bb051a 0x6c2e440158002) (w 0x3b40a985f10bb2 0x196c23280330176 0x24dc01080510cb2 0x662078941004a))) (q (q (w 0x50420a809b1191 0x447c8b7b0016 0x8fc09b8af48037 0x1fac03682cb0192) (w 0x9d40e8801b12b2 0xbc429a80190e06 0x1418b82af040e 0x1fec00a87e91032)) (q (w 0x23e414681a70056 0x4003800d0f76 0x1aac58a80828033 0x196c3e582d70772) (w 0x188c31086750d3e 0x256416581b503c2 0x206400c81830356 0x5426580670fd2))))) (q (q (q (q (w 0x1fec01580c11022 0x343dd828d000a 0x44200cc001000e 0xdfc0268693081e) (w 0x4416d80030e06 0x69c00c875901fa 0x132c033828d11f2 0xac0608811002a)) (q (w 0x1c3dd87fb0692 0x460008005001a 0x118427a8b6108cd 0xccc02682dd085e) (w 0x3fc01a8349051a 0x2dbc37540198002 0xffc20a84170222 0x6414082210aaa))) (q (q (w 0x19c3f4881901fe 0x6649b87030e82 0x92400dc6a30e89 0x247c48e85f702ba) (w 0xccc16582dd01ce 0x41a4828d0b02 0x414682ca803b 0x43c2a885a88043)) (q (w 0x6a41da84291342 0x143c010895906f6 0x1d1c00c81d7003a 0x132c3f488190b02) (w 0xc1c22680c11022 0x1fec00a80050e82 0x1eec008814d02f6 0xd240158007001a)))) (q (q (q (w 0xce400d40198002 0xa9c2fb815d067e 0x6e22683070212 0x32c1468019055d) (w 0x1fec00887410036 0x5403380070f76 0x3440c87e90056 0x128200cc001000a)) (q (w 0x162c3e582d70772 0x188c41a86750d3e 0xb2c0da81e10c3a 0x60c0d587b712b2) (w 0xa343f484870032 0x204400a84cb00ce 0x1134183802b0182 0x1441080110e82))) (q (q (w 0x3400387bb0ff6 0xc21240198002 0x212c0eb8b6703fa 0x287c16d804d071e) (w 0x304002858101fa 0x1c00687bb051a 0x256441740038002 0x643ac401b83f2)) (q (w 0x5441080110006 0x184a001c00d0692 0x2312008c00101da 0x117422484450702) (w 0x1d6400881871202 0x16dc46687970aba 0x150412f843b081a 0x160424383490006))))))))) (q (q (q (q (q (q (w 0x19c3f48819000a 0x30440880150996 0xac00387bb0ff6 0x6a001c001001a) (w 0xa3400187cf116a 0x4003800d0f76 0x1600081a48007 0xab2003c0010555)) (q (w 0x415740118002 0x6600082b0802b 0x37200dc00111f1 0x4071401d8002) (w 0x9600082288043 0xa32016c0010325 0x414740338002 0xe60008328806b))) (q (q (w 0xc6201fc0010621 0x406c40418002 0x116000863c8087 0x1942024c0010b1d) (w 0x417d404d8002 0x156000806e80a3 0x194a02cc0010d09 0x4177405b8002)) (q (w 0x186000869280bb 0x147a031c00110dd 0x419040658002 0x1ae000831e80cf) (w 0xb4a036c0011121 0x40cf406f8002 0x1ce00082ce80e3 0xf8a03ac0010331)))) (q (q (q (w 0x40a840778002 0x1ee17287588003 0x1fea003c06b000d 0x10540174081801a) (w 0x841b0402f8162 0x1c4002401d803a 0x1d40f540058042 0x62041c06f04ee)) (q (w 0x661b0802100e2 0x62003c01b000d 0x1294372401980c6 0xcdc1a74021922e) (w 0x14f402e406385ee 0x16ac1b080f3004e 0x6c3b8817113ae 0x24ca013c04308e6))) (q (q (w 0xc2022c361008a 0x112018c0730066 0x1402c8529003a 0xc601880730066) (w 0xd2425284850042 0x9642c640218006 0x1974351874d00c6 0x118c23285f50bee)) (q (w 0x7e077801f1472 0x15c0ed80bd00a1 0x1ec03c860700be 0x2cf42f4822b0c8a) (w 0xd3c0318a31060a 0x1d6400f833d01de 0x1d9400688190f76 0xe3405c83e4808b))))) (q (q (q (q (w 0x8c028800b084a 0x2d6402984b90c32 0x40c4ee8017036a 0x196432185f10572) (w 0x1c0c14380450caa 0x1d64077833d003e 0x15043dd88190eca 0x14b4000882509c6)) (q (w 0x2044040801b0252 0x2e0158021001a 0x159c28a880b0011 0x1c403f8015044e) (w 0xd8402e803904de 0x10c5148563108e 0x6c00584731002 0x84408852d09c6))) (q (q (w 0x31c357400b801a 0x93c32f85f7106a 0x34406686a30d32 0x103c4848a870f2e) (w 0xcec59e4015889a 0xc1c1a7806306a6 0x12042008690803f 0x1a7c31885dd1632)) (q (w 0x7c32b865d106a 0x211c1038209002a 0xd5c3ac84730ac6 0x2c3a0844d060e) (w 0x15043dd88190eca 0x14b400088250056 0x8400688110102 0x1e9400180c48003)))) (q (q (q (w 0xdc1b784fb07aa 0x204206857500ca 0x340008add1042 0x70409e400b8006) (w 0x28c426082510e8a 0x158200ac33d00c6 0x16142bc8b4f0772 0x20d4360869f1302)) (q (w 0x5432b865b0cba 0x13f4206803d00ae 0xfe41b78060802b 0x9c3818b0711ea) (w 0x543ac84731452 0x2c41285b709fa 0x1d941a4808115ba 0x20443dd88071032))) (q (q (w 0x4410802b0042 0x1a8a005c003001a 0x4ac20284651416 0x17dc063401591fe) (w 0x2bb435180d1019a 0x9443158015117e 0x209c518830305ea 0x5619e80ef081a)) (q (w 0x2d640ba80cd0c35 0x17c444c8103002e 0x5432a86590c86 0xff4131401581de) (w 0x47c2498703005a 0x2420c86a51102 0x82410c80130052 0x20cc1ea83df0cde)))))) (q (q (q (q (w 0x13ec547836f1456 0x111c2cd84251642 0x15d440384430896 0x741a4800f0082) (w 0x543ac84731452 0x1d044128add0102 0xac00088210016 0x20443b288190f76)) (q (w 0x26001800d0042 0x2bb40838057083d 0x3c078820e801f 0x2445f86a30bee) (w 0x1eec40c87651566 0x1034015800b0e82 0x3400088210102 0x110c22381348013))) (q (q (w 0x1a7c58c88bf08fe 0x2432c865d112e 0x1d642398a29003a 0x1d94040840d002a) (w 0x8440887bb1032 0x2b7400587411042 0xc006802b0002 0xc1c32688068013)) (q (w 0x2404080030e82 0x3400088210016 0xc24280308003 0x1cc0198349048a) (w 0x1d42eb40018002 0x1c035803b0aca 0x4403b400980de 0x2e14285b30272)))) (q (q (q (w 0x10bc017807d0f49 0x13c025804703c6 0x9cc03482070106 0x1b4142806f0032) (w 0x43e785af090a 0x71c588400f8006 0x74213842900d2 0x13ac41983d9084a)) (q (w 0x15943d28005082e 0x4429a85d3086e 0x2c0bc800f007e 0x16bc242806d0012) (w 0x1bc02d85b3012e 0x208400180010f9e 0xeb446b4005801a 0x1b7c024837d010e))) (q (q (w 0x1d403886f90886 0x209401280350306 0x1c035803b0036 0x1f3c03788071326) (w 0x132003c0030002 0x1f3c41280670846 0x11344c840098006 0x1c3a0800914fa)) (q (w 0x1f3c0378541100e 0x1400680030002 0xc02a40018102 0xac00687fb0002) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h36 h44 h59 h64 h81 h95 h106 h107 h108 h122 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u43 := (R u107 Z2170 107)
  have u112 := (R u108 (R u107 (R u106 Z2250 106) 107) 108)
  have u124 := (R u108 (R u107 (R u106 Z2252 106) 107) 108)
  have u76 := (R u108 (R u107 (R u106 Z2253 106) 107) 108)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have good : Claims4 f s2730253 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4142,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1064 85),(R u36 Z2016 36),Z3454⟩,⟨Z291,Z1224,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3668⟩,⟨(R Z559 u76 76),Z1513,Z2768,Z3914⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1771 36),Z3158,(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4162 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1110 85),(R u108 (R u106 Z2154 106) 108),Z3512⟩,⟨Z346,(R (R (R Z1311 u25 25) u28 28) u58 58),(R Z2592 u122 122),Z3763⟩,⟨Z660,Z1539,Z2802,(R Z3935 u76 76)⟩,⟨Z924,(R u37 Z1873 37),(R u127 Z3245 127),Z4045⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1168 85),(R Z2325 u105 105),Z3570⟩,⟨(R u65 Z434 65),Z1381,Z2652,Z3829⟩,⟨Z713,Z1565,Z2859,(R Z3958 u124 124)⟩,⟨Z959,(R u37 Z1907 37),Z3322,Z4066⟩⟩,⟨⟨Z158,Z1201,Z2382,Z3620⟩,⟨(R u106 Z504 106),(R u21 Z1455 21),Z2674,Z3874⟩,⟨Z752,(R Z1657 u95 95),Z2911,Z3985⟩,⟨(R Z1013 u28 28),(R u37 Z1959 37),Z3417,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4146,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1076,(R u36 Z2023 36),Z3467⟩,⟨(R Z298 u69 69),Z1228,Z2554,Z3746⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1518,Z2777,(R Z3919 u76 76)⟩,⟨Z897,(R u107 Z1808 107),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4029⟩⟩,⟨⟨(R u65 Z65 65),Z1129,(R u108 (R u107 Z2203 107) 108),Z3519⟩,⟨(R Z375 u16 16),(R Z1336 u122 122),(R Z2617 u49 49),Z3780⟩,⟨Z671,Z1543,Z2812,Z3940⟩,⟨Z928,(R u101 Z1889 101),(R u127 (R (R Z3260 u95 95) u123 123) 127),Z4050⟩⟩,⟨⟨(R u65 Z127 65),Z1187,Z2343,Z3589⟩,⟨(R Z455 u105 105),(R (R Z1392 u95 95) u123 123),Z2656,Z3850⟩,⟨Z722,Z1606,(R Z2881 u64 64),Z3965⟩,⟨Z969,(R u37 Z1911 37),Z3327,Z4073⟩⟩,⟨⟨Z173,Z1206,(R u127 (R u107 Z2420 107) 127),Z3641⟩,⟨Z513,(R u85 Z1482 85),(R (R Z2694 u100 100) u124 124),Z3879⟩,⟨Z772,(R u101 (R u65 Z1692 65) 101),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123),(R Z3999 u112 112)⟩,⟨Z1024,(R u37 Z1970 37),Z3427,(R Z4097 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z4151 u124 124),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1080 21),(R u36 Z2030 36),Z3496⟩,⟨(R Z323 u5 5),(R u121 Z1271 121),(R (R Z2565 u49 49) u58 58),Z3752⟩,⟨(R Z640 u5 5),Z1527,Z2793,(R Z3924 u76 76)⟩,⟨Z903,(R u36 Z1825 36),Z3193,Z4034⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1133 21),Z2276,Z3525⟩,⟨Z402,(R Z1340 u122 122),Z2639,Z3813⟩,⟨(R Z697 u16 16),Z1547,Z2839,Z3945⟩,⟨(R Z933 u81 81),(R u101 Z1894 101),(R u127 Z3294 127),Z4057⟩⟩,⟨⟨Z139,Z1191,(R u106 Z2361 106),Z3610⟩,⟨Z470,Z1425,Z2660,Z3859⟩,⟨Z740,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2890,Z3973⟩,⟨Z979,(R u101 Z1934 101),Z3372,Z4077⟩⟩,⟨⟨(R Z272 u5 5),Z1216,(R u107 Z2426 107),Z3654⟩,⟨Z520,Z1500,(R u37 (R u21 Z2716 21) 37),Z3900⟩,⟨Z805,(R u36 Z1724 36),(R (R u59 (R Z3024 u43 43) 59) u63 63),Z4009⟩,⟨Z1039,(R u101 Z1988 101),Z3434,(R Z4133 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4156 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1106 85),(R (R Z2058 u100 100) u112 112),Z3503⟩,⟨Z335,(R Z1282 u81 81),Z2586,Z3759⟩,⟨Z648,Z1533,Z2797,(R (R Z3931 u76 76) u112 112)⟩,⟨Z920,(R (R u36 Z1840 36) u44 44),(R Z3207 u122 122),(R Z4041 u112 112)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1156 85),(R u101 Z2304 101),Z3564⟩,⟨Z406,(R (R Z1362 u25 25) u28 28),(R Z2645 u123 123),Z3823⟩,⟨Z703,Z1556,(R u127 Z2849 127),Z3953⟩,⟨Z943,(R u101 Z1901 101),Z3317,Z4061⟩⟩,⟨⟨(R u36 Z151 36),Z1196,(R u106 Z2373 106),Z3616⟩,⟨Z491,(R (R Z1445 u76 76) u124 124),(R u36 Z2664 36),Z3863⟩,⟨(R Z746 u16 16),(R Z1653 u95 95),Z2907,(R Z3978 u124 124)⟩,⟨Z989,(R u101 Z1939 101),Z3395,Z4088⟩⟩,⟨⟨Z287,Z1220,(R (R Z2456 u44 44) u64 64),Z3661⟩,⟨(R u107 Z554 107),Z1507,(R u101 (R u85 Z2746 85) 101),Z3905⟩,⟨(R (R Z825 u76 76) u112 112),(R u106 Z1756 106),(R u121 Z3138 121),Z4018⟩,⟨(R u21 Z1057 21),(R u101 Z1999 101),Z3445,(R Z4137 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4143,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1066 85),(R u36 Z2017 36),Z3458⟩,⟨Z292,Z1225,(R u121 Z2516 121),Z3670⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1514,Z2770,(R Z3915 u124 124)⟩,⟨Z883,(R u36 Z1772 36),Z3178,Z4026⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4163,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1111 85),(R u108 (R u106 Z2156 106) 108),Z3514⟩,⟨(R Z349 u69 69),(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z2593 u122 122),Z3764⟩,⟨(R Z668 u69 69),Z1540,Z2803,(R Z3936 u76 76)⟩,⟨Z925,(R u37 Z1875 37),(R u127 Z3251 127),Z4046⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1171 85),Z2329,Z3572⟩,⟨(R u65 Z440 65),(R (R Z1389 u95 95) u123 123),(R u36 Z2653 36),Z3830⟩,⟨Z719,Z1570,Z2872,Z3959⟩,⟨Z962,(R u37 Z1908 37),Z3323,(R Z4070 u112 112)⟩⟩,⟨⟨(R u36 Z159 36),Z1202,Z2386,Z3632⟩,⟨(R u106 Z505 106),(R u21 Z1461 21),Z2677,Z3875⟩,⟨Z757,Z1659,(R u121 Z2939 121),Z3987⟩,⟨(R Z1014 u28 28),(R u37 Z1960 37),Z3418,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4148,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1077 21),Z2025,Z3488⟩,⟨Z300,Z1230,Z2560,Z3747⟩,⟨Z618,Z1519,Z2790,(R Z3920 u76 76)⟩,⟨Z898,(R u107 Z1809 107),(R (R Z3182 u61 61) u64 64),Z4030⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1130 21),(R u108 (R u107 Z2205 107) 108),Z3521⟩,⟨(R Z378 u16 16),(R Z1337 u122 122),Z2626,Z3784⟩,⟨Z681,Z1544,(R Z2832 u63 63),Z3941⟩,⟨Z929,(R u101 Z1890 101),(R u127 (R (R Z3262 u95 95) u123 123) 127),Z4051⟩⟩,⟨⟨(R u65 Z128 65),Z1188,Z2344,Z3598⟩,⟨Z459,(R (R Z1393 u95 95) u123 123),(R u36 Z2657 36),Z3854⟩,⟨Z723,Z1608,(R Z2883 u64 64),Z3966⟩,⟨Z970,(R u37 Z1913 37),Z3328,Z4074⟩⟩,⟨⟨Z179,Z1213,(R u107 Z2421 107),Z3644⟩,⟨Z515,(R u85 Z1490 85),(R (R Z2697 u100 100) u124 124),Z3881⟩,⟨(R Z773 u95 95),(R u101 (R u65 Z1698 65) 101),(R u59 (R u57 Z3001 57) 59),Z4001⟩,⟨Z1036,(R u37 Z1972 37),Z3428,(R Z4098 u124 124)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4152,Z35,Z35⟩,(R u21 Z1081 21),Z2031,Z3498⟩,⟨Z331,(R u121 Z1274 121),(R Z2567 u58 58),Z3754⟩,⟨(R Z643 u5 5),Z1529,Z2794,(R Z3925 u76 76)⟩,⟨Z904,(R u36 Z1831 36),Z3204,Z4035⟩⟩,⟨⟨Z87,(R u21 Z1140 21),(R u37 Z2278 37),Z3545⟩,⟨Z403,Z1341,(R Z2641 u123 123),Z3816⟩,⟨Z698,Z1550,(R u127 Z2840 127),Z3946⟩,⟨(R Z934 u81 81),(R u101 Z1895 101),(R u127 Z3299 127),Z4058⟩⟩,⟨⟨Z141,Z1193,(R u106 Z2362 106),Z3613⟩,⟨Z471,Z1431,(R u36 Z2661 36),Z3860⟩,⟨Z742,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2894,Z3974⟩,⟨Z980,(R u101 Z1935 101),Z3375,(R Z4085 u112 112)⟩⟩,⟨⟨Z284,Z1217,(R u127 (R u107 Z2427 107) 127),Z3656⟩,⟨(R Z538 u43 43),Z1501,(R u101 (R u85 Z2736 85) 101),Z3901⟩,⟨Z806,(R u36 Z1728 36),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),(R Z4011 u124 124)⟩,⟨Z1041,(R u101 Z1996 101),Z3436,(R Z4134 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4157 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1107 85),(R (R Z2059 u100 100) u112 112),Z3505⟩,⟨Z336,Z1288,(R Z2588 u122 122),Z3760⟩,⟨Z651,Z1536,Z2798,(R Z3932 u76 76)⟩,⟨Z921,(R (R u36 Z1842 36) u44 44),(R Z3209 u122 122),Z4042⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1158 85),(R u101 Z2310 101),Z3566⟩,⟨(R u1 Z408 1),Z1369,(R Z2646 u123 123),Z3825⟩,⟨Z705,Z1558,(R u127 Z2850 127),Z3954⟩,⟨Z944,(R u101 (R Z1904 u69 69) 101),Z3318,(R Z4062 u124 124)⟩⟩,⟨⟨Z152,Z1197,(R u106 Z2374 106),Z3617⟩,⟨(R u106 Z492 106),(R (R Z1446 u76 76) u124 124),Z2665,Z3864⟩,⟨(R Z747 u16 16),(R Z1654 u95 95),Z2908,Z3979⟩,⟨Z1001,(R u101 Z1941 101),Z3399,Z4089⟩⟩,⟨⟨Z288,Z1221,(R (R Z2457 u16 16) u44 44),Z3663⟩,⟨(R u107 Z556 107),Z1510,Z2753,(R Z3909 u112 112)⟩,⟨(R (R Z826 u76 76) u112 112),(R u106 Z1758 106),(R u127 (R u121 Z3143 121) 127),Z4019⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z2000 101),Z3446,(R (R Z4138 u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4144,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1068 85),Z2019,Z3460⟩,⟨Z293,Z1226,(R Z2537 u81 81),Z3735⟩,⟨(R (R Z589 u28 28) u44 44),Z1515,Z2771,Z3916⟩,⟨Z894,(R u36 Z1775 36),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4027⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4165 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1112 85),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3515⟩,⟨(R Z352 u69 69),(R (R Z1314 u28 28) u58 58),Z2594,Z3776⟩,⟨(R Z669 u69 69),Z1541,Z2804,(R (R Z3937 u76 76) u124 124)⟩,⟨Z926,(R u37 Z1879 37),(R u127 (R Z3258 u123 123) 127),(R Z4047 u124 124)⟩⟩,⟨⟨(R u65 Z125 65),(R Z1180 u95 95),Z2332,Z3578⟩,⟨(R u65 Z443 65),(R (R Z1390 u95 95) u123 123),Z2654,Z3831⟩,⟨Z720,(R Z1575 u63 63),Z2875,Z3963⟩,⟨Z967,(R u37 Z1909 37),Z3325,Z4071⟩⟩,⟨⟨(R u36 Z160 36),Z1203,Z2391,Z3635⟩,⟨(R Z506 u76 76),(R (R Z1470 u25 25) u61 61),Z2680,Z3876⟩,⟨Z768,(R u37 (R u1 Z1666 1) 37),(R u121 Z2941 121),Z3989⟩,⟨(R Z1015 u28 28),(R u37 Z1962 37),Z3420,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4149,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1078 21),(R u36 Z2028 36),Z3491⟩,⟨Z305,(R u121 Z1265 121),(R (R Z2562 u49 49) u58 58),Z3749⟩,⟨Z634,Z1521,Z2791,(R Z3922 u76 76)⟩,⟨Z899,(R u107 Z1811 107),(R (R Z3184 u58 58) u64 64),(R Z4031 u124 124)⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1131 21),(R u107 Z2214 107),Z3522⟩,⟨Z400,(R Z1338 u122 122),Z2630,Z3810⟩,⟨(R Z694 u16 16),Z1545,(R u127 Z2837 127),Z3943⟩,⟨(R Z930 u81 81),(R u101 Z1891 101),(R u127 (R (R Z3263 u95 95) u123 123) 127),Z4052⟩⟩,⟨⟨(R u65 Z129 65),Z1189,Z2345,Z3603⟩,⟨Z460,Z1421,Z2658,Z3856⟩,⟨Z724,(R (R Z1628 u28 28) u64 64),(R Z2884 u64 64),Z3967⟩,⟨Z971,(R u101 Z1932 101),Z3331,Z4075⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1214,(R u127 Z2424 127),Z3645⟩,⟨Z517,(R u85 Z1493 85),(R (R Z2699 u100 100) u124 124),(R Z3895 u76 76)⟩,⟨(R Z775 u95 95),(R u101 (R u65 Z1704 65) 101),(R u59 (R u57 Z3003 57) 59),Z4003⟩,⟨Z1037,(R u101 Z1985 101),Z3432,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4154,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1083 21),Z2047,Z3500⟩,⟨Z332,(R u121 Z1277 121),Z2573,Z3755⟩,⟨Z645,Z1530,Z2795,(R Z3926 u76 76)⟩,⟨Z906,(R u36 Z1837 36),(R Z3205 u122 122),Z4036⟩⟩,⟨⟨Z88,(R u21 Z1141 21),(R u37 Z2291 37),Z3546⟩,⟨Z404,Z1358,(R Z2642 u123 123),Z3820⟩,⟨Z699,Z1551,(R u127 Z2841 127),Z3948⟩,⟨Z936,(R u101 Z1896 101),Z3305,Z4059⟩⟩,⟨⟨Z149,Z1194,Z2365,Z3614⟩,⟨Z473,(R (R Z1443 u76 76) u124 124),Z2662,Z3861⟩,⟨Z743,Z1645,Z2903,Z3975⟩,⟨Z982,(R u101 Z1937 101),Z3380,(R Z4086 u112 112)⟩⟩,⟨⟨Z285,Z1218,(R u127 Z2428 127),Z3658⟩,⟨Z550,Z1503,(R u101 (R u85 Z2742 85) 101),Z3902⟩,⟨Z811,(R Z1737 u42 42),(R u127 (R u121 Z3132 121) 127),Z4013⟩,⟨(R u21 Z1046 21),(R u101 Z1997 101),Z3437,(R Z4135 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4158,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1108 85),(R (R Z2062 u100 100) u112 112),Z3509⟩,⟨Z343,Z1305,(R Z2589 u122 122),Z3761⟩,⟨Z654,Z1537,Z2799,(R Z3933 u76 76)⟩,⟨Z922,(R (R u36 Z1843 36) u44 44),(R Z3210 u122 122),Z4043⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1159 85),(R u101 Z2317 101),Z3568⟩,⟨(R u1 Z411 1),Z1370,Z2647,Z3827⟩,⟨Z706,Z1559,(R u127 Z2852 127),Z3955⟩,⟨Z945,Z1905,Z3319,Z4063⟩⟩,⟨⟨Z155,Z1199,Z2375,Z3618⟩,⟨(R u106 Z495 106),Z1447,(R u36 Z2666 36),Z3866⟩,⟨(R Z748 u16 16),(R Z1655 u95 95),Z2909,Z3981⟩,⟨Z1008,Z1957,Z3412,Z4090⟩⟩,⟨⟨Z289,Z1222,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3665⟩,⟨(R u107 Z557 107),Z1511,Z2764,Z3911⟩,⟨(R (R Z829 u76 76) u112 112),(R Z1761 u100 100),(R u127 (R u121 Z3144 121) 127),Z4020⟩,⟨(R u85 Z1060 85),Z2009,Z3447,(R Z4139 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4145 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u36 Z2022 36),Z3465⟩,⟨(R Z296 u69 69),Z1227,Z2541,Z3742⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1516,Z2776,(R Z3918 u76 76)⟩,⟨Z896,(R Z1791 u43 43),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4028⟩⟩,⟨⟨(R u65 Z64 65),Z1128,(R u108 (R u107 Z2201 107) 108),Z3517⟩,⟨Z353,Z1326,Z2613,Z3778⟩,⟨(R Z670 u69 69),Z1542,Z2806,(R Z3938 u76 76)⟩,⟨Z927,(R u37 (R Z1888 u5 5) 37),(R u127 (R (R Z3259 u95 95) u123 123) 127),Z4048⟩⟩,⟨⟨(R u65 Z126 65),Z1182,Z2333,Z3579⟩,⟨(R u65 Z449 65),(R Z1391 u123 123),(R u36 Z2655 36),Z3832⟩,⟨Z721,(R Z1579 u63 63),(R Z2880 u64 64),Z3964⟩,⟨Z968,(R u37 Z1910 37),Z3326,Z4072⟩⟩,⟨⟨(R u36 Z161 36),Z1205,(R (R Z2408 u43 43) u63 63),Z3639⟩,⟨Z512,(R u85 Z1481 85),Z2686,Z3878⟩,⟨(R Z771 u95 95),(R u37 (R u1 Z1672 1) 37),(R u121 Z2943 121),Z3990⟩,⟨Z1022,(R u37 Z1969 37),Z3422,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4150,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1079 21),(R u36 Z2029 36),Z3495⟩,⟨Z308,(R u121 Z1268 121),(R (R Z2563 u49 49) u58 58),Z3750⟩,⟨(R Z639 u5 5),Z1525,Z2792,(R Z3923 u76 76)⟩,⟨Z901,(R Z1814 u100 100),Z3192,Z4032⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1132 21),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3524⟩,⟨Z401,(R Z1339 u122 122),Z2632,Z3811⟩,⟨(R Z695 u16 16),Z1546,Z2838,Z3944⟩,⟨(R Z932 u81 81),(R u101 Z1892 101),(R u127 Z3292 127),(R Z4056 u112 112)⟩⟩,⟨⟨(R u65 Z130 65),Z1190,(R Z2354 u42 42),Z3608⟩,⟨Z462,Z1422,(R u36 Z2659 36),Z3858⟩,⟨Z736,(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z2885 u64 64),(R Z3972 u112 112)⟩,⟨Z972,(R u101 Z1933 101),Z3339,(R Z4076 u124 124)⟩⟩,⟨⟨(R Z270 u5 5),Z1215,(R u127 (R u107 Z2425 107) 127),Z3653⟩,⟨Z518,(R Z1496 u95 95),(R u37 (R u21 Z2710 21) 37),Z3897⟩,⟨(R Z776 u95 95),Z1712,(R u59 (R u57 Z3014 57) 59),Z4006⟩,⟨Z1038,(R u101 Z1987 101),Z3433,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4155,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1103 85),Z2053,Z3501⟩,⟨Z334,(R u121 Z1280 121),Z2577,Z3756⟩,⟨Z647,Z1532,Z2796,(R Z3927 u76 76)⟩,⟨Z908,(R (R u36 Z1839 36) u44 44),(R Z3206 u122 122),Z4037⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1142 21),(R (R Z2299 u41 41) u61 61),Z3551⟩,⟨Z405,(R u59 Z1360 59),(R Z2644 u123 123),Z3822⟩,⟨Z700,Z1554,Z2842,(R Z3952 u112 112)⟩,⟨Z941,(R u101 Z1898 101),(R (R Z3316 u112 112) u124 124),Z4060⟩⟩,⟨⟨(R u36 Z150 36),Z1195,(R u106 Z2372 106),Z3615⟩,⟨(R Z484 u42 42),(R (R Z1444 u76 76) u124 124),(R u36 Z2663 36),Z3862⟩,⟨(R Z745 u16 16),Z1646,Z2906,Z3977⟩,⟨(R Z985 u81 81),(R u101 Z1938 101),Z3390,Z4087⟩⟩,⟨⟨Z286,Z1219,Z2437,Z3660⟩,⟨(R u107 Z551 107),Z1504,(R u101 (R u85 Z2745 85) 101),Z3904⟩,⟨Z817,(R u106 Z1755 106),(R u121 Z3137 121),Z4017⟩,⟨(R u21 Z1048 21),(R u101 Z1998 101),Z3439,(R Z4136 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4159,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1109 85),(R (R Z2063 u100 100) u112 112),Z3510⟩,⟨Z344,(R (R (R Z1310 u25 25) u28 28) u58 58),(R Z2591 u122 122),Z3762⟩,⟨Z656,Z1538,Z2801,(R Z3934 u76 76)⟩,⟨Z923,(R (R u36 Z1844 36) u44 44),(R u127 Z3240 127),Z4044⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1167 85),(R u101 Z2322 101),Z3569⟩,⟨(R u1 Z417 1),Z1375,(R u36 Z2650 36),Z3828⟩,⟨Z709,Z1561,Z2855,Z3957⟩,⟨Z946,(R u37 Z1906 37),Z3321,Z4065⟩⟩,⟨⟨(R u36 Z156 36),Z1200,(R Z2379 u112 112),Z3619⟩,⟨(R u106 Z503 106),(R u21 Z1449 21),(R u36 Z2667 36),Z3868⟩,⟨(R Z749 u16 16),(R Z1656 u95 95),Z2910,Z3983⟩,⟨(R Z1011 u28 28),Z1958,Z3413,Z4091⟩⟩,⟨⟨Z290,Z1223,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3666⟩,⟨(R u107 Z558 107),Z1512,Z2767,Z3913⟩,⟨(R u21 (R u1 Z836 1) 21),Z1765,(R u121 Z3150 121),Z4021⟩,⟨(R u85 Z1062 85),Z2011,Z3449,Z4141⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
