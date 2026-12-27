import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s2756145 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 11274616862) (lf 155653) (lf 155653)) (lf 22542605918217) (lf 126457193447558) (lf 16712007896)) (node (node (lf 42333143965709) (lf 15772074038) (lf 42333143965709) (lf 42333143965709)) (lf 12819226791) (lf 5839151123) (lf 3490073)) (node (node (lf 3691241497) (lf 16913358972) (lf 3691241497) (lf 3691241497)) (lf 4094124083) (lf 59930162520133) (lf 3227975)) (node (lf 35736342732817) (lf 106115691372719) (lf 1941613) (lf 3449251))) (node (node (node (lf 10000343173) (lf 12080021539) (lf 10000343173) (lf 10000343173)) (lf 1044931881915941000) (lf 8560226109437932765320) (lf 8389500989)) (node (node (lf 82209907429028706310520840) (lf 14227767363) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 106114751766697) (lf 9003002018649834291348) (lf 3326247)) (node (lf 1677893641) (lf 68723839311931) (lf 13208364209916567371814) (lf 3391829)) (node (lf 319523) (lf 106115624304800) (lf 1648378493627121710) (lf 9663922192))) (node (node (node (lf 13355786375) (lf 13087604776) (lf 13355786375) (lf 13355786375)) (lf 4094042157) (lf 6241755205) (lf 3162371)) (node (node (lf 46731190509587) (lf 13422477384) (lf 46731190509587) (lf 46731190509587)) (lf 12550840499) (lf 1810525) (lf 3277107)) (node (lf 10470252690) (lf 106115557187741) (lf 57731273269289) (lf 3342685)) (node (lf 125906229469349) (lf 55531042054213) (lf 811091) (lf 98966247473176))) (node (node (node (lf 79791760605864921497911300) (lf 12080300084) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 15906349229) (lf 5302181903) (lf 3211529)) (node (node (lf 99516339626131) (lf 876630) (lf 99516339626131) (lf 99516339626131)) (lf 1098981675319574692) (lf 139103053652125) (lf 3277117)) (node (lf 8117288054694580748428) (lf 9298023808194401697964) (lf 136904835899593) (lf 3539303)) (node (lf 88859811084653856798556166) (lf 7822338331541218279556) (lf 16712114405) (lf 92369446043676)))) (node (node (node (node (lf 1597573) (lf 548894) (lf 1597573) (lf 1597573)) (lf 10920940892388331913224) (lf 12101532530700077023300) (lf 8255135803)) (node (node (lf 86321394720901) (lf 13087801408) (lf 86321394720901) (lf 86321394720901)) (lf 1450033) (lf 1744981) (lf 3490077)) (node (lf 5838921753) (lf 3959840795) (lf 13134568226422340206628) (lf 3457353)) (node (lf 10625612834976808763408) (lf 12819292335) (lf 16980484325) (lf 3162491))) (node (node (node (lf 13221601413) (lf 13422362659) (lf 13221601413) (lf 13221601413)) (lf 483375) (lf 745549) (lf 139105067049149)) (node (node (lf 7674566190327676371080) (lf 15301640259) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879686289) (lf 14564368537) (lf 3522857)) (node (lf 87971199090824) (lf 35738221977645) (lf 128108608413863) (lf 3539285)) (node (lf 29140078370853) (lf 1597507) (lf 16040911023) (lf 9664225296))) (node (node (node (lf 22541129293831) (lf 125355600674856) (lf 22541129293831) (lf 22541129293831)) (lf 3020201997) (lf 14027432133) (lf 3252619)) (node (node (lf 29138736029701) (lf 15772221512) (lf 29138736029701) (lf 29138736029701)) (lf 1482805) (lf 68725718556749) (lf 3424565)) (node (lf 33537051025429) (lf 139100906021021) (lf 66527500509225) (lf 3309923)) (node (lf 125906229436549) (lf 55531042021381) (lf 2056437) (lf 13087473688))) (node (node (node (lf 92919001325703) (lf 15772057652) (lf 92919001325703) (lf 92919001325703)) (lf 4228259887) (lf 14027432137) (lf 3326221)) (node (node (lf 99516339658901) (lf 126459138850916) (lf 99516339658901) (lf 99516339658901)) (lf 1098981675319459988) (lf 1777825) (lf 3277119)) (node (lf 8117414157133615890572) (lf 35738356244535) (lf 16712016041) (lf 3162479)) (node (lf 127005338443943) (lf 1630279) (lf 16980549845) (lf 10469531676)))) (node (node (node (node (lf 106662426886276) (lf 704542) (lf 106662426886276) (lf 106662426886276)) (lf 97318121824393) (lf 12101532530700077023240) (lf 2056379)) (node (node (lf 112711552966797) (lf 125357211287616) (lf 112711552966797) (lf 112711552966797)) (lf 35737416605737) (lf 1531270608053633044) (lf 3244321)) (node (lf 3691241479) (lf 12685107379) (lf 9003074085041039229092) (lf 3195211)) (node (lf 106113677893777) (lf 35738221944865) (lf 16980484269) (lf 3342715))) (node (node (node (lf 1105927) (lf 15435874339) (lf 1105927) (lf 1105927)) (lf 1532077) (lf 876635) (lf 1139548161054572732)) (node (node (lf 172051) (lf 1925187) (lf 172051) (lf 172051)) (lf 7084346957107568115856) (lf 16711885001) (lf 3260715)) (node (lf 118757994471560) (lf 68723839311901) (lf 1071984270166769830) (lf 3490135)) (node (lf 55528088969221) (lf 811075) (lf 130857723298000) (lf 9664380944))) (node (node (node (lf 22541666164741) (lf 136350717116456) (lf 22541666164741) (lf 22541666164741)) (lf 90673421238059478307602444) (lf 15906480325) (lf 3326211)) (node (node (lf 46731190509573) (lf 125358553464916) (lf 46731190509573) (lf 46731190509573)) (lf 1387141674136125476) (lf 14832804045) (lf 3359031)) (node (lf 51131384602653) (lf 106115557073053) (lf 16712016103) (lf 3457381)) (node (lf 1368103) (lf 125907840344261) (lf 2056419) (lf 125354526933016))) (node (node (node (lf 92919001325701) (lf 12214362166) (lf 92919001325701) (lf 92919001325701)) (lf 7449468967) (lf 1712329) (lf 3522833)) (node (node (lf 117110136316053) (lf 138553766936676) (lf 117110136316053) (lf 117110136316053)) (lf 4228309031) (lf 14564335777) (lf 3522881)) (node (lf 10551816850933027127310) (lf 35738356146207) (lf 893035) (lf 3482023)) (node (lf 127005875364007) (lf 47833655336967) (lf 16443416757) (lf 10469687324)))) (node (node (node (node (lf 4630683653) (lf 1925150) (lf 4630683653) (lf 4630683653)) (lf 1044931881915957412) (lf 114912455598217) (lf 68727732019293)) (node (node (lf 9961593105863934074886) (lf 136352327729216) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 106114751783081) (lf 8117540287063797563540) (lf 3162407)) (node (lf 10256632915856673882118) (lf 9224227824150620029082) (lf 9003074085041038983332) (lf 3342667)) (node (lf 12953329817) (lf 11806208975238779502624) (lf 9298226494919463764140) (lf 3383707))) (node (node (node (lf 581639) (lf 98967321215016) (lf 581639) (lf 581639)) (lf 1925307) (lf 15705145538) (lf 16779165886)) (node (node (lf 945853788618653843) (lf 16644595832) (lf 945853788618653843) (lf 945853788618653843)) (lf 3557187603) (lf 1117012018828214424) (lf 3440943)) (node (lf 50029859676187) (lf 68723570745373) (lf 57731273498697) (lf 3178845)) (node (lf 88255274414894044026257412) (lf 1859779) (lf 129757943038128) (lf 85772107743256))) (node (node (node (lf 40133852274697) (lf 12080144436) (lf 40133852274697) (lf 40133852274697)) (lf 12684992677) (lf 8707854109071898083468) (lf 3522821)) (node (node (lf 83418980732527781374738436) (lf 136353669906516) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1387141674136010772) (lf 14832738461) (lf 3359035)) (node (lf 85837127663781805736280076) (lf 139100905971885) (lf 128108608430249) (lf 3408231)) (node (lf 56628540153895) (lf 125907571875973) (lf 1859763) (lf 136349643374616))) (node (node (node (lf 110511187435657) (lf 12214517814) (lf 110511187435657) (lf 110511187435657)) (lf 91277957943850287122137102) (lf 5839167571) (lf 3277079)) (node (node (lf 117110136283269) (lf 138553901154406) (lf 117110136283269) (lf 117110136283269)) (lf 12282380454) (lf 106993846205060452603936802) (lf 3260741)) (node (lf 35736342749213) (lf 11732417495893935505438) (lf 1941739) (lf 3252619)) (node (lf 1035923583082487942) (lf 98530627489893313900199942) (lf 136905574121688) (lf 15771861020))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080021534) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920940892388331929636) (lf 1646665) (lf 2056315)) (node (node (lf 9887797121270329483268) (lf 136351656640566) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11745419407) (lf 6107586579) (lf 3522841)) (node (node (lf 5838725145) (lf 138555109113976) (lf 5838725145) (lf 5838725145)) (lf 8254890043) (lf 55531981545509) (lf 3342663)) (node (lf 35736342700049) (lf 12953575607) (lf 68726792429645) (lf 3473785))) (node (node (node (lf 11074084997) (lf 12214255651) (lf 11074084997) (lf 11074084997)) (lf 385069) (lf 8560262142083443769480) (lf 8389369917)) (node (node (lf 82209907429036952849072140) (lf 14228676692) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 97318390276241) (lf 188022327492678) (lf 3375401)) (node (lf 1261025489527668744) (lf 33539064504349) (lf 13208337187768711561254) (lf 3424597)) (node (lf 417827) (lf 869299194305052832) (lf 1958119) (lf 9663963152))) (node (node (node (lf 11208351879) (lf 109962437656616) (lf 11208351879) (lf 11208351879)) (lf 3288702989) (lf 7315497029) (lf 3187075)) (node (node (lf 46732801122323) (lf 125357748158536) (lf 46732801122323) (lf 46732801122323)) (lf 12148170899) (lf 68725718605909) (lf 3309875)) (node (lf 12483526811) (lf 139101174472891) (lf 66527500738633) (lf 3318163)) (node (lf 125905424130181) (lf 46734143692805) (lf 811059) (lf 100065759117336))) (node (node (node (lf 79791760605869319544422404) (lf 125356405981236) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 15906218125) (lf 1712209) (lf 3326217)) (node (node (lf 117108525670547) (lf 1925206) (lf 117108525670547) (lf 117108525670547)) (lf 1098981675319574676) (lf 1810649) (lf 3309885)) (node (lf 8117414157133615939732) (lf 9298023808194401632412) (lf 136904835899561) (lf 3178861)) (node (lf 88859811120685952352403462) (lf 8412634141899923931268) (lf 16712114389) (lf 98966515908636)))) (node (node (node (node (lf 1204359) (lf 1597470) (lf 1204359) (lf 1204359)) (lf 97318121824421) (lf 12101424440460528091144) (lf 13946297033705294348346)) (node (node (lf 95118293082253) (lf 109964048269376) (lf 95118293082253) (lf 95118293082253)) (lf 35737416622121) (lf 51132995510293) (lf 3522845)) (node (lf 3691241491) (lf 8254873627) (lf 13134550210374361710628) (lf 3490121)) (node (lf 10625612834976674545680) (lf 864796144299327662) (lf 15906676941) (lf 3187075))) (node (node (node (lf 11074183301) (lf 14227767331) (lf 11074183301) (lf 11074183301)) (lf 876603) (lf 876621) (lf 139104127525053)) (node (node (lf 7674638256168252850316) (lf 15302418532) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12953460905) (lf 136903762026697) (lf 3162411)) (node (lf 972865490711117960) (lf 35738221977629) (lf 1071984270166999238) (lf 3359063)) (node (lf 55528357437477) (lf 565315) (lf 16040960233) (lf 13087408144))) (node (node (node (lf 22541666164743) (lf 126455112319016) (lf 22541666164743) (lf 22541666164743)) (lf 7315234853) (lf 14832771277) (lf 3260675)) (node (node (lf 46730922074117) (lf 136352864600136) (lf 46730922074117) (lf 46730922074117)) (lf 33538661834773) (lf 51132995575837) (lf 3473717)) (node (lf 51129237069845) (lf 106115557138605) (lf 15638257893) (lf 3342691)) (node (lf 810742502202318980) (lf 97926090784102505085681668) (lf 2007267) (lf 109961363914776))) (node (node (node (lf 110511187370119) (lf 136351522422836) (lf 110511187370119) (lf 110511187370119)) (lf 7449485359) (lf 14027432137) (lf 3211535)) (node (node (lf 117108525703317) (lf 15301697636) (lf 117108525703317) (lf 117108525703317)) (lf 1499191) (lf 1712289) (lf 3350935)) (node (lf 2080595983) (lf 35738356244511) (lf 15638012073) (lf 3211631)) (node (lf 100616656707719) (lf 47834058006599) (lf 16980549813) (lf 13087506460)))) (node (node (node (node (lf 1409359877) (lf 15301640222) (lf 1409359877) (lf 1409359877)) (lf 128104984289447) (lf 12101532530700077006856) (lf 2072701)) (node (node (lf 774704907479523460) (lf 126456722931776) (lf 774704907479523460) (lf 774704907479523460)) (lf 26941055115281) (lf 12544200348022960848916) (lf 3178789)) (node (lf 5838725127) (lf 12685107355) (lf 8707908163813707907236) (lf 3244363)) (node (lf 10805813393) (lf 4362575921) (lf 15906480301) (lf 3391869))) (node (node (node (lf 73735) (lf 1925155) (lf 73735) (lf 73735)) (lf 1925293) (lf 12175328519692063703106) (lf 1139548160517701820)) (node (node (lf 221203) (lf 1597547) (lf 221203) (lf 221203)) (lf 1466419) (lf 14564270233) (lf 3309867)) (node (lf 972865490711117960) (lf 33538661785629) (lf 1071983720075411622) (lf 3539287)) (node (lf 55528894341157) (lf 1614019) (lf 130857723297968) (lf 15771762704))) (node (node (node (lf 40133852209157) (lf 138549740404776) (lf 40133852209157) (lf 40133852209157)) (lf 11879686309) (lf 13758931085) (lf 3350935)) (node (node (lf 46732801187861) (lf 126458065109076) (lf 46732801187861) (lf 46732801187861)) (lf 1387141674136125460) (lf 16980353237) (lf 3408183)) (node (lf 51129237020685) (lf 139101174472877) (lf 15638257865) (lf 3506533)) (node (lf 30239724216359) (lf 112713432342661) (lf 2056403) (lf 126454038577176))) (node (node (node (lf 110511187370117) (lf 13087719478) (lf 110511187370117) (lf 110511187370117)) (lf 4228243471) (lf 14027399313) (lf 3178773)) (node (node (lf 99516339626117) (lf 15435915366) (lf 99516339626117) (lf 99516339626117)) (lf 1396149973036711974) (lf 120960776274080) (lf 3547567)) (node (lf 1318945) (lf 34638576148511) (lf 909419) (lf 3359091)) (node (lf 127005875298439) (lf 56629748359175) (lf 2039929) (lf 125354795368476)))) (node (node (node (node (lf 4630814725) (lf 16643981342) (lf 4630814725) (lf 4630814725)) (lf 8560081976655523119240) (lf 119310502109321) (lf 68727732019261)) (node (node (lf 9961593105864873598982) (lf 138551351017536) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11879702697) (lf 9003002018649834406036) (lf 3211559)) (node (lf 10256777044239291924486) (lf 1548349) (lf 1892455) (lf 3178833)) (node (lf 12953329809) (lf 106115691421857) (lf 1957999) (lf 3178881))) (node (node (node (lf 4765048839) (lf 100066832859176) (lf 4765048839) (lf 4765048839)) (lf 128655344124076) (lf 1679437) (lf 8389599297)) (node (node (lf 1220629) (lf 16912449603) (lf 1220629) (lf 1220629)) (lf 3959873587) (lf 8255152219) (lf 3522863)) (node (lf 10404368998033204142098) (lf 95509714830349899919622172) (lf 57731273498665) (lf 3195229)) (node (lf 99517413531813) (lf 1613893) (lf 1007715) (lf 10200793112))) (node (node (node (lf 40134926016521) (lf 13087703092) (lf 40134926016521) (lf 40134926016521)) (lf 11611185293) (lf 5436465223) (lf 3547567)) (node (node (lf 86321931657363) (lf 138552693194836) (lf 86321931657363) (lf 86321931657363)) (lf 103915996881045) (lf 16980353181) (lf 3522875)) (node (lf 85837127663781805736230924) (lf 139100905971869) (lf 16712016101) (lf 3424615)) (node (lf 56627600613383) (lf 125908377247941) (lf 1728691) (lf 138548666662936))) (node (node (node (lf 110512261243017) (lf 125356540198966) (lf 110512261243017) (lf 110512261243017)) (lf 11879702695) (lf 6107603027) (lf 3293463)) (node (node (lf 6641530511650192507012) (lf 16643981419) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12752183462) (lf 15504023779) (lf 3293509)) (node (lf 35736342749209) (lf 11732412989545260630046) (lf 1958123) (lf 3375481)) (node (lf 1035927981531652230) (lf 98531217785703672605851654) (lf 16712106216) (lf 136349911810076))))) (node (node (node (node (node (lf 1106053) (lf 12214255646) (lf 1106053) (lf 1106053)) (lf 10920940888539839889416) (lf 44535120453701) (lf 8389615707)) (node (node (lf 9887797121271134814221) (lf 138550679928886) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 16040452263) (lf 14295916691) (lf 3244315)) (node (lf 3691192327) (lf 4228341811) (lf 59930162274341) (lf 3375433)) (node (lf 10625612834976808796184) (lf 12953575599) (lf 68726792429613) (lf 3506553))) (node (node (node (lf 13221568645) (lf 12885426211) (lf 13221568645) (lf 13221568645)) (lf 483373) (lf 8560262142083443753096) (lf 68726792364093)) (node (node (lf 82209907429036952849072136) (lf 704579) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11879686313) (lf 14564368585) (lf 3408169)) (node (lf 88520954912905) (lf 68723570860085) (lf 13208364209916567142438) (lf 3473749)) (node (lf 811043) (lf 106115624206496) (lf 16040911023) (lf 92368640737296))) (node (node (node (lf 13356032135) (lf 116559507521576) (lf 13356032135) (lf 13356032135)) (lf 7315267629) (lf 5167947789) (lf 3195139)) (node (node (lf 29139004497941) (lf 126457259802696) (lf 29139004497941) (lf 29139004497941)) (lf 12550856883) (lf 51133398294557) (lf 3375413)) (node (lf 12483518610) (lf 103916399665309) (lf 66527500738601) (lf 3514795)) (node (lf 99517413499013) (lf 55530236715013) (lf 679987) (lf 105563317338136))) (node (node (node (lf 84122371432583) (lf 126455917625396) (lf 84122371432583) (lf 84122371432583)) (lf 1433647) (lf 44535388905489) (lf 3178765)) (node (node (lf 117110136283283) (lf 16643981398) (lf 117110136283283) (lf 117110136283283)) (lf 1098977826827436180) (lf 1810593) (lf 3162431)) (node (lf 8117414157133615939724) (lf 9298010295745849426076) (lf 128108474212521) (lf 3309933)) (node (lf 100617059377319) (lf 8412670170696942895236) (lf 16712114357) (lf 100066027552796)))) (node (node (node (node (lf 1597575) (lf 13422362654) (lf 1597575) (lf 1597575)) (lf 92919941079177) (lf 99135754491495030974873608) (lf 2072827)) (node (node (lf 112710479126669) (lf 116561118134336) (lf 112710479126669) (lf 112710479126669)) (lf 26941189333009) (lf 1531274456545771588) (lf 3522847)) (node (lf 5838725139) (lf 94905178124558541550665754) (lf 13134568226422339960868) (lf 3539273)) (node (lf 106113677893785) (lf 1581121) (lf 15906676909) (lf 3219847))) (node (node (node (lf 13221666949) (lf 704547) (lf 13221666949) (lf 13221666949)) (lf 10994736881380318609442) (lf 745551) (lf 1139548161054703836)) (node (node (lf 7674638256168252850312) (lf 15435874371) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879653521) (lf 119311307448473) (lf 3195179)) (node (lf 118757994471572) (lf 68723839311925) (lf 1071984270166999206) (lf 3408215)) (node (lf 29139809902597) (lf 581699) (lf 16040960177) (lf 109960827043856))) (node (node (node (lf 40133852209159) (lf 11275165736) (lf 40133852209159) (lf 40133852209159)) (lf 4094009357) (lf 15906513101) (lf 3293443)) (node (node (lf 46732801155093) (lf 138551887888456) (lf 46732801155093) (lf 46732801155093)) (lf 29140480991253) (lf 68725718556701) (lf 3506485)) (node (lf 51131384569883) (lf 106115557138589) (lf 128108608659657) (lf 3375461)) (node (lf 1026915284316102788) (lf 97926681079912863791333380) (lf 2007251) (lf 116558433779736))) (node (node (node (lf 110512261111943) (lf 138550545711156) (lf 110512261111943) (lf 110512261111943)) (lf 4228243495) (lf 1712333) (lf 3244303)) (node (node (lf 99516071190661) (lf 15772450916) (lf 99516071190661) (lf 99516071190661)) (lf 4228309043) (lf 14832836817) (lf 3408193)) (node (lf 4228112411) (lf 35738356211759) (lf 136904835670185) (lf 3285391)) (node (lf 127005875314855) (lf 56630151028807) (lf 16443547861) (lf 109961632350236)))) (node (node (node (node (lf 4630585349) (lf 15435874334) (lf 4630585349) (lf 4630585349)) (lf 128104447402121) (lf 110514274869385) (lf 8389615709)) (node (node (lf 25840603766799) (lf 12885778496) (lf 25840603766799) (lf 25840603766799)) (lf 35737416572945) (lf 1531274456545656852) (lf 3309861)) (node (lf 5838921759) (lf 12819325083) (lf 9003056068993060733092) (lf 3260747)) (node (lf 12953329821) (lf 4362575905) (lf 139104127590573) (lf 3416479))) (node (node (node (lf 4764803079) (lf 16643981347) (lf 4764803079) (lf 4764803079)) (lf 1532079) (lf 1679555) (lf 1139544861982818492)) (node (node (lf 417811) (lf 1925315) (lf 417811) (lf 417811)) (lf 3691421747) (lf 16711884953) (lf 3391789)) (node (lf 17044376608787) (lf 68723570810925) (lf 1908841) (lf 3359067)) (node (lf 55528894275589) (lf 1630403) (lf 130857723101360) (lf 136349106503696))) (node (node (node (lf 40134925950981) (lf 100067638165556) (lf 40134925950981) (lf 40134925950981)) (lf 12685025453) (lf 15906611405) (lf 3416479)) (node (node (lf 46732801122309) (lf 14227955796) (lf 46732801122309) (lf 46732801122309)) (lf 1387137825643986964) (lf 14832803997) (lf 3473719)) (node (lf 51131384569877) (lf 139101174472861) (lf 15638257833) (lf 3539301)) (node (lf 56628003282983) (lf 125908377215173) (lf 2056371) (lf 10201423896))) (node (node (node (lf 110512261111941) (lf 109963377180726) (lf 110512261111941) (lf 110512261111941)) (lf 7449600047) (lf 1712273) (lf 3211543)) (node (node (lf 117108525670533) (lf 15772467302) (lf 117108525670533) (lf 117108525670533)) (lf 104465887019174) (lf 1859683) (lf 3178821)) (node (lf 18144022470681) (lf 34638307647519) (lf 876643) (lf 3391859)) (node (lf 819750800968704134) (lf 56630687948871) (lf 25233924200) (lf 126454307012636)))) (node (node (node (node (lf 78582687194285503361908741) (lf 16912449566) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1044928033423917192) (lf 8560262142083443769540) (lf 68727731888189)) (node (node (lf 11678113926) (lf 13422362691) (lf 11678113926) (lf 11678113926)) (lf 12953460911) (lf 9002984002601856041108) (lf 3227943)) (node (lf 1253401) (lf 35738222026805) (lf 56631493189671) (lf 3342673)) (node (lf 864779649611399312) (lf 869299194305052832) (lf 61029808201775) (lf 3342721))) (node (node (node (lf 9597689991) (lf 105564391079976) (lf 9597689991) (lf 9597689991)) (lf 1417261) (lf 5436448837) (lf 25770819704)) (node (node (lf 46730922074131) (lf 16913031292) (lf 46730922074131) (lf 46730922074131)) (lf 92484965266054652776169490) (lf 8255135771) (lf 3178801)) (node (lf 10404369013426366930962) (lf 95509714816837451367415836) (lf 66527500755017) (lf 3277149)) (node (lf 125905692598437) (lf 46734412161093) (lf 1007699) (lf 10200834072))) (node (node (node (lf 40134926082057) (lf 109963242962996) (lf 40134926082057) (lf 40134926082057)) (lf 15906218149) (lf 7449747535) (lf 3383707)) (node (node (lf 99516071190675) (lf 15301640278) (lf 99516071190675) (lf 99516071190675)) (lf 134702322458773) (lf 139103053717709) (lf 3178813)) (node (lf 103914654638229) (lf 139100905906333) (lf 15638241481) (lf 3457383)) (node (lf 56628540203047) (lf 117111747289221) (lf 1126034062429536434) (lf 10469228572))) (node (node (node (lf 15944059559941) (lf 126456051843126) (lf 15944059559941) (lf 15944059559941)) (lf 12819243183) (lf 5704933395) (lf 3408153)) (node (node (lf 7822230220957683957892) (lf 16644923512) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 104465887019174) (lf 1053968771944571074) (lf 3342661)) (node (lf 35736342749201) (lf 106115691405495) (lf 1925347) (lf 3408249)) (node (lf 1384489) (lf 127007083520135) (lf 16712106200) (lf 138548935098396))))) (node (node (node (node (node (lf 1204357) (lf 12885426206) (lf 1204357) (lf 1204357)) (lf 10920940892388331929608) (lf 40136939708425) (lf 8389615675)) (node (node (lf 9887797121271134789636) (lf 12885450816) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 16040583343) (lf 116562394103954) (lf 3440925)) (node (lf 5838675975) (lf 8254906427) (lf 13134568226422340206660) (lf 3408201)) (node (lf 10625612834976808796176) (lf 12819325111) (lf 13429788191944845393964) (lf 3539321))) (node (node (node (lf 11074117765) (lf 1597475) (lf 11074117765) (lf 11074117765)) (lf 876589) (lf 647245) (lf 14020088513050138345532)) (node (node (lf 6493974569610265067656) (lf 1597526) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12953460909) (lf 16711885013) (lf 3457321)) (node (lf 119307280490633) (lf 68723570860061) (lf 131407277777063) (lf 3490133)) (node (lf 1351717) (lf 106115489988768) (lf 1958063) (lf 98965710602256))) (node (node (node (lf 1122313) (lf 11274993704) (lf 1122313) (lf 1122313)) (lf 4094009381) (lf 7315628109) (lf 3227907)) (node (node (lf 46731190542357) (lf 13422649416) (lf 46731190542357) (lf 46731190542357)) (lf 12282388627) (lf 68725718605853) (lf 3391797)) (node (lf 1286173) (lf 139100906021045) (lf 57731139051561) (lf 3162467)) (node (lf 125906229502117) (lf 55531042086981) (lf 1666398938913718322) (lf 10201096216))) (node (node (node (lf 92918464454791) (lf 12080472116) (lf 92918464454791) (lf 92918464454791)) (lf 3288719399) (lf 1513254010252525584) (lf 3244301)) (node (node (lf 86321931657349) (lf 16912449622) (lf 86321931657349) (lf 86321931657349)) (lf 9002857884217955877012) (lf 1777873) (lf 3244351)) (node (lf 8117414155484147122316) (lf 1564735) (lf 16712016073) (lf 3342701)) (node (lf 96218610196615) (lf 8412670172895966150788) (lf 16980549861) (lf 105563585773596)))) (node (node (node (node (lf 1597587) (lf 14227767326) (lf 1597587) (lf 1597587)) (lf 128104447402149) (lf 12101532526851584983048) (lf 16980598971)) (node (node (lf 112710479093893) (lf 12885606464) (lf 112710479093893) (lf 112710479093893)) (lf 35737416622097) (lf 1531274456545771540) (lf 3211553)) (node (lf 5838921747) (lf 12819341499) (lf 9003074085041039229124) (lf 3162443)) (node (lf 10805813401) (lf 4362592317) (lf 16980484301) (lf 3309947))) (node (node (node (lf 13221798021) (lf 15301640227) (lf 13221798021) (lf 13221798021)) (lf 1433773) (lf 876623) (lf 1139548161054703804)) (node (node (lf 7674638256168252833928) (lf 15436636262) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460881) (lf 136903762026649) (lf 3244331)) (node (lf 118757524668552) (lf 35738221912093) (lf 1044962122311188646) (lf 3473751)) (node (lf 55528894308389) (lf 680003) (lf 16040927409) (lf 116557896908816))) (node (node (node (lf 40134925950983) (lf 15771959336) (lf 40134925950983) (lf 40134925950983)) (lf 7315365933) (lf 14832738501) (lf 3318163)) (node (node (lf 29139004465157) (lf 14227783764) (lf 29139004465157) (lf 29139004465157)) (lf 33538661720085) (lf 12839492372788972978204) (lf 3522869)) (node (lf 51129505521685) (lf 139101174472885) (lf 128108608659625) (lf 3391845)) (node (lf 1026919682631049348) (lf 117111747322053) (lf 2007219) (lf 10201251864))) (node (node (node (lf 84122371432581) (lf 105565330604086) (lf 84122371432581) (lf 84122371432581)) (lf 3154436111) (lf 14027432081) (lf 3326223)) (node (node (lf 117108257235077) (lf 136354743648356) (lf 117108257235077) (lf 117108257235077)) (lf 3691405351) (lf 14832836769) (lf 3440961)) (node (lf 4228112399) (lf 35738356211743) (lf 9150634525732254580904) (lf 3342703)) (node (lf 127004935774343) (lf 56630687899719) (lf 16443547829) (lf 116558702215196)))) (node (node (node (node (lf 2483200005) (lf 876574) (lf 2483200005) (lf 2483200005)) (lf 792726454291169416) (lf 119310502125705) (lf 8389615677)) (node (node (lf 43433863667727) (lf 15772155968) (lf 43433863667727) (lf 43433863667727)) (lf 11215908654132681342992) (lf 9003002018649834406084) (lf 3326245)) (node (lf 5838921735) (lf 16845889723) (lf 9003074083391570215076) (lf 3293515)) (node (lf 10805780625) (lf 4362477601) (lf 139104127393965) (lf 3441021))) (node (node (node (lf 319495) (lf 16912449571) (lf 319495) (lf 319495)) (lf 1925295) (lf 1925325) (lf 1958079)) (node (node (lf 14161191059) (lf 16643981379) (lf 14161191059) (lf 14161191059)) (lf 3959857203) (lf 136903761928345) (lf 3522861)) (node (lf 32437673631771) (lf 68723570810909) (lf 66527500755045) (lf 3391835)) (node (lf 88255274378863047984037892) (lf 1728707) (lf 130857454665904) (lf 138548129792016))) (node (node (node (lf 22541666230281) (lf 105565196386356) (lf 22541666230281) (lf 22541666230281)) (lf 15906250925) (lf 14832738445) (lf 3514795)) (node (node (lf 83417800140907063963435012) (lf 15772319828) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11363464594523139899412) (lf 16980353229) (lf 3522871)) (node (lf 85837127663781805736280084) (lf 103915996946589) (lf 136904835915945) (lf 3359079)) (node (lf 30239321546759) (lf 117111478853765) (lf 1859795) (lf 15771828248))) (node (node (node (lf 92919001391241) (lf 116560447045686) (lf 92919001391241) (lf 92919001391241)) (lf 7449468943) (lf 1728595) (lf 3227927)) (node (node (lf 117110136348821) (lf 136354877866086) (lf 117110136348821) (lf 117110136348821)) (lf 12752183474) (lf 6913040483) (lf 3227973)) (node (lf 18144022470673) (lf 11732417495893935570990) (lf 1007723) (lf 3539315)) (node (lf 1035927981531660455) (lf 56630687883271) (lf 136905641238745) (lf 10469859356)))) (node (node (node (node (lf 9463472261) (lf 11274616867) (lf 9463472261) (lf 9463472261)) (lf 1044931881915957384) (lf 7969930299079227113608) (lf 8389501021)) (node (node (lf 82209907356971112272592904) (lf 13423370312) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 11879702673) (lf 9003002017000365523092) (lf 3309863)) (node (lf 2214797333) (lf 35738222026781) (lf 13208364209916567371846) (lf 3375445)) (node (lf 303139) (lf 106115624304816) (lf 1648378493627318350) (lf 83572547584016))) (node (node (node (lf 11208302727) (lf 11274838056) (lf 11208302727) (lf 11208302727)) (lf 3288703013) (lf 6241787981) (lf 25770819648)) (node (node (lf 29139004465171) (lf 116561655005256) (lf 29139004465171) (lf 29139004465171)) (lf 12282405043) (lf 12765696388745191374874) (lf 3244337)) (node (lf 10404369013426501148690) (lf 106115557187765) (lf 66527500754985) (lf 3293533)) (node (lf 99517145063557) (lf 55530505183301) (lf 1007667) (lf 92369177608216))) (node (node (node (lf 79791760533807327459983364) (lf 116560312827956) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12684992653) (lf 7449731143) (lf 3178761)) (node (node (lf 117108257235091) (lf 15435874390) (lf 117108257235091) (lf 117108257235091)) (lf 846776247694688404) (lf 139103053717661) (lf 3244349)) (node (lf 6936696433977169445004) (lf 7084401006900703232156) (lf 15638241449) (lf 3506535)) (node (lf 88858040197222780681601030) (lf 125908377182341) (lf 16980582645) (lf 10469269532))) (node (node (node (lf 24740957921293) (lf 12214689846) (lf 24740957921293) (lf 24740957921293)) (lf 11879702671) (lf 6107619411) (lf 3473689)) (node (node (lf 5838675987) (lf 16912449643) (lf 5838675987) (lf 5838675987)) (lf 4228358203) (lf 1876069) (lf 3162439)) (node (lf 35736342732825) (lf 12953575611) (lf 2056427) (lf 3424633)) (node (lf 26940786663461) (lf 109964519030918) (lf 136905574121688) (lf 286750))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x128a305c5770c15 0x173c174490587de 0x7141ab82df85be 0xafc17b41c581e6) (w 0x96412d815e920f 0xdfc1c2823a9213 0x242e3ca874e86ff 0x18ce31a85c90c65)) (q (w 0x18d615a80cd05a5 0x1caa486c34d05c5 0x1e543c9490f8f32 0x18e414282fc8f27) (w 0xd7411d89118712 0x1462489c6330692 0x14b2289c5130b96 0xc4c0a245198bb2))) (q (q (w 0x126248ac16102d2 0x126a24cc4a10b9a 0x12862f4862d0ba6 0x17a448bc60d0c59) (w 0x246e23c848e9233 0x247607c83d70939 0x147a48fc0c505a5 0x12cc465492189ee)) (q (w 0x12c43e54923896a 0x18c2492c9230fb2 0x3c424d49278c1a 0x1cac3cc871e9253) (w 0x24b63ca86ec9257 0x249a497c4a91089 0x17ac4934931869e 0x124249ac34f1267)))) (q (q (q (w 0x24ae23c84a31256 0x1dce32e87730b8d 0x24de30683590c61 0x2302364c7810d91) (w 0x1dc439749398966 0x168c31c493b8eba 0x15b62b68600927b 0x143a49fc7950e41)) (q (w 0x24b436345658aca 0xc2c09f49418732 0x8a409f430b897a 0x250e2ef85fc897b) (w 0x1a1c391c7810e45 0x125a343c15b0926 0x12cc4454945879e 0x2526306862e928f))) (q (q (w 0x1f72494c5f11251 0x19d408c494b831a 0x1bbc36482d88ceb 0x159c300494d8732) (w 0x2546150823a929f 0x9ce139826f05e5 0xe9a4a9c3cf0931 0x1b4417949558556)) (q (w 0x255e23884f28da3 0xb524acc4b30fd9 0x177c436495b856a 0x1624319495d8bca) (w 0x193e327867a92bf 0x236232bc6570d11 0x217a33dc5df0bd2 0x1c5a344c5eb0bd2))))) (q (q (q (q (w 0x8b421986b30e86 0x258e0f582f892c3 0x259646585e510b9 0x259e07282c305c5) (w 0xb7a4b4c2ab073d 0x169c2d9496b8376 0x18c24b7c58912db 0x1df24b8c5eb069e)) (q (w 0x8724b9c6c70f2a 0x7ac17d4975808a 0x25e62e1850a92ef 0x25ee1ad85eb0c61) (w 0x19da4bec60f0475 0x94c11d46778ef2 0x26063ca86c692ff 0x18ca45cc8b90021))) (q (q (w 0x1b324c1c4e10b1e 0xb544c2c7270e8a 0x1dc439249878922 0x142c24889898ea2) (w 0x2636306897a9317 0xbea4c7c35b05c5 0xe1c11d499183ca 0xb5c2e284929327)) (q (w 0x265e3a28726932b 0x223a4ccc19910ad 0x1604319499b8332 0x1dfe3c0877e933b) (w 0x12444cfc93f0ef9 0x268e3cc87569343 0x269e29189a58e9a 0x8b24d4c5c50921)))) (q (q (q (w 0x134c49346b38d66 0x136c4bd49ab8bd2 0x26b622885b092f7 0x26be279844f0871) (w 0x244c4d8c5cf0c59 0x26ce15583a49227 0x26d62c882a50b71 0x263a405c80b0021)) (q (w 0x87a4c7c2bf0bd6 0xe9a4dbc56b0556 0x1e5a4dcc18d06aa 0xf5428a46c98d92) (w 0xf3c23584249377 0x178c25585fe937b 0x26fe02d879e8957 0x1abc4e0c7790c8d))) (q (q (w 0xd6411d49c38006 0x270438949c5868e 0x8124e0c4330006 0x1de438949c78036) (w 0x272e15f82e49393 0x1c1a4e6c5e30bf5 0xbca4e7c7210f2a 0x23405449d1856a)) (q (w 0xd241ae823a93a7 0x27560d7850a8693 0x2e2328c6530ca1 0x170428346538586) (w 0x1954390874f091a 0x1d3e16285dc8cab 0x80a398c7450e61 0xb1411d49d7835e)))))) (q (q (q (q (q (w 0x6bc2a3850a93b3 0x27761be83a093b7 0x222a4efc5df0bf5 0x17e24f0c8910782) (w 0x11e425149e38bc2 0x16cc2c9843893cb 0x95c2d849e7876a 0x16c42cc89e98b6e)) (q (w 0x27b6308823a93d7 0x1a0a385c7450e15 0xf0424646838cb6 0x27c606387e293df) (w 0x1e5a4f9c5e50bf5 0x191c00147238e46 0x197436846478c92 0x1fcc1e087ec8c93))) (q (q (w 0xb542e2848e8cbb 0x1e5e23185b08da3 0x16cc2db844d0b31 0x1742a3840e8b33) (w 0x21741e0886293eb 0x21ec1e0887493ef 0x27ee01783e493f3 0x17724fec2bf05c1)) (q (w 0x196c35449ff862e 0x1b5a500c2070d53 0x7a411d46d78cb6 0x2816066895a9407) (w 0x281432dc65b0d9d 0xf0c46146cf8e52 0x270c1164a058792 0x281e0e389fc9387)))) (q (q (q (w 0xbca357c6af0459 0x1c4c2194a098b86 0xcfe19f823a8e27 0xd161ab83450475) (w 0x19f2505c8970fce 0x1c1a363c6c70f2a 0x242c3524a0d9216 0x284601582e2941f)) (q (w 0xb52509c25905c5 0x1dc43844a15819a 0x27c606689f08e13 0x19f250bc9cf0921) (w 0x19040014a19927e 0x1dc435346418c86 0x18e2353c67f0c87 0x196c50a4a1b8706))) (q (q (w 0x27b62bf89ec943b 0x287e0cf81a31429 0x18e2510c3bb0919 0x24b43904a238c1a) (w 0x28960818804925b 0x812513c3df0a29 0x2aa514c1af0a8e 0x40c4064a2b8116)) (q (w 0x28be1ef8498945b 0x28c624282c70bb9 0x28ce43781ed1079 0x143251ac7990e09) (w 0x1a8a51bc7450ea6 0xc4c1b04a398f32 0x28f603d81329477 0xd8a19fc34b067d))))) (q (q (q (q (w 0x12d43004a3f84b2 0x180425883fe9483 0x14a62948045076a 0x80a521c3bb0931) (w 0x1e643a64a458d52 0xb542e18508948f 0x16dc22685b29493 0x2936141809c9497)) (q (w 0x1f92527c05d040d 0x133448d4a51818e 0x17f2529c0c71237 0x156c2fd4a55894e) (w 0x175412982e094af 0xe9252cc2570c5e 0x13342474a5b853a 0x4dc09c896094bb))) (q (q (w 0x29562f18a5494bf 0x104a530c5510bf5 0x28444fe49cf939e 0x15c3d64a11857e) (w 0x40c4074a6380ba 0xd041a8823a94cb 0x299e153823a8683 0x1242534c2a7074d)) (q (w 0x15842ff4a6b93c2 0x40c40345618962 0xb040e682e08bff 0x6541d34a6d8462) (w 0x29c63ca875894df 0x1092506ca0d081d 0x12c44a74a7388e2 0x29de2a8860094eb)))) (q (q (q (w 0x265253cc03f0261 0x26560698337099a 0xe941d383810681 0x8ec1a089dc94f7) (w 0x277653d82a7053a 0x29a253dc29d067d 0x11a42794a698696 0x189a53fc4d714fb)) (q (w 0x159c46447238e46 0x26264c485069503 0x1c823aec7710eb9 0x28e43ab4a7194e2) (w 0x18e429382f49473 0x28dc39345278706 0x1c943658994946f 0x2a0e3b88750932b))) (q (q (w 0x2a1609880210259 0xb94171830f147d 0x2a1e25a8a76947f 0xe9c1be838114cd) (w 0x1b3416b4a678742 0x1c9c4ed87450b86 0x34c3b8848d0ea2 0x6bc1e08995099a)) (q (w 0x1d461c182f48e4f 0x1dc62a4853f1189 0x1caa544c5890c5d 0x9f44bf472b948e) (w 0x291e020852e92ff 0xb8c17482c112fd 0xdfc52d42e9874e 0x13ec2d1853294b7))))))) (q (q (q (q (q (q (w 0x172c2ec82e49517 0x2a3e22684f2951b 0x2a462ae84710b6d 0x297a328c6510005) (w 0x5dc0ab815b00fe 0x2a562e48a1a9527 0xcfa54bc1f305f1 0x2a661d383a50702)) (q (w 0x128a292c3ef0a49 0x1c8639087950e5a 0xb924c9c3891325 0x244254dc5ef0392) (w 0xa0417c49118c1a 0x8ec54ec2bf120e 0x2a8627b8520953f 0xb921fec3fd0845))) (q (q (w 0x285c2074a139426 0x1bc637986f0942f 0x148a551c993120d 0x2a9e1f78aa589ee) (w 0x13b631684ed0b69 0x2712554c383120d 0x18e2555c2bf1222 0x17942fe4aad93da)) (q (w 0x11c42a98422955f 0xfc02180a69563 0x2ace05b85dc814f 0x1d5e3ab8a35081d) (w 0x8ea3adc7810eb5 0x29723c0c3530686 0x8d41b24a3581a6 0x175431c4365845e)))) (q (q (q (w 0x2ade14e8780956b 0x1232346c6f30d19 0x15244664a37946e 0x1bda55cc5f50c76) (w 0x27261e684331392 0x2aee40e81151109 0x29ee54c8a7b14cd 0x2a6631685d10a2d)) (q (w 0xba42ea85790c5d 0xba61a783a105c6 0x2af640a811510f9 0x2afe46683c111e1) (w 0x2b06013825b0399 0x1002526c0431499 0xee427e4401876a 0xffe1da83fe89fb))) (q (q (w 0xf9a243c3b7090d 0xecc1f043e78766 0xf8e1d983e287c3 0x27f21f2c3b307c9) (w 0xecc4fd4ac38bca 0x272e2f289ca93f7 0x161a486c0e91219 0x6840ef45878ae2)) (q (w 0x78e0d081e283bf 0xaf20f0c1a103c1 0xeac1e642bd8346 0xfe61d683f8879b) (w 0x16821fdc3ad07f5 0xeac1e545a18ae6 0x167e2b9859e8797 0x6da27cc57509f1))))) (q (q (q (q (w 0x67c0dc41b7833e 0x24de2f589368373 0x289a4ddc5ed1375 0x14e45534a278bda) (w 0x2a662f38a98954f 0x26ba52cc35914b1 0x8cc4f349af8766 0x244e306891293cf)) (q (w 0xa326c64d0005 0x192c00146458c8a 0x7632c801c8007 0x8b2325c6ab0459) (w 0x1ac411646598d5a 0x1aae35a8250845b 0x9e2128c6b704a1 0x1aec13c46ad8d72))) (q (q (w 0x1ac636082bc84f3 0xc3215ec6c30579 0x1b6c18646b58db2 0x1ade3878432861b) (w 0x10ca35cc7110865 0x1c5c21946bb8e2a 0x10ce38c84328d83 0x12fa361c735097d)) (q (w 0x1d2c27c44bf8e6e 0x1b6e3a484f88db3 0x171a27cc74709f1 0x1ddc2e3470f8eea) (w 0x1c463c8860a8b8f 0x182a38ac78f0c15 0x1e6435a460b8f12 0x1b0e3cc86c28d6b)))) (q (q (q (w 0x12fa355c7950d55 0x1e5438744bf8f2a 0x1a063a286808e1f 0x19c2345c6f30d15) (w 0x1bcc00e46718de6 0x9463798250803b 0xc3213cc6f304f1 0x1e2c372430d8de6)) (q (w 0x1a663c586988dcb 0x1da2379c78b0dfd 0x1e2c32546ff8f16 0x1ade3c586b68c97) (w 0x182a27cc78b09f1 0x1e3439d460b8f16 0x19163c686448e2f 0x1ae232cc78d0cb1))) (q (q (w 0x1de434e46b98f1a 0x1bde3bc86f68d3b 0x1be2380c7790e01 0x1db400146f98eda) (w 0x8b63b6822c8007 0x1bea35dc76d0d75 0x1d0c39f46fb8e86 0x19363a1864c8e33)) (q (w 0x19ba360c7430d81 0x1bac34b466f8dd6 0x1a8637586a08d2f 0x19a2331c6eb0cc5) (w 0x22d400846698dd6 0xede1db80108dd7 0x421d9c3b30021 0x22cc0084735904e)))))) (q (q (q (q (q (w 0xea61d480108e6f 0x421dac3b50021 0x10d400843b98772 0x1cee4208010886b) (w 0x4239fc8ab0021 0x228c0084743913e 0x1d1e44480108e8b 0x423a4c8bd0021)) (q (w 0x21cc008474b914e 0x1db645780108ed3 0x423bac7c90021 0x1eac008477790b6) (w 0x463f580108ef3 0x10e2007c00f0871 0x3421c40098012 0x10e62f28a10801b))) (q (q (w 0x1b6a36cc1a50db1 0x69427c46db834a 0x1e262f58a5889f3 0x2922393c3370e4d) (w 0x241db478b835e 0x6bc286478d801a 0x6bc4bc82d08f1f 0x15e42c7878c8f23)) (q (w 0x134c24d84a1090a 0xcb43fe478d8bd2 0x151446147958656 0xadc4e147998a92) (w 0xb4c0d687ab8572 0xf5421247c985b2 0x209e23887eb8aba 0xb9450980230399)))) (q (q (q (w 0x260448587909083 0x3400788b88f23 0x14ba42dc8fd0012 0xa941af487383da) (w 0x18cc31685b90c1e 0x22262af85e70b12 0xfbc23c87211469 0x162c23685b08e43)) (q (w 0x228e1308630913f 0x1844509836305c5 0x25cc16948a78baa 0x22be4c982f69157) (w 0x22ce06989a10be9 0x22d6238856b0845 0x15c4122844312c1 0x219245ec5090a16))) (q (q (w 0x16ca4b9c85d07de 0x26862aa89798b46 0x2332453c5c9114d 0x1a1a508c8f10a86) (w 0x25fa03ec3c900fa 0x87c10e82f5070e 0x7b42d185550a32 0x168c2aa85189493)) (q (w 0x16340f489ec8a33 0x168c4d086390a5a 0x14b252cc55f09f6 0x2b1e2d18ac583da) (w 0x2adc564c3850749 0xe041d24ab78f02 0x2b361dd849e9597 0xbe255bcab70741))))) (q (q (q (q (w 0xac17040a7814e 0x29b653682c1159f 0xe843c4827d0476 0xf2a3c4c2e9074e) (w 0x2b040b44ad18dea 0x11ec4e04ad385be 0x31c24a4ad588fa 0x48c50c849495af)) (q (w 0x24fc4d482d29433 0x95c4be49a99302 0x270a4bec6330c62 0x1e2256cc1d503b6) (w 0x7323c4c34f0bd6 0xb84171802b04ba 0x2b6e31986310baa 0xb061608a6d05c5))) (q (q (w 0x2a82059c0b30275 0x67c101413b83b2 0xc33c4a6d8342 0x78c101411b8236) (w 0x2b7e260899c95bb 0x1dca570c3831009 0x183c31845018a02 0x34007874695c7)) (q (w 0xf042094ae58012 0x14244174ae780ba 0x1e82574c19f034a 0x5140b241918322) (w 0xde411686e882cb 0xa41f1437985fe 0x3dc0b4849f08a6 0x17c448e40298be2)))) (q (q (q (w 0xebc1d5848c88a7 0x24762c889488dd3 0x161a575c59106fd 0x2bb62b886b70ec6) (w 0x1af614b864b0d79 0x1c6a577c0190a19 0x9142c3471b8d6e 0xf2c32886fc95e3)) (q (w 0xb8a579c3ab0032 0xeac4fa4af5857e 0x15d42844af7875a 0x15ec14289c495f3) (w 0x2bf62e1852295f7 0xe76570834d0739 0x81257fc26905e5 0x1952580c1a1033e))) (q (q (w 0x148a32ac583078e 0x99c5504b038072 0x32c0914b0584d6 0x2a0c3c14b0780a2) (w 0x2c2627b85f50a12 0x123c24a83c715a9 0xd3c57a4b0b8dd2 0xe0c1cf4af58bd6)) (q (w 0x2c0e01b8b02961b 0x17d2587c77d0be9 0x288a340c6810f0a 0xd9c1794b118b46) (w 0x2bae2bc8aea9627 0x154c58ac5a30b6d 0x2c6627b8506962f 0x81258dc13d02e1)))))))) (q (q (q (q (q (q (q (w 0x6c45774b1d80ba 0x1dfe3bf85f495df 0x17d258fc2bf05f1 0x14323c1c6430f06) (w 0x18c2590c441088e 0x2bca591c2e70baa 0x111c2834af38916 0x2c8e2f58b22964b)) (q (w 0xbda593c5f111b5 0x13dc5814b2995c2 0x2be62b88af89657 0xbf2596c02f0765) (w 0x5c1024b2f83e2 0x3c006873e9663 0x1441044b338012 0x17ac5934b358362))) (q (q (w 0x2cde07c8748964f 0x2ce609186a70411 0x8ea59dc5a30a61 0x20c0ac4b3d853a) (w 0x2b9644b8ae4967f 0x81a340c6810245 0x15d428347838f06 0xd6448e4b418ae2)) (q (w 0xb0411d491d8bd6 0x2d160e882fc9687 0x1aca5a3c2a70745 0x14b25a4c28b0522) (w 0x1d2a5a5c5a503e2 0x238c0078009001a 0x2d3e0e88204969b 0x12325a8c1490d85)))) (q (q (q (w 0x27145a14b5388f6 0x2d5651c82069687 0x90428485bb0c4d 0x1e4c4858245047e) (w 0xa741bf8aac96af 0x283c1024b59854e 0x2d6e27b81d90a16 0x14ec09d845f0a45)) (q (w 0x292a5aec1d909ee 0x168c5ac85530b46 0x2d86307862e96bf 0x17944fe84390399) (w 0x2d962d2853096c7 0x8ec4e285910c5d 0x2cb60068b2c96cf 0x1a8a1f1c00907c5))) (q (q (w 0xd6c59146498c92 0x7645aa852296d3 0xbe25aac53b09ee 0xa9c59e4b6b83f2) (w 0x1f943fc8aa2967b 0x2dbe48e837e96db 0x141a5b8c5d505c9 0x15f427e4b739216)) (q (w 0x2dd6072849c89fb 0x2462567cacf05c5 0x2d8a5bbc58f09ba 0xd141714b639556) (w 0x159c2554b7981ee 0x18bc12e8ac28957 0x17943068aab16c6 0x2b042ed82e696c7))))) (q (q (q (q (w 0xb9e16182e696f7 0x141a5bec1011021 0xbca1dfc3bf0b06 0x147a2c1c36d03ba) (w 0x16825bfc45d08b6 0xe2417a4b818ed6 0xbd25c2c1e51707 0x15545634b8783ca)) (q (w 0x14ac294852c958f 0xc33c81188a53 0x1cc07681328cf3 0xba62f582e89713) (w 0x17725c5c4e50c61 0x12d44a14487890e 0x179c2c4862c971b 0x2ade1c18ab6971f))) (q (q (w 0x124a5c8c4b50bf9 0x168c5ac4b93932e 0xfbc1e0840e972b 0x291e01f8a46972f) (w 0x17f25ccc58b0b71 0x2e7625a8b9b8bc2 0x2e7e17c803f025d 0x25225d0c5810a0d)) (q (w 0x169c3c0839f0b5a 0x164431945ad9446 0x1be03781329747 0xe825d2c06b076d) (w 0x212a5d3ca6906fe 0x14aa5d4c8430a7a 0x2a3428a4bab8b46 0x190437a83cc975b)))) (q (q (q (w 0x2ec650981cc975f 0x71c2884bb385ca 0xf0451b4bb58b1a 0x2ede27d8510946f) (w 0x16b25dcc1d1154d 0xf0456b4b6f96de 0x16a455a875095af 0xe0c17b475183e2)) (q (w 0x2eee2f08a56956b 0x137e1aa84df124d 0x19425dec24b15d9 0x2efe21980ff020e) (w 0x262a5e0c5670bf5 0x13dc29c8bc38782 0x183c12e8a9e978b 0x2a7e4fe86310c66))) (q (q (w 0x7e25e3c37d12fd 0x2f1c4fe4bc984f6 0x2f2e2698632978f 0x12425e6c4710b71) (w 0xd5c5034bcf9312 0x2f4e0798a9a97a3 0x11d420580590f51 0x102e1d583ad08c6)) (q (w 0xe9c1d0831512fd 0x2f5615a82d28f53 0x24a25ebc98505a5 0x1dec2fa49298952) (w 0x3d41eb849897b3 0x2f76238889c97b7 0x22ea5efc5450a15 0x23c48a4be18c76)))))) (q (q (q (q (q (w 0x229408a8808811f 0x3c0a0487190e2 0xea20a0c4db09ae 0x2a2248ac00f0012) (w 0x1ea416f4a898bce 0x2f960cc812c97c7 0x4b25f3c0d305a5 0x6bc5ef4be98952)) (q (w 0x2c3a5efc3b10756 0x9740e54beb9216 0xeb425188a497db 0x2fbe1d7877b121e) (w 0x12725f8c46d1229 0x17a426f4bf387aa 0x18341a9862e89bf 0x2f725fac5950bce))) (q (q (w 0x18344bd440b8816 0x2fde2c7862c97bb 0x2fe61d883ab13a9 0x39c0b4801f0255) (w 0x2fee32d8754803f 0xb4a5fec4b517c9 0x12725ffc7730d8a 0x17f2600c49b089e)) (q (w 0x22dc257c4af0bc6 0x2fc64588bf09807 0x30163af870b13e9 0x20fa603c4d10931) (w 0x13ec5d54c098ad2 0x302e23684f29757 0xeac1d780cd0921 0x172c2d18528981b)))) (q (q (q (w 0x17ea294c5510bf6 0x30462f28c0f8ad2 0x2fca609c32b05a5 0xcdc1694bf38bda) (w 0x305e2a485f4982b 0x24ae1d583ad1255 0x18ca60cc4510019 0x2fbc2fa4a8f951e)) (q (w 0x305615a8c1497df 0x255260dc4690019 0x243c4f24c1d869e 0x162448b4c1f8ef6) (w 0x138c5f089178bce 0x66431d888697c3 0x11b40068bf09843 0x12625f8c8b109e6))) (q (q (w 0x1002611c0f107aa 0x309620e84250082 0x126a613c5450be9 0x3448a4c29890a) (w 0x2d862c48b60922b 0xe92615c5a30b61 0x30be5348c2d86fe 0x4aa48ac8b11229)) (q (w 0x12145f94c318176 0x267e4cf85f49867 0x180261acbd70921 0x37c1d44c378ad2) (w 0x30ee19682d09873 0x210261cc0ef1871 0x1834544484180f6 0x30fe2b389de987b))))) (q (q (q (q (w 0x3106306835b1511 0x4aa621c1fd0add 0x3a40b14c4580d6 0x12b46114c47831a) (w 0xeac29b85069847 0xb1c17c4c498762 0x14545f6850e9897 0xbda5f6c5cd0bae)) (q (w 0xe9459e8c4d858a 0x313e43888b10706 0x22ec5f884d71229 0x2fc662788870c76) (w 0x18342c484e50c59 0x221c31d88bb0bce 0x30ca5f8cbf10332 0x1ac0984c3381be))) (q (q (w 0x2fc44f188b698a3 0x2fc445b49e38ab6 0x163428949e393c6 0x313e0cc8c4e97e3) (w 0x278c6278be1110d 0x278c5dd88b693c7 0x2f86166870e93c7 0xbea629c4b70ad9)) (q (w 0xebc2484c558706 0x2fe46044c578756 0x1fa25fcc5351152 0x2ec069812d031e) (w 0x1d4c4cb84b518ae 0x179442c89e317f2 0x18045c885e31142 0x1ec2124bf9896a)))) (q (q (q (w 0x151444e883f08e2 0x22dc4f188a90a86 0x313c4434c0997f2 0x2fe445b8c578c76) (w 0x302629a8c0898b3 0x316e26985e9092d 0x242c26d8ba11225 0x17d4459877d0fd2)) (q (w 0xec41d583af1162 0x163c48a4ba190e2 0x2e8445084d31232 0x2fe445b89e31152) (w 0x24566048c591176 0x128a5d0c4d31231 0x2fba604c77b121e 0x2454259889d0a86))) (q (q (w 0x278c4548bf9116e 0x24cc0a08318922b 0x24745558b671326 0x22ec2f5860d1222) (w 0x216415f88b118b2 0xbe20a0c871122a 0x17c4172431983da 0xb4097491581e2)) (q (w 0x18ec6014b67804a 0x30e2443cc4f110e 0x134c3c6862d1832 0x17a40a088b10c1a) (w 0x221e44388bb0952 0x1582458c55113bd 0x17bc17245618bc2 0x1ec0984bef857e))))))) (q (q (q (q (q (q (w 0x88260cc4b31807 0x21040974c3984aa 0x2ec49588a49083 0x12cc45085eb1082) (w 0x21c415f89e3110e 0xea46108c509083 0x2d9c5fc88b701ba 0x210445d81410966)) (q (w 0x24ac610812c9257 0x2fe445b88411176 0x151445948418966 0x1ec0c7883f0fd2) (w 0xeac1d7812f025a 0x221c4508bf9116e 0x216425989e31152 0x18dc17b492b9082))) (q (q (w 0x15ac2d882c71843 0x1ec098818f01fa 0x1c945418bdf107e 0x216449580bb0922) (w 0xf9c22884491082 0xeac1d784b316ce 0x2fe445b814110e2 0x278c45488871142)) (q (w 0x17ac62b88ba87cf 0x22dc43882bf05ca 0xf9401689fb17f2 0x50444389e307ce) (w 0x1fa40c78128907f 0xebc41f88591166 0x22742a188a10756 0x944548bf9116e)))) (q (q (q (w 0x278c1f383e5005a 0x72a016c141110e 0x7045f7414184b6 0x24007874487cf) (w 0x2ab241fc8d7001a 0x1d12420c2a51326 0x270a42cc0dd01da 0xbcc2c183690162)) (q (w 0x221e14c89508b07 0xd242d2829b0b65 0x80420748a98c66 0x72a459caa707de) (w 0xd6c3f3492b805e 0x278e27d887292a3 0x27ee06180d50ca1 0x24006800f0ee9))) (q (q (w 0x264c5114b678fae 0x984187823a97bf 0xb4a5fcc6310c5a 0x3b450947ab8f56) (w 0xae400d8678989f 0x122c16982d9056a 0x278e2a789e28cf3 0x172c4a2c4d11289)) (q (w 0x45c3264c518bae 0x8d41b04c578d66 0x116c1fd4361845e 0x67c0d18c3a98b3) (w 0x317636087149877 0x2d8a54dc0ed1535 0x271417089930376 0xafc2f288330712))))) (q (q (q (q (w 0x13f418b8ab298bf 0x7ac0f6823b0e6a 0x179415f88330376 0x179452b8c5e9567) (w 0x1a9c5804c5f920e 0x2c061c08b868d4f 0x1a9e02e86a70245 0x14d4630c5671052)) (q (w 0x2ec608881f0bf6 0x20943ef8a3f02fe 0x1794419833f068a 0x241c15f8a9d18be) (w 0x1a9e05d86a6947f 0x14d435385671051 0x317e0bd87fe8d4f 0x83e10786a7103d))) (q (q (w 0x17ea353c1c11565 0xb8417c8c5f041e 0x179415f8a3f05c6 0x14d40b98c60841f) (w 0x20945e389f3074e 0x2ec353881f041e 0x28fc21c82e305c2 0x20cc4838a9d05f2)) (q (w 0x2e42107c5e5057e 0x83c3de84398bca 0x6841f78522841f 0x68458e46a7834a) (w 0x284c5514a3f833e 0x2c7631d88249567 0xf042854bc79552 0x31860d2819f18bf)))) (q (q (q (w 0x318e107863b1069 0x318e6318aa91049 0x244448e8a891685 0x17ac15f88331556) (w 0x318c41b8b438c1a 0x17d441a4c6383fa 0x20b2632c535041e 0x20bc4148831154e)) (q (w 0x6842af856b0aaa 0x207c632877b1346 0x2c7441b4c6398c6 0x2a8a632c33f163b) (w 0x13f44ff4c678376 0xb740dd81c10476 0x2f1c41b42dd9066 0x27fe10788350bd6))) (q (q (w 0x27fc170835918c9 0x2dc16e83870476 0x7b44838a9d1066 0x83c41a82bf05f2) (w 0x9544ff8ace85bb 0x8411083870476 0x7ac16e8735037e 0x20cc17c8a9d120e)) (q (w 0x20da16ecc63057e 0x150c41443598c76 0x20cc4e2835893ff 0xb7a1acc20f106a) (w 0xb74419835918ce 0x241a1acc2bf170a 0xb7c0dd823b06fa 0x209416e8833067e)))))) (q (q (q (q (q (w 0xd644128b0106b2 0x7c45c142dd857e 0x2b3e2c0850886b3 0x2d8428881c70475) (w 0x318c41989c50b12 0x20bc27d85ef153a 0x20d429f88310a8a 0x2e0e16e881f041e)) (q (w 0x20945ca85a31521 0x20cc5c188370c76 0x14fc41885491052 0xb7440f8545105e) (w 0x299a5c1c20f106a 0x65c0564b858332 0x139409640ad88ea 0xcfc4e28b1c978f))) (q (q (w 0x2a7410788351066 0x18ec5c28824963b 0x267c2474b859066 0x2a7c23c84c118c7) (w 0xb8c05d80f11056 0x20cc5c288370bd6 0x20d458e8b83057e 0xb745a14a9f841e)) (q (w 0x319602b81229687 0x1aa43d180570409 0x20943c38a670336 0x2d0c41b863b0bea) (w 0x2e0c0cf88330342 0x207c54f87bd163a 0x83e107883505ba 0x3400780090e69)))) (q (q (q (w 0x83e107882c85bb 0x1ffa39ac58f1291 0x208c41687a3822a 0x14fc418420f841e) (w 0x299e0f48b648fff 0xcfa54fc1091045 0x296e5d38a6914b6 0x3ac16b83370fbd)) (q (w 0x20840cf81a30176 0xe0c4d94a69841e 0x2d0e0348128963b 0x1f7c412818d17d1) (w 0x29a461d82d1066e 0x20844c0882b033e 0x2ba2534c1a3041e 0x17ec29a86210ab6))) (q (q (w 0x242c4c0819f05a2 0x178c0d1820f1042 0x83c61d882096cb 0xe7c1448a6c9707) (w 0x1aa41c1856b103e 0x209429a85f50f0e 0x2084168831b1706 0x68c4c0819f041e)) (q (w 0x11dc2528bf2974f 0x2fa43108ae897d3 0x2ec0d2870f1216 0x68c4c082d505a2) (w 0x20a41078821033e 0x105c4db4be99056 0x20c440f81ed10e6 0x17b441785370a8a))))) (q (q (q (q (w 0x105e24f84990b96 0x106c43985cb0935 0x207c0f689b7082a 0x20bc29b85451062) (w 0x2fa426a841707aa 0x20940d2870f08ee 0x3143ef80bb1706 0x67c0d1898105aa)) (q (w 0x20a45d3820f1042 0x1ef44158b65106a 0x291c1ff441594d2 0x7b44f182ab043e) (w 0x20c4417881f09f6 0x14d429e85430a92 0x1ea410e44178806 0x103c0ca804702c6))) (q (q (w 0x278c24f83e90776 0x21ca20dc1ed0bda 0x87c2e58a4707fe 0x142c1dd82ab093e) (w 0x67c419841b105e 0x20d420b8403034a 0x20c42aa84d503da 0x1c2c51f86a7103e)) (q (w 0x1dec3c286a91346 0x105420b85f50f0e 0x69438784771216 0xc6c05d8b83104a) (w 0xb5406287df05a2 0x26044158b65106a 0x29a43de819f0346 0x13ca20ac20f1042)))) (q (q (q (w 0x11c425284d5032a 0x1ef420a8a9e882f 0x185c168441594d2 0x83c410819f0346) (w 0xffa20ac981082a 0x168c295852d03de 0x20c440f882f09f6 0x20a429e85490a86)) (q (w 0xf5441741ef8a6a 0x168c4188c250a6e 0x1ffc40f441b8a6a 0x106c2db82ab172a) (w 0x20ac419863b104a 0x12940f784710a6a 0x1df42fa882b03de 0x298441841ef882a))) (q (q (w 0x1d6425588290d4e 0x7bc41a85e3082a 0x273441544159056 0x105429a81ef106a) (w 0x2a9c4d28c6083df 0x1544414882f1062 0x14d40d085670ab6 0x10560f78a410343)) (q (w 0x2e1220dc2c505e9 0x67c0d182d10636 0x1e8c411820f1042 0x63c4ee88248937) (w 0x265c51a87df0c76 0x2084419849b0d9a 0x1e8c4118479041e 0x105441a449b83de))))))))) (q (q (q (q (q (q (q (q (w 0x185424744158936 0x1b143668773132e 0x10543de80cd143e 0x6940d181ef08f2) (w 0x16da0f7c20f1042 0x2c442d183891082 0x20a441884711066 0x7bc41b85430a6e)) (q (w 0x17d429a81091046 0x208450f89810efa 0x2e3c4174415841e 0x207a24dc603106e) (w 0x17d424d84150a8a 0x287c26089810efa 0x1dcc0f780cd091e 0x83c41081a50346))) (q (q (w 0x1304510441588f2 0x162427d862d0a1e 0x14fc41788310bce 0x1f7a353c5350a8a) (w 0xe4c06988251372 0x29b416882d50512 0x17d43c386a90cb6 0x7bc41b819f0d4e)) (q (w 0x6940d187730c06 0x1ef423c820f1042 0x267457446a7882a 0x34c3ef8a8909b6) (w 0x242c16882d50636 0x17d43c3877d0cb6 0x7bc41b819f0346 0x255a3d1c20f1042)))) (q (q (q (w 0x150c41487a98966 0x1ec2598a728fff 0xeec24d85431052 0x14d424784910982) (w 0x20bc2c488a88937 0x20a429e85431062 0x1f7c0c784db0f52 0x1e8c29a849b01a6)) (q (w 0x20dc41986a7103e 0x68c3b9860303de 0x11e41078821034a 0x1f7a20ac4150f7a) (w 0x130426d848f01a6 0x267224dc20f1042 0x12cc51e46a78636 0x105620a88348f47))) (q (q (w 0x126c0c787ff105d 0xc6c3ef860d1512 0xb442fa87bd01a6 0x1b143bd8a1f05aa) (w 0x20dc0cf81a3082a 0x83c410847903de 0x2a244174415906a 0x27fc417449b8a8a)) (q (w 0x207c544818f0f46 0x34c18d87df0936 0xb442fa87bd0176 0x67c0d18a1f05aa) (w 0x1df4301820f1042 0x1c7c49f865b0ee6 0x68c41a84150e52 0x11e40f78837034a))))) (q (q (q (q (w 0x177c2fd81a1033f 0x67e0f78837033e 0x290a0d0c4db0c61 0x260458741a38176) (w 0x83e2d38780834b 0x24642c7883305b9 0x20ac0f7883709a6 0x1294279419f833e)) (q (w 0x261424741ef88e2 0x67e0cf882c85bb 0xac220ac3671621 0x168c5ef449b84aa) (w 0xa244dc47bd8b22 0x1ffe26b8a8e8fbf 0x1b6a016c02d0f8d 0xec436c46db8762))) (q (q (w 0xec61d884f88db3 0xb227cc5df1291 0x3c442c47c7981a 0x20862568c32903f) (w 0x209a411c4a518a1 0x14dc5524825894a 0x20a629b8b2a904f 0x2f42415caf70059)) (q (w 0x102c016482d8bde 0x20be2f38b608817 0x299a418c34d188d 0x183445348338aaa) (w 0x20de29b8b08906b 0x2de2420c54715cd 0x17ac56d48598be2 0x229e0c689dc90e7)))) (q (q (q (w 0x2d6a03ec0d100f9 0x6544ee49578a76 0x22a62aa88a8936f 0x2d7a09dc53b0275) (w 0x132432a49b9886e 0x1d461c487508cab 0x23a24ffc5eb16dd 0x275250fc53f0a8a)) (q (w 0x3c59649d589ee 0x28f63b88ba89443 0x26fe53189bf0f95 0x28fe29b8beb13a9) (w 0x1df2521c72d1209 0x17d2531c5f51352 0x2c0c4e148ab9156 0xb4413482ff0162))) (q (q (w 0x196c4e8820305aa 0x76415a86d70d52 0x90416842ff833e 0x1aa432d82ff0406) (w 0x80a17fc1d9056a 0x14ec58282750c92 0x1932324c13b03b2 0x142c00c8b030162)) (q (w 0x1a944c0890b05aa 0x13dc1758871056a 0x270e0cf853b035e 0x196c17f801305a9) (w 0xbfe1758871056a 0xf2c302847d0b8d 0x101c2218af10c9a 0x142c28488bd002a)))))) (q (q (q (q (q (w 0x80c01a82ff0eaa 0x1bec3b189c3040a 0xbac43886b30c96 0x76429d852316ba) (w 0x6bc15a864909ee 0x19260cf813b0ae6 0x120e30484830b8d 0x181c1e58ad50b8d)) (q (w 0x110c3898aed0dee 0x11ec56846f7833e 0x182424185c70c82 0x110c12286490dee) (w 0x1d542858509080e 0x2d74175887105fe 0xd4101813b0ae6 0x76429d8523040a))) (q (q (w 0xb52122c19f09ee 0x273c2464483836a 0x76c02582048c93 0x22f60cf8bae8def) (w 0xc6c247898505b1 0x2616316862f0982 0x7340b380070289 0x136c3f341679582)) (q (w 0x270e2b489de839b 0x1f124e7ca71154d 0x22cc2854a67971a 0x1c944d187091506) (w 0x13dc23c89ef0e3e 0x29a622886329167 0x142a536c47309e5 0x1482547c2d517f6)))) (q (q (q (w 0x9a613582691412 0x13dc504c3ef0a3d 0x2a964768b32953f 0x163c5524ad189ae) (w 0x2b463068ad10c5a 0x2b6e005800501f9 0x128c07f83f51381 0x130c24649c1833e)) (q (w 0x194445e8ae78866 0x19cc06b4ae9833e 0x6e206bc19f0c82 0x3b4037423f847e) (w 0x17c45d8891480df 0x6640994af781e2 0x173c18c4b098952 0x43c08b80d6961f))) (q (q (w 0x242c3c54b2b8212 0x17d43c3877d0cb6 0x1c0c1fd4b2d819a 0x2d6e2ca862c9667) (w 0x2a4a52fc19f14bd 0x67c3e44a93833e 0x2b660cf8ad88f93 0xa320c19f0c81)) (q (w 0x67c3224003833e 0x2b560cf8ad48c8b 0x191a328c19f0ca1 0x67c3264647833e) (w 0x1ace0cf86b28c9b 0x192a357c19f0d5d 0x67c32c464b833e 0x8b60cf822c8cb3))))) (q (q (q (q (w 0x46a585c19f1615 0x67c4b0411b833e 0x2d260cf8b4892c3 0x2bca35ec19f0d79) (w 0x67c1bc4af3833e 0x2d7e0cf8bbe86f3 0x19e22c1c19f0b05 0x67c3d54679833e)) (q (w 0x27ee0cf89fa8f57 0x87a0cfc19f18ad 0x22e25b0c06903d6 0x1aca5b2c0db01ce) (w 0x2640b84b6f8c9a 0x23740d7884696f3 0x142422185869707 0x2e160d784f713aa))) (q (q (w 0x1acc34282771635 0x197a13bc64d0c8e 0x193434a465f8c82 0x178460741b7836e) (w 0x1abc34e81de9637 0x2c2c25d8c5c83bf 0x2f0a585c93f0e1e 0x11ac2d84ba789ee)) (q (w 0x19442194ba98b1e 0x29be1a08a6e975f 0x252449a845516cd 0x1eea5d8c34f0bd6) (w 0x2f0e3e18bbf822a 0x29a25e8c5890b71 0x6bc16a4a69889e 0x83e1078a2297d3)))) (q (q (q (w 0x2fae10f80230431 0x1fba4d8c5d51361 0x9840b44bfb818a 0x2834283426184c6) (w 0xfc44fd86d8941b 0x191433a4c0d87de 0x8bc11a835e8ceb 0x35e05880d6846b)) (q (w 0xbec17b81e513b1 0x2f9e1958be693b3 0x304619c3bd175d 0x11e448d848d01a2) (w 0x126261dc3f107d6 0x311e1eb80ef095a 0xf5c24c8021083d 0x4241c188808043))) (q (q (w 0x315e0f6853298a3 0x1df432d893f0da1 0x16c2368c5f50f0e 0x31762bc857b08e2) (w 0x15e42bf85e90c5d 0x319e02083fe98c3 0x2064440811511c5 0x23b2635c38318d3)) (q (w 0x152c2964c6d8a26 0x31c60d7820898df 0x29166138a450f0d 0x31ce44081151031) (w 0x2742630cc611201 0x15fc31c4c7583b2 0x81a635cc6b0af6 0x24ec4824c7783b2))))))) (q (q (q (q (q (q (w 0x3bc584493b954e 0x2cce3288b329613 0x31c263cc1af10d1 0x152c4648aa500b6) (w 0x10de21b85350aa6 0x31ee288892b0a1d 0x4a2240c4810e1d 0x37c0964c7d81ce)) (q (w 0x320606f83b498ff 0x15ec641c4750b61 0x17c446b4c858af2 0x15fc23b84790bba) (w 0x32141584c878afa 0x321663582370466 0x15e41dd83c118d9 0x238c081881898db))) (q (q (w 0x2bde15f8af69913 0x318618d832d18c1 0x318416885c50945 0x31e43eb8af710d2) (w 0x144f288d715ee 0x31ac44b83e907fe 0x1f5c47188ed109e 0x318631d890095ef)) (q (w 0x124405d82e50bd6 0x321c48a88d70782 0x69c0d78869057e 0x2bdc29981d10406) (w 0x24fc4878c890fae 0x1df43bd86a90cb6 0x15ec47185f50f0e 0x14d442782890afa)))) (q (q (q (w 0x23b444b85531192 0x32142a888fd0a96 0xe2c31c4af798d6 0x2bdc11c857b0afe) (w 0x155457bc23718d6 0x15fc2f4862c98f3 0x15ec5624c858af2 0x31e42964ac58afa)) (q (w 0xffc2be857b008a 0x15f42bd8c56990f 0x15ec63c853098af 0x14c4109852a8a63) (w 0x14c657b857d0af6 0x321c2a98ac518d1 0x1422298caf70a62 0x235a562c247049e))) (q (q (w 0x321457bc5f5183e 0x134c57b4c6991c6 0x14f447183ef18d2 0x18ec4808c5d1192) (w 0x14c447a8c6b112e 0x12d408187d695ef 0x23f447188190c02 0x26a43ac481995ee)) (q (w 0xadc15c8ad895ef 0xfe4328870298bb 0x31a61e089d487f3 0x206232fc65f00bd) (w 0xd9c31c4c798abe 0xbca643c57b0afe 0x1dec36b89a315fa 0x22040ec85f50f0e))))) (q (q (q (q (w 0x2bf6643853111ea 0x1baa604cc090be9 0x28c4542813100ca 0x11e446b85ed0952) (w 0x65c2be857f0946 0x243c3bd8c1680cb 0x238c1f78afd00ca 0x1f5a032c53111ea)) (q (w 0x232403286eb9912 0x31e442782b10aba 0x14d463582370466 0x2e8463040659032) (w 0x31ac44b8579150b 0x11e4618848e95fb 0x30c454288d69863 0x12cc03c87a90982))) (q (q (w 0x24fc64487d7032e 0x225c2bc85f50efa 0xac42b788e318d6 0x14c429a82370466) (w 0x2792542c5f318d6 0x235c2b588c907de 0x17d43bd890f15fa 0x238c40c8535150a)) (q (w 0x196032853111ea 0x21a4251872b18d1 0x295446b8b1f08f2 0x2a0447688e307de) (w 0xe2c2b4884f0ab6 0x15fc03288fd0c72 0x31ac11c82370af6 0x206429a853111ea)))) (q (q (q (w 0xe2e56c82028473 0x17ea395c3e91169 0x23f42f282390426 0x290447e481980ca) (w 0x279611c821300ca 0x23d46368af7154d 0x82c10981d10a62 0xcb42f088ed0472)) (q (w 0x31ac44b85df1202 0x23f42f188d7019a 0x1f5c40c886900ca 0x12c4464481993ca) (w 0x17ec03288fd1032 0x84c03288fd0c02 0x275a109c8e30472 0x2a044768c69141e))) (q (q (w 0x23d414485350ab6 0x23f411c81d10a62 0x2066109884f00ca 0x121a4f2c5411165) (w 0x206443485e5057e 0x15f42bf84af11ae 0x84c0fb81f90016 0x23f42988239046e)) (q (w 0x2a9c47141f780ca 0x1f5c52786a31346 0x156c54088ed03ee 0x74447a82890a6a) (w 0x8e4427806511fa 0xac464182130a62 0x15ec1198c6b0426 0x2a82032c579046e)))))) (q (q (q (q (q (w 0x16ca0fbc9d71472 0x84e03285790af6 0xe92119c1a705b1 0x1f5c27788e318a2) (w 0x18b403285fd096a 0x8de2ef857f0af2 0x21a211cc5510425 0xc6c3fc8791069a)) (q (w 0x27d41d384cd0e0e 0x16d442784f11166 0x1942bc857b0ad2 0x12d43eb82130a6a) (w 0xfbc52a88d70782 0x8dc480823911ea 0x17f425888c911c6 0x10341f788e2846f))) (q (q (w 0x1ecc3a9805b0e16 0x213c231847513aa 0x2a042b485b50782 0x14d403285790af6) (w 0x21a411c88f50426 0x295446b82370bca 0x8dc2ad88ec846f 0x15a442742378426)) (q (w 0x2c7c43442398426 0x242c1038c6903a2 0x102438687070d52 0x220452a88d70782) (w 0x1ecc02d829516aa 0x14d447183ef08ea 0x2a0411c8237112e 0x156c476855111ea)))) (q (q (q (w 0x15ec2da84630426 0xb4211bc0650af2 0xf042484239835e 0x15ec2bf8a1a8563) (w 0x121e15b82d0881b 0x13c606683c11351 0x14c61e084c316a5 0x8222becad90a45)) (q (w 0x119a351c1ab0522 0xf24285471b8e36 0xfdc41347d78362 0x75c32347f983b6) (w 0x41c32841d78d5e 0x134c642481981fe 0x10441f788f49103 0x1ecc14a805b086e))) (q (q (w 0x118c23884751192 0x15e42bd85b30b6a 0x173c17b441180ca 0x1ece07a8a2e886f) (w 0x15e42bd857f09d9 0x23f463085eb00ca 0x1baa276c897046e 0x15e42f5862d178e)) (q (w 0x24fc24780bb0afe 0x235c23c85f50efa 0x17ac31688810982 0x8dc47e85790afe) (w 0x8dc47e84ed18c2 0x139c2da44ed912e 0x10362068c7289cf 0x15ec27344ed89da))))) (q (q (q (q (w 0x22d2032c0650af2 0xfbc464857980f6 0x10444278c5711ea 0x243c38584a307d2) (w 0x1e1c3bd87850d52 0x220446b84790bea 0x318411b88fd0dd6 0x8dc47e8869112e)) (q (w 0x103403284ed18e6 0x14d4109406591c6 0x16ec290406580ca 0x8de0388c7c8427) (w 0x103613682750a41 0xb4410182b31689 0x812208c65b0d52 0xbfe0d784f705fe))) (q (q (w 0x81a276c0d50c8d 0x15ee1fd80350076 0x11e4251803901ad 0xb42fa877b121e) (w 0x1bae45e848c8aff 0x2bcc184c3090d85 0x161c30485070ee6 0x20643b384f71382)) (q (w 0x11e448780bd0196 0xf1c592848c909f 0x81c4278ad890d3 0x2f406581210d46) (w 0x8ac3588772909f 0x117c2d0422b8aee 0x20dc0ff8aa1104e 0x2c143b3876f15e2)))) (q (q (q (w 0x16041ad86328d63 0x31243f488bb0982 0x206435846e98dd2 0x31c3bd89a30dd2) (w 0x242c27b88690196 0x11e42fa877d127e 0x220626d8b688fd3 0x225e37e83cd15cd)) (q (w 0x207245dc35b124d 0x1304464c7dd131a 0x24fc23c848f0206 0x1dca46bc5f50efa) (w 0x80455048e38976 0x2702476c57315f2 0x3fc47ac0030456 0x1fe431d88d7098a))) (q (q (w 0x1dec4d1890f09ee 0x123c22083ab0592 0x24fc23c84910792 0x40c40a85f50efa) (w 0x23f6081880091af 0x11e447a48d791ae 0x1cf426748f5921e 0x11c421046bb8d76)) (q (w 0x24041f484a29203 0xeec3bd890f131b 0x1df449f84790922 0x133a4e0c5530bea) (w 0x15ee2bd89d7885a 0x5fc3818741183e 0x270402381231032 0xeac3c386a90d06)))))))) (q (q (q (q (q (q (q (w 0x11e424784910882 0x146c2fa877d127e 0x12441e483c10c76 0x17d43be893f08f2) (w 0x1c0c3a0857a9383 0x48c023898c8af7 0x1e1c3418553072e 0x12441dd877b121e)) (q (w 0x17d43be893f08f2 0x28b246bc8d71382 0x24fc23c84910782 0x235e46b85f50efa) (w 0x23f24c6c63b10a5 0x1aa442748d791ae 0x1ba447a84310f0e 0x1fe405e80c70c76))) (q (q (w 0x21a446b80cb1346 0x13dc3be893f1216 0x11e42fa877b0592 0x1fe602e8b968dd3) (w 0x235c374863b0fd1 0x17d43c2870b0ff2 0x9b419e83988dd3 0x1a8c10381e30452)) (q (w 0x1b7c34d811f0242 0x2f406386470c8a 0x1bc4083863b0196 0x9b62fa87870d52) (w 0xb2413681031011 0x207444087dc84db 0x4840818205034e 0x2ec2fa87870d52)))) (q (q (q (w 0x15d411546df818e 0x1a6c0f186de8fd3 0xa2c05e80cb0c8a 0x1b7e31d826d020e) (w 0x22b444e840b162d 0x9b414486df1056 0x1ba42fa87850e16 0x2f744c6426d91ae)) (q (w 0x9b446b80c70fc2 0x43c2b98bae84db 0x424136440b8276 0x1b7e1a7895084db) (w 0xc262df83090579 0x1ba63f28aa90fcd 0xc2630283090ee5 0x1fe62f58931100d))) (q (q (w 0x21ca182c3050579 0x2aa44024809869e 0x9b6081826d100e 0x814104826703c5) (w 0x213e5ee87e49057 0x57a136c10904d9 0xb7c560819517c6 0x57e03284ff069a)) (q (w 0x1dcc0dc82250579 0x1a6c34a84bb1056 0x1b6402e83eb16be 0x206445e86450c9a) (w 0xeb408380ff0212 0x2276220890f0946 0x1f92456c55d17a1 0x82246bc87b1882))))) (q (q (q (q (w 0x5400d8b07072e 0xeb41f788bd11eb 0xc3f4889c9263 0xeb408380ff0212) (w 0x24c244ec90f0946 0x23d444e49318882 0x123c24885ff1262 0x1e1c35486830592)) (q (w 0x11e4251877d127e 0x3fc2fa877b121e 0x13044af48f5820e 0x81c11181e29263) (w 0x2546415823f0372 0x88c123837b0731 0xdee11f81b9044a 0x20724c6cbdd0fb9))) (q (q (w 0x31c403898d0c76 0x23d6081826d11ea 0xa244c6c34f074d 0x6c583820902e6) (w 0xfbc45e89c1802a 0x3fc3c386a90d06 0x243c25183ad020e 0x123c24884410ef6)) (q (w 0x17d43be893f08f2 0x283c4e0889c941f 0x1e1c35486830592 0x11e424784910ef6) (w 0x27062fa877d127e 0x3fc44e83ef1179 0x243c25183ad020e 0xe74374489d8882)))) (q (q (q (w 0x1a84415439d871a 0x207448d839c941f 0x2c1c10481730512 0x270444e80150036) (w 0x1a0c164848f0922 0x1df449f87870d52 0x1dec23c81030212 0x2bd4402439d8bea)) (q (w 0x286e0d382de9383 0x26c04f81910745 0x81410482670512 0x1ba4570834d1436) (w 0x1324246843d088a 0xfd44e0881d15d2 0x1a543f4895107de 0x1934001866b0d36))) (q (q (w 0x32c08f81210c8a 0xe341ce80bb018e 0x41c08183ad11ea 0x11e4251810901fe) (w 0x19c4354826d0592 0x243c3be893f0f0e 0x225204dc5f50ef6 0x1a544a8409f8c76)) (q (w 0x47e322864d0d36 0x76463b823f0409 0x4863268b330d2a 0x22120c8c55d1201) (w 0x8fc103426d926a 0x235c442439d840a 0x5420388bc8cd7 0x26e04d88fc91af)))))) (q (q (q (q (q (w 0xb6415b8ac50675 0x2e1247ac857035e 0x200c0d782d90652 0x2ccc27b877311ea) (w 0x1b8c267842d0976 0xb6247ac3ad0c9a 0x270659681af0c4a 0xf0447a8a1b9006)) (q (w 0x40c083890b0cb6 0x24fc24784910882 0x20643b387410efa 0x243c23c84a3075a) (w 0x17d43c380ff0ef6 0xd244984a2f828e 0x19413288911136 0x2a062c48a989263))) (q (q (w 0x74417c887b110a 0x1acc4988b49149e 0x12ec3b982b3056e 0xeec26084cf0862) (w 0x1b6c0a388190e82 0x20ac0d481a70c9a 0x191434d88bd07de 0xeb408380ff11ae)) (q (w 0x424220890f0946 0x24fc248848f113a 0x1dec3c386a90efa 0x2d7a498c4790bea) (w 0xfac49884c3013e 0x41c07f8a2f117a 0x1dec48784a3075a 0x11e424784910882)))) (q (q (q (w 0x27e2fa877d127e 0x242c59988ed0865 0xeb43bd89a30efa 0x6bc19582d891db) (w 0x23d440388031263 0x1104081890b0cb6 0x1d9c3a08107091e 0x243c25183ad1032)) (q (w 0xf043c380ff0ef6 0x1df449f84790922 0x27043f148f58bea 0x1e1c32d88f51236) (w 0x1df449f8479091e 0x2d7a47ac09f0bea 0xeb4262817f112a 0x1f7423c84a307d6))) (q (q (w 0x23d446b88bd0246 0x3fc3c38683013e 0x128c1d68103020e 0x1244220877b121e) (w 0x1df449f8479091e 0x8b4370409f8bea 0xb6415b82410676 0x8b644a8857142a)) (q (w 0x215c116815105b1 0x123c3c3865b072e 0x17d43be893f08f2 0x188c16c422d84ce) (w 0x200a47ac8570dc3 0x8b447a839105b2 0x6c58382050412 0x123c248809f002a))))) (q (q (q (q (w 0x196c354868308f2 0x17d43be893f0f0e 0x334401409f8206 0x26c081809f045b) (w 0xe460078776813f 0x161a47ac1031005 0x270616c824f849e 0x196c47a8b2d035e)) (q (w 0xeb440c87670f0e 0x11043bd890f0946 0x24fc23c848f0922 0x282517c5f50efa) (w 0x1acc146820704de 0x10c425d8773056e 0x2862678087030e 0x13140c3c81716bd))) (q (q (w 0x1b6c41581a90142 0x48c1f7840507d6 0x28bc44e88d7117a 0x1e1c33886a90d06) (w 0x19341c681030212 0x1a6c34788190e82 0x3fc32086650c8a 0x1dec48784a3075a)) (q (w 0x123c2488441020e 0x17d43be893f08f2 0x22f41f581868143 0x110405084c31436) (w 0x1e1c32d848f0922 0x41c07f877d127e 0x11e425183ad0206 0x8b42fa877b121e)))) (q (q (q (w 0x10c426740a18206 0x1b8c3258719020f 0x544120833b0dba 0x200c50a82d9056e) (w 0x1b844014151871a 0x814104826702a2 0x123c24884410036 0x2840658051160e)) (q (w 0x1a0c23c8103013e 0x24fc3c3865b0d52 0x26e04d85f50efa 0x27e004800d0721) (w 0x28619481b305b1 0x23f20a8c5531201 0xb9c3a3409b8136 0x4ac0b4806b1582))) (q (q (w 0x3a42f586df003e 0x1f9c44d8947031e 0x434403401f9116 0x1ee45ee87da8257) (w 0x3a444041878f82 0x69c116c7ed119a 0x161c0b988370f52 0x1ac411283010732)) (q (w 0x19443b28305057a 0x13dc3b980b50c9a 0x22ec3ee42bd9346 0x2322180c5eb05cf) (w 0xb415e8b33021a 0x128c01c84410982 0x8b215ec187121e 0xcf41cc81730f52))))))) (q (q (q (q (q (q (w 0x2d2410181a70356 0x7643b982ed0576 0x193459986e309ee 0xb400f82bd021e) (w 0x243c25180390982 0xe4200fc18709fe 0x13cc53f8c1b0012 0x21b43f184b3031e)) (q (w 0x130c0c3801f13ee 0x11e421684bb098a 0x1aa4378877b0136 0x13fc26085f50f0e) (w 0x7e03283c10792 0x2f0a116c10d0f75 0xfd43e985a917be 0x271411686510866))) (q (q (w 0xb42f58937124e 0x19423c84a30072 0x10cc1168650857b 0x18e2182c039005a) (w 0x14ac4f485d11326 0x1f0c23885530b46 0x24fc24883c10f96 0x1f4c23c85f50efa)) (q (w 0xc141fa8bbf00ca 0x128c1f484410136 0x7c1e4877b121e 0x1df449f848f0922) (w 0xe62182c4790bea 0x2a8441b817303fe 0x20342d085870f52 0x894114831f060e)))) (q (q (q (w 0x13dc40387731616 0x2d408683fb099e 0x1c0439c87630ed6 0x1c4c35b86b90ca2) (w 0x1e1c378802d0866 0x1104260877b1346 0xf041e48039091e 0x17d43be893f0922)) (q (w 0x24dc55141ff88f2 0xcf6032889b10de 0x10721c8c0651545 0x19962a9840588e2) (w 0x27e443e868f8966 0x1b8649b83910dbf 0x183449b897b16d9 0xeec37046e38982))) (q (q (w 0x5345a483988dc3 0x133c0bc8171026e 0x193432083670e72 0x221440e810d120e) (w 0x26c016833d0dc2 0x13043c3868d0de2 0x128c01c83e90882 0x11e42fa877b121e)) (q (w 0x53600f83c909fe 0x11c420e85531029 0xeec370c80d0966 0xfa40a681150782) (w 0xc140ff83f508c2 0x24fc2478491003e 0x243c251809b0efa 0x53623c85f50ef6))))) (q (q (q (q (w 0xfa41fa866510c9 0x1944086880283ff 0x27dc25981ff0866 0x26c016814d03ff) (w 0x128c01c84410776 0xf2427f877b121e 0x24fc2478491003e 0xc1423c85f50efa)) (q (w 0x2d430a8772829b 0x13dc1fa84330ca2 0x63c3fa47018072 0x1c6625987a90cca) (w 0x3a43b1c35715a5 0x21d43f68391031e 0xb423c87010e32 0x13042fa877b0136))) (q (q (w 0x13fc1f484410776 0x1b82380c3c10792 0x43c328843307ea 0x26c0168701022a) (w 0xe41f484410776 0x17d43bd890f0946 0x7fc1e083c908f2 0x11041dd809b005a)) (q (w 0x1dec48784a30072 0xf2427f84790bea 0xc140a6891b003e 0x1df449f8491091e) (w 0x2d9a00fc4790bea 0x20243ed414d8b1e 0x1d220ffc4ff0f82 0x4b409880dd00d6)))) (q (q (q (w 0x202455f84b31712 0x1ea2182c4ff0332 0x7fc18289f71332 0x7fe1c684ff0136) (w 0x1f04182caa91785 0x3a41a68ad28e03 0x1ba408a87dc8e33 0x1c661c681990e32)) (q (w 0x3c08a88a70ed1 0x11a400688030012 0x26643f184b309e6 0x246c380871913ee) (w 0x26c00f838d03fe 0x124427f848f0982 0x11e42fa877d127e 0x102c599401f80ca))) (q (q (w 0x1dcc05a80030456 0x15dc21784310aea 0xb41e483c1003e 0x124422089a30136) (w 0xe43be893f091e 0x17d43bd890f0946 0x1a744a8401f88f2 0x7fe35b87130d26)) (q (w 0x1f4426089170fb5 0xb411688bc8457 0x43c4a844318072 0x10cc34b86a10ca2) (w 0xfac20383ef0e33 0x10c601c802d0862 0x15742dc858b16cd 0xa2414a879f08e6)))))) (q (q (q (q (q (w 0x5400d87cb0412 0x8ac26184310786 0x243c25187870d52 0x123c24884410ef6) (w 0x11e42fa877d127e 0xc143e2422b8fa2 0x22f2115c7c10456 0x3a44c7412b8256)) (q (w 0x1dcc177839c860b 0x193436c86950863 0xc14437810f0ca2 0x11e425d84c50fce) (w 0x101c1f7871910ae 0x110444d812b07d6 0x1a844a8412b8072 0x1a861d886d90d26))) (q (q (w 0xfd44e484c505cd 0xb9e2f584410982 0x182c1bd822915b9 0x1dcc37182950302) (w 0x254436d842d00be 0x2d423c82e707f6 0x43440e88030df6 0xb401c88bd021e)) (q (w 0x1bd437986990dca 0xf3437e86630d2e 0x12ec0ff42298882 0x47c05a86a10ee6) (w 0x1a5425d843083ff 0x193421982e78db2 0xfbc0ff810f0ca2 0x4ac11483eb080e)))) (q (q (q (w 0xe4220802d08f2 0x201c08a833c8257 0xbe433541ff90ae 0x21b448b88628453) (w 0x1dcc159822886f7 0x5c2114c4bb098a 0x2640bc8a5f06d6 0x19dc33784cf0232)) (q (w 0x1c4c21989610e72 0x1b6204cc02d0d6e 0xfee102851d141e 0x5e41b5813702e1) (w 0x196432784cf0232 0x20ac34d869f0e2e 0x8a404c846107ea 0x99c01c847907f6))) (q (q (w 0xa4414a820503a2 0x76437040998412 0x7fc1bd8099022a 0xf0c00a801b040a) (w 0x1aa4378812b0002 0xeec26087870d1a 0x243c25183e90882 0x623c85f50ef6)) (q (w 0x3a404cc2bf1565 0x2244374886f0bde 0x46631d806510ae 0xfbc0ec89c71179) (w 0xfac5d7412b91ae 0x4ac37081ff8786 0x130c08c8115021e 0x1aa401680011236))))) (q (q (q (w 0x124422083bb0f0e 0xfa43be893f091e 0x1dec48784a30072 0x7c11584790bea) (w 0x193417340018136 0x11e41e181ff0ca2 0xe4087812b11ae 0x2aa413641198882)) (q (w 0x4ac62a88548257 0x20743fc88028257 0x8fc3498641021a 0xb410382050036) (w 0x24d440142298072 0x8a446b810d103a 0x1304016812b03a2 0x8a61c680390882))) (q (w 0x200c0cc898d1039 0x6c104828904db 0x43c08c88d7117a 0x1aa40168229022a) (w 0x128c01c84410f0e 0x11e42fa877b121e 0x453 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,31904879643264924308919034015564242964),(1,1805979735667294212),(4,15705145477),(6,15705145479),(7,15705145491),(8,702641815212294172),(14,130868728892618215167950853),(15,3407744426338785637392811991310356),(16,66498890031625530464845957),(20,4624934147632914851794182187778205),(22,548888),(50,235),(55,7969808679346279424133),(62,2048751176628746425861783922286597),(71,66498483964537087500370053),(76,1099006964221255828),(77,6198651001501764984857),(79,128656552132660),(80,11363649248705133256724),(83,55314924080981030422544519),(86,792717656788680840),(89,1270064574955225115),(107,19949194611139032291262468),(131,12839492380485755699228),(140,2531904136690197289203005127805342885820052315792742973481),(141,25994340335143130677428228),(143,3300651863796856685990537217635618789364121604),(144,221502997016559089918075834167429225614762821153767428),(149,8117436678428072263732),(157,13208364209366676987945),(160,810740302977540228),(166,139104126959640),(168,1040442028130336904),(175,7121258456353955020901),(178,66497856892333821558669452),(179,4624934140076242909375426030968980),(195,684615316571127832),(200,1031434828875595912),(207,2150150839503328814783444000325636),(208,1139548161054310557),(209,990910679572062229),(210,20737630312),(219,247607956756593339174915981316),(220,10773348927599370608644),(226,99517413433477),(230,1139532214645030940),(235,17613609726801645310645872814238875652),(239,262460819745340580137078677510),(240,10847144907794660253702),(241,10847144912193109417990),(247,120960574890144),(251,272378244514577812723161440294),(255,144294679154210597108698960016868626284550),(263,1139539361538752701),(265,13208422760010325221414),(276,144433722786708396113239574522469560738833380621492248),(277,206911785811559772379913462105002677043220),(278,83568722378771),(281,1387199398966370324),(282,864795044384989340),(283,761196308493181061),(284,11363649245956354228265),(287,10773348927599706152964),(290,59488956659663841706005026728650768388),(295,1639378441399271485),(296,130870204740245898366582796),(304,8744747577974843482260),(308,886458763716739078921877053478),(310,7121235930107265581086),(313,1396146124410445839),(315,214020748107309767399000198071403884530558459881504772),(316,130870278536229392593764366),(344,12544240880419607224340),(350,3813771831261501923516892014708203789253541892),(352,9003038032051945513128),(366,1391662868097286164),(367,103366241058964),(372,1139516820744831124),(383,589428548463732511108972005697780283940902),(384,1139531664150741020),(386,1139511323186667673),(388,68629589685390789112046723528302952466),(389,1270082716897075218),(390,130870721258093759498174490),(396,127005875388585),(414,8117432183074782183478),(415,1053948428361834670),(416,1053948428361777309),(418,1053946228801650845),(420,1139539361270186141),(428,127005875388591),(432,1135012671898681519),(434,1135011022027219100),(444,32038895686789422668677150),(445,990890882390327348),(447,128655814025388),(453,3300654586388159899674493626128887334977028100),(456,12282405036),(462,6004316231099598000573751083728900),(468,80273342496835),(472,213861857525859),(473,108311694327940),(474,109411205955716),(475,116008275722372),(476,124804368744580),(479,107599010100150317097787465),(485,11953868503918762827780),(486,11953940561512800755716),(496,954875284611965060),(497,1053967670822109381),(498,1026937276696404100),(499,1031424932129874068),(508,212949263467218831024366600196),(510,70126220906302428157116551),(511,13423403142),(512,15436669062),(514,1044953874296258756),(517,3991973603655482048055875720232058106662666244),(518,13208337187768711503919),(520,8782753830908295178455355725520932),(522,16980435007),(523,117111478821021),(525,104466155495590),(537,15053020595190753755202),(538,112709740839044),(539,16443228343),(540,16711590041),(553,7969952822025367494789),(576,15385134050510213890067),(577,11363649242107861958661),(579,1387141674538803236),(588,990910679573102740),(589,7084401001952498221200),(592,9335115471769868869780),(597,16711852233),(599,16711852185),(606,10404369007379187195922),(607,15385134047211947704346),(623,139102516682909),(627,130857723175088),(630,119989023840511190087385094),(632,126034243319974085320417305),(636,139104932954300),(638,15436906723),(640,124826092371712337643085874),(649,1062977070777794724),(652,127005606879398),(658,108202919607636519171989542),(659,9224421502574499651762),(660,2040039),(664,12544348975607361216585),(688,16711983305),(690,73753182891143743537709225),(694,136903694819497),(700,972888033719558297),(701,4549754935427825069846881310641578529901584412),(702,3991977687542609296293890848450006720660520964),(703,2454429079867296237708086993920004),(705,3456759802610970310560007358970267057571020804),(707,1639378441399271468),(716,76171108339870595208839340),(719,201218077802574),(720,201218077605934),(726,1139544861848379582),(739,1945622115810689074),(767,105558955261977),(793,139104060407996),(794,11363577188362450542617),(800,1751936540138848260),(801,3481897),(802,1769950938648330244),(803,1787965337157812228),(804,257519336601526065335468851208),(805,1751958533056086060),(806,1823994134176776196),(808,1842008532686258180),(809,945855437886095507),(810,15385147564608570695757),(811,3514653),(813,3547445),(814,8412616103304641421340),(815,178283313818643190094904737796),(818,1040450274668888260),(820,3350797),(824,3547409),(826,19949268407122526182883332),(828,51177164312283063796289460847652306950),(829,139104663568468),(832,4464580457792821952520),(833,3547417),(835,1866192158128120523177374324523020),(836,139104663273524),(837,3547421),(838,3547423),(839,1040442028130336921),(846,3252519),(849,89464348029149190027550728),(851,139102985756733),(852,3547433),(853,126034501461787381667758092),(854,126941269622481847775969294),(855,1783483730447679532),(856,67797889194714520402310277521419411497),(857,1819512527466643500),(858,124826092160020613624643610),(859,14352044320389790793794),(860,14499618272979467206722),(861,307041169708493860410606764060),(862,32038895664264827462058000),(864,14942340130748496445506),(865,15237560094622271291418),(867,2531609),(868,3121461),(871,12581062294478367522841),(872,36573843380487762640928788),(875,3547447),(876,224307217989731),(877,222108194734179),(879,4624879673132218332315316969316406),(884,815237298756435996),(885,462800636228615779887016488839898437042180),(888,3547457),(891,89464348038143194538647559),(892,3285317),(895,3187055),(896,869278296805113880),(900,3481929),(901,3514697),(903,1878068121400131634),(904,1837536825943212090),(905,14610298737421724516418),(906,1819522427433730106),(909,32039854998555396720312336),(912,37782732284096247601995805),(913,12581242475300793319484),(915,309515538334606165947242061853),(917,972888031773130823),(920,3514711),(922,139104597156028),(923,80273342496875),(925,756685010740740136),(927,1026900988382969956),(929,900800198816596040),(930,954843394345042004),(931,864771401797632064),(932,1134987379439861884),(933,80273342496854),(935,9224471039422762541239),(936,127006546518191),(939,13245230659421577183240),(941,3449191),(942,3481959),(945,564567155512712779746717704340),(948,819735405523927094),(950,1035908187637710950),(952,1035937873579024425),(953,1860053722890649650),(954,684627416702812184),(955,810728206269186100),(956,657604719426961424),(959,28253823080),(960,1139539361538744494),(961,4464580466589988864008),(964,76473192193778621430956192),(965,881506399244266231986032812052),(966,139102718173332),(967,107598382910851808959569961),(968,126034354072493372836585513),(969,3416445),(970,1134992872366907445),(971,130857723297873),(972,1026930674324283433),(977,905316444572688532),(980,120959769247897),(981,51177427936563469212387987540404125700),(985,8449599696438547423365),(990,1139541013557993655),(995,186922681524277),(996,51177427936563469212387987541813526534),(1003,107598235323386772274356229),(1007,1139516819134160945),(1012,124836348752399673659392018),(1013,8449581680390435315848),(1023,1139529466739392672),(1029,80273342496798),(1039,815235655193903188),(1040,1031441426146336915),(1041,124808865620169),(1042,125908377215112),(1043,13208413748962578186278),(1044,1612355193965158407),(1045,6004321182859828938078344638955526),(1046,1031424932129906845),(1047,139103590383803),(1048,8117436686676624883865),(1049,127006881996969),(1050,1130509071734243476),(1051,544994935452770340),(1055,14228750420),(1056,99135643833552435346219033),(1063,1139510773430009884),(1068,8634035592734449189021),(1069,16644669560),(1076,881516070503235683983752314957),(1080,1491011),(1081,9335079442970970595496),(1091,1053948428160475305),(1092,626466878999079603339101806748),(1099,4549814825290597214354594864633513172867235844),(1103,130857454837965),(1105,9335178535360200933549),(1107,1053948427958984857),(1108,76473266007797407371567261),(1109,4464580473187864035348),(1110,1139536613766406320),(1111,128655142830252),(1112,16980582631),(1113,2109625644956638050465994297081897),(1114,972888033719558280),(1116,1116972980930379896),(1118,247610980104290664207699984388),(1131,247610980067397176060280905734),(1137,15237452008780970213426),(1142,305336283823982144756312752356105744825891931329445892),(1146,98961885397017),(1150,92364815532057),(1154,1540287703248683081),(1155,12752183477),(1156,6383316631413488566420),(1157,3416421),(1158,9002880402216092672153),(1159,3383639),(1160,139100503294127),(1161,9335115479466718453917),(1162,959366238378950809),(1163,16980418780),(1164,139104060408021),(1165,12544348967910376710164),(1166,16980025517),(1167,11363464594523139842073),(1168,13208364209916567396422),(1169,119307280253000),(1170,119305065267224),(1171,139104597278908),(1172,990909030104211609),(1173,887308094182588581),(1174,2793793),(1175,977373488384475176),(1176,93091014645392451370721300),(1177,139102986404021),(1178,139102986444981),(1179,139102986346669),(1180,119307279974472),(1181,3800484190580791386150),(1182,16779108542),(1183,3416405),(1184,11400380605617169367072),(1185,16980582616),(1186,9002984002601856114889),(1187,977386682523910208),(1188,139104597409980),(1189,869283249036443676),(1190,160950945671151468505186172948),(1191,16711876809),(1193,8117540287063462060180),(1194,106115489931424),(1195,31133566403654604560826376),(1196,977366891314610204),(1197,1387138925356941332),(1198,136905640345652),(1199,139103590645948),(1200,262470492037476332793191841836),(1201,100617260703879),(1202,1103491867922202676),(1203,1098995419684708499),(1204,106115624304809),(1205,846776247359185044),(1206,129757942775983),(1207,1139538264442929327),(1208,1139548159443738805),(1209,8486403092793753395252),(1210,8560185559446818193543),(1211,104465886945415),(1212,129757943226544),(1213,139104999612573),(1214,76473561155696537263022254),(1215,1053947328648847525),(1216,3416373),(1217,139101979771037),(1218,5132068673496697549942326563209236),(1219,25692699239112873404039188),(1220,12581165904211053658180),(1221,257522057164249056065618214932),(1222,1139516820744962208),(1224,104465886994601),(1225,128655679742124),(1226,128150748948012475185659933),(1227,3514709),(1228,810736453880905780),(1229,88520954396736),(1230,139102986403949),(1231,22885113960),(1232,129757875667113),(1233,3383655),(1234,2941285),(1235,13171443699621292458022),(1236,15384967400829514850324),(1237,16980287676),(1238,1071984268623323333),(1239,1053961074020753568),(1240,139104060407987),(1241,106115624149152),(1242,1139538263033618601),(1243,128655813959837),(1244,127007351972033),(1245,8560320698775009566884),(1246,8560262144832491298952),(1247,900803498021822473),(1248,901313440463150630997365915668),(1249,16980582569),(1250,1139539361270243502),(1252,2150183033198643116711202311913476),(1253,1121496924677243028),(1254,16712007893),(1255,12581143384562709635110),(1256,1396149973036736550),(1257,62871706505693199774892168),(1258,107598235332395619655786537),(1259,12839492372788234780700),(1260,1053946778691666089),(1261,107598124629397786098835497),(1262,1053948427959009437),(1263,16980582632),(1264,8412616123095850721344),(1265,1040457421293019305),(1266,255046176864326375480163336233),(1267,1071984268019105965),(1268,130857454665901),(1269,76171108339870595209101516),(1270,16845750444),(1271,12544240884268099321929),(1272,810733700538114069),(1273,16712007861),(1274,99135643779503741924089881),(1275,8412616116498780954676),(1276,8412616117598292582454),(1277,15089819494550180372486),(1278,1098981675453816996),(1279,139103925969077),(1280,15975348768584749072392),(1281,8634116660276118233255),(1282,1026930671908069381),(1283,9003042535651304448173),(1284,108202919607636519910301769),(1285,7084401004151520624668),(1286,267426484283635815526437519368),(1288,9298185943824139755625),(1289,1098977826827509908),(1291,257517220870620737397615394824),(1292,27808430103891370167140360),(1294,15975263202941212065817),(1295,1035953266741813289),(1296,128656552272037),(1297,16980492478),(1298,100061397041177),(1299,8560320698775009263749),(1300,89464237222577360865640456),(1301,62870636653085369849487502),(1302,109957001838617),(1304,9224471039422963835027),(1305,8523260544995784310824),(1306,12544348966810663952413),(1307,267426484283608800526548410404),(1308,2941225),(1309,9298023808193998979227),(1310,1035937876733272169),(1311,4464575992129231691817),(1312,16712007833),(1313,1873554075674099785),(1314,36573843420999817516859428),(1315,1044962122310688903),(1316,1053969318680010888),(1317,130857454641328),(1318,1368207),(1319,89464347903039054343880729),(1320,6715317451105014849557),(1321,12544348967910376710169),(1322,2040021),(1323,16712106213),(1324,1040457420756091049),(1325,128655813943456),(1326,12544348966810663755796),(1328,16712106215),(1329,36573843348953219870400532),(1330,116554071703577),(1331,1139547607807819800),(1332,139101979844796),(1333,841868142865338988141386137620),(1334,990910678767501457),(1335,1053948427489362077),(1336,2941269),(1337,1044953874296242312),(1338,2040009),(1339,16711999704),(1340,972869339471618183),(1341,1053948427959181472),(1342,990910679036272800),(1343,1139529466739499168),(1344,1139536614571671716),(1345,3481957),(1347,16711999641),(1348,139105000005820),(1349,127008962560166),(1350,124806717800596),(1351,257522057164172478927826354196),(1352,130857253281968),(1353,3166850113202627131669033295454382120826470417),(1354,134706147893431),(1355,127005875388551),(1356,9335115476717939490980),(1357,1031423832416788613),(1358,12282405039),(1359,108202919607636520111628361),(1360,13208364209916567396390),(1362,15302492260),(1363,13208332683068834390054),(1364,12953510069),(1365,1139539361270259893),(1366,130854635815084),(1367,16711876789),(1368,1040450274668888200),(1370,12953510066),(1371,1139539361538695328),(1372,13873086560494963662889),(1373,138550679928919),(1374,126456051843159),(1375,9298185943824139460677),(1377,1121499673590669476),(1379,127008761110697),(1380,106114684674208),(1381,869295345209041056),(1382,9003002017000365129797),(1383,13135149190774271000612),(1384,139104597344356),(1386,262468981064678267941168398340),(1387,102762421323924269040902169),(1388,2150190453584585897409895756611588),(1389,954862087519248519),(1391,139100838273117),(1392,106115690315806),(1393,1139544860908814523),(1394,13691781184),(1397,139104127295679),(1398,37480722203628425615786028),(1399,107598382910851807147368453),(1402,1139516820879220884),(1404,1603340298196131876),(1405,1139542110049312935),(1407,11437229051170506792998),(1408,869295345343258793),(1409,1612345848116297735),(1410,13208337187768912715823),(1412,959372833770766469),(1414,106115490046128),(1415,134705678049449),(1416,16980435134),(1417,1396220891536703526),(1418,127558852673712),(1420,13134568226422474448964),(1421,16711983273),(1422,106115154387104),(1423,12282405030),(1424,13134550210374026240036),(1425,9335043396581295685780),(1427,134702322122836),(1428,869295345342267422),(1429,26296571794562482897592324),(1431,1040435979809603759),(1432,89464347758918367367462917),(1433,252563344724350999821138575364),(1434,89464348029139843910148101),(1435,76170185763930494244798588),(1436,257506036793989633953746812936),(1437,127558852591782),(1438,128655813984433),(1439,386605299826214757733571640212996665507844),(1440,1603340298196131908),(1441,761196308224704647),(1442,104465887019047),(1443,869299194305028256),(1444,14905446628855839596585),(1445,1044962122311065775),(1446,1671254),(1447,10921224649951181832200),(1448,1022575348081833135469223976981),(1449,1531274456948449348),(1451,126035128849273411609174061),(1452,130857588760753),(1453,9335178535359664062637),(1454,13208332683068297371689),(1456,8560113505701406646407),(1457,76473745623141672069537960),(1458,9150292209824074612856),(1459,13691453464),(1461,8486326530506415734918),(1463,262463237744553761983627837444),(1464,1130537659036631188),(1465,15385071003414905503812),(1466,73752444949314404689027219),(1467,16980287693),(1468,47525377293041114583293504812870664198),(1469,604183655728356383366185123981),(1470,5771812889),(1471,13208337187768711651407),(1472,215511728767022),(1473,1026913079789002789),(1474,7383678546517717019819654160678953),(1475,855784546461147305),(1477,1139548161054310561),(1478,16980582553),(1479,139105000005852),(1480,16712106137),(1481,15827720793143261036564),(1482,128658364178609),(1484,1044961021591658672),(1485,16711983320),(1486,16711983257),(1487,7969817696441138839687),(1488,16980476117),(1489,139102986404013),(1490,7785431306752970793092),(1491,257522661737839327822798422036),(1492,1139541563179376841),(1493,127558852845766),(1494,73753035317174659844440212),(1495,262470492037476332790507159556),(1496,1139516820744765464),(1497,73752887527039391577047172),(1498,9003056068993060610221),(1499,9003074085041173471396),(1500,13208620914545437368393),(1501,2040037),(1502,37480722203628425615786021),(1503,83568722632728),(1504,16712106185),(1505,100065759387672),(1506,31133566480230643780583444),(1508,1035925232349929606),(1509,139104060350652),(1510,129757942980784),(1511,267426484283635822124312592404),(1513,1031423832416821381),(1514,1387141674270367764),(1515,1535760461839351828),(1516,27649843304),(1517,8117540287063193264261),(1519,1139541563313414316),(1520,126035018141776923609833493),(1521,70729281737444505093890196),(1522,118760209064084),(1523,11363577191111095369757),(1524,11363649242107862130708),(1525,1044931881915957381),(1526,70126147096801536703266948),(1527,1031424932129833108),(1528,1044961020786090148),(1529,8449581680390569533588),(1530,139103590424749),(1531,1139548161054572749),(1532,76473782561669116780339374),(1533,7822122094977765023765),(1534,136902150922388),(1535,36875853429412795251048468),(1536,9002984002601856114836),(1537,972888031773327513),(1538,108504818881517118028062745),(1539,972894631259308180),(1540,544992735355617350),(1541,120960776249504),(1542,2028486098790218399601680219283477),(1543,16712106153),(1544,16711590057),(1545,11363487112521276694548),(1546,11363757329598631878676),(1547,206716306792489),(1548,110512261300377),(1550,1139516820744904864),(1552,16040517810),(1553,8449599694788474871961),(1554,8560325196876743254212),(1555,206716307021865),(1556,9003002018649833898131),(1557,129757943226576),(1558,1053948427489345696),(1559,1053948427824922784),(1560,841864514611965006009848225877),(1561,17614096571487847391846150224063021060),(1562,25692699239116721896177684),(1563,16711876777),(1564,8560140525649903517832),(1565,462804790350073675779050220645598882185245),(1566,16980418748),(1567,16980582601),(1569,9150634525732254580777),(1570,7969898751338826858631),(1571,990909029500002437),(1573,12282282131),(1574,12752216247),(1575,9002826357370961207429),(1577,136902687924377),(1580,12027736547755672788998),(1581,1139529467276443844),(1582,2150190453584401461496005454520324),(1583,107598235323386772274618404),(1585,4464580490782197825556),(1586,10330361346455935025169),(1587,13423403145),(1588,881444743842984925567394422825),(1591,1071983720276967590),(1592,89464348029142593159110664),(1594,11437445230550093045801),(1595,89464348038150891925479432),(1597,604186074354943536044875022504),(1599,972894628239057043),(1600,7859209275848755560580)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756145,get4 s2756145 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756145 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a4418834d17c5 0x1941c686e9031e 0x21544db87e285cf 0x30ba173c06505ce) (w 0xfee40180650332 0x22f400d82090512 0xb9c08a810f0232 0x13043c386a9005a)) (q (w 0x243c25180390882 0x26c23c85f50ef6 0x235c08782e68233 0x4114891b0232) (w 0x130404d802d0456 0x24fc24784910882 0x243c25180390efa 0x7c23c85f50ef6))) (q (q (w 0x245c31d88fe8003 0x24fc24784c10233 0x8a623c85f50efa 0xb841d0860f12fd) (w 0x23fc1a78971131a 0x66448687f714ba 0x17bc1598229112a 0x1f5443388eb0ee6)) (q (w 0x7c00085770aea 0x24fc24784c10136 0x11e42fa877b0efa 0xc14437400180ca) (w 0x258200fc89b0fce 0x1f6a114c3f503aa 0x1f12115c7c11762 0xe0411d401f803e)))) (q (q (q (w 0xc1603282f706fa 0x34426284cb175d 0x14760098b308863 0x182e00980170411) (w 0xbe40098017169d 0x21bc26682bf0afe 0x1e1c35484c1067a 0x454403464f8bea)) (q (w 0x213a327c64f0cb3 0x2c7c4424663963e 0x104a337c63b0cd7 0x19ba33bc3eb0e36) (w 0x5c10281d10cc6 0x1e1c354857f0026 0x28c02f46638bea 0xdac0f18b49040e))) (q (q (w 0xfac1fa817106e2 0x1fa4218845b08c2 0x193400186610d36 0x54c0a586750c8a) (w 0xb433180d1029e 0x19c434686a90162 0x243c25180390f0e 0x17e23c85f50ef6)) (q (w 0x54e2bb85750ee5 0x63c331c7a91019 0x132426181530cee 0xc043dd87dd103a) (w 0x182c102829505de 0xb42bf8013002e 0x1e1c354848b0982 0x11e425187850e16))))) (q (q (q (q (w 0x1dec487805f022a 0x1f5415e43018bea 0x19de0cb87a08cdf 0xfac2188b4111d5) (w 0x122c26089170cc6 0xe405882950cee 0x6ac1fa86d88d27 0x80c3b984310d5e)) (q (w 0xbb4178871502a6 0x11e41cc836906da 0x13342628155029e 0x34432686470ca2) (w 0x19ba0aac0390162 0x1df448584c10d26 0x34426584c5022a 0x11e448784a302aa))) (q (q (w 0x1dec3c386f10d52 0x133440e802d0bea 0x193c02f81150602 0x20aa02fc0010136) (w 0x251c618466f8d36 0x24fc2468047080e 0x1dec48784a30efa 0x664174469388f2)) (q (w 0x1aba174caf50f86 0x6644c6428d851a 0x6a419482d88d2f 0x6a412082d88d33) (w 0x641e0811e8d3f 0x1f8c3ef860a823f 0x47c24684310afe 0x11c42e83eb07de)))) (q (q (q (w 0xb409681290966 0x1df449f87870d52 0x1dec48784a30072 0x219c3e084790bea) (w 0x1072350c0b10176 0x1b6625984710aba 0x1b860d789c10f15 0x20aa371c1990251)) (q (w 0x1ba620386e587de 0x93410480a30cbd 0xcea126c02d0482 0x1b94466433b898a) (w 0x4b409484b3008e 0x215a372c7db0332 0x1a74415401f803e 0x8a610286af0452))) (q (q (w 0x244a34ec91713f1 0x1943f988e90f7a 0xeec34e8a810de7 0x1bee2a58baa8d3b) (w 0x1a7437ec8f111f2 0xfbc0ff84c50986 0x69c0d788bd0806 0x1c561f484410982)) (q (w 0x1ba431186e11179 0x1d9c34d871505b2 0x1aa401686510c8a 0x110448587870cb6) (w 0x1df449f848f0922 0x1dec48784a30072 0x204a370c4790bea 0xc6c311881d12be)))))) (q (q (q (q (q (w 0x43416a82d3035e 0xcea38ac4c10572 0xe4c32582290dba 0xadc311869f04ce) (w 0xb5416c82050412 0xb437081ad002a 0x128c38a80390882 0x123c248877b121e)) (q (w 0x196c23c877d127e 0x8a62fa87870d52 0x23ac55a81191129 0x21fc0a9878b0566) (w 0x196c3bd82290ae2 0x123c260890b0f0e 0x11e42fa877d127e 0x8a636c88cc8233))) (q (q (w 0x1adc37c83eb0799 0x110426787390e7a 0xfbc36086da8677 0xfd41d8457187d6) (w 0x15c41e689c90dea 0x110419d861d0ee6 0x26c08c80008677 0x197c0be83988233)) (q (w 0x2d24357820706e2 0xec6016864d0c8e 0x2e3c1e6c6f310f5 0x30343b986030dfa) (w 0xfa4069847907de 0x2b641d845718c76 0x1ea446143b1805a 0x1f443f9818f0fa2)))) (q (q (q (w 0x63c3d44623922e 0x1f6c3fe88cd0c97 0x6bc16685710c46 0xb42fa877b01a6) (w 0xf322b8c63b0982 0x2a2c47c43cd922e 0xf3435bc8f10d3f 0xadc5a4820303a2)) (q (w 0x12ec38843cd8c76 0xf341688773063a 0x34c23c83ef181a 0x1e1c32d86a90ef6) (w 0x19344fd83e90bea 0x18ec26080c301aa 0x188c2088884879b 0x197c0be839906ce))) (q (q (w 0xadc1658b490412 0xb432686a90de2 0x109c2bd46c18c76 0xc741018ad91666) (w 0x1b0416883930652 0x30c06a80d3079a 0x17d43c3865b0d52 0x18ec260802d13f6)) (q (w 0x14341278790879b 0x242c2b883cd1642 0x35433a85f50efa 0xe44fd87670186) (w 0x93e31d848b005a 0x18ec127842b020d 0xe44fd874101a6 0x185431f4107805a))))) (q (q (q (q (w 0x1e7423c8c0d0ee6 0xfd436d424f859a 0x132430a88970ee6 0x1945ef43cd88f2) (w 0x15ee03289928ae3 0x93c1e6c3cd0c7d 0x1df449f877b059a 0x354061864d0bea)) (q (w 0x93e01689fb0f3a 0x185626484c30e25 0x191c1f586c18c7e 0x30c06a89fb0f3a) (w 0x21ec55a88908dbb 0x222c4a38ab08dc3 0x10441c187c51126 0xa36149828c8823))) (q (q (w 0x10440e88a8b10f9 0x197c370828d0406 0x225c1fa882b008e 0xadc165863f0992) (w 0x1df449f84790566 0x27ec3ce864707d2 0x30c06a86450d36 0x1e1c354824f0dba)) (q (w 0x1b741e6802d0bea 0x17d43be893f0ef6 0x1e7406a80c30c9a 0x2252127c02d13f6) (w 0x1f5443f87f7114e 0x189431f441180ca 0x93c0d7850d0f22 0x34c24581070822)))) (q (q (q (w 0x1e742fa877d1216 0x41e016803913f6 0x1fca127c63b0d6d 0xd243fa450d89b6) (w 0x1624544851709f6 0x1a7428680650bce 0x9940e8824f0776 0x18245a486af040e)) (q (w 0xef438987730c06 0xfac1f78407181a 0x1dec06984790806 0xfa42fa87870d52) (w 0x93e16681a9034e 0x144a34ec4db0fd9 0x143434e85890aba 0x23c2286c1a70c46))) (q (q (w 0x93c28687db0452 0x193432383e901a6 0xb401c80d50186 0x24fc083848d0776) (w 0x18ec23c85f50efa 0x2d2435583b08453 0xb432682b70596 0xca418e838a849f)) (q (w 0x2ccc12782d10726 0x22f42138443088a 0x1aa437882290dd2 0x1a6c33a87870cb6) (w 0x30c06a80390c8a 0x24fc083848d005a 0x8a623c85f50efa 0x23fc127c4db122d))))))) (q (q (q (q (q (q (w 0x34c11487f711d6 0x5b425f42298c76 0x5f41fa839911da 0x80c111865f03c6) (w 0x14245a485870412 0x16fc2e182b70596 0x19d43c386a90de2 0x191434d87670c9a)) (q (w 0x6bc57c802d0072 0x28a0f1c77d1216 0x1abc32f8c5904de 0x8241018b85010e) (w 0xe4c1ca8329063a 0xf1c57c81e305a2 0x18ec11481af0782 0x19c432d86a901a6))) (q (q (w 0x1d9c381890b0f0e 0xe4323866713f6 0x123401680d50186 0x1dec48784a3020e) (w 0x11e42fa877d127e 0x1dcc302863e83c7 0xfac60683bd0e26 0x2242114c2cd08f2)) (q (w 0x1f2a165c7d10dc6 0xfa40c8438b8252 0xeec3bd890f0946 0x11e43be893f091a) (w 0x11c165838b008e 0x9ac13b820702e6 0x1abc56c852104ea 0x18fc31386070b76)))) (q (q (q (w 0x1e4c3c3868d0d52 0x104432386751346 0x109c59984430852 0x1df449f848d117a) (w 0x243c251802d0072 0x64623c85f50ef6 0x2ec0d482cf0452 0x1e7406a80c30c8e)) (q (w 0x1234016803913f6 0x1dec48784a3020e 0x11e42fa877d127e 0x9ae06981e30822) (w 0x1f443f988a71121 0x2b6213bc06510f6 0x2ccc2088191064a 0x24fc24688bd084e))) (q (q (w 0x128c01680390efa 0x11e42fa877b121e 0xcd412842cb8c7e 0x111422182030596) (w 0x191434d86e9117a 0x128c01c87870d52 0x1234016877b121e 0x11e42fa877d127e)) (q (w 0xa3432f42518c7e 0x6441658325040a 0x1a6c37484110c8e 0x24fc246802d0c8a) (w 0x243c25180390efa 0x1e1c35484790ef6 0x646128863f0bea 0x4f41bb818b16f1))))) (q (q (q (q (w 0x64411282230526 0x1b9c33a868d04a2 0x191c34886850cda 0x1ba445e8429084e) (w 0x1e1c35486450d36 0x1dec48784a30072 0x17d43be893f091a 0x2ec135802d08f2)) (q (w 0x35401c89fb0f3a 0x128c083802d0186 0x11e42fa877b121e 0x21ba09ec0d303c6) (w 0xbe20c5c7c30dc6 0x74432d82d10566 0x17d43c386a90406 0x94634987c48323))) (q (q (w 0x8ec1288383168d 0x28c0b982f9058a 0x21c357826504de 0x74433387870ce2) (w 0x20dc62c833500ca 0x64418d8621064a 0x80c023865f0316 0x191c3c386a90412)) (q (w 0x104438180d50186 0xf041e381af01a6 0x24fc083848d027a 0x78c31f80bb0efa) (w 0x128c01c89fb0f3a 0x11e42fa877b121e 0x21e08c809b005a 0xa34133865f0409)))) (q (q (q (w 0x62e01686470d5e 0x62c0c8c325090d 0x35431f808716ae 0x1e1c32d86a90186) (w 0xb401c89fb0f3a 0x6bc06981e30822 0x41c246813d0782 0x4643bd890f0946)) (q (w 0x17d43be893f0136 0x197c415408788f2 0x130402f837a820f 0xe640b68158827b) (w 0x8fc197824902db 0x2b620f1c1790372 0x5bc1cc832f063e 0x824101865f0146))) (q (q (w 0x5620b7c179005a 0x5bc1c98b49026e 0x109c21e84451666 0x1fa40f186e9117a) (w 0xc0bc869b0d2a 0x35c33a86450c9a 0xb409e848d0032 0x18ec1c680870136)) (q (w 0x1aa437881190162 0x24fc3c386710d16 0x243c25180390efa 0x5be23c85f50ef6) (w 0xfd40b8841510c9 0x52c218886d08c2 0x2c404d802d00be 0x128c01c87870d1a)))))) (q (q (q (q (q (w 0x11e42fa877b121e 0xdac1b886ae83c7 0x9bc32f820684a3 0x5243578171012a) (w 0x9440bc8399063e 0x2cfa04ac02d0c8e 0xe4c5a48295026e 0x12344f783c7012a)) (q (w 0x5e433387e903c6 0x19d4323864d0006 0xb400b81ab01ae 0x18ec1c680870136) (w 0x1aa437881190162 0x24fc3c3868b0d1a 0x243c25180390efa 0x5bc23c85f50ef6))) (q (q (w 0xa5405687a683c7 0x81410180470512 0x168c29981d1149a 0x142c27a84f710ca) (w 0x26c02f848b0f82 0x1aa41c680870232 0xfa43be890b0f0e 0x17d43bd890f0946)) (q (w 0x17e0f1816f08f2 0x197c197807f02d9 0x2c40168209012a 0x1ac4083409582f2) (w 0x191434d8095052a 0xf1c06b86750ca2 0x17c24689ef0032 0xe40b781e315f2)))) (q (q (q (w 0x242c48789a30946 0x1aa4346868b127e 0x1df43bd80b10de2 0x11e431d85f50f0e) (w 0x21c08c809b005a 0x10c4230817080bf 0xbea04ac14f0296 0x1b6443d41078af6)) (q (w 0x74408387c310ea 0x109c59985a10a42 0x16ec3028c3b117a 0x1dbc1f4863f0c4e) (w 0xeec01686510f3a 0x47a083c479091a 0x41a08fc3ef080e 0x91c1258377012a))) (q (q (w 0x6e411e82250446 0xc37386950fd2 0x35c33a86470c9a 0x1a34058802d002e) (w 0x1df43c9893f0f0e 0x243c25180391346 0x25623c85f50ef6 0x215a00fc12b003d)) (q (w 0xb9c380412b8c9e 0x1a820a5c12b0982 0x1a6c37282e91332 0x34426686450456) (w 0x2ec016812b0296 0xe43c386a90162 0x17d43bd890f0946 0x18fa0a5c09508f2))))) (q (q (q (q (w 0x5b6328814f8f3a 0x24fc0a5848d0032 0x128c01680390efa 0x11e42fa877b121e) (w 0xc9c357416f8162 0x28c0b581590672 0x80c32f81d502ee 0x28e01686470412)) (q (w 0x5ae30383270c4d 0x1abc11e8339020d 0x41e0b5802d0c8e 0x5ac08382230315) (w 0x1114599816f0146 0x1fa4213843d0886 0x35c33a8003117a 0x52c2468019023e))) (q (q (w 0x1aa4058802d012a 0x24fc3c386710d16 0xe44d1877d0f26 0x17d43bd890f0946) (w 0x13340a7409588f2 0x2c401680d70ca2 0x1dec48784a30072 0x7a051c5f508f2)) (q (w 0x2bbc102861f03a2 0x28c0688013002e 0x242c3c386a90982 0x4e04a85f50efa) (w 0x222c44989470cc9 0x1a3c43240178f8a 0x1b7a00fc3bb13ee 0x7e1dd801f1552)))) (q (q (q (w 0x7c3e08aa90f85 0x10ca00fc3bb002e 0x7c1fa84f70612 0xc3ce87e90c7e) (w 0x641e386510c9a 0x13fc009848d13de 0x128c1f48039012a 0x1dec058893f121e)) (q (w 0xb423c85f50efa 0x17c04381190136 0x4e21389d68007 0xb456c818b0405) (w 0x7fc36d88e2803f 0x123c24881af0882 0x11e415a815312b6 0x804209405f87de))) (q (q (w 0x133c1b4843f13a2 0x30343b984bb0e22 0x1d0415a8479035e 0x74c35740878916) (w 0xca418e80958406 0x28e15a82d10726 0xdb40e9827304f1 0x7fc304819f1692)) (q (w 0x30342468773077a 0xfbc2cf805f010e 0x1df449f86d707d6 0x1dec0a987850e16) (w 0x19443b7864d08f2 0x17d43c3865b17ce 0x21e0d481af056a 0x123c24884411179)))))))) (q (q (q (q (q (q (q (w 0x35e0ec85828163 0x2ccc21380130dd5 0x6a404380b101ae 0x18ec5f380a3035e) (w 0x1e1c32d86a90dae 0xad40a9877d127e 0x191c23c85f50ef6 0x1c42043c6510e82)) (q (w 0x1b02051c4bb0606 0xad40a9809b005a 0x1e7423c85f50ef6 0xc0c357410787d6) (w 0xb443b981d30482 0x8a436d82050412 0x41c24689ef080e 0x196c35483ef00be))) (q (q (w 0x54c3be893f0f0e 0x11e42fa877b056a 0x19443ce864d0c8e 0x17e04d802d010e) (w 0x41e4ad81af0161 0x1dec15a81530799 0x21c328879d0c9a 0x17d43be893f00be)) (q (w 0x6bc23c809b005a 0x179c31585168233 0x52e016816c823f 0x181c2908275033d) (w 0x31d40a586270b76 0x109c2218b3303b2 0xb3c08c848d117a 0x1e4c36b81af0352)))) (q (q (q (w 0x1dec15a81531346 0x24fc02f8107010e 0x17d43c3865b0efa 0x26c016810f022e) (w 0x7c36d411988f2 0x185c19283350ee6 0x193415a815302da 0x62c04a414b805a)) (q (w 0x1184126863f064a 0x52c1228b3318b2 0x34c0c2811905a2 0x1a44043805f020e) (w 0x194432387030f3a 0x454087809b005a 0x19c432d86a9022e 0x268c3be893f0f0e))) (q (q (w 0x17d43bd82b502a6 0x6b44ad405f88f2 0x196c02f808781aa 0x207202fc5f50f0e) (w 0x205204ac813122e 0x1a7c544811f09f6 0x180c04a881307d2 0x81c0e882ef0ee6)) (q (w 0x10c424683bb080e 0x69c0dc823f044e 0x1aa408a877b08f2 0x17d43be893f0f0e) (w 0x193436d83eb0d2a 0x2561f78117021e 0xbbc24681530861 0x41e1048203080e))))) (q (q (q (q (w 0xbbc0ac830b0ee5 0x101c1de82050106 0xa541cb813d091a 0x1a2c08a838d0726) (w 0x1b6c32386850cce 0x25408383ef0c9a 0x17c000857f07d6 0x1df449f890f0946)) (q (w 0x43c08b87870d52 0xb400185f50ef6 0x1e7431f84790136 0xc08781170ca2) (w 0x18fa08cc09b005a 0x25408381190522 0x1df449f87870d52 0x1e7402f80010afe))) (q (q (w 0x26c01681170ca2 0x243c25183eb021e 0x11e400185f50ef6 0x1dcc3028c3a812b) (w 0x101c1ce82ef02a6 0x1b6c04a84cd091a 0x1df449f87870d52 0x1a5402f80010afe)) (q (w 0x26c016810f0c9a 0x243c25183ef022e 0x11e400185f50ef6 0x27bc5a08430812b) (w 0xfac04a81078782 0x24fc08b810f005a 0x26c2bf877d1216 0x243c251805f0002)))) (q (q (q (w 0xc23c85f50ef6 0x12340aa863e812b 0x7645998427117a 0x1e7423c81b90406) (w 0x43c32686950ca2 0x6040ac4119822e 0x10a4090813f0cbe 0x55424688bd084e)) (q (w 0x1bc408a877b08f2 0x24fc3c3868b0d52 0x191c34285f50efa 0x18fc0168117021e) (w 0x19443ce82470492 0x464112810f022e 0x11e448784a30afe 0x1bc4354877d127e))) (q (q (w 0xb42fa877b0f0e 0x10b43888772823f 0x7641778b330db6 0x464112811f0406) (w 0x24fc3c386a90de2 0x1dec48784a30efa 0x19442bf84790bea 0x45c016810f0c9a)) (q (w 0x47e14a863e8233 0x128c02f838d0279 0x11e42fa877b121e 0x9b4115413d8006) (w 0x22f4246813d0256 0x47c32f8121084e 0x1aa408a81190512 0x43be893f0f0e)))))) (q (q (q (q (q (w 0x1dec48784a300be 0x19443ce84790bea 0x45c04d802d021e 0x84a08cc0950006) (w 0x91c11186270b42 0x197c14682030372 0x2ccc090816b03b2 0x22f4213842b0886)) (q (w 0x1aa408c84cd091a 0x1df43c9893f0f0e 0x17c000857f1346 0x17d43bd890f0946) (w 0x19443b7864708f2 0xb4087864d0d2a 0x25400181170136 0x1b0c0a483988233))) (q (q (w 0x35c0c085bf05da 0x6ac21884330c7e 0x29142b988690cbe 0x76409d84f718ee) (w 0x19443ce89a31666 0x9e435740d7805a 0x48615d82ed05de 0x198c3e082bd0fb5)) (q (w 0x4f6217842d084e 0x24007800d1015 0x4f409fc06509ae 0xc0c1cc81731576) (w 0x4541758711060e 0x43c01681170ca2 0xc7c1cc4149885a 0x74c17881810d5e)))) (q (q (q (w 0x140c10482030cbe 0x191c09081490ee6 0x35c230845f085e 0x1b5c48580950232) (w 0x554246810f022e 0x15fc3c386f10d52 0x243c251805f0002 0x24fc04d802d0ef6)) (q (w 0x11e400185f50efa 0xbc40c0839881af 0xcbc35182030cbe 0x43c01680d70356) (w 0x1e1c35486f1022e 0x17c000809b0afe 0x17d43bd890f0946 0x46404a800308f2))) (q (q (w 0x45c328879d0c7e 0xc087809b005a 0x2ccc2d0813a81af 0x1f02090c6510ede) (w 0x109c09e8677057a 0x2aec09f842f085a 0x454175828b0242 0x243c251805f1346)) (q (w 0x25423c85f50ef6 0x1e7406b811f0232 0x26c01681170ca2 0x1e7431f8003021e) (w 0x26c01681170ca2 0x189a06bc003021e 0x2914302850516a2 0x268c59981d90816))))) (q (q (q (q (w 0x1aba08fc90f0946 0x6ac28281d302d6 0x1f4a09ec209040e 0x11c37187cb02a2) (w 0x10bc1fa8017027a 0x1e4c3c386a9023e 0x1dec48784a307d2 0x45c08786470176)) (q (w 0x12341dd8655005a 0x1df449f857f099a 0x48208fc4790bea 0xe9a090cb33160a) (w 0x4fe3dd813d8332 0x20c14b84bd02b1 0x181c28040838312 0x20c14682bb02d6))) (q (q (w 0xfd400b813f0636 0x2d5c090842d085e 0x12341dd811f0512 0x35c31d84cd0caa) (w 0x1a2c08a80950232 0x1df43c9893f0f0e 0x42bf83e91346 0x1dec48784a300be)) (q (w 0x1a1433384790bea 0x43c32386bf0d22 0x26c0168003022e 0x11e41f58106802f) (w 0x25618088028107 0x25409583fb0e01 0xa2406881150136 0x12343c386a90c16)))) (q (q (q (w 0x17c00080170032 0x24fc3bd890f0946 0x11e400185f50efa 0x226c48b88908003) (w 0x5e0328c2c8007 0x257c18d82331531 0xfc40ff40198b12 0x136c325405f877a)) (q (w 0xdc0198204812b 0xde01381408067 0x1f6c44288a70ff9 0xb62068c0651136) (w 0x31ba06bc1a90666 0x103a083c4fb0b46 0x26208cc3f1009e 0x21b447888850bde))) (q (q (w 0x135c04f409980ca 0x143a04fc06506f6 0x304218411f8ba2 0x13ec2a5850e8183) (w 0x4ae032837e8243 0x244a09fc0650475 0x1944d7414180ca 0x52e03285988293)) (q (w 0xd120a7c0650691 0x19419f415180ca 0x566032834082ab 0x29ea0b5c06513d5) (w 0x1944bf416d80ca 0x5c6032878082df 0x2aaa0c2c0651389 0x194457418980ca))))))) (q (q (q (q (q (q (w 0x67e0328a488317 0x1e22004c0650011 0x1944be41ab80ca 0x36032800c8373) (w 0x2d62007c065001d 0x1941f141d580ca 0x7fe032885883c7 0x16b2109c06513fd)) (q (w 0x19459e422380ca 0x89e0328b62844b 0x2e52114c06514b5 0x19455b423380ca) (w 0x8fe03289dc8477 0x2fe2120c065114d 0x194443424980ca 0x93603288a88497))) (q (q (w 0x2762133c0651441 0x194537426b80ca 0x9be0328a0284db 0x2032c065041d) (w 0x243bb400183fa 0x9ce1b686b2841f 0x1da2060c0c10921 0xb8a13ac009001e)) (q (w 0xe4213cc2bf0312 0x3c3a4428b926e 0x3c006876c8523 0x26c3df42938012) (w 0x155459d409b8002 0x56215ec1ed052f 0xe0c1d283a10532 0x318a167c1950597)))) (q (q (q (w 0xd2c09542e78176 0xe82174c3a5074e 0xa6415081550256 0xba60cc829985d2) (w 0x4aa176c99f1469 0xaac1d283a706a2 0x1ec2b58a7285df 0x157c2f78bac85e3)) (q (w 0x6543ee43018382 0xc1e2c6812a8607 0x83e007800d041d 0xc262af81bd17e1) (w 0xc2e004800f0e75 0xd0c095824b0749 0x66418fc95506a6 0xcbe4a5831e864f))) (q (q (w 0xe9c1d0837d0495 0x5c41258aca8673 0x142219cc3390686 0x17ac13c433f89ee) (w 0x215406687c284f3 0x2400682908683 0xfbc15e88f88523 0x12cc2bc434587d2)) (q (w 0xdb62d381848693 0xdde2af85890a25 0xbc21bfc2b30e1d 0x13dc28542f18966) (w 0x1ee406987c08717 0x63c3ee439393e2 0xe5e2b58bcc872b 0xe763f281090f71))))) (q (q (q (q (w 0x21ba1d8c63b0f89 0x20b43b143bd8c76 0x282c2bd8b86879b 0xe421f1c2bf06ae) (w 0xfee0b482df04b6 0xe242bd815112d5 0xf8e1f183fa880f 0x1ec1fdc4b3025d)) (q (w 0x104649f8a428817 0x105614d82a5027d 0x1f9a10dc56b0436 0x1f12197c7fd065e) (w 0x109e3dc87c3059e 0x20ec3f282ef10dd 0x1f84120883c8857 0x1f940c7842a885f))) (q (q (w 0x6640c787e68863 0x251c601888a887b 0x21bc18f8884888b 0x1fb4177888a88bf) (w 0x17bc0e089fc890f 0x12fe11587c4897b 0x17fa267c5cf0445 0xa8413545019552)) (q (w 0x20f2282c383073e 0x441c883b1552 0x14ce58e845e8a1b 0x8ea135c57b04d5) (w 0x20f442987e1031a 0x16440a045799076 0x140c05187728aff 0x169c2da40a38ca2)))) (q (q (q (w 0x112c1a38185082a 0x18342c7862d0c5e 0x120c05145838bd6 0x28e24882d505a6) (w 0x4fc55082c51689 0x2c442cd85a71096 0x15fc424857b0ae2 0x9643194587922e)) (q (w 0x15ac15285910442 0x21bc0ca842a8b33 0x29443e1442b828e 0x16b651287c28b3f) (w 0x140655485010f89 0x14042ddc8f50f81 0x4245df45018b5a 0x2152280c5010c07))) (q (q (w 0x1232304c86f05d2 0x102c4f0888b0822 0xc64449847907ce 0x1d1a305caa9057e) (w 0x7ac30580dd01da 0x182415f82f91552 0x2c7442b460b8a1a 0x185e28686091332)) (q (w 0x51c0c780e907c5 0x1f9c266833c87c7 0x130430482e907c6 0xcf628686170c16) (w 0x41f1c1151001 0x16a62d48a228a1b 0x79e0f3829b042d 0xcf428682e90cb1)))))) (q (q (q (q (q (w 0x45440142e98a02 0x140419e82e90a1b 0xcf608187da85d3 0x16b413c8501903a) (w 0xba423c863b05ce 0x384079877485cf 0x24dc28040f38f72 0x130431d85ad04d6)) (q (w 0x16ec04d82e905ce 0xafc4b142e78c06 0xeec18089f88c13 0xf9c13c8abe8603) (w 0x3439d43018602 0x284c62784d701ba 0xafc1c885eb126e 0x182e000883b10a6))) (q (q (w 0x2a3430bc54f0a29 0x9d600682748c47 0x18be442862b8b06 0x9e41a2c3451199) (w 0x1c7c48784a30c5e 0x102c23c8301091a 0x7ac48e87488603 0x18bc15f839105f2)) (q (w 0x182c18080dd01da 0x20344f788128603 0x2a3430b88f88c17 0x23342f781c107de) (w 0x2af230bc3bb157e 0x182c1f781c10c46 0x185c2f58479101a 0x2ec1dd88010816)))) (q (q (q (w 0x243c247848d0946 0x17d43be877b127e 0x11e418082eb022a 0xba4173863b0002) (w 0x11e44f7809e8603 0x146204fc85d10da 0x128c4b9831903da 0x11e404f871f121e)) (q (w 0x128a04fc0011072 0x123c38f890f0e56 0x1ec20584b30176 0x20e423c8855013e) (w 0x18ec180850d0002 0x214a04fc2e905ce 0xc06000883b0516 0x1466238856b0b6d))) (q (q (w 0x128a2dbc1eb0e91 0x23e2305c75f0e62 0x23340e881ed1276 0x26644280990cd6) (w 0x26418082790c55 0x130418084790816 0xb9c174863b013e 0x22142db866a8133)) (q (w 0x1da403481e68b6f 0x249c0c482db030a 0x37407685b70bd6 0x27c26083010132) (w 0x26617482e70c76 0x204c1e080830921 0x11e45c787dd101a 0xb4205860d12f6))))) (q (q (q (q (w 0x17a041c4c1023a 0xbc43ee880d098a 0x18344bd811d005a 0x20c05d84910776) (w 0x243c25188011576 0x43c08b893f1216 0x17d43be877b022a 0x423c809905d6)) (q (w 0x27c17482e70c76 0x26603d85988107 0x11e41f5805f0181 0x182c55340c1898a) (w 0x264432885d12e6 0x26c44d082f903a2 0x9ac2c882a506f6 0x441c847910aa))) (q (q (w 0x27c260808310da 0x143417482e70c76 0x6c05840838106 0x1dcc281833a8133) (w 0x128c00d861d0986 0xb4c51a848f0922 0x28c04c409f92b6 0x266248848f05aa)) (q (w 0x79e19481b305a1 0x109a16dc4bb0e1d 0x1f92173c0cd01a6 0x140c3b942e98856) (w 0xc0645582d50c3a 0xdee0818b290bfd 0xb54180801b0675 0xba216ac3ad1156)))) (q (q (q (w 0x109c16a82b306f6 0x196c0008a350986 0x1244247877b0f0e 0x11e42fa877d127e) (w 0xb56041809b05ce 0x20143ee83030595 0xba62138103100e 0xdec06082b30131)) (q (w 0x123c01c83ad01fe 0xd4c282430188f2 0x9ac18087c50fb6 0xb5417482e70b5a) (w 0x1df43bd865b127e 0x20c04d85f50f0e 0xb5630184791812 0x1f6c26d814d0281))) (q (q (w 0xb2406683410726 0x53604182d50c76 0x7440f685210fa5 0x15ec2b882fd0b36) (w 0xb9e2bf85c30566 0x28c18d895f0fa1 0x123c26087c705a6 0x156459d42e98fb6)) (q (w 0x1c4c1fa87d303da 0xb643e5801b0c8e 0x1ee419584c50182 0x1f6c11682e905ce) (w 0x1e1c32d809b0f86 0xe41f487c71346 0x1dec48784a30c76 0x124424784410982))))))))) (q (q (q (q (q (q (q (q (w 0x1df449f8479029a 0x8b604182d50bea 0xb9e55f89e311f1 0x7440f685211029) (w 0x15ec2b882fd0b36 0x2642c885c30566 0x204a174c7c71346 0xfbc1e0881513c6)) (q (w 0x20743ee814105d2 0xfa43c3865b0136 0x243c251863b0072 0x123c26084910ef6) (w 0x17d43be893f08f2 0x8b42d680ff0206 0x26e04182d5029a 0xa3c1cc836705ed))) (q (q (w 0x28433086b300c2 0x6c46b86450c9a 0xacc15b82d90246 0x2f9c19580c102fe) (w 0x8b407f85ad0136 0x53424784910882 0x196c34186f10002 0x1df449f87c70f0e)) (q (w 0x1dec48784a30072 0x20c16a84790bea 0xb2c44540618c06 0x9043fa409b8fda) (w 0x27bc13b89e31126 0xfac1f886470c2a 0xb423c83e907de 0x1e8c04d8c09023a)))) (q (q (q (w 0x423c8431085e 0x10f406a80c30176 0x536030808301a6 0x1c3a116c43d090d) (w 0x27bc02f8c0d0c0a 0x8b41f58615091a 0x243c25188010f46 0x1df43bd8647022a)) (q (w 0x53415a85f5022e 0x474016800108f2 0x10f406a80c30176 0x267c030808301a6) (w 0x504130826a829b 0x34411d81cd0fce 0x10f408e85790862 0x10f41778806845b))) (q (q (w 0x8b408a8801065e 0x405d80d3029a 0xc220a6c0610106 0x11e42488a6b0776) (w 0x224c5198296845b 0x243c25183e907de 0x11e4165822d0e3e 0x10f4218842f0136)) (q (w 0xe0c15083a48137 0x1f9c201809a845b 0x10bc135822d088a 0xbb4000843d0862) (w 0x534030808308f2 0x24fc487809e8137 0x1e1c3be877b0cb6 0x11e404d82b50bea))))) (q (q (q (q (w 0x18408e802d0106 0x165c135409b829a 0x7343f38ae50282 0x10c42bc80d10476) (w 0x8ea04fc11d087a 0x20ec42980d18332 0x67c20041cd907a 0x1ec2058adb0692)) (q (w 0x66443784890483 0x13042f38b5a84ef 0x2b9214bc48f14d6 0x2c3c17d824909ae) (w 0x128c1f788931466 0xa5e14b871f121e 0x9ac11782771116 0x664437889b0c1a))) (q (q (w 0x9de00081cd08f2 0x11143068403052d 0x9ac117822d1136 0x51c0e6827708be) (w 0x27e0008479013e 0x6c12380a3036d 0x256c169848f0922 0x1dec087865b127e)) (q (w 0x17d408b87870efa 0x53404d809f056a 0x20c164800108f2 0x26e030811d005a) (w 0x214c3f084db0b0d 0xaf43fa409f9076 0x1f9420587ed07de 0x53a0a6c3e9031e)))) (q (q (q (w 0x13ec493852f03d2 0x73626d85e70a9e 0x9220f4c43f08cd 0x168c419852b0b96) (w 0xfbc43e8b110aaa 0x1f9443a860d09b6 0x8b606983e9110a 0x91e26d82610281)) (q (w 0xfbc16383190fe9 0xd1412387ed0022 0x2d0c135812900e2 0x27c0a687a3045a) (w 0x17d43bd89a30002 0x27e06980bb0c76 0x15542d182a50b65 0x8b61758aba829b))) (q (q (w 0x4fc0b183151621 0xda44e84163829e 0x58a0f0c1e10d66 0x784132814f1746) (w 0x20540e6881303ce 0x20341f784db056a 0x1e1c32d86d7045a 0x191434d864d07d2)) (q (w 0x474016803901aa 0x18ec40087a30186 0x4541ca80bb0002 0x1dec48784a3013e) (w 0x34c04d84790bea 0x4543ee80610106 0x243c25180d3013e 0x26c23c85f50ef6)))))) (q (q (q (q (q (w 0x29204fc08300c2 0x116c23086b3051e 0x198438980a100c6 0x191432686470162) (w 0x30415b82d90036 0x4345f3832b098a 0xb440087e10f4a 0x124424784410072)) (q (w 0xbc432e406388f2 0x1e1c32d87fd0032 0x12441dd848f0982 0x17d43be893f08f2) (w 0xbc43d64019831e 0x1acc1288399051e 0x193432380b10142 0xb6433c805f0036))) (q (q (w 0xcac26282b9056e 0x65c031801917ce 0xb40008173031e 0x19c432d86f1023a) (w 0x123c31d80390f0e 0x24fc23c84910776 0xc2a00cc5f50efa 0x161c3f040a5801a)) (q (w 0x27c24784c11346 0x4429877d127e 0x11e42fa877b0c76 0x12cc20f40b18136) (w 0x18c421807908e6 0x2c40a381790182 0x441d8801021a 0x19c432d811d005a)))) (q (q (q (w 0x123c01c83e90f0e 0x1df449f84910776 0x1dec48784a3013e 0x18404d84790bea) (w 0x306440640638106 0x30660c88cc8163 0xd7413180db02c9 0xbdc1c38141048e)) (q (w 0x2c408680990566 0x21d4135811d005a 0x123c26080c11832 0x26660c87ed08f2) (w 0x257a058c2e71109 0xb433c88130636 0x73443e40c18982 0x179c474416393f2))) (q (q (w 0xbdc48883190492 0x58c3f241cd8c1a 0x1b6c3b982b3039a 0x2c4060810d0c9a) (w 0xf041e186bb0976 0x26420183ef07d6 0xe41f4811d005a 0x124424784410982)) (q (w 0xc64462409988f2 0x3064389887507ea 0xb6402f801b0c8e 0xcac26282b30572) (w 0x64031809917ce 0x1e1c32d811d005a 0x243c251863b0072 0x123c22080610ef6))))) (q (q (q (q (w 0x24fc23c809f0922 0x20c04d85f50efa 0x6c19481b68033 0x43c4ad82d30146) (w 0x123c2488019056a 0x128c01c863b013e 0x1dec32d893f121e 0x26c2fa87870efa)) (q (w 0x20c030811d005a 0x4fa00cc00108f2 0xafc18c401b86fa 0x1862b58c2480bf) (w 0x311200dc3810035 0xf0c61940638966 0x2f406586508107 0x24fc27b88688133))) (q (q (w 0x3545b7409b9216 0x179c08f409f8186 0x28e5c7855f0b12 0x2c65f581cf0431) (w 0x23ca060c25d027d 0x15cc0e881ed0a42 0x1dec4d182f90aea 0x18ec48e88fe823f)) (q (w 0x21fc5548391112a 0x205a0b1c01910ce 0x58e00c8163022a 0x1dea0dbc195047d) (w 0x54e15a85f502a6 0x47a0e6c24704d5 0x15dc2fa877d06fe 0x21fc000884d0aea)))) (q (q (q (w 0x6423c816302a6 0x133419b87228003 0xffc2974019946a 0x101c483411f8aae) (w 0x58e258856c82a7 0x7860c784b50259 0x107a0f3c3890491 0x27ba116c46907a6)) (q (w 0x31c3dd42478822 0x2c040aa42618fba 0xf1c040868684c7 0x6ec1c842658996) (w 0x3744b188b884ef 0xafc131428f81da 0xa5e633821e84c7 0x17ea147c2bf051d))) (q (q (w 0x100421042a18aae 0xb562d2852c8597 0x13ca173c4d910b5 0x157c28842e988ea) (w 0x165409f42ed8b12 0xd242b589748603 0x12d461b430380f6 0x1c403487488617)) (q (w 0x3a40a882de862b 0x10242cd8796865f 0x73a19dc3ef153e 0x87c129811f000a) (w 0x3a0e7c5cb043a 0x2624246434189b2 0xdfe2c884f8868b 0x13343fd80e902a5))))))) (q (q (q (q (q (q (w 0x240c147827882a7 0x91a0a9c00102a6 0xc0c200424788f2 0x23dc12388cb0692) (w 0xf9c54688ef158e 0x54c000828f04ee 0x304400088830fb2 0x9de081881a82a7)) (q (w 0x135c42d42798002 0x54c6088278851f 0x290c30f8b7282a7 0xf0423c84f7048e) (w 0xc0e08a881a848f 0xd120a9c1530002 0xf0427b833b0b02 0x1c94384871f1346))) (q (q (w 0x216a1a2c47913de 0xa6c54843959306 0xf4428943e78b4e 0x187c28343eb8b16) (w 0x54e608815287e3 0x218c294824710c9 0x21ac0b1885d1636 0x169c0a542478002)) (q (w 0x21b21a8c15906a2 0x21aa123c153048e 0xb52205c0011386 0x91a137c13f04de) (w 0x83a0a9c1530816 0xb34285424789ae 0x24fc485870f0922 0x69c4fd8ba685ab)))) (q (q (q (w 0x2dfc0e8821d0866 0x10245538b03008e 0xb543838759081e 0x54c23c84f707de) (w 0x105414b42d58782 0x7b418c82bd058a 0x1ec0c78130852f 0x47a15ec8cb1246)) (q (w 0x2a9c47b411f83da 0x141a205c1d103da 0x2e9c47744278c32 0x2d8410b855f034e) (w 0x2ec06d88b903d6 0x1fec0c782370252 0x11e40cf88f70e42 0x36e000826b054a))) (q (q (w 0x41e087570815 0x16e423683e0846f 0x8dc477858d0612 0xbe447b821507de) (w 0x1a445c82c70632 0xa9406d804700e2 0x100c000826b0912 0x36e000890302a6)) (q (w 0x36c46582bd0481 0x1f640a982c90912 0xc0c44140db8002 0x9e406d8001046f) (w 0x90608a888281b7 0x109a13cc46b0b71 0x130c52182d51216 0xf041a284f70992))))) (q (q (q (q (w 0x14a43e887cb0fa6 0x11e460785e102c6 0xb406d830b0ad2 0xb563ac8aa6857b) (w 0x204c40a81d109e2 0x28b4196810305f2 0x58c29485ff02a6 0x36c60785cf0bc2)) (q (w 0x4245124319857a 0xc6615e8319084f 0x13dc19d8581179d 0xc2c18c85008677) (w 0x85417c431981b6 0x47c52381ce8857 0x155c15085cb03da 0xc2c3e9411f9636))) (q (q (w 0x4c42e7842a839f 0x290425a81990bfa 0x13342b483448543 0xa8615082cf0f72) (w 0x73a167c925186d 0xb3c20182a1023e 0xbba150c2c90002 0xa1c0a542cf832a)) (q (w 0x73e29481ce850f 0x4c405d8047142d 0x2f0c25a819917fa 0xfbc1e082a108f2) (w 0x30dc06d41cf839e 0x54c00081cf124a 0x21f20e7c0db0632 0x5641d342a18a52)))) (q (q (q (w 0x8bc14342ef831a 0x9b60ca826d074a 0xdea143c11d0739 0x303c2e7838d05d6) (w 0x18d419b8286868b 0x1ca432d83450542 0x33423c83c10922 0x15a4155826d0676)) (q (w 0x1c2438f89a309fe 0x11e41e084910e4a 0x73c06d8319019a 0x173c1bd428782a6) (w 0x196c31a88750bf6 0x1fb451a83370e52 0xaac1c6847904da 0x36c18c81630ad2))) (q (q (w 0xa1c0a981cf09fe 0x9b60b188c2839f 0x21ec08f890511d1 0x28d438f8109121e) (w 0xb2423c82cf0fe6 0x9b208fcb1b0806 0xc640a9811f1636 0x47e15e81cf01b6)) (q (w 0xc6c06982b51869 0x2afc4aa87fd0a66 0x11e458d8199059e 0xc642808c53071a) (w 0x36e0a9811f01b6 0x47e1fb83f5175d 0x73e4c585c305ad 0xeec1e082f11195)))))) (q (q (q (q (q (w 0x232c4928a7e84db 0x4540e68882850f 0x34c3fd818f1036 0x1f6406d81530176) (w 0x165c42d41cd8002 0x50613584db0282 0xbe42e7828f0491 0x1c7c4d1840b05f6)) (q (w 0x306446583c10922 0x8bc30681cd08f2 0x406d87d904d6 0xbe42e782488543) (w 0x13140ab42bd85f6 0x23dc251811f0272 0x6d414782bd03da 0x196c345890f039e))) (q (q (w 0x11e424887290e3e 0x445b80db02a6 0x65c3da826504da 0x1fec19581790542) (w 0x206c117810d0282 0x1f640a9847904d6 0x36c30681cd0002 0x8da09cc001046e)) (q (w 0x4e444c81990672 0x4e600087d901b6 0xbb20a0c36904e5 0x7362f38b8f0ba2) (w 0x9ac2ca828f0c59 0x42f388830c1a 0x34c16e8be6839f 0x99626084db0ff6)))) (q (q (q (w 0x4e44778303039d 0x413b800101b6 0x28c236826681b7 0x9d209cc1cd1112) (w 0x69c28a41cf89ae 0x9ce2708ae484db 0x912150c4b7129d 0x9f40dc42bd9346)) (q (w 0xc6c26083a70742 0x6e62ef82d3091e 0xc660d783c1130d 0x1f4a0d0c3550341) (w 0xce62ef8b8d14c2 0x23a219dc1af174d 0x147a1a2c5510ab6 0x24fc3ae81b90b86))) (q (q (w 0x1ccc396872f0cb6 0x1d3435482bc8373 0x13dc0d785090eaa 0x30fc3e542bd856a) (w 0xdee5fa812a86d3 0xb242ef81a10725 0x6e425141a18c1a 0x4ac31c859b09d2)) (q (w 0xfbc19d87d117ea 0x6841b485fd0672 0x177c23c87bf0c1a 0x16bc0ea41a19386) (w 0x299c5c681a08373 0x6ac27788728343 0x2e3425f41ab869e 0x262a0d0c1a10c26))))) (q (q (q (q (w 0xf0418c83398b86 0xeac0414319835e 0xcee08481a08107 0x17f451284e90475) (w 0x8ee0d085df0676 0xd7419dc5a70ae1 0x196c16c435d829e 0xb64353878a86d3)) (q (w 0x8ec2ff81a0873b 0x68429a89de8343 0x8ee25888748343 0xb7606a82dd0905) (w 0x2524493845510b5 0xf841a98a6887ef 0x143c288802f1256 0x13ec2f385890a96))) (q (q (w 0x4540688882805f 0x4068c7d91036 0xce416e440b8342 0x16ca16ec0d50792) (w 0x8cc2d18b1115d6 0x102c217c5350857 0x1452218c1a111ee 0xf821ecc3d90392)) (q (w 0x11160e4844194d2 0x102c29a842b0fa5 0x143c1e8826688ab 0x16940b842678a22) (w 0x1186125821e88bf 0x179c54485d104cd 0x8944b642678b12 0x1624544834302e2)))) (q (q (q (w 0x11a63068535143e 0x10bc23483271095 0x102e218840b08aa 0x10bc218c4691095) (w 0x143c1a7844488ab 0x13ec2c4802f0a22 0x14d451e88490bce 0x70c220850e805f)) (q (w 0x179c27d82ed0b12 0x1d743eb82448883 0x1b4c36a890b0c86 0x111615a81af09ee) (w 0x11a61c184cf05ed 0x1f42239c1a1046e 0x2122241c7cb04ce 0x4f2243c84304ce))) (q (q (w 0x14d424184870556 0x429f85370002 0x34209ec40b08e6 0x92c4b740d18342) (w 0xd0c3df87d102e2 0x12464b788488907 0x2060ad80811525 0x14d411283270921)) (q (w 0x5c400085370a7e 0x14d409e84830686 0x34400085370a7e 0x30f4477413d8816) (w 0x34429e80008907 0x1e2a068c40b027a 0x24fc485848f15be 0x154c215413d9302)))))))) (q (q (q (q (q (w 0xd4c09585a88817 0x1574133449182e2 0x12de23888ac84cf 0x429f81fd08a9) (w 0x2400687428977 0x14dc21844bf801e 0x10be29a8487085e 0x10c643a840b10f9)) (q (w 0x4241cf810315c1 0x12ec000842f0556 0x1e1a217c0d108e6 0x794058448786d2) (w 0x2642267c87b0163 0x1b1c16c44e18036 0x2c4084843089df 0x13fc29b84550496))) (q (q (w 0x20ea058c0010a6a 0x25bc267433b8676 0x2c4084833b0496 0x12ec000853502e2) (w 0x10bc1a7834306a6 0xc62058c0d108e6 0x117c2d9424b8a8e 0x21ec43e85890882)) (q (w 0x20bc112433b8556 0x10be08480d08687 0x10bc29a85050675 0x15242a1802f0a7a) (w 0x11cc00080b10806 0x138419d442f8912 0x10bc1a981710212 0xbc29e853501a2)))) (q (q (q (w 0x2c420185490a86 0xbe24484730002 0x143c12c8a6915c9 0x162427d851118f6) (w 0x14fc44888930bce 0x2c629a81fd0a8a 0x1124227824d1111 0xbb428781c307c2)) (q (w 0x224c2c485e709f6 0x100c2a1853d1122 0x346058883d0a6a 0x201c08a819f10dd) (w 0x2c441e87c500f6 0x226400080d11116 0x67e01784890342 0x21bc13582591871))) (q (q (w 0x123c394865b17aa 0xc6c13987e701a6 0x22440018a890982 0x1ec0cf88930a6e) (w 0x14d430984790f8a 0x222c058883d10ae 0x226400080d10c1a 0xe01784890342)) (q (w 0xa058c5910299 0x21ba001c02f0bfe 0x15c440380d1822a 0x14dc449891d0b46) (w 0x68401788990002 0xf44572414d8006 0x222c44984fb0a1e 0x17ac29a85490a7e))))) (q (q (q (q (w 0x106410d419f8b12 0x222c2d985b915f6 0x6141a3853d0536 0x174427d8a891126) (w 0x20f40e083770a22 0x5344488589033e 0xbc44c80010a6a 0xe00185eb0342)) (q (w 0xbe2d18ba910b5 0x17ec465414d8bf6 0x154c465414d829a 0x5360a6819f8aa2) (w 0x232a0d0c2550b65 0x67c0a685df005e 0xb7415e8874805f 0x16442d584c10ae2))) (q (q (w 0x183427c86310b02 0x159c46188c5035e 0x11e44ef85df0a6a 0x30fc42e414d805e) (w 0x31d20a6c14d033f 0x14ec19f41c3888a 0x93625888c48437 0x1b2c2c08a830435)) (q (w 0x2b440d782d9130a 0x249430680cd049a 0xbc23c85fd0bbe 0x5360a6831b0bbe) (w 0x67a126c3671299 0x43440d414d829a 0x23ec194831d003e 0x86c56f848e803f)))) (q (w 0x1b2c3668a83132e 0xf24019801f05b2 0x11e409e898b0d4a 0x13dc29d81af0006) (w 0x3f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,139094060081216),(4,1671301),(6,1671303),(7,1671315),(8,702641815212294172),(9,1567320846287626268),(11,106114684649632),(12,37783433354946641343717405),(13,106115691372716),(14,130868728892618215167950853),(15,23112760188611800625186094470273843420854734749716),(16,66498890031625530464845957),(20,4624934147632914851794182187778205),(22,548888),(23,139103724044360),(27,98967322140813),(47,127005875413161),(48,8486475165788605546665),(49,905311496300560519),(50,139101174481085),(55,7969808679346279424133),(62,2048751176628746425861783922286597),(64,3166850113202627106908418604445470220431294481),(65,262470492295739760873408970758),(67,11363577185613537157125),(71,66498483964537087500370053),(74,139101711081625),(76,15089819494548301324294),(77,126034354081518715711144013),(79,2150145887743171664255145149112326),(80,11363649248705133256724),(81,1139536614571671721),(82,13691584552),(83,55314924080981030422544519),(86,792717656788680840),(88,139103724478633),(89,1270064574955225115),(96,130304611565733),(104,864791189852258335),(107,11363433064927097757716),(109,9150346227178059522133),(121,6678405983748827086872),(131,15504023718),(140,99135754523020228232028167),(141,25994340335143130677428228),(143,2150190460839210870385628521054212),(144,1099008066954502340),(149,12953575596),(156,76473007690308537493561500),(157,13208364209366676987945),(159,12483674284),(160,14905446628856175190060),(164,118761216057504),(165,9298230997419579277484),(166,5132066192778849823015742481170473),(167,139100905914525),(168,103915996954781),(169,761165517469425716),(170,106115557138606),(172,106115557081245),(175,7121258456353955020901),(177,16711753897),(178,66497856892333821558669452),(179,4624934140076242909375426030968980),(181,9298230997419579539660),(182,106115154485408),(183,105015844151461),(184,139101174472878),(194,139100905971886),(195,684615316571127832),(196,139100905988277),(197,12282380460),(200,1387177408666705956),(208,1071986469257060525),(209,990910679572062229),(210,20737630312),(213,9335079441322038698152),(219,12953510045),(220,15637946545),(225,257522661737839316826474324009),(226,99517413433477),(230,1139536614571450532),(231,139103053463606),(234,15973490865),(235,17613609726801645310645872814238875652),(239,262460819745340580137078677510),(240,136899735003284),(241,125358017413317),(243,9335178535359059845303),(244,1513260607523635216),(247,120960574890144),(251,272378244514577812723161440294),(255,959366238379032733),(263,13691682868),(265,16980123829),(269,13134568225872583925796),(273,139104597057726),(274,12953534641),(275,9335174022960856342696),(276,12953493664),(277,869278299288141848),(278,7969916788280344510597),(281,15503728817),(282,864795044384989340),(283,136351656640599),(284,11363649245956354228265),(285,1121515616441270326),(287,106115154313373),(288,1116992771199787039),(290,59488956659663841706005026728650768388),(291,139103053447220),(292,9335178535359059845294),(293,30528513261097222461005844),(294,472912742265432008751646507028),(295,16980418717),(296,14610298723676822274079),(304,702645110458007573),(305,869298644213735593),(306,5132063714780937301012009401622578),(307,139103590490300),(308,886458763716739078921877053478),(309,12282331305),(310,9003056068993060732965),(311,8560329705972452130985),(314,13691699254),(315,136347495620633),(316,1062977069167222960),(323,76473708599011747832594456),(325,139102986363061),(326,14610298719827592028177),(327,139104865722488),(328,16913105020),(329,15436709990),(331,1044962120566235305),(332,106115020169376),(336,16711753881),(344,12544240880419607224340),(350,267426484357436292723412115460),(352,9003038032051945513128),(357,70126183976781635092807814),(359,12953395357),(362,15348154995619142377510),(365,15385025961370646626354),(367,103366241058964),(371,136354274189432),(372,120960775880849),(374,9335151505515360886948),(375,869291496783978649),(376,110514073313433),(383,589428548463732511108972005697780283940902),(384,1139541013222080686),(385,136347495620663),(386,106115154460844),(387,130307497402559),(388,125907236135081),(389,16711491737),(390,130870721258093759498174490),(394,9297920205609078169724),(396,257522056684620194401478844436),(399,139101174309024),(403,139101174309017),(407,815247201072816281),(412,257522056684620191652565516308),(414,1134990677303287839),(416,14832345235),(417,1139536612759666865),(418,136904834859108),(420,110514207531161),(424,76170886951898669836009629),(428,127005875388591),(430,139100905988253),(432,1135012671898681519),(434,1135011022027219100),(436,1950091627557322772),(438,139104261480629),(444,32038895686789422668677150),(445,139103590424767),(447,139104932561069),(453,13134550211474074664996),(456,12282405036),(457,810733705034899477),(458,1139547057784332408),(459,129755862401193),(462,59156893421050835694568873673198174228),(468,80273342496835),(472,864774699728445464),(473,108311694327940),(474,109411205955716),(475,116008275722372),(476,124804368744580),(478,864791192402862134),(479,107599010100150317097787465),(485,11953868503918762827780),(486,544748932320315260028465684628),(492,73753035317191153861173381),(496,954875284611965060),(497,92364815654952),(498,1026937276696404100),(499,125907571695785),(501,1044961021390299300),(504,107599010100150317097918532),(507,1139547061542682744),(508,212949263467218831024366600196),(509,110511187460232),(510,70126220906302428157116551),(511,13423403142),(512,15436669062),(514,1044953874296258756),(515,7047480494406002516116),(517,139103724708033),(518,13208337187768711503919),(520,1535784103621312585),(522,12483698857),(523,117111478821021),(525,104466155495590),(531,12214525977),(533,139103792062657),(537,15053020595190753755202),(538,112709740839044),(539,16443228343),(540,16711590041),(542,88520954216476),(553,7969952822025367494789),(560,8560158547195238596744),(564,16980123831),(576,15385134050510213890067),(577,1139547057784029284),(579,1697890048424574996),(584,139103724642493),(588,990910679573102740),(589,7084401001952498221200),(592,9335115471769868869780),(597,16711852233),(599,16711852185),(603,139103590490288),(606,1031427681043259561),(607,13691846728),(623,139102516682909),(627,130857723175088),(630,119989023840511190087385094),(631,1265544484197007380),(632,126034243319974085320417305),(636,139104932954300),(638,15436906723),(640,138548666662999),(649,1062977070777794724),(652,130855374028969),(654,10920940888539839766533),(658,108202919607636519171989542),(659,9224421502574499651762),(660,2040039),(664,12544348975607361216585),(688,16711983305),(690,73753182891143743537709225),(696,139104194322604),(701,12819292332),(702,3991977687542609296293890848450006720660520964),(705,139101979713705),(719,6715317487940734992405),(720,201218077605934),(726,100065759387702),(733,98966247759924),(739,1945622115810689074),(767,105558955261977),(769,10201260087),(772,100617462030471),(778,119688268305299409180672066),(793,139104060407996),(794,11363577188362450542617),(800,1751936540138848260),(801,3481897),(802,1769950938648330244),(803,1787965337157812228),(804,257519336601526065335468851208),(805,120959769223321),(806,1823994134176776196),(809,945855437886095507),(810,15385147564608570695757),(811,3514653),(813,3547445),(820,3350797),(823,7951437456570546440298380358909958),(829,139104663568468),(832,4464580457792821952520),(833,3547417),(836,139104663273524),(843,1139516820744962201),(844,11363487112520941248532),(846,1139532215181967388),(849,89464348029149190027550728),(852,3547433),(854,126941269622481847775969294),(855,1783483730447679532),(857,1819512527466643500),(858,124826092160020613624643610),(860,14499618272979467206722),(861,307041169708493860410606764060),(862,32038895664264827462058000),(868,3121461),(871,12581062294478367522841),(872,36573843380487762640928788),(875,3547447),(876,1031434828875595929),(888,3547457),(891,89464348038143194538647559),(893,15504023750),(895,3187055),(900,3481929),(901,3514697),(905,14610298737421724516418),(912,37782732284096247601995805),(915,309515538334606165947242061853),(922,139104597156028),(923,80273342496875),(927,1026900988382969956),(929,900800198816596040),(930,954843394345042004),(931,864771401797632064),(932,1134987379439861884),(933,80273342496854),(935,9224471039422762541239),(936,127006546518191),(941,3449191),(942,3481959),(948,819735405523927094),(950,1035908187637710950),(952,1035937873579024425),(954,684627416702812184),(956,657604719426961424),(959,28253823080),(961,4464580466589988864008),(966,139102718173332),(967,107598382910851808959569961),(968,126034354072493372836585513),(970,1134992872366907445),(972,1026930674324283433),(980,120959769247897),(981,51177427936563469212387987540404125700),(985,8449599696438547423365),(996,51177427936563469212387987541813526534),(1003,107598235323386772274356229),(1013,8449581680390435315848),(1023,1139529466739392672),(1029,80273342496798),(1039,815235655193903188),(1040,1031441426146336915),(1041,124808865620169),(1042,125908377215112),(1043,13208413748962578186278),(1044,1612355193965158407),(1050,1130509071734243476),(1051,544994935452770340),(1055,14228750420),(1056,99135643833552435346219033),(1069,16644669560),(1080,1491011),(1081,9335079442970970595496),(1103,130857454837965),(1105,9335178535360200933549),(1109,4464580473187864035348),(1112,16980582631),(1113,2109625644956638050465994297081897),(1114,972888033719558280),(1116,1116972980930379896),(1146,98961885397017),(1150,92364815532057),(1154,1540287703248683081),(1155,12752183477),(1156,6383316631413488566420),(1157,3416421),(1159,3383639),(1160,139100503294127),(1162,959366238378950809),(1163,16980418780),(1164,139104060408021),(1165,12544348967910376710164),(1166,16980025517),(1167,11363464594523139842073),(1168,13208364209916567396422),(1169,119307280253000),(1170,119305065267224),(1171,139104597278908),(1172,990909030104211609),(1174,2793793),(1175,977373488384475176),(1176,93091014645392451370721300),(1177,139102986404021),(1178,139102986444981),(1179,139102986346669),(1180,119307279974472),(1182,16779108542),(1183,3416405),(1184,11400380605617169367072),(1185,16980582616),(1186,9002984002601856114889),(1188,139104597409980),(1190,160950945671151468505186172948),(1191,16711876809),(1193,8117540287063462060180),(1195,31133566403654604560826376),(1196,977366891314610204),(1198,136905640345652),(1202,1103491867922202676),(1203,1098995419684708499),(1204,106115624304809),(1211,104465886945415),(1212,129757943226544),(1213,139104999612573),(1216,3416373),(1218,5132068673496697549942326563209236),(1219,25692699239112873404039188),(1221,257522057164249056065618214932),(1226,128150748948012475185659933),(1227,3514709),(1228,810736453880905780),(1229,88520954396736),(1230,139102986403949),(1232,129757875667113),(1233,3383655),(1234,2941285),(1235,13171443699621292458022),(1236,15384967400829514850324),(1237,16980287676),(1238,1071984268623323333),(1241,106115624149152),(1242,1139538263033618601),(1244,127007351972033),(1245,8560320698775009566884),(1246,8560262144832491298952),(1247,900803498021822473),(1249,16980582569),(1253,1121496924677243028),(1254,16712007893),(1255,12581143384562709635110),(1257,62871706505693199774892168),(1258,107598235332395619655786537),(1261,107598124629397786098835497),(1263,16980582632),(1266,255046176864326375480163336233),(1267,1071984268019105965),(1268,130857454665901),(1270,16845750444),(1271,12544240884268099321929),(1272,810733700538114069),(1273,16712007861),(1274,99135643779503741924089881),(1277,15089819494550180372486),(1278,1098981675453816996),(1280,15975348768584749072392),(1282,1026930671908069381),(1283,9003042535651304448173),(1284,108202919607636519910301769),(1286,267426484283635815526437519368),(1288,9298185943824139755625),(1289,1098977826827509908),(1291,257517220870620737397615394824),(1292,27808430103891370167140360),(1294,15975263202941212065817),(1295,1035953266741813289),(1297,16980492478),(1298,100061397041177),(1299,8560320698775009263749),(1300,89464237222577360865640456),(1301,62870636653085369849487502),(1302,109957001838617),(1304,9224471039422963835027),(1306,12544348966810663952413),(1307,267426484283608800526548410404),(1308,2941225),(1309,9298023808193998979227),(1310,1035937876733272169),(1311,4464575992129231691817),(1312,16712007833),(1313,1873554075674099785),(1315,1044962122310688903),(1317,130857454641328),(1318,1368207),(1319,89464347903039054343880729),(1321,12544348967910376710169),(1322,2040021),(1323,16712106213),(1324,1040457420756091049),(1326,12544348966810663755796),(1328,16712106215),(1329,36573843348953219870400532),(1330,116554071703577),(1332,139101979844796),(1334,990910678767501457),(1336,2941269),(1337,1044953874296242312),(1338,2040009),(1339,16711999704),(1340,972869339471618183),(1342,990910679036272800),(1345,3481957),(1347,16711999641),(1348,139105000005820),(1351,257522057164172478927826354196),(1352,130857253281968),(1354,134706147893431),(1355,127005875388551),(1356,9335115476717939490980),(1357,1031423832416788613),(1358,12282405039),(1359,108202919607636520111628361),(1362,15302492260),(1363,13208332683068834390054),(1364,12953510069),(1366,130854635815084),(1367,16711876789),(1370,12953510066),(1372,13873086560494963662889),(1374,126456051843159),(1377,1121499673590669476),(1380,106114684674208),(1382,9003002017000365129797),(1383,13135149190774271000612),(1384,139104597344356),(1386,262468981064678267941168398340),(1387,102762421323924269040902169),(1388,2150190453584585897409895756611588),(1389,954862087519248519),(1393,1139544860908814523),(1394,13691781184),(1397,139104127295679),(1398,37480722203628425615786028),(1404,1603340298196131876),(1407,11437229051170506792998),(1409,1612345848116297735),(1410,13208337187768912715823),(1412,959372833770766469),(1414,106115490046128),(1416,16980435134),(1417,1396220891536703526),(1418,127558852673712),(1420,13134568226422474448964),(1422,106115154387104),(1423,12282405030),(1425,9335043396581295685780),(1427,134702322122836),(1429,26296571794562482897592324),(1431,1040435979809603759),(1434,89464348029139843910148101),(1435,76170185763930494244798588),(1436,257506036793989633953746812936),(1442,104465887019047),(1444,14905446628855839596585),(1445,1044962122311065775),(1446,1671254),(1449,1531274456948449348),(1454,13208332683068297371689),(1458,9150292209824074612856),(1459,13691453464),(1461,8486326530506415734918),(1464,1130537659036631188),(1466,73752444949314404689027219),(1467,16980287693),(1469,604183655728356383366185123981),(1470,5771812889),(1471,13208337187768711651407),(1472,215511728767022),(1473,1026913079789002789),(1477,1139548161054310561),(1478,16980582553),(1479,139105000005852),(1480,16712106137),(1481,15827720793143261036564),(1484,1044961021591658672),(1485,16711983320),(1486,16711983257),(1487,7969817696441138839687),(1488,16980476117),(1490,7785431306752970793092),(1492,1139541563179376841),(1497,73752887527039391577047172),(1498,9003056068993060610221),(1499,9003074085041173471396),(1500,13208620914545437368393),(1501,2040037),(1502,37480722203628425615786021),(1504,16712106185),(1505,100065759387672),(1506,31133566480230643780583444),(1508,1035925232349929606),(1509,139104060350652),(1510,129757942980784),(1513,1031423832416821381),(1514,1387141674270367764),(1515,1535760461839351828),(1516,27649843304),(1517,8117540287063193264261),(1520,126035018141776923609833493),(1522,118760209064084),(1523,11363577191111095369757),(1524,11363649242107862130708),(1526,70126147096801536703266948),(1527,1031424932129833108),(1529,8449581680390569533588),(1531,1139548161054572749),(1533,7822122094977765023765),(1535,36875853429412795251048468),(1536,9002984002601856114836),(1538,108504818881517118028062745),(1539,972894631259308180),(1541,120960776249504),(1543,16712106153),(1544,16711590057),(1545,11363487112521276694548),(1546,11363757329598631878676),(1547,206716306792489),(1548,110512261300377),(1550,1139516820744904864),(1552,16040517810),(1553,8449599694788474871961),(1554,8560325196876743254212),(1555,206716307021865),(1556,9003002018649833898131),(1557,129757943226576),(1562,25692699239116721896177684),(1563,16711876777),(1567,16980582601),(1569,9150634525732254580777),(1571,990909029500002437),(1573,12282282131),(1574,12752216247),(1581,1139529467276443844),(1582,2150190453584401461496005454520324),(1583,107598235323386772274618404),(1586,10330361346455935025169),(1588,881444743842984925567394422825),(1592,89464348029142593159110664),(1594,11437445230550093045801),(1595,89464348038150891925479432),(1597,604186074354943536044875022504),(1599,972894628239057043),(1600,7859209275848755560580)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2756145 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7a019c5ab0ae1 0x1f6404a87fb01a6 0x7e40d88cb0206 0x1314251810d023d) (w 0x1b344878997091e 0xb641e483c70d8a 0xd743fd80d31316 0x11e440d801f0636)) (q (w 0x21ac0d788b711f6 0xbc47b84f70a76 0x53411b814d11de 0x245a017cbbb003f) (w 0x94c288410d851e 0xc3c17b413d98f6 0x2a2426d825506be 0x4f42e885d9171e))) (q (q (w 0x15742c485e7096e 0xbc001838d1196 0x7e0178237003e 0x7c4288c3f1085) (w 0xbe2c88032803f 0x170c15c82b70af9 0xbe01784f88067 0x28da0a6c5df0bf6)) (q (w 0x1f4a0cfc547035e 0x16c0f44273971a 0x22cc20784090026 0x277c2a8827307de) (w 0x4644fd871d0e82 0x3340698707005a 0x151c18c83c10f22 0x2b4418d861308f2)))) (q (q (q (w 0x67a009c5df029a 0x13e431885810982 0x53623c85df0c1a 0x27ec3ce86130c79) (w 0xc6c3c887070232 0x4c43883c1029a 0x11e400f85470632 0x4c2ef8ad08027)) (q (w 0x4c5c685ba8027 0x1efa009c5df14ae 0x4e0098b8d11fa 0x34c3fd835d0729) (w 0x46611b84790496 0x93c477414d8906 0x4c43588510232 0x152c5db419f803e))) (q (q (w 0x15041f7857c83d3 0x6b44d181e911ee 0x261438f81a70352 0x123c2e182b9056e) (w 0x11e426082650c52 0x179c00188b711f6 0x53408c88ef0b12 0x285c02a8ad88497)) (q (w 0x170c15c82b70a46 0x26a461a83ef0eb2 0x14441dd88f70a6a 0x8f412c8a9903d2) (w 0x2e3c2e8860f06be 0x23ec1c684790496 0x16242f38003116e 0x53418d811911de))))) (q (q (q (q (w 0x67c43587fb01a6 0x4e00f801310a2 0x7e02b81831671 0x13ca08cc60f0601) (w 0x18ca0a6c4b5031e 0x136c0a786310232 0x67e0d482d08233 0x1cd2125c04f040d)) (q (w 0xafc54d424f8bbe 0x9962ae83ea84b3 0xbb2147c53b13a9 0x17bc1ec42dd8bce) (w 0xc061d78ad485db 0x31a218cc53f18ed 0x179c08c431d8a8e 0x47e1d6811e8233))) (q (q (w 0x7da0eec1dd04d1 0x14ec15e41f78a76 0xa5e2aa829684d3 0x2a7a122c1af0489) (w 0xf044f242bd8a72 0xcee1aa83508653 0x6242bd859509f1 0xcfe15f82f7044e)) (q (w 0x42449243478026 0x8ee1a389430476 0x177c5128b910f85 0xac21aac10906a3) (w 0x204a1afc479139e 0xd7c08a83779776 0xd441aa827303b2 0x4245c887be84e7)))) (q (q (q (w 0xd1c11d82731076 0x21ca11dc5df1162 0x8ea139c35b09b6 0xf84289423b9386) (w 0x73e0e78916868f 0x9164d186430489 0x1f6208fc11f0a45 0x26d4135435184ee)) (q (w 0xa5c47b435588e2 0x23bc1aa88cb0a72 0x4544418535021a 0x23ec00980db1036) (w 0x61214bc23b01b7 0x11b453485b10b4a 0x7a428781c907c2 0x16242f5854b09f6))) (q (q (w 0xfdc1b685708393 0x7a611b891d0bd6 0x30211dc23b052e 0x62417089490582) (w 0xa1c42d40c19222 0x17ac15f80c0850f 0xa5e20088b48183 0x1a92170c56b06a9)) (q (w 0x284c1c8435f8f22 0x9740b3436d857e 0xd6c3198b230c1e 0x9820b3c4db12f6) (w 0x89c130c59f022a 0x89e306897b171a 0x2e74306897b04c1 0x8ec0098227067e)))))) (q (q (q (q (q (w 0x1fb4069885c844f 0x98606987f48477 0x89c00980c1046d 0x4e4e18227021a) (w 0x4e00981e901b6 0x212a060c7991085 0x36e50f88490a6e 0x4362a185491091)) (q (w 0x11c40c285a70b61 0x7a62c4860d1512 0x2ea455285450149 0x30406d85350b46) (w 0x3060098001021a 0x429a813d12f1 0x13ec2c485e70026 0x14fc052410d8182))) (q (q (w 0x4f648b84d70526 0x4f408681e90391 0x4c00085350912 0x2c42bd40c18182) (w 0x45440540b19622 0x34004800f021b 0x163c2d8413d84ea 0x168c058813d08da)) (q (w 0x30400980010a6a 0x14dc1aa88c4827b 0x4c00085350a86 0xd5446141c98182) (w 0x14d40e488e90a7a 0x4f400980010182 0x7a608a88148393 0x4c00085371579)))) (q (q (q (w 0x204c08a887a844f 0x72609e81c9044e 0x89e48b84d70525 0x3400783b905b9) (w 0x261426b81a70012 0x30423c860d122e 0xcfe0e485890bce 0x34c48b83550d39)) (q (w 0x14d4113853d067e 0x3040e480130002 0x2f540e7433f827a 0x130424787290cb6) (w 0x179c4a4831b122e 0x3414b41cf8b12 0xe4c11d895900f6 0x135c26d81cf01a6))) (q (q (w 0xcfc113853d122e 0x724060800108f2 0x4e20e7c013027a 0x12dc14d8119048e) (w 0x73c432853d10ba 0xe3400081c9027a 0xe06080130006 0x4e3e885370fa5)) (q (w 0x17ac0c28ae3027d 0x150c29b88c48233 0x230c29e88e88273 0x3c40541398272) (w 0x3c00483b8827b 0x73416e84d7001a 0x30400181c90382 0x3060c78ada8007))))) (q (q (q (q (w 0x6bc4c0890b0739 0xb640da87aa8393 0x124449340a18142 0x289c0158498836b) (w 0x228c48c402b87be 0x29b20e6c5e90c1a 0x3d40b441cf894a 0x135c41f40898112)) (q (w 0x13ec2a689ba81eb 0x91e26e885a844f 0x2c4214bc27d027d 0xccc35942498492) (w 0xadc16942dd8646 0xcce14a82088647 0xf6c006800f0765 0xedc24f433f87be))) (q (q (w 0x3400481e3001e 0xd56322866e83c7 0xb4320867301b1 0xedc1d98c5a81b3) (w 0x11b40068009001e 0xe4e25484d309e6 0x7243c880bb1599 0x2ec24c43958bd2)) (q (w 0x1e440d182d8873b 0x2fc067864c8347 0xad411c40bf85ba 0xb760818814819f) (w 0xd4e1a9812b00c9 0xeb64a48aeb073d 0xc7c1d6839b0445 0x4aa1cdc5e90556)))) (q (q (q (w 0x16d21bfc35306fe 0x2fa21d6c59104aa 0x1d54354865b0a3a 0x14ec0d782690436) (w 0x8e2134c1d9056a 0x1b5c32d8c75071e 0x28e4514438f856a 0x13bc09143af954e)) (q (w 0x28a1ecc32b018a 0x3c07d40a3867e 0x127c1dd878e87bf 0x18b21f5c5d30b02) (w 0x8e42e985c3159e 0x242c26985e9072a 0xfac3184395835e 0x2ec1ca831b1796))) (q (q (w 0x242c26985e90392 0xe5600483de8393 0x1e1c3be865b0391 0x2a9405285450bea) (w 0x83a0e4cba10b1e 0x7260e483df96ee 0x7241f5cb7710b5 0x2a9a0e4c4d3122e)) (q (w 0x12a43c643f783b2 0x2ddc5b3441981e2 0x10660e48419085f 0x106421384d30515) (w 0xf1428541c98392 0x722145c5470362 0x163c0f1439b8736 0x92220cc5e90942))))))) (q (q (q (q (q (q (w 0x1df42fa81390c1a 0x106405d8bd51302 0x63c4d5831b046a 0x134c2f484a90726) (w 0x346404249885e 0xbc462383cf0f1a 0x10bc26984a50692 0x9d2124c3df0492)) (q (w 0x134c5bb81cd04d6 0xd7407d42498492 0x9d400481e3001e 0x17a45bb89270bd2) (w 0xf7e124811d09a6 0x249c3c6815d0729 0x7bc26985e916ee 0x47408483df094a))) (q (q (w 0x1dd20aec4d30492 0x3c078880b0206 0x2ddc00481e3001a 0x14620f1c4d30bd2) (w 0x46414d81e30b4e 0xfac0ae84d3126e 0x134c051839b0392 0xad445540a38392)) (q (w 0x24142e08a088233 0xe3c3b083f682bb 0x5fc0d783d88393 0x28e52a80a283c7) (w 0x23641a9824f107d 0x92608a880e83df 0x20fa127c0a30006 0x3d4306862d0b1e)))) (q (q (q (w 0x15c40d0863286a7 0xaf410d859b0b02 0x1df448588d30ade 0x150c2fa877b1346) (w 0xd4c34481af01ea 0x236445f824f10ee 0xc05188d1108a 0x18cc23683ac8343)) (q (w 0x168c2b88591107e 0x93c43b80f50342 0x20fa0d0c0a30006 0x164415285b508da) (w 0x268c15e859b0ae2 0x2c446985f50ef6 0xc12788770a86 0x22fc46c81a10146))) (q (q (w 0x2c600180a311a2 0xc05185df06a5 0x3d448b40b18162 0x28c00180b10343) (w 0x1aa40ec82fe8163 0xbfc109885e85ff 0x309c3c3877b1346 0x2114468854511aa)) (q (w 0xc058840b11a6 0x11a443b42138146 0x7bc00180a30426 0x99a0f7c0030146) (w 0x7bc032c37b00ca 0x110c1e541ef8162 0x2a0c37a828f0436 0xb6407f86cb0c82))))) (q (q (q (q (w 0x78c062804b00a2 0x228418d835d0fde 0x2c420180030146 0x30842da404b835e) (w 0x18cc11a849b00a3 0x1ea40cb883f0b1e 0x17ac2e78471012a 0x267204ac0f506a6)) (q (w 0x2543e688370096 0x1a240d780f50162 0x21dc0f7888d06a6 0x28c4688845049e) (w 0x27a42bd404b8006 0x154c58885a3012b 0x2c4238804b11a6 0x28c001824f10ee))) (q (q (w 0x19ec5e088d88097 0x28c00180b10096 0x12e05180030342 0xc12782e110ed) (w 0x12e02580b10146 0xbfa051c1991831 0xcca058c1af15f2 0xa242da40ff80b6)) (q (w 0xa7c09f41a188c6 0xa45bd816883c7 0x15cc15e88f28053 0x1ae41388b8083df) (w 0x7be0f782bd154e 0x84e44985371121 0x8d644885431115 0x93e230837d0835)))) (q (q (q (w 0x107214fc0ef17d9 0xffa15ec4250082 0xb86295852d008a 0x2fe5f480bf0471) (w 0x4fa111c37f0445 0x18445a5852b13ce 0x168c11986390ba2 0x3c1da42ff8706)) (q (w 0x2ad42e785fc8667 0x2a3c2e2898a86a7 0xd760d785470782 0xbe4f98189005d) (w 0x6bc49089a515f1 0x75a0c4c5730a76 0x131c06c41d783a6 0xb432387130c2a))) (q (q (w 0x126414f849681b3 0xcac24385f4853f 0x80c62e82d086f7 0xb4c364862686fb) (w 0xdfe19b80d3099a 0xe3e0698bd71469 0xe56069832b14c5 0xe6e0c1817b0f41)) (q (w 0x23721d6c3c11631 0xf2e42388e50a8a 0xf665a68003107d 0x41e37d8045020d) (w 0x67a1efc4d1092d 0x176c600419f866a 0xc4c1b143358b9e 0xd8e2bd8aac8627)))))) (q (q (q (q (q (w 0x4fc4f683110a4d 0x1d441d283a104aa 0xb1411243118706 0xfae17b83a50743) (w 0x7e45cf80c114f1 0x173c17b82f90502 0x14a425a830b0bfa 0x1f32140c4390183)) (q (w 0x1066140840b94ca 0xac2217c52911a5 0x2182218c35d0b82 0x2d41fc44418096) (w 0x103418c82f3006a 0x1aa436b81d903ba 0x2d631d8746806b 0x7765bf83ed0811))) (q (q (w 0x17d2179c0c309d9 0x134453e43198a7e 0x10c6066843087f3 0xad436282450d95) (w 0x6bc3678430848b 0x111626a84988887 0x19320c1c18318c9 0x111222ac0bd0196)) (q (w 0x7ac10b44458952 0x1186077849c88bf 0x12a449c83c1119d 0x1034582839888e7) (w 0x268c3c386f109ee 0xcdc1c7440d8ef6 0x2fcc1ea8bec871f 0xc14162813e8907)))) (q (q (q (w 0x121e27b8a8e860b 0x302a24dc5f116e9 0x121424d449f89a2 0x58451d81688937) (w 0x1286160822482c3 0x121a231c46309e5 0xf5c2304487835e 0xa3c0ec89a687af)) (q (w 0x912230c53b09ee 0xad411c8461078a 0x3ae0758444878b 0x662df85c50031) (w 0x641c785bd06fd 0x11160c7812c86ff 0x16e213cc59304f1 0x301a230c58b0abe))) (q (q (w 0x136404744b787b6 0x12ee4ae8b90811f 0x295442f832910c1 0xc2c543883910ca) (w 0x21742608b9d10c6 0xca2263ca410ace 0x1f8c52a885f099a 0x83c430846d029a)) (q (w 0xc2c2a8883910ca 0x12ec26382a110ba 0x12ee5ce88631482 0x3ea263c19705d1) (w 0x301429144cf800a 0x103a26ec4f70a82 0xe841cf44e187e6 0x63456482ee8743))))) (q (q (q (q (w 0xbbe5ae8300831b 0xd0a276c46b1731 0x48214ec29d02e2 0x191a090c33f0b16) (w 0xffa026c053009a 0x99a029c6fb020e 0x1cc5d2417182e2 0xeb404d8bbc84cf)) (q (w 0x133a04dc90b18be 0x39c04743438016 0xa5a003c18f000e 0x1fc2047c30f04aa) (w 0x31643087cf018a 0x73a073c51b03dd 0xb8a0e7c19309aa 0x2dc48382bf061e))) (q (q (w 0xc5c48340b78bde 0xafc27d80b70bba 0x2ed409f40b78bde 0x2dc2f784fb03e2) (w 0xbb41ff40b7963e 0x14ac0f983b5000a 0x168c05b84fb0a5a 0x55450340b78a96)) (q (w 0x1f720f7c5ef0036 0xc3e7429782f6 0xc42342e38f9a 0xc472430f908a) (w 0xdc22c431791b2 0x5be162816e806f 0x9be2e8861104dd 0x3d2267c4d110b5)))) (q (q (q (w 0x17c44b340f589a6 0x13e6252894489df 0x7ba276c55d09d9 0x17bc1b641ef8702) (w 0x88e2ef82228703 0x7a243c53b090d 0x17b414f401f852a 0x2c629d80b0853f)) (q (w 0x202014c0f70051 0x9fc04e408182ee 0x23e213fc0af0152 0x23c227dc8cd0a7a) (w 0x2c52281c8f90a6e 0xdc132450588e2 0xed437d40378b16 0x1426007800d0012))) (q (q (w 0x14d4284858b1855 0xe3a285c4710002 0x15ec20d40198032 0xc2420a820b071f) (w 0xa441e8826509da 0x142c47c853f10a6 0x32105c0030002 0xd24178840107a2)) (q (w 0x105408487da882b 0x14fc429820b110a 0x142c000800311f2 0xef408483b08417) (w 0x42413a43bd8556 0x9d62768b6709da 0x9d613a83bd0415 0x9d441d81090f7d)))))))) (q (q (q (q (q (q (q (w 0x1f4c084887c84eb 0x142c00082750a7e 0x1f4c28582dc84eb 0x99405243bd8a16) (w 0x16345e682a504a6 0x1054626813e882b 0x106e1f385350a7e 0xdc554863b1079)) (q (w 0x2941e88c2509c6 0x14d420a857b0836 0x9d4105850b08e2 0xde00083bd0a7e) (w 0x2b9213ac3d11849 0x18ec13a80a50146 0x11c400085350a7e 0xdc259820b0a16))) (q (q (w 0x82c13a82928417 0x14d428580370966 0xe8a01bc4710002 0x25a2105c1950676) (w 0x1fd41bf886502aa 0x164c2d3812b0416 0x160428c80030a06 0xdc06d82ab0b72)) (q (w 0xa4c23880010a6a 0x9d608188128417 0xdc06d80a30026 0x4e000820b0a6e) (w 0x140c009863b0425 0x4e01b80030002 0x28e478854510a5 0x8cc41e85451121)))) (q (q (q (w 0x14d4051863b162a 0x5ae4d6816a8147 0x14d405182f10b46 0x8cc58a420b88e2) (w 0x1f6c31d87c505e3 0x429a80030416 0x82e009803708e2 0x9bc31c857b084d)) (q (w 0xc05185a313d2 0xdc23880010a6a 0x14b2009c20b0026 0xde2e889ed04f6) (w 0x12fc28485431549 0x14d42d189e908da 0xf8401282208147 0xc240de85b908da))) (q (q (w 0x28f409c82a50b1a 0x224a012c5350146 0x11b423082ab0c76 0x222a051c8f90526) (w 0x11b423082ab0c76 0x429e88cd097e 0x4e405180130006 0x4c0018001147a)) (q (w 0x8cc31d82348147 0x168c0298a110296 0x9429a80030146 0x4e24480010026) (w 0x244012c59308b1 0x6e00d82f48147 0x22644468013111d 0x52e57f82028273))))) (q (q (q (q (w 0x2172101c337123d 0x38c61442358872 0x64e0c982e884df 0x1ff213dc4db05d1) (w 0x4c47342938096 0x17f2174c4a911b6 0x134270430992ba 0x11f40ee87130602)) (q (w 0x11e4158404d88f6 0xdfe2a38c708677 0xb2408a80c11109 0x12d41848a5511ce) (w 0x17045c94309903a 0x239c18485008747 0x1ca42e18a1c877b 0x3340d7843106ba))) (q (q (w 0xce619c898687c3 0xef61de80131205 0xaac4d0830714b1 0x10561e48244860f) (w 0x303a20dc93f0675 0xc4a218c3bd164e 0xb0c32984ef1426 0xba40974313890a)) (q (w 0x240c5938313062a 0xc4e1de88db0862 0x240c18982e917c9 0x154c20042e98862) (w 0x11141748bb28627 0x12dc24c88e707ba 0x17c407884d1066a 0x2dc2174c2910952)))) (q (q (q (w 0xef447343158b92 0xba6174843191b6 0x111606982b5090d 0x5cc0bf8229111d) (w 0x1314180809a88c3 0x286433e84cd0996 0xfb40d884610246 0x1374063895707e6)) (q (w 0xf0447088a500ba 0x104a04dc1d909ee 0x2c4a0d0c2070342 0xc5417286390566) (w 0xeb42c084e68827 0x54431c890b04fa 0x104c16f83150da6 0x26c4ab87f1034e))) (q (q (w 0xc561e081d900ba 0x1254158843f0099 0x268c38589971082 0xf0427b874d0ea6) (w 0xac42238300809b 0x682209c3c1092a 0x1ca439286a90e12 0x1341d685810826)) (q (w 0xfb418a81b10176 0x1374430895707e6 0x12d43e7844300ba 0x76447088a50782) (w 0xeb20d0cbbb11ba 0x24fc48580bb0826 0x4ec0a8875905be 0x166c2d387f107e6)))))) (q (q (q (q (q (w 0x7640d0809b09ba 0x69c1e0854111c2 0x17dc0d788610362 0x100c27f851b0ade) (w 0x118450c409b83fa 0x2a740a841a1899a 0x2ec47381a10fe2 0x21e44e58ac3005e)) (q (w 0x21840d383c10136 0x13fc28d856f035e 0xbe0fe840300ba 0x170422d8aed0a0d) (w 0xac4351884113ea 0x24fc48586430e12 0x19f433f84cb098a 0x223c0bf81231432))) (q (q (w 0x13fc45288e70356 0x218402e83c10a8e 0xf040d081fd07c2 0x26e1f0886100ba) (w 0xd341608225074d 0x17ea0d0c4ff032a 0x17942a3838b005e 0x47425c83e110c2)) (q (w 0x210422d84030912 0x212017c3c113ea 0x2cd400f82430cd2 0x7426484330d52) (w 0x265c0d884950a62 0xbc3aa8753009a 0x151c42089f508b6 0x237c0a3805d0782)))) (q (q (q (w 0x179445288e114c2 0x47425c83e110c2 0x46a00ec4030912 0x5ec23e8b0305de) (w 0x268c09182b10fae 0x1a0c49f890b0caa 0x7438687070e0a 0x229453088df09ee)) (q (w 0x179402e854711c2 0x47425c83e110c2 0x223a00ec4030912 0x21842f2801d0342) (w 0x47425c81fd07c2 0x239a00ec4030912 0x218427f801d04e6 0x1fc200ec1fd07c2))) (q (q (w 0xc0200ec01d0136 0x17041f8401f8fae 0x57a017c4950562 0x33443080bb03fa) (w 0x13644780c70fe2 0x293a042c5e506d9 0x192204dcb4903ae 0x10a4261847b08ce)) (q (w 0xa5408080b3085a 0x26438e80c70782 0x32c05e86470d0a 0x204204cc54700ba) (w 0x2641cc80b382f6 0x26c30382bb061a 0x1a8c37888e10282 0x2f42a3805d0d52))))) (q (q (q (q (w 0x26645284550196 0x21e4042863b11c9 0xf8443080990237 0x26c08d40998176) (w 0x229422a80990642 0x1a8c1f0886111c2 0x2ec2a3805d0d52 0x21e204cc0cb017a)) (q (w 0x18ec4728085020a 0xf8443080bb0132 0x2140598122810b 0x2d32042c68300ba) (w 0x9ec3f840998ffe 0x60c0b9817f0f62 0x1a0c02e801d0246 0x1fc204dc08511ce))) (q (q (w 0x2ec063810582ce 0x7f404288e70136 0x21627f83e110c2 0x334063810510c1) (w 0x26e27f81fd0176 0x11ec22d84650d75 0x1c24158884113ea 0x286433e867f127e)) (q (w 0x31e02e83c10246 0x229406381730131 0x51c04d801d11c2 0x239c1f0886106b6) (w 0x2640c987b08133 0x239c04d801d09b6 0x1a040ba88108133 0x1742a3894311ca)))) (q (q (q (w 0x26c00e80990fe2 0x1d54017409991ce 0xf042a380850e52 0x118c420402f8132) (w 0x23942f281a08137 0x26c38587850bea 0x130426687f1032a 0xf042a381fd092a)) (q (w 0x741f088610132 0x7a00ec02f111e 0x7e2a385c1077e 0x5b404dcb7d10f1) (w 0x1ca4341812302e6 0x174017888f003a 0x27ba00ec3e110c2 0xe400f86470c2a))) (q (q (w 0x1d5442089f508b6 0x134042870d0e52 0x238445280bd0196 0x7600e80990782) (w 0x83a00fc1ed049d 0x18ec435402f893e 0x1361ee84988073 0x16ea042c2a903c5)) (q (w 0xe404cc8610976 0x1d3a01cc44110da 0x218205ec13f13da 0xe442b40c78026) (w 0xbe254802e8073 0x2182065c08d0155 0x155458a410591ea 0x31c42f411b8556))))))) (q (q (q (q (q (q (w 0xbe04c886b005e 0x864110803f03f5 0x266152855f037a 0x5e2da8593002d) (w 0xe41c68999005d 0x1282017c1050f82 0xd3c34b8c1d053a 0x52a01cc1990bd6)) (q (w 0x31e0e986d70d52 0x506279846d1699 0x5040a5c4d11699 0x7542d78c248283) (w 0x2d320afc383074a 0x2e8425284f3089a 0x18d4082416789a6 0x135c3ff89350636))) (q (q (w 0x12e43c3865b07b2 0x4162f984890bea 0x314017831b0231 0x17a426f8935124e) (w 0x21e408288cf01ea 0x2d3207ac7cf08d2 0xf043c7410589ae 0xbc2f3858111ba)) (q (w 0x135c49a81b50c66 0x17d43be890b07b2 0x12444d588cf108e 0x154c2aa88c111be) (w 0x46646f842b0a6a 0xc74082891711b9 0x233c18c877d1216 0xe41c98847005e)))) (q (q (q (w 0x46446080f5064e 0x4ec01a85a08073 0x268c3eb8b5d104e 0x1e1c3be877b1216) (w 0x229442381d90632 0x233c46e831f09ee 0xe4201816700ca 0xd608c846910f2)) (q (w 0x211c46083e702e1 0x14dc29f853d11ba 0x1e6c37f8119006a 0xd6309838d0c7e) (w 0x237401cc105171d 0xe2032c60d0a6e 0x135c1ec40398c1a 0x33405040f582ce))) (q (q (w 0x17ac18d802f081a 0x5ec31686331052 0x1f3c1ec88110b1e 0xe446e80f50f52) (w 0x1e1c3bd865b1346 0x23840b388cf0bea 0x286032860d114a 0x2bb423d82db16a5)) (q (w 0x26a40ee81b3059a 0xf041d68c5f0882 0x18cc46785eb0636 0x10ec2c78b770c5a) (w 0x183430988a5169a 0x24fc46e84f71182 0x268c3be80a11216 0x17d43c2870b0ef6))))) (q (q (q (q (w 0x16d2050c10500ca 0x3d62c78633011e 0x168c5a6846d09ae 0xe405088df1622) (w 0xba01ac035111e 0x8cc00b40a18452 0x21e200bc46d0b46 0x4ee58e81198202)) (q (w 0xbc0b3c16d0231 0x11cc3e7813b1706 0x20dc3be890b0a0e 0x14dc27b85810bea) (w 0x59c3e7413b91ba 0x141c5c18473005e 0x237429b84f7106e 0x211c18c877d1216))) (q (q (w 0x2c605880a082cf 0xdf4323828d0f61 0x31406486f7011a 0xadc16c84590f9e) (w 0x2e0c1dd84730572 0x5b40178a3f0472 0x18842c280b110f2 0x196c48589a302ce)) (q (w 0x1e1c3be877b0d52 0x229447088470632 0x237c09d88dd0a6e 0x11b42798811002e) (w 0xd4473863b111e 0x16d431b89b28163 0x237c09d80b10556 0x11b42798811002e)))) (q (q (q (w 0xd4473863b111e 0x112c5a64017969a 0x3260698c148163 0x1fc409dc4d91699) (w 0x196c0a588cf0192 0x21e429b85f50f0e 0xa6458e88df005e 0x2c647380b10236)) (q (w 0x4ec3f880d30da1 0x52c46740c98982 0x2c41e58b830192 0x18ec44788dd002e) (w 0x2842f9803511ce 0xd4473863b111e 0x1abc0438646802f 0xdcc1ba810b0222))) (q (q (w 0x196c63a819f1022 0x238418c87870dae 0x8a401782b5114a 0x41c54883fe810f) (w 0x2c62d182330df6 0x4aa043c08711be 0xc1c4d983850132 0x21e1758087108e)) (q (w 0x21c43c838307d5 0x26604d87ce810f 0x21c46784a90281 0x239c31d888f002e) (w 0x5540174017806a 0x2661f58098810f 0x1f3c04c83830135 0x239c31d888f002e)))))) (q (q (q (q (q (w 0x2df43e74017806a 0x26600b8199006b 0x326238855305e1 0x266c3e783830231) (w 0x41e00b8811071a 0x312030c47100c1 0x15c29f86811552 0x18202bc7cf108e)) (q (w 0xe5c5a6845109d2 0x266c0b980570556 0x66c3d88195071a 0x26443c851b002e) (w 0x98c062868080c3 0x16402b82ab161a 0x21e403088c10a7a 0x1f3c0ca81730132))) (q (q (w 0x66c3d8838d1336 0x125c4674057802e 0x2d344238451003a 0x17242e9811b0b6a) (w 0x13ac27284e91182 0x2c4064863911ba 0x15c46f85a30466 0xe344cd87cf020e)) (q (w 0x139407a4057802e 0x2c442d18b4d09d6 0xe45c1837a80c3 0x5c03088df00ca) (w 0x169c0a787f101a6 0x233c319808f1446 0x18b42f5802f16ee 0x239c26b860d0b1e)))) (q (q (q (w 0x26602b888f0c76 0x1d8443c865b17a9 0xfa4200892112ee 0x237c032803911ba) (w 0x18ec473801700c2 0xe52058c057111e 0x2c41a488c10782 0x34c04c82ad033a)) (q (w 0x166c2d3814f0fe2 0x23c2f58a23005e 0x18cc31688cf0636 0x183426b858f16ee) (w 0x237c032803911ba 0x18ec473801700c2 0xb4a01cc057111e 0x26615a832b1282))) (q (q (w 0x24ca01cc0391699 0x1dfc37740b1820a 0x5cc058831b0732 0x5c03088df00ca) (w 0x18ec473881106de 0x2d32058c057111e 0x223c31d88e70b06 0x1f3a062c02f00ae)) (q (w 0xa543d881970202 0x5c05880c5108e 0x15c447802f1022 0x169c0c28b8a8163) (w 0x247405888790ae2 0x183400b802f0bd6 0x15c447863b11ce 0x13945fb8b4c8163))))) (q (q (q (q (w 0x163c02840c58c1a 0x3142e784eb169a 0x223c31d88e7002e 0x2f9a01cc03900ae) (w 0x18446f8065034a 0x223c31d88e7002e 0x14605882b500ae 0x1443f8818f0069)) (q (w 0x2ddc5a64017802e 0xe443c8017119e 0x15c447863b11ce 0xd600e88ce802f) (w 0xdb201cc0e5166d 0x48457240518b9a 0x134402640618bda 0x19641a802e809b))) (q (q (w 0xd4c058c5f31245 0xb5c5028244818b 0x1fb411d8337088a 0x233445f82b5035e) (w 0x17942f18965031a 0x21d42fe81b91286 0x156c42188c3018a 0x29dc30088c50ad2)) (q (w 0x2c615080b10be6 0xad45f48415090d 0x3d65dd87d0818b 0xde430d80c70b8d) (w 0x35412281150472 0x9a406281c30b0a 0x11e40d784f70a76 0x24944a74105856a)))) (q (q (q (w 0x29ca083c5f30f96 0x11c40a484010082 0x29d451688c08083 0x41455a87c28217) (w 0x17ec3e887d30b9e 0xb8c1de8bbb0a52 0xe3425587cd0f9e 0x1efc3e585670faa)) (q (w 0x2c408587cb02c6 0x42e2b389f2820b 0x42c01741198f96 0x4140178119145a) (w 0x42c46041198162 0x416082802f0232 0x3c4085c4d112a5 0xae424041198966))) (q (q (w 0x11401f841e8237 0x7e2ac801e808b 0x2fea090c3a105ed 0x2992095c02f13e2) (w 0xa9c13c413b8026 0x108406484008283 0xf4c002802308e2 0x21142a288d08193)) (q (w 0x32413283cb0026 0x6bc1b441498a6a 0x21144688787066e 0x4ac00985f50fde) (w 0x324132412b8592 0x52400b812b0aba 0x1d400f82ca8193 0x7e1e980050ad6))))))))) (q (q (q (q (q (q (q (q (w 0x11c400f81b70191 0x1f3a00fc4690862 0x8b203ac7cd0416 0x12cc0398a730626) (w 0xba039c3d3000a 0x1d400f80c99552 0x26e4200401f80e6 0x7c25284d10042)) (q (w 0x414004800508e2 0x1fc400987ee803f 0x5262ae8bcc8043 0x52e5a68013107d) (w 0xfaa0a7c1031015 0x3c0a78b670332 0xba0aac383001a 0xfc17d416382da))) (q (q (w 0x7c0aa801682cf 0x42e252810a82ab 0x5b646f801311a5 0x9aa095c12b002d) (w 0x4aa0a0c56b0282 0x10c4554802f036e 0x13b406d84ed08d2 0x23740e881f681b7)) (q (w 0x4ec13282fd108e 0x8940e5859b058a 0x36c14482a703aa 0x2aa4017838302da) (w 0x57a06dc9b90282 0x12cc3d4844f1372 0x11c406d80750332 0x7e41428a9480eb)))) (q (q (q (w 0x5044dc82fd09f2 0x3ec1a182c7090a 0x42c0cc83831552 0x1d4252841707f2) (w 0x1f2a00fc01f02aa 0x36e0cc80758206 0x36c24f84a900e9 0x1d600f880d1182)) (q (w 0x12fa06dca2d0f95 0x230203ac01f00ea 0x7c03a88bf0026 0x1d618882fe803f) (w 0x1f32095c2e90fb5 0x136c319413b8502 0x233c1f088c08283 0x55618788dd05c6))) (q (q (w 0x57e0d789810345 0x5b61ae85c10671 0x233a0b8c9f3005d 0xe8c4ed41758832) (w 0x265416c8a830d9a 0x13340d7833701a6 0x6160a881688307 0xf042a381af02d9)) (q (w 0x64e32d820282db 0xba0caca410f9d 0x27343e6419b955e 0x45c05f419d9482) (w 0xbac438865b018e 0xff205fc1af056a 0x4245be4117948e 0x68600483b6833f))))) (q (q (q (q (w 0x68201ac03511b9 0x135413741a1801a 0xc48d83bc8347 0xf8c060883a834b) (w 0x12d40cd82c90912 0x18e42ea82f68357 0x64c3f041b38706 0xafc0ac8761005e)) (q (w 0xbdc2d38a090566 0x13dc08281b30b36 0x14a41c181211096 0x211a0acc22310a6) (w 0x14e40ac41938212 0x64c41d8bbb1092 0x211c08285291096 0x12bc0d5884482b3))) (q (q (w 0x56642381590f7e 0x211a0c9c04b108d 0x24bc0d9c7bf11fa 0x127c05241b58912) (w 0x2940cc81b2814b 0x4c42340a5836a 0x56442880a5108a 0x12b41ea829e814b)) (q (w 0x6d62a9850482b3 0x295442281ab108d 0x4dc35a41ab8366 0x18ec052883c826f) (w 0x2940c98852814b 0xba052c1ab10a2 0x241c01740e981d2 0x6ae161802e8327)))) (q (q (q (w 0x13207bc0f70309 0xba026c4a901de 0x6ec017418586ae 0x6ee172802e8367) (w 0xba0dec1c5005d 0x3c401741c58696 0x74e16f802e81e3 0x3f207dc2c901f5)) (q (w 0x38401740fd8592 0x37606e802e81c3 0xba072c0e5005d 0x3e401740ed81da) (w 0x7562f2802e81f3 0xba0f1c5f1005d 0x6fc01741f78bde 0x7ee15f802e837f))) (q (q (w 0xba0e0c1c1005d 0xb240e541c7838e 0x82e4fe802e8397 0xba107cac3005d) (w 0xe44017415182a2 0x8b654e802e8453 0xba11cc2c906c9 0x7fc017424388a6)) (q (w 0x93e611802e83ff 0xba131c929005d 0x207c017426b97a6 0x9e648a802e84e7) (w 0xba13dc2c906c1 0x1bc017428597de 0xa361648ada80df 0xba12cc259005d)))))) (q (q (q (q (q (w 0x3cc0174299963e 0x17e02f802e81e7 0xba14ec4bd005d 0x101c017429f879a) (w 0xade197802e8563 0x8ea15dc381005d 0xbb4017423b8592 0xa6014802e857f)) (q (w 0x582160c439005d 0x182401741618592 0xb2e24d802e8587 0xba05bc0b7005d) (w 0xdb401741ef83de 0xb6e608802e859b 0x30216fc2c90685 0xba401740c18592))) (q (q (w 0x4ae095802e85c7 0xba028c051005d 0xb2424140398072 0x46608c802e85cb) (w 0xba0acc2c902b1 0x5c472402f81ee 0xb2621788d881ef 0x162c2dc84490a25)) (q (w 0x2b5c5dd88dc85d3 0x80c26686cd132e 0x80e46788e7056a 0x8fc1e081830fe1) (w 0x23742b48847020a 0x2e440cd813b0bc2 0x239425a819514aa 0xe3408e899b00ae)))) (q (q (q (w 0x4f202bc46911ce 0x193209dc00d0012 0x10d209ec1d70496 0x109a071cbdb01c6) (w 0x67446781d782ea 0x23420cec8d90ad2 0xc1de423f9776 0x150c03088908007)) (q (w 0x2b92125c5291132 0x843fd42ed89a2 0x241403a88f68043 0x28d438f890f0332) (w 0xc0db87fb08f2 0x1f620b1c19902c6 0x4c44181630206 0xbbe1638ab482c7))) (q (q (w 0x143a0b1c16311c9 0xbc61e8858b0aba 0x239a17fc3c10305 0xcac19687f10282) (w 0x29d446041418636 0x81400a828e8603 0x1b2c12286431506 0x9a42c08141019e)) (q (w 0x30200ac53b03b2 0x2e0c00a8879095e 0x237429488df108e 0x239416088e50616) (w 0xdcc1ba809e802b 0x70c08880c50b0a 0x2044185884704d2 0x66c52a88e7119e))))) (q (q (q (q (w 0x65443c85351286 0x237400a888f00ae 0x237c08e88a511c2 0x2e7447284b50a52) (w 0x15e00b801591ca 0x80c43c84e91639 0x30dc2f182cf0fe2 0x88c3e782db181e)) (q (w 0x30652a8034813f 0x4145dd809f108e 0x15c3e7801711ca 0x12b43f5409f911e) (w 0x562062c82104ce 0x112c0d040cf8aba 0x33c41080c50223 0x159422681a0819f))) (q (q (w 0x20842eb83d50bda 0x93a067c0cf018a 0x208406280cf0222 0x107403583b4818b) (w 0xf5c2ae8471084a 0x17b441084ad018a 0xf54202406b87aa 0x8c19940c58aba)) (q (w 0x20942688401044e 0x1b44124023818a 0x8c00282df05ca 0x3ea002c55d00d6) (w 0x12642eb84850056 0xf542f68005092e 0x32002c55d00d6 0x9bc2eb83b705e2)))) (q (q (q (w 0xf542f684970f66 0x1600284d5000a 0xb2c2ae83b50809 0xaf2011c3d5000a) (w 0x90a015c00d08d6 0x8a035c2bf0bae 0x1403583d50056 0x109c04d40058aba)) (q (w 0x1ae02580168047 0x12062c4850341 0x15ec31c4005894a 0x44602588e4819f) (w 0x12520a0c60d03cd 0xe4c18b41598c4a 0x21c409e86b2832b 0x144131413d85d6))) (q (q (w 0xa7405241a181e2 0x79e1c183b08387 0x21e2101c5390759 0x552111c8770026) (w 0x27342fc84b11776 0x17cc00a85df02e2 0x30446041559386 0x2940aa855b0ace)) (q (w 0x17cc00a87cf1386 0xee01d840e8183 0x2920aac1970f51 0x66405042278442) (w 0x91615580a48487 0x6ea0e0c1c10149 0x1ca20d5c0dd0356 0x6960d2805b1402))))))) (q (q (q (q (q (q (w 0x292034c0690149 0x23a4393824f8ad2 0x14a41218a41173a 0x6e4520426388f2) (w 0x98c3fa818d0373 0x2972131c0b10a52 0x11e412180d30822 0x292133c0b104c6)) (q (w 0xd9c63a826f8616 0x241439986d70486 0x98e058847904c6 0x66413181b90749) (w 0xe941c187e484c7 0x66413181b9031a 0x6362f9801504ce 0x17cc0c680030029))) (q (q (w 0x6e65c68308831b 0x6762f9818d0339 0x1aa406386bd0279 0x43c02a805b064a) (w 0xfdc1d783c50ec2 0x76429c82b507de 0x1561348585035e 0x292063c5f30029)) (q (w 0x90c1c6819d00aa 0x17cc16488d50372 0x31c058828110ee 0x12bc0c6823f031a) (w 0x2c610e80a480ab 0x2d9c063c46f0195 0xbf45e481f90506 0xe245b540cb83f6)))) (q (q (q (w 0x32e3dc81fb0196 0x1f641078253014d 0x15ec0f381850116 0x274c00640a783f6) (w 0xbf401f804308ea 0x1ee40fd80cb014e 0x32e25281a2814f 0x5e40c38173014d)) (q (w 0x29e3dd817d0f3e 0x1ee407982b10325 0xa8c0d9845e81e7 0x7ac03382f50af6) (w 0x5f43cf80a701e6 0x19e0fd87bb02f2 0x29e3f781530fe1 0x5e440781531021))) (q (q (w 0x9e415b8535014e 0x8bc15181b30442 0x2b2053c07703f6 0xbd403b82ad149a) (w 0x19c0fd80a70af6 0x3b4038812880ef 0x5f440540a782e6 0x78c01040f38ef2)) (q (w 0x64c16682b103aa 0xb0c05380f301ba 0x6040bc87a0814f 0x1de0338077014e) (w 0x204440780131035 0x7e453c84a9096a 0x5cc0bc822d0532 0x82053c07700ce))))) (q (q (q (q (w 0x4a407480f1096a 0xa640fc803f14f2 0x19c03b80a7045a 0x5fc14b406782e6) (w 0x31c09d407780ce 0x29e0fc8bc90506 0x4c26c802f101d 0xe240b980b30276)) (q (w 0xe6c0bd857b0116 0x5cc05382f8805f 0x5ec0fd80770736 0x136400640a780ce) (w 0xe1c0c2808b02ca 0x29c0c9800b0af6 0x1dc03381730736 0x6f4070880a8017))) (q (q (w 0xbe411482b103d6 0x7ec03b800b0326 0x2302005c06702f6 0x11b4012401d803a) (w 0x5e43dd40258122 0xa5c3dc406782fe 0x12a4037406780ce 0x60400987a1101e)) (q (w 0x1f7440d88111016 0x542037c06702e6 0x73c014802f165e 0x4c40784d503c6) (w 0x5ec1cd881b1022 0x17c05b852903f6 0x1dd2017c1730016 0x78c01480890196)))) (q (q (q (w 0x4c3e7402989aa 0x7c40a880290f9a 0x79c3cf82fd03e6 0x1f643dd818702fa) (w 0x14a40b981fb005e 0x51c005805f016e 0xd040a2402980ce 0x3a415b829f1212)) (q (w 0x8a4118822d00be 0x840bc806e805f 0x14416680b903c6 0xbc0fd8a970a52) (w 0x1460b9800b0052 0x37400881791015 0x50c028405f81da 0x8a4118802f00be))) (q (q (w 0x7ec0058029152e 0x4c3d7400b82e6 0x1d22014c7b10f6a 0x292017c74b0096) (w 0x90c115404b8ad6 0x17e529800280a3 0x6a033c4a507f1 0x1c84001401b83f6)) (q (w 0x80c30c8be080df 0x22615280a480ef 0x292048c1b30149 0x157c05240a78ac6) (w 0x32e2aa80a4818f 0x292079c2ad0149 0x844052410f8536 0x1ee03d80a48277)))))) (q (q (q (q (q (w 0x292038c0710149 0x6fc052406d80da 0x51610a80a4827b 0x2920a3c1e50149) (w 0x834052415383da 0x5e60f580a482cb 0x2920bdc2190149 0x87c052417f842e)) (q (w 0x6060fe81f4814b 0x72a0c2c1fd03f1 0x7bc0c9418783fa 0x67631d802e831b) (w 0x1454287825d030d 0x6ce12180b48347 0x6e643781790e8d 0x13dc55389a518bd))) (q (q (w 0xb4430d811a837b 0x1d2c5538c5d15b2 0xa2c41b81910b0a 0xbc39b83a9035e) (w 0x46e27b890b0e86 0x2d2090c3830241 0x1da20c8c02f048a 0x1d2c40581150706)) (q (w 0x6743a38199074a 0x143a141918322 0x6762a285490e7e 0xca05ac0b5005d) (w 0xb6416980d7035a 0x4424e83370176 0x196c4d180eb0952 0x1e1c3bd83b707de)))) (q (q (q (w 0x68c2a585f50eda 0xea400285ed0e86 0xbc1dc83b30e6e 0xce3a58191033a) (w 0x46c3b480750ed9 0x1e1c3be865b017e 0x67439b84030bea 0xcc39f874b0322)) (q (w 0x3ac00880b50332 0x4343b440338766 0x2d43a58033003e 0x6440ce8bd91346) (w 0x52a019c02f0366 0x22e2019c033086a 0x22e203ac03304de 0x22e205ac033096a))) (q (q (w 0x2fe05a80330c02 0xcc45c80b50335 0xce405d81e0816b 0xf040c184790022) (w 0x1d0c29a84af0e8a 0x2d40d7802f0ace 0x2fc2ad873f00ea 0xcc00a80331172)) (q (w 0x80c0ac84f08023 0x242c49f80cd0782 0x1dd40a7874a805f 0x93c2fd40338022) (w 0x2d6127860080eb 0x2fe20084a50809 0x14a43e980551125 0x224087813e81af))))) (q (q (q (q (w 0x13c01d820481d7 0x108a01dc7070d4a 0xca027c07b0096 0x1c403481451896) (w 0x23942548350821b 0xf4055410f894e 0x9c0c3403d815e 0x162c28b845904b6)) (q (w 0x1c4584402788da 0x4c40b380328157 0x4c40348032815f 0x3b409e81d28237) (w 0x178405385fa81db 0xbe40b780a4814f 0x51c09f40a585f6 0x62c2bd82c505f6))) (q (q (w 0x52e0ee80d8828b 0xa120a7c9a30e16 0xc9419141598382 0x29605280b082df) (w 0x47a036c17900da 0x18645ff82b918ba 0x86c24785850986 0x1b344d18a83132e)) (q (w 0xf1c1e486c50d96 0x14ec0d7898b05b2 0x47e001847909ee 0x71404381470035) (w 0x21e048817a8037 0x16c42da8c4301d5 0x163404485b88307 0x18ec09c4187818e)))) (q (q (q (w 0x64603585f30862 0xa4419f847707bd 0x64425485ed0946 0x1dec48788f907de) (w 0x1ac31d80170bea 0xeec1ce8c128337 0x39c0c781dd0526 0x11fc21d84d1093e)) (q (w 0x13dc25182910b8a 0x268c385819b11e2 0x1dec3c2865b121e 0xb8c1f785f50f0e) (w 0x18ec47c88cd09f6 0x644254801700d6 0x61a073c11d005a 0x3c42eb8093004e))) (q (q (w 0x12dc2c5849708b2 0x13426385ed067e 0x12a424f818f08da 0xbec16381b88127) (w 0x164c0c1863705ee 0x60e43781450462 0x60c60b815f0ef9 0x5c44d8337022a)) (q (w 0x201c44588930a7a 0x127c21e846d009a 0x2b9404988910952 0x1ac2f9819105da) (w 0x684068404d81ce 0x39c40382ed009a 0x1402026c0170322 0x5c026806b0c76)))))))) (q (q (q (q (q (q (w 0x3442ff87c481a3 0xbea026c017009a 0x22140d78295049a 0xcc08a804b008a) (w 0x37c3ca87b7137a 0x554039864b024a 0x5cc08187db0256 0x42c03383cf0176)) (q (w 0x23c440e829109a2 0x11c425280170c76 0x1ac0c8804d000a 0x129401580be81a3) (w 0x1df4310815e8057 0x12940d78319106e 0x224410988931136 0xac02582ed000a))) (q (q (w 0x6440688ae5079e 0x1f12002c06b009a 0x1408c802b8206 0x134068880715ca) (w 0x10c2002c191002e 0xcf2026c63b00d6 0x172c2eb84970952 0x5c2d182e102d6)) (q (w 0x1342688053103a 0x1431d829108da 0x12a426340bf80d6 0x6bc07f87b681a3) (w 0x40c3ed812b01a2 0x32c55c87870d52 0x284447884d1017e 0x5c40e80530522)))) (q (q (q (w 0x1ac00288cd009a 0x2643fe404d8c76 0x2ec07181730072 0x42c4118067022e) (w 0x10c414884a509a2 0x24f40678367110a 0x6d44f48289006e 0x18ec02684710aa6)) (q (w 0xe603580050b46 0xda026c54b113d 0x168c58a803793d2 0x21bc25486028133) (w 0x172c2eb80cf092e 0x27a40b582e10132 0xbb402985a30196 0x2b9423680170322))) (q (q (w 0x2fe03580050072 0x21bc0d0833702bd 0x12a424f843d022a 0x224457282ed100e) (w 0x2fc2fa877d00a6 0x226c0c880050496 0xe4445806b002e 0xe400b88070056)) (q (w 0x14b40c0813a8057 0x5ac4118117084a 0x4e40308ae5094a 0x26449e80cf04fa) (w 0x11c42a981b513d2 0x142d180390056 0xca002c06b0be6 0x26004800f001a))))) (q (q (q (q (w 0x5c11180130491 0x3e24f8008801b 0x16b2015c4a90332 0x3401580398c06) (w 0x16d2030c005002e 0xc1204cc46d0b26 0x6dc1d28239054e 0xe0c03581990242)) (q (w 0x102a035c00500c2 0x1ae03580170026 0xbdc16380fb0669 0x164c12f845907ba) (w 0x13a40db846d028a 0xe0c00484d10056 0x1ac1cf83a5000a 0x1403083830192))) (q (q (w 0x13441ed8026817f 0x1f4a013c5d10b92 0x166c0ae80cf85ba 0x292c0138c4281a3) (w 0x243c4d180d10c72 0x2fc3b88c170ef6 0x1ac00b802b003e 0xe0c2f980090192)) (q (w 0x1e0a013c00500c2 0x1dc44df82c5168a 0xa2412282af044a 0x324035802b004e) (w 0x9e00280610706 0x8cc04c8b2f0179 0x2a542e885d30baa 0x2401385a3127a)))) (q (q (q (w 0x9e00280610706 0x66463f80ab0235 0x7c002402b8952 0x3600680270806) (w 0x34030c0670011 0x7c01c400d804e 0x6640138403002e 0xca002c005001a)) (q (w 0x89a006c06900e2 0x3200bc25704ba 0x374166401f858e 0xe626c8008804f) (w 0x22033c58d068d 0x3ac043406988da 0x54c17a83870af6 0x1eaa035c0cb03f6))) (q (q (w 0x21e1b8825105e6 0x2ae43782430f85 0xda05ec1db010d 0x168c49e81b50aa6) (w 0x90c3e8403788e2 0x16340a440bf9122 0x168c026800881a3 0x460778010809b)) (q (w 0x6bc24385c50671 0xbc33e40e38a76 0x58c40d40e78246 0x3be02688ee81d7) (w 0x21da075c0eb11b1 0x43c25b40fb8502 0x45e13b88e4821f 0x7c05241198fb2)))))) (q (q (q (q (q (w 0x7e065815305f2 0x4fa008c0df0021 0x245c0e684fd0e9e 0x288c12380c50b4e) (w 0x3165bb860d1622 0x19ec06282470281 0xc0c47240c58912 0x127c42d40cb9106)) (q (w 0x46401580ea8237 0x4da015c0cb05d6 0x148c13881df0c0e 0xb5c36289a31412) (w 0x5fc47781a709ee 0x2241598535018e 0x51417c80a5047a 0x5e41f782fb06ce))) (q (q (w 0x2ec00888f70062 0x239447d812f003e 0x1fec195881b05d6 0x32c2548131031e) (w 0x240c01588990232 0x50a008c8cb0222 0x4b40c781450462 0x37c24282c70172)) (q (w 0x32c2548011001a 0x2f1447740118232 0x2940bf80c7034e 0x4a405d8b6502f2) (w 0x22403787fb031e 0x32c00f88f7028a 0x4446c84790232 0x19a015c8e51196)))) (q (q (q (w 0x9442d403185d2 0x1fec01883e505ce 0xbe4044816500de 0x7c47b8145021a) (w 0xac0068071058e 0x2394465801111b2 0x1002006c1190196 0x12c065801f00da)) (q (w 0x342598471009e 0x66408d400d8232 0xf404e40118952 0x9ec12a808b1456) (w 0x3aa00fc16902c2 0xbac46581190022 0x1bc46c40118196 0x46447284a9004b))) (q (q (w 0x1a92015c8cb0ff6 0x216a025c37f02be 0x46402588ef0126 0x232c02d87fb0656) (w 0x4444c800d052a 0x239401580250023 0x3446585410ff6 0x239401288f7099e)) (q (w 0xae46588f70ff6 0x46a025c0c5062d 0x94027c1970952 0x239447b802b0f6a) (w 0x963fd88cb0232 0x34008854701dd 0x46425480251196 0x23bc17f88d9099e))))) (q (q (q (q (w 0x1fec465800d009a 0x94065804b1206 0x16042a585b08023 0x11e417f801911de) (w 0x1ed423a804f11b2 0x240c01285a30022 0x46447287fb0096 0x4606588cb001a)) (q (w 0x151c1bf83c106bd 0x6a40d680bc8033 0x196c1cc80ff040e 0x241439986f10d52) (w 0x23bc02988f70a82 0x12a446c84790032 0x5f442d846d09e6 0x23ec45b805b052a))) (q (q (w 0xcb4465800d11ca 0x6dc44c81951206 0x440c780cb1036 0x29341c740198232) (w 0xf405482a9010a 0x23400f8b65024e 0x1ed423a84c710b6 0x63c0ca81b70032)) (q (w 0xb9c06580110232 0x90447240118022 0xb1c27c80fc8033 0xd9c17b85cf0bb6) (w 0x15f200fc0bb129a 0xfd409a84f70a76 0x2040ab88f700fe 0x268c32b803702b6)))) (q (q (q (w 0x1b341b3836b06e2 0x1f4498894d0d8a 0x236423c80d3099a 0x22dc0d7801f0216) (w 0xcac0bb88e511f6 0x216c039804b1206 0x66444c82950032 0x1fec008881b001a)) (q (w 0x13461240198232 0x64477855d07a2 0x11c408c84b310b6 0x10436c40198022) (w 0x7e259855d009a 0x961778383015d 0x12447b853b0411 0x9441b38647006e))) (q (q (w 0x9444c82950732 0x56c0ab807f026a 0x260432186570dda 0x1f416c86cb0d9a) (w 0x32c00f88ef035e 0x1cc227847901a6 0x216c26088d9066e 0xa1c3d480611206)) (w 0x23ec45b81770032 0x100c006811d11ca 0x464008881b0966 0xd8ff6))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,8322211925),(2,121),(3,112710479192197),(4,204),(5,100609676443681),(6,1116978477548347409),(7,14497259680),(8,136352864600117),(9,8120885333),(10,10268639318),(11,1067480666646577192),(13,869298644212678696),(14,7379152540330889650201),(16,136353670201372),(17,1490969),(19,1098978924661202996),(20,136353670103056),(22,548888),(23,1032479775496354295908254785561),(24,574473397053909689020403974276),(25,9798992004),(26,8412670108016457359385),(27,15503794366),(28,1810589),(29,125732122491488924701327367),(34,7969930299079092658311),(39,1117009815845085304),(40,106111194005528),(42,16711688345),(43,1253462),(47,1531271707766267929),(49,905311496300560519),(50,1130509070056456244),(52,209),(53,127005874356264),(55,3800421139085892427805),(57,112713431982213),(58,16712106024),(59,38094356125740295076283726161251867060432741376021),(61,110511187370024),(65,262470492295739760873408970758),(67,3434459054421676696904829147278699238827016196),(71,12819341489),(72,95118829191208),(74,1071984268623208631),(76,130855642464429),(77,12214517785),(79,704576),(80,12953321524),(81,8117504253867792375965),(83,16711983144),(85,819690320177823768),(86,792717656788680840),(88,1044926384022028328),(89,47283362340889),(90,16711876648),(91,127008962437172),(95,1026875694917255192),(96,16980582486),(99,15638241320),(100,12953509940),(101,16644489336),(103,126454038577239),(104,125907571703981),(107,136896043286552),(108,20771337599837721755763337266649415684),(109,109961364037704),(110,84122639949876),(112,86321663205428),(113,31133566480222945857052692),(114,117107988783156),(115,20771276772418066938952621419057545224),(116,86321931657268),(118,846760851511083048),(120,117108257234996),(121,11879456808),(122,136899399024664),(123,2031702),(124,117107988668468),(125,1121512865716142134),(130,16711688264),(131,136899398795288),(135,1031441426414731384),(139,16643981337),(140,16644243576),(143,17614360282429496646496306924706144276),(144,12953551031),(158,90718635196456),(162,12282331176),(163,100617059360808),(165,17979630097842858151111933999928537181339597799759201393754116),(166,1121517267454238873),(167,21545544932026387227182504230299722810808166063516315421818884),(168,103915527053364),(170,120959769190545),(172,1031424929914322984),(179,104465886683271),(182,3726625148993387438100),(183,1387177408666705940),(184,16712007732),(186,136903426236500),(188,100616522227752),(189,1044931881714614312),(194,1035923583015108649),(196,3948067158065498464297),(197,12282380460),(198,125907034890292),(201,12752183348),(207,450585),(208,990909028292042804),(210,17281728725311295388871088463302262801),(213,1098968479300739124),(221,1098976176620339252),(222,257522661737848336671320621092),(224,125905154768936),(225,1031427681042202664),(227,125905692565556),(228,255046176679795873351960272937),(234,16712114228),(235,1121512861286957081),(238,886464203882927368394676707396),(241,16443416628),(244,126450683011127),(251,16443547700),(253,12282388532),(255,959364588843016244),(261,1098981675453677620),(276,12282331188),(278,12282355764),(282,1121506268646277172),(283,136351656640599),(285,7379400237759766896661),(289,12953264180),(292,116554071703607),(295,16712015912),(300,1031424930250530868),(304,8486204891529061244949),(306,125907840344228),(309,1031422181739896884),(310,9003056068993060732965),(311,16711360552),(313,689132665597231156),(314,125351037165593),(315,136347495620633),(319,7674566190327542120582),(326,954848892909838389),(332,12282282036),(336,16711753881),(347,783716505653289012),(349,125906363514932),(352,16711360564),(358,134152700723252),(362,15348154995619142377510),(366,126450683011097),(371,136354274189432),(384,16710811720),(385,136347495620663),(395,139104865648760),(398,107598198429891477224464425),(404,31133566511758590756855849),(413,12544240881519320178708),(418,136904834859108),(424,136349643374679),(426,402911604467305548626650698080924291088388),(428,127005875388591),(433,130854166053036),(443,16710926366),(498,1026937276696404100),(507,108202661339699891323461673),(509,110511187460232),(525,15385039468870591127572),(531,12214525977),(536,16913170556),(539,16443228343),(638,15436906723),(658,108202919607636519171989542),(660,2040039),(688,16711983305),(769,10201260087),(805,120959769223321),(806,1823994134176776196),(844,11363487112520941248532),(854,126941269622481847775969294),(888,3547457),(900,3481929),(941,3449191),(942,3481959),(968,126034354072493372836585513),(996,51177427936563469212387987541813526534),(1069,16644669560),(1080,1491011),(1103,130857454837965),(1154,1540287703248683081),(1157,3416421),(1159,3383639),(1169,119307280253000),(1174,2793793),(1182,16779108542),(1183,3416405),(1216,3416373),(1233,3383655),(1236,15384967400829514850324),(1271,12544240884268099321929),(1286,267426484283635815526437519368),(1302,109957001838617),(1304,9224471039422963835027),(1313,1873554075674099785),(1322,2040021),(1336,2941269),(1338,2040009),(1363,13208332683068834390054),(1429,26296571794562482897592324),(1444,14905446628855839596585),(1470,5771812889),(1485,16711983320),(1486,16711983257),(1487,7969817696441138839687),(1500,13208620914545437368393),(1501,2040037),(1504,16712106185),(1505,100065759387672),(1554,8560325196876743254212),(1582,2150190453584401461496005454520324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2756145 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x115c13f828d00c5 0x65c027815510b6 0x11c400687b500f2 0x192a006c1190022) (w 0x44006801985ce 0x15444a400d8232 0x15444840118faa 0x543e7401f8fa2)) (q (w 0x9606088e6802b 0xae3e580551115 0x1f3201ec5fd0019 0x129c01e404181f6) (w 0xf600688cf0bc6 0x3cc0a280170b71 0x11c02c87b108ea 0x2eec46e80b301ce))) (q (q (w 0x14a446f8b7d10f2 0xf404f824f019a 0x34180800d004a 0x5c5dd8034802f) (w 0xc04006803d0912 0x129c0eb4017801a 0xd60068017016a 0x5a01ec101101d)) (q (w 0xbc16a4049884e 0x40c17c881303a2 0x28b429482dd0006 0x29c00b803514ea) (w 0x12412785fb0b9e 0x2954006402f801a 0x12452a8174806b 0x40c1bb4049801a)))) (q (q (q (w 0x5c017800d02da 0x3092025c049019a 0x158444880e30776 0x224c2b384b108e2) (w 0x33402581051116 0x3401785290092 0x13e29482dc809b 0x47a029c56104e9)) (q (w 0x38c08183ab102e 0xcb4516804f00a6 0x12c0248003019a 0x134006802f002e) (w 0x340e480f4802f 0x7a2017c017002a 0x5c00a800d0a52 0xd412480408093))) (q (q (w 0xd600b8015001a 0x17ea020cbbb0019 0x180c3e18383086e 0x9bc12780150f8a) (w 0x32025c017001a 0x180c00a404d814e 0x13e00b800d04de 0x242c4d4807713dd)) (q (w 0x6f45538759127e 0x17ec2e782f903a2 0x13dc29c804f0f86 0xcb402687d10782) (w 0x9bc12787d30096 0xd423c80030a52 0x12e0068017002a 0x53a026c0690299))))) (q (q (q (q (w 0x6f43a6875303b6 0x13dc26480c301aa 0x5b41e081af063a 0x1504020801f0652) (w 0xc006801101ae 0x5c0258015006a 0x14a401787d28023 0x445ce8017001a)) (q (w 0x454409804b001a 0x12200fc017002a 0x44025801f0392 0x1ab200fc017002a) (w 0x1d6c2ce8b49012e 0x20c32687c9010e 0xae462e81130a46 0x1a640b783c30b86))) (q (q (w 0xb44c089a905a6 0xd40018011065a 0x150400a83ef0faa 0x5c00685290fa6) (w 0x11e4521402f8096 0x149410082d08083 0x103c0ee845d0b86 0x1cbc384875d0812)) (q (w 0x122c08980d9120a 0x260401780c301aa 0x132426187bb0082 0xc008832d08f2) (w 0x541f787d5006a 0x3429487d30a82 0xb42017c04b002e 0x1262e184f504da)))) (q (q (q (w 0x147c2cd889f0011 0x124482872f0eba 0x260449f848d0776 0xc008832d08f2) (w 0x1f4c2a0801507de 0x17842ad804b0a52 0xd4017800d0fa2 0xd423c8a43002e)) (q (w 0x3429487d3002a 0xbc1944009802e 0x3429487d30012 0x12c00b8015006a) (w 0x4cc02383548013 0x1e4401d818f0d4a 0x2ec06180d504c2 0xd140b683c1035e))) (q (q (w 0xb429486010a6a 0xc008832d0096 0x12d400f8015006a 0x7e00b800d0012) (w 0x1fcc017c0390099 0xd400a8b9b00de 0x5c0068009096a 0x1d640a54009803e)) (q (w 0x1e4401d84c90e0e 0xca40c480c301aa 0x5b41e081af09ee 0x7c1f785410012) (w 0xc0258011065a 0x2600b8015006a 0x4600b800d020e 0x5c00482a10055)))))) (q (q (q (q (q (w 0x231200fc011001a 0x3400485290542 0x8ec08f402b8022 0x2401688c71186) (w 0xc00f832d04de 0x2e6c00b8015006a 0x44017802b096a 0x3400882a1001a)) (q (w 0x360a382f48013 0x1f3a004c0050011 0x143ec401180ae 0x3c4087885a802f) (w 0x7e00b80050012 0x5ec058808f02cd 0xb6063802b82f2 0x1407b8277003d))) (q (q (w 0xbe0028116803f 0x2400f855b02e1 0x1f3c121888e803f 0x240b840358012) (w 0x9600180248073 0x6ea01dc00511b1 0x240c940478012 0x12e00480dc8093)) (q (w 0x3e2026c00901c9 0x240ea404f8012 0x15600481e280a7 0x7ea02bc00903ed) (w 0x240e340598012 0x186004820a80b7 0x322031c00902a1 0x2411640678012)))) (q (q (q (w 0x196004806480d3 0x282036c00903fd 0x24135406f8012 0x1de0048b2a80e3) (w 0x14203cc00904b1 0x2414c40518012 0x1fe00482b680fb 0xb02040c0090575)) (q (w 0x2416640838012 0x21e00480b6810b 0x382044c0090469 0x24139408b8012) (w 0x23e00480e8811b 0x90a049c0090381 0x240c640978012 0x27e004813c813b))) (q (q (w 0x682005c0090015 0x2411440a18012 0x2460048090814b 0x70a054c0090355) (w 0x240ac40af8012 0x2ce00480ec8163 0x6a013c009004d 0x2405f401b8012)) (q (w 0x2ae00480aa816b 0xc0a004c00900d5 0x12d4181406b9736 0x1ae002801500d6) (w 0x1ae03586030f9d 0x239205bc26510b5 0x67c03540b98212 0x145dd888280d7))))) (q (q (q (q (w 0x224465406b80d6 0x9418b40898f96 0xb404640bd8862 0x2bc049801f0f9a) (w 0xca046c06b0162 0x24c02b80790152 0xac00b80a980d6 0x24c2f980010a6a)) (q (w 0x6008806b015e 0x24c3ec802d0151 0x45dd806b015e 0xe446c4001811a) (w 0xb600f80c7000a 0x164038808b0065 0x2da01cc06b0162 0x241446540718126))) (q (q (w 0x17c38f890f00e2 0x31c01580390042 0x7c47288f708f2 0x1ac0578093010e) (w 0x29c000802d000a 0xae00f803a8003 0x232c29a82950349 0x2b406880310052)) (q (w 0x184021803f04aa 0x74402d80330ff6 0x29401380bb011e 0x1f6403c808100fa) (w 0x7c02b802b0026 0x2eec000806b0022 0x408180f68003 0x1440d40019776)))) (q (q (q (w 0x2262000cbbb0002 0x40358005013a 0x13c01940019776 0x27c0234013809a) (w 0xcea00fc055009e 0x13340d8893f00ee 0xfdc19481bd0eb2 0xa630f8a0c804f)) (q (w 0xae44c80970fb1 0x28c2016c0050195 0x32018c03300ca 0xc2006c0590712) (w 0xbe2009c0550026 0x7c036801302f2 0xfea009c00d00b2 0x29c44f7401f80f6))) (q (q (w 0x133400f88cb154e 0xcc03f804b0ff6 0x2940e881790122 0xc00688ef00fa) (w 0x13f4009803b08f2 0x216a00fc0010a36 0x3dc3ec801f00e6 0xc61c6802d000a)) (q (w 0x1c7c03e89a31771 0x133401888cb13de 0x7c05980630ff6 0xc00688ef0fb2) (w 0x4c01d80f708f2 0x146c27e802d000a 0x1413b8001071a 0x2447b400381ee))))))) (q (q (q (q (q (w 0xe001802d000a 0xc004c05300e9 0xac05c88828007 0x482006c003000a) (w 0x1444c800d0036 0x1f32001c0090006 0x8da004c03b0106 0x440028bc30106)) (q (w 0x284272800e801b 0x2452a80170952 0x29544414009801a 0x36002809b0212) (w 0x24006803d10ed 0x239452a8276801b 0x260048a55000a 0x3400481750075))) (q (q (w 0x222c04b87ca8013 0x3e2448008801b 0xdc2d185530129 0x28c0c5401188e2) (w 0x11b400384d907ca 0x164201800510b6 0xe62003c001001e 0x2ec1448493125a)) (q (w 0x18dc5cf83bb0b6a 0x614022859306ce 0x1a403e818b0092 0x8419884cd10b6) (w 0x11e405e89230032 0x2264005805901ee 0x14465801108e2 0x3c0018009005a)))) (q (q (q (w 0x24f2008c0050232 0xe6403083670b92 0x264144825304aa 0x168c1ac86f106c6) (w 0x27bc42d88f70e52 0x8419884cd0652 0x1405e88ef000e 0x3dc005805908f2)) (q (w 0x400780030012 0x3dc016801106a2 0x29d4002c0051132 0x23745e0801c800f) (w 0x1402985f3002a 0x2e00080090006 0x1404181090fa1 0x12007c0010016))) (q (q (w 0x21c401340118106 0x2429d81d905d6 0x42404440138006 0x3c00985f3000e) (w 0x2400280250016 0x20c08487d2801f 0x2c0028529001e 0x20c13a87d0801f)) (q (w 0x56000800b000a 0x21405d841b0081 0x14c2f980890f86 0x3c0038011000a) (w 0x3e004800b002a 0xfbc1e0805d0051 0x14ec00280250652 0x2c007801509ee))))) (q (q (w 0x4406d80090006 0x33a001c00b000e 0x14a400580030106 0x161c68003800a) (w 0x5a003c0970005 0xc2018105005e 0x4c01a4009800e 0x14400b800d01ae)) (q (w 0xc0028009016a 0xbac0118001000e 0xc03380aa8003 0x601780050002) (w 0x13a4037400580a6 0x1400080030bfa 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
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
  intro h11 h28 h44 h58 h59 h64 h81 h92 h111 h112 h120 h123 h127
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u109 := (R u127 (R u112 (R u111 Z2411 111) 112) 127)
  have u107 := (R u127 (R u112 (R u111 Z2414 111) 112) 127)
  have u103 := (R u127 (R u112 (R u111 Z2416 111) 112) 127)
  have u79 := (R u127 (R u112 (R u111 Z2418 111) 112) 127)
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2756145 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3963 u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,Z992,(R (R Z1817 u103 103) u107 107),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z262,Z4060,Z262,Z262⟩,(R u85 Z1166 85),(R u57 Z2080 57),Z3437⟩,⟨⟨(R u11 Z518 11),Z4159,(R u11 Z518 11),(R u11 Z518 11)⟩,(R u21 Z1452 21),Z2547,Z3645⟩,⟨Z791,Z1584,Z2753,Z3861⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3983,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1041 u92 92),Z1867,(R u64 Z3173 64)⟩,⟨⟨Z376,Z4081,Z376,Z376⟩,Z1219,Z2169,Z3506⟩,⟨(R u11 Z567 11),Z1504,(R Z2616 u59 59),Z3708⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1655 u92 92) u128 128),(R (R Z2830 u56 56) u63 63),(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4021,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1078 21),(R u37 Z1910 37),Z3317⟩,⟨⟨Z466,(R Z4104 u107 107),Z466,Z466⟩,(R u121 Z1268 121),Z2329,Z3559⟩,⟨(R (R (R Z666 u69 69) u79 79) u109 109),Z1529,Z2657,Z3749⟩,⟨Z924,Z1726,(R u57 Z2926 57),Z3923⟩⟩,⟨⟨⟨Z164,(R Z4040 u107 107),Z164,Z164⟩,(R u85 Z1111 85),(R u37 Z1971 37),Z3352⟩,⟨⟨Z491,(R Z4127 u107 107),Z491,Z491⟩,(R Z1336 u92 92),Z2375,Z3602⟩,⟨Z719,Z1548,Z2687,Z3792⟩,⟨Z959,Z1760,(R u121 Z2974 121),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3967 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1015 u28 28),(R Z1839 u44 44),(R u57 Z3124 57)⟩,⟨⟨Z284,Z4066,Z284,Z284⟩,Z1182,Z2117,Z3456⟩,⟨(R u11 Z522 11),(R u21 Z1464 21),(R Z2563 u58 58),Z3656⟩,⟨(R Z802 u48 48),(R u127 Z1597 127),(R u120 Z2790 120),Z3865⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3993,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1050 21),(R u37 Z1875 37),Z3194⟩,⟨⟨Z401,Z4087,Z401,Z401⟩,(R u120 Z1224 120),(R u112 Z2262 112),Z3515⟩,⟨(R (R Z612 u75 75) u92 92),Z1511,Z2630,Z3715⟩,⟨Z894,Z1659,(R u127 Z2850 127),Z3904⟩⟩,⟨⟨⟨Z147,Z4026,Z147,Z147⟩,(R u21 Z1082 21),(R u101 Z1932 101),Z3322⟩,⟨⟨Z473,Z4109,Z473,Z473⟩,Z1288,Z2346,Z3566⟩,⟨Z677,Z1536,Z2667,Z3773⟩,⟨Z929,Z1732,(R u121 Z2931 121),Z3927⟩⟩,⟨⟨⟨Z175,Z4045,Z175,Z175⟩,(R u21 Z1131 21),(R u112 Z2048 112),Z3380⟩,⟨⟨Z497,Z4141,Z497,Z497⟩,(R Z1340 u92 92),(R u112 (R u111 Z2468 111) 112),Z3610⟩,⟨Z723,Z1554,(R u120 Z2691 120),Z3818⟩,⟨Z969,Z1765,(R u121 Z2978 121),Z3947⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R (R Z3971 u79 79) u107 107),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1021,(R Z1843 u44 44),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z293,Z4071,Z293,Z293⟩,Z1193,(R (R Z2141 u44 44) u58 58),Z3471⟩,⟨(R u11 Z529 11),(R u85 Z1478 85),Z2589,Z3663⟩,⟨Z817,Z1620,(R u120 Z2794 120),Z3872⟩⟩,⟨⟨⟨Z88,Z4003,Z88,Z88⟩,(R u85 Z1062 85),(R u37 Z1885 37),(R Z3207 u128 128)⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z4092,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,Z1229,(R u112 Z2266 112),Z3522⟩,⟨(R (R Z616 u75 75) u92 92),Z1516,(R Z2645 u123 123),Z3722⟩,⟨Z899,(R u37 (R u1 Z1678 1) 37),(R (R u120 Z2906 120) u128 128),(R Z3908 u107 107)⟩⟩,⟨⟨⟨Z155,Z4031,Z155,Z155⟩,Z1102,(R u101 Z1937 101),Z3327⟩,⟨⟨Z477,Z4116,Z477,Z477⟩,(R (R Z1310 u28 28) u58 58),(R u112 Z2366 112),Z3572⟩,⟨Z687,Z1540,(R u120 Z2678 120),Z3780⟩,⟨Z936,Z1750,(R u121 Z2939 121),Z3932⟩⟩,⟨⟨⟨Z181,Z4051,Z181,Z181⟩,(R u21 Z1142 21),(R u120 (R u112 Z2054 112) 120),Z3399⟩,⟨⟨Z501,Z4146,Z501,Z501⟩,(R u11 Z1358 11),(R u112 Z2479 112),Z3619⟩,⟨(R Z748 u47 47),Z1561,(R u37 (R u21 Z2710 21) 37),Z3830⟩,⟨Z980,Z1774,(R u121 Z2982 121),(R Z3951 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3976 u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1037 u92 92),Z1857,Z3166⟩,⟨⟨(R Z323 u5 5),Z4076,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1213,Z2165,Z3498⟩,⟨(R u11 Z533 11),Z1496,Z2593,Z3670⟩,⟨(R u112 Z822 112),(R Z1627 u28 28),Z2804,Z3881⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z4017,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,(R u85 Z1073 85),(R (R (R u101 (R Z1904 u69 69) 101) u103 103) u109 109),(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨⟨(R Z455 u75 75),Z4098,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u57 Z1245 57),(R Z2273 u107 107),Z3539⟩,⟨Z622,Z1520,Z2650,Z3742⟩,⟨Z908,(R u101 (R u65 Z1704 65) 101),(R (R u120 Z2911 120) u128 128),Z3918⟩⟩,⟨⟨⟨Z159,Z4036,Z159,Z159⟩,(R u85 Z1107 85),Z1957,Z3338⟩,⟨⟨Z481,Z4121,Z481,Z481⟩,(R (R Z1314 u28 28) u58 58),(R u112 Z2370 112),Z3589⟩,⟨Z695,Z1544,Z2683,Z3786⟩,⟨Z945,Z1754,(R u121 Z2943 121),Z3937⟩⟩,⟨⟨⟨Z185,(R Z4055 u107 107),Z185,Z185⟩,Z1154,(R u57 Z2067 57),Z3427⟩,⟨⟨Z505,Z4152,Z505,Z505⟩,(R (R (R Z1391 u75 75) u92 92) u123 123),Z2511,Z3637⟩,⟨Z780,(R Z1577 u63 63),(R u101 (R u85 Z2736 85) 101),Z3854⟩,⟨(R Z985 u81 81),Z1787,(R (R Z3099 u123 123) u128 128),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3964 u79 79),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1011 u28 28),Z1818,Z3105⟩,⟨⟨(R Z270 u5 5),Z4062,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1167 85),(R u57 Z2083 57),Z3439⟩,⟨⟨(R u11 Z519 11),Z4165,(R u11 Z519 11),(R u11 Z519 11)⟩,(R u21 Z1456 21),Z2551,Z3651⟩,⟨Z794,(R u127 Z1586 127),Z2770,Z3862⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3985,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1044 21),Z1869,(R u64 Z3174 64)⟩,⟨⟨Z377,Z4082,Z377,Z377⟩,Z1220,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3508⟩,⟨(R (R Z591 u28 28) u44 44),Z1506,(R Z2618 u59 59),Z3710⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1656 u128 128),(R u127 (R u120 Z2837 120) 127),Z3898⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4022,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1079 21),(R u37 Z1911 37),Z3318⟩,⟨⟨Z469,Z4106,Z469,Z469⟩,(R u121 Z1271 121),Z2335,Z3560⟩,⟨(R (R (R Z668 u69 69) u79 79) u109 109),Z1530,Z2661,Z3756⟩,⟨Z925,Z1727,(R u57 Z2927 57),Z3924⟩⟩,⟨⟨⟨Z165,Z4042,Z165,Z165⟩,(R u85 Z1112 85),Z2011,Z3359⟩,⟨⟨Z492,(R Z4128 u107 107),Z492,Z492⟩,(R Z1337 u92 92),(R u112 (R u111 Z2462 111) 112),Z3603⟩,⟨Z720,Z1550,Z2688,Z3810⟩,⟨Z962,Z1761,(R u121 Z2975 121),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3968 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1016,(R Z1840 u44 44),(R Z3129 u63 63)⟩,⟨⟨Z287,Z4067,Z287,Z287⟩,Z1187,Z2135,Z3458⟩,⟨(R u11 Z524 11),(R u21 Z1467 21),(R Z2565 u58 58),Z3658⟩,⟨(R Z803 u48 48),(R Z1600 u79 79),(R u120 Z2791 120),Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3995,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1057 21),(R u37 Z1876 37),Z3204⟩,⟨⟨Z403,Z4088,Z403,Z403⟩,(R u120 Z1226 120),Z2263,Z3517⟩,⟨(R Z613 u75 75),Z1512,(R Z2641 u123 123),Z3716⟩,⟨Z896,(R u37 (R u1 Z1666 1) 37),(R u120 Z2886 120),Z3905⟩⟩,⟨⟨⟨Z149,Z4027,Z149,Z149⟩,(R u21 Z1083 21),(R u101 Z1933 101),Z3323⟩,⟨⟨Z474,Z4111,Z474,Z474⟩,Z1294,Z2347,Z3568⟩,⟨Z678,Z1537,(R u120 Z2674 120),Z3774⟩,⟨(R Z930 u81 81),Z1734,(R u121 Z2932 121),Z3928⟩⟩,⟨⟨⟨Z176,Z4047,Z176,Z176⟩,(R u21 Z1133 21),(R u120 Z2049 120),Z3384⟩,⟨⟨Z498,Z4142,Z498,Z498⟩,Z1341,(R u112 (R u111 Z2470 111) 112),Z3613⟩,⟨(R u11 Z735 11),Z1556,(R u120 Z2692 120),Z3820⟩,⟨Z970,Z1770,(R u121 Z2979 121),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3973 u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1022,(R Z1844 u44 44),Z3158⟩,⟨⟨(R Z294 u69 69),Z4072,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1194,(R Z2142 u58 58),Z3488⟩,⟨(R u11 Z530 11),(R u85 Z1481 85),Z2590,Z3665⟩,⟨(R u112 Z818 112),(R u64 Z1621 64),(R u120 Z2795 120),Z3874⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z4006,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,(R u85 Z1064 85),(R u37 (R Z1888 u5 5) 37),(R Z3208 u128 128)⟩,⟨⟨(R u11 (R u1 Z417 1) 11),Z4093,(R u11 (R u1 Z417 1) 11),(R u11 (R u1 Z417 1) 11)⟩,Z1235,(R u112 Z2267 112),Z3524⟩,⟨(R Z617 u92 92),Z1517,(R Z2646 u123 123),Z3724⟩,⟨Z901,(R u101 (R u65 Z1692 65) 101),(R (R u120 Z2907 120) u128 128),Z3913⟩⟩,⟨⟨⟨Z156,Z4032,Z156,Z156⟩,(R u85 Z1103 85),(R u101 Z1938 101),Z3328⟩,⟨⟨Z478,Z4117,Z478,Z478⟩,(R (R Z1311 u28 28) u58 58),(R u112 Z2367 112),Z3574⟩,⟨Z689,Z1541,(R u120 Z2679 120),Z3782⟩,⟨Z941,Z1751,(R u121 Z2940 121),Z3933⟩⟩,⟨⟨⟨Z182,Z4052,Z182,Z182⟩,(R u21 Z1143 21),(R u112 Z2055 112),Z3412⟩,⟨⟨Z502,Z4148,Z502,Z502⟩,(R (R Z1363 u28 28) u59 59),(R (R u112 Z2487 112) u128 128),Z3620⟩,⟨Z777,Z1565,(R u37 (R u21 Z2716 21) 37),Z3833⟩,⟨Z982,Z1775,Z3052,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z3978 u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1038,Z1859,Z3167⟩,⟨⟨(R Z326 u5 5),Z4077,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u120 Z1215 120),Z2166,Z3500⟩,⟨(R u11 Z538 11),Z1500,Z2594,Z3689⟩,⟨(R u112 Z823 112),Z1635,Z2806,Z3887⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4018,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1905,(R u64 Z3277 64)⟩,⟨⟨Z459,Z4099,Z459,Z459⟩,(R u57 Z1248 57),(R u37 Z2284 37),Z3543⟩,⟨(R Z640 u5 5),Z1524,Z2651,Z3743⟩,⟨Z920,Z1712,(R u57 Z2923 57),(R Z3919 u79 79)⟩⟩,⟨⟨⟨Z160,Z4037,Z160,Z160⟩,(R u85 Z1108 85),(R u37 Z1959 37),Z3339⟩,⟨⟨Z486,Z4122,Z486,Z486⟩,Z1331,(R u112 Z2371 112),Z3596⟩,⟨Z697,Z1545,(R u120 Z2684 120),Z3787⟩,⟨Z946,Z1755,(R u121 Z2944 121),Z3938⟩⟩,⟨⟨⟨Z187,Z4057,Z187,Z187⟩,(R u85 Z1156 85),(R u57 Z2070 57),Z3428⟩,⟨⟨Z506,Z4156,Z506,Z506⟩,(R (R (R Z1392 u75 75) u92 92) u123 123),(R u121 Z2516 121),Z3639⟩,⟨Z783,(R Z1579 u63 63),(R u101 (R u85 Z2742 85) 101),Z3858⟩,⟨(R Z988 u81 81),Z1788,(R (R (R Z3100 u92 92) u123 123) u128 128),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3965 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1013 u28 28),Z1819,(R u57 Z3111 57)⟩,⟨⟨(R Z271 u5 5),Z4063,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u85 Z1168 85),(R u121 Z2100 121),Z3445⟩,⟨(R u11 Z520 11),(R u21 Z1458 21),Z2560,Z3652⟩,⟨(R Z800 u48 48),(R u127 Z1588 127),Z2771,Z3863⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3987,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1046 21),Z1870,Z3178⟩,⟨⟨Z378,(R Z4083 u107 107),Z378,Z378⟩,(R u120 Z1221 120),(R u112 Z2260 112),Z3509⟩,⟨Z602,Z1507,(R Z2619 u59 59),Z3712⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1657 u92 92) u128 128),(R u120 Z2839 120),Z3900⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4023,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1080 21),(R u37 Z1912 37),Z3319⟩,⟨⟨Z471,Z4107,Z471,Z471⟩,(R u121 Z1274 121),Z2336,Z3563⟩,⟨(R (R (R Z670 u69 69) u79 79) u109 109),Z1532,Z2662,Z3763⟩,⟨Z926,Z1728,(R u57 Z2928 57),Z3925⟩⟩,⟨⟨⟨Z172,Z4043,Z172,Z172⟩,Z1129,Z2024,Z3372⟩,⟨⟨Z495,(R Z4130 u107 107),Z495,Z495⟩,(R Z1338 u92 92),(R u112 (R u111 Z2465 111) 112),Z3606⟩,⟨Z721,Z1551,Z2689,Z3816⟩,⟨Z967,Z1762,(R u121 Z2976 121),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3969 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1018,Z1841,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z288,Z4068,Z288,Z288⟩,Z1188,(R (R Z2138 u44 44) u58 58),Z3467⟩,⟨(R u11 Z525 11),Z1470,(R Z2567 u58 58),Z3660⟩,⟨Z815,Z1606,(R u120 Z2792 120),Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3997 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1879 37),(R Z3205 u128 128)⟩,⟨⟨Z404,Z4089,Z404,Z404⟩,(R u120 Z1227 120),Z2264,Z3519⟩,⟨(R (R Z614 u75 75) u92 92),Z1513,(R Z2642 u123 123),Z3718⟩,⟨Z897,(R u37 (R u1 Z1672 1) 37),(R u120 Z2889 120),Z3906⟩⟩,⟨⟨⟨Z150,Z4028,Z150,Z150⟩,(R u21 Z1084 21),(R u101 Z1934 101),Z3325⟩,⟨⟨Z475,Z4112,Z475,Z475⟩,Z1296,Z2348,Z3569⟩,⟨Z681,Z1538,Z2676,Z3775⟩,⟨(R Z932 u81 81),Z1735,(R u121 Z2933 121),Z3929⟩⟩,⟨⟨⟨Z177,Z4048,Z177,Z177⟩,(R u21 Z1140 21),(R u120 (R u112 Z2051 112) 120),Z3385⟩,⟨⟨Z499,Z4143,Z499,Z499⟩,(R u11 Z1353 11),(R u112 Z2472 112),Z3615⟩,⟨(R u11 Z736 11),Z1558,Z2693,Z3823⟩,⟨Z971,Z1771,(R u121 Z2980 121),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3974 u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1025,Z1848,(R u64 Z3161 64)⟩,⟨⟨Z308,Z4073,Z308,Z308⟩,Z1199,(R (R Z2143 u44 44) u58 58),Z3495⟩,⟨(R u11 Z531 11),(R u85 Z1487 85),Z2591,Z3666⟩,⟨(R u112 Z819 112),(R u64 Z1622 64),Z2797,Z3875⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4011,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1066 85),(R u101 Z1890 101),(R Z3210 u128 128)⟩,⟨⟨(R u11 (R u1 Z420 1) 11),Z4094,(R u11 (R u1 Z420 1) 11),(R u11 (R u1 Z420 1) 11)⟩,(R u57 Z1239 57),(R u112 Z2268 112),Z3528⟩,⟨Z619,Z1518,Z2647,Z3733⟩,⟨Z903,(R u101 (R u65 Z1698 65) 101),(R (R u120 Z2909 120) u128 128),Z3915⟩⟩,⟨⟨⟨Z157,Z4034,Z157,Z157⟩,(R u85 Z1104 85),(R u101 Z1939 101),Z3331⟩,⟨⟨Z479,Z4118,Z479,Z479⟩,(R (R Z1312 u28 28) u58 58),(R u112 Z2368 112),Z3577⟩,⟨Z690,Z1542,(R u120 Z2680 120),Z3783⟩,⟨Z943,Z1752,(R u121 Z2941 121),Z3934⟩⟩,⟨⟨⟨Z183,Z4053,Z183,Z183⟩,(R u21 Z1144 21),(R u120 (R u112 Z2057 112) 120),Z3424⟩,⟨⟨Z503,Z4149,Z503,Z503⟩,(R (R Z1389 u92 92) u123 123),Z2488,Z3632⟩,⟨Z778,Z1570,(R u37 (R u21 Z2719 21) 37),Z3835⟩,⟨(R Z983 u81 81),Z1782,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z3954⟩⟩⟩,⟨⟨⟨⟨Z61,(R Z3979 u79 79),Z61,Z61⟩,(R Z1039 u92 92),Z1865,Z3168⟩,⟨⟨(R (R (R Z352 u69 69) u79 79) u103 103),Z4079,(R (R (R Z352 u69 69) u79 79) u103 103),(R (R (R Z352 u69 69) u79 79) u103 103)⟩,(R u120 Z1217 120),Z2167,Z3501⟩,⟨Z565,Z1501,Z2610,Z3696⟩,⟨(R Z824 u79 79),(R Z1653 u92 92),Z2825,Z3892⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4019,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1076,(R u37 Z1906 37),(R u64 (R (R (R Z3285 u48 48) u56 56) u63 63) 64)⟩,⟨⟨Z463,Z4100,Z463,Z463⟩,Z1256,(R u37 Z2296 37),Z3545⟩,⟨(R Z643 u5 5),Z1525,Z2655,Z3746⟩,⟨Z922,Z1723,(R u57 Z2924 57),Z3920⟩⟩,⟨⟨⟨Z161,Z4038,Z161,Z161⟩,(R u85 Z1109 85),(R u37 Z1961 37),Z3341⟩,⟨⟨Z488,(R Z4125 u107 107),Z488,Z488⟩,Z1334,Z2372,Z3598⟩,⟨Z709,Z1546,(R u120 Z2685 120),Z3789⟩,⟨Z954,Z1756,(R (R u121 Z2945 121) u123 123),(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z258,Z4058,Z258,Z258⟩,(R u85 Z1157 85),(R u57 Z2074 57),Z3433⟩,⟨⟨Z510,Z4157,Z510,Z510⟩,(R (R Z1393 u75 75) u123 123),(R Z2537 u81 81),Z3641⟩,⟨Z785,Z1580,(R u101 (R u85 Z2745 85) 101),Z3859⟩,⟨Z989,Z1801,(R (R (R Z3101 u92 92) u123 123) u128 128),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3966 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1014 u28 28),Z1822,(R u57 Z3112 57)⟩,⟨⟨(R Z272 u5 5),Z4065,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1170 85),(R (R Z2112 u107 107) u109 109),Z3454⟩,⟨(R u11 Z521 11),(R u21 Z1462 21),(R Z2562 u58 58),Z3653⟩,⟨(R Z801 u48 48),(R u127 Z1592 127),(R Z2777 u56 56),Z3864⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3990,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1048 21),(R u37 Z1873 37),(R Z3183 u58 58)⟩,⟨⟨Z400,(R Z4084 u107 107),Z400,Z400⟩,(R u120 Z1223 120),(R u112 Z2261 112),Z3512⟩,⟨Z606,Z1510,Z2627,Z3713⟩,⟨Z883,(R (R Z1658 u92 92) u128 128),(R u127 (R u120 Z2841 120) 127),Z3901⟩⟩,⟨⟨⟨Z141,(R Z4024 u107 107),Z141,Z141⟩,(R u21 Z1081 21),(R u37 Z1913 37),Z3321⟩,⟨⟨Z472,Z4108,Z472,Z472⟩,(R u121 Z1277 121),Z2339,Z3564⟩,⟨Z671,Z1533,Z2663,Z3765⟩,⟨Z927,Z1729,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3926⟩⟩,⟨⟨⟨Z173,Z4044,Z173,Z173⟩,(R u21 Z1130 21),(R (R Z2035 u48 48) u56 56),Z3375⟩,⟨⟨Z496,(R Z4131 u107 107),Z496,Z496⟩,Z1339,(R u112 (R u111 Z2466 111) 112),Z3609⟩,⟨Z722,Z1553,(R u120 Z2690 120),Z3817⟩,⟨Z968,Z1763,(R u121 Z2977 121),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3970 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1019,(R Z1842 u44 44),(R u121 Z3138 121)⟩,⟨⟨Z291,(R Z4069 u107 107),Z291,Z291⟩,Z1190,(R (R Z2140 u44 44) u58 58),Z3470⟩,⟨(R u11 Z528 11),(R u85 Z1475 85),Z2588,Z3661⟩,⟨(R u112 Z816 112),(R u64 Z1610 64),(R u120 Z2793 120),Z3871⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4001,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1060 85),(R u37 Z1880 37),(R Z3206 u128 128)⟩,⟨⟨Z405,Z4090,Z405,Z405⟩,(R u120 Z1228 120),Z2265,Z3521⟩,⟨(R (R Z615 u75 75) u92 92),Z1514,(R Z2644 u123 123),Z3721⟩,⟨Z898,(R u37 (R u1 Z1677 1) 37),(R u120 Z2892 120),Z3907⟩⟩,⟨⟨⟨Z151,Z4029,Z151,Z151⟩,(R u21 Z1085 21),(R u101 Z1936 101),Z3326⟩,⟨⟨Z476,(R Z4114 u107 107),Z476,Z476⟩,Z1305,(R Z2353 u48 48),Z3570⟩,⟨Z684,Z1539,Z2677,Z3776⟩,⟨(R Z934 u81 81),Z1749,(R u121 Z2934 121),(R Z3930 u107 107)⟩⟩,⟨⟨⟨Z178,Z4050,Z178,Z178⟩,(R u21 Z1141 21),(R u112 Z2052 112),Z3390⟩,⟨⟨Z500,Z4145,Z500,Z500⟩,(R u11 Z1355 11),(R u112 Z2474 112),Z3616⟩,⟨(R u11 Z741 11),Z1559,Z2697,Z3825⟩,⟨Z972,Z1773,(R u121 Z2981 121),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3975 u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1036 u92 92),Z1853,(R u64 Z3162 64)⟩,⟨⟨Z320,Z4074,Z320,Z320⟩,(R Z1206 u56 56),Z2164,Z3496⟩,⟨(R u11 Z532 11),(R u85 Z1488 85),Z2592,Z3668⟩,⟨(R u112 Z821 112),(R u64 Z1626 64),Z2799,Z3876⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z4013,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,(R u85 Z1068 85),(R u101 Z1892 101),(R u127 (R u111 Z3257 111) 127)⟩,⟨⟨(R u65 Z441 65),Z4097,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1242 57),Z2269,Z3534⟩,⟨Z621,Z1519,Z2649,Z3735⟩,⟨Z906,(R u101 (R u65 Z1703 65) 101),(R (R u120 Z2910 120) u128 128),Z3916⟩⟩,⟨⟨⟨Z158,Z4035,Z158,Z158⟩,(R u85 Z1106 85),(R u101 Z1940 101),Z3337⟩,⟨⟨Z480,Z4119,Z480,Z480⟩,(R Z1313 u58 58),(R u112 Z2369 112),Z3579⟩,⟨Z694,Z1543,Z2682,Z3784⟩,⟨Z944,Z1753,(R u121 Z2942 121),Z3935⟩⟩,⟨⟨⟨Z184,Z4054,Z184,Z184⟩,(R u21 Z1145 21),Z2064,Z3425⟩,⟨⟨Z504,Z4151,Z504,Z504⟩,(R (R (R Z1390 u75 75) u92 92) u123 123),(R u57 Z2490 57),Z3635⟩,⟨Z779,(R Z1575 u63 63),(R u37 (R u21 Z2720 21) 37),Z3841⟩,⟨(R Z984 u81 81),Z1785,Z3092,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3981,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1040 u92 92),Z1866,(R u64 Z3172 64)⟩,⟨⟨Z375,Z4080,Z375,Z375⟩,(R u120 Z1218 120),Z2168,Z3505⟩,⟨(R u11 Z566 11),Z1503,(R Z2615 u59 59),Z3707⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1654 u92 92) u128 128),(R (R Z2827 u56 56) u63 63),Z3895⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4020,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1077 21),(R u37 Z1907 37),(R u64 (R (R (R Z3288 u48 48) u56 56) u63 63) 64)⟩,⟨⟨Z465,Z4103,Z465,Z465⟩,(R u121 Z1265 121),(R Z2299 u47 47),Z3547⟩,⟨(R Z644 u5 5),Z1527,Z2656,Z3747⟩,⟨Z923,Z1724,(R u57 Z2925 57),Z3922⟩⟩,⟨⟨⟨Z163,Z4039,Z163,Z163⟩,(R u85 Z1110 85),(R u37 Z1970 37),Z3351⟩,⟨⟨Z489,(R Z4126 u107 107),Z489,Z489⟩,(R Z1335 u92 92),Z2374,Z3601⟩,⟨Z718,Z1547,(R u120 Z2686 120),Z3791⟩,⟨Z957,Z1758,(R u121 Z2973 121),Z3941⟩⟩,⟨⟨⟨Z261,Z4059,Z261,Z261⟩,(R u85 Z1158 85),(R u57 Z2076 57),Z3436⟩,⟨⟨(R u11 Z516 11),Z4158,(R u11 Z516 11),(R u11 Z516 11)⟩,(R u21 Z1449 21),Z2541,Z3642⟩,⟨Z789,(R u127 Z1583 127),(R u101 (R u85 Z2746 85) 101),Z3860⟩,⟨Z990,(R (R Z1813 u103 103) u107 107),(R (R Z3102 u92 92) u123 123),(R Z3961 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
