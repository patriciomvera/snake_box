import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2506315 : Store4 := (node (node (node (node (node (lf 155655) (lf 417811) (lf 1098999269854716100) (lf 8523833403)) (node (lf 112710479093893) (lf 139101174472891) (lf 68725987057749) (lf 3244321)) (node (lf 990879889489084556) (lf 1026932878649892996) (lf 1859683) (lf 3342691)) (node (lf 385069) (lf 8707854109071898083468) (lf 201219084509262) (lf 123156577386536))) (node (node (lf 1105927) (lf 34088551759894) (lf 9076798002144061472918) (lf 563017030879117372)) (node (lf 5704458259) (lf 69823216705591) (lf 139103053766813) (lf 3326251)) (node (lf 10625756967207516209168) (lf 14430036103) (lf 9003074083391570215076) (lf 3309947)) (node (lf 11879686309) (lf 16040845519) (lf 130857723101360) (lf 117660629778496))) (node (node (lf 13745036271623) (lf 105565331456152) (lf 119311307448473) (lf 1148555360443678942)) (node (lf 30238247673863) (lf 35738356260897) (lf 69825498701911) (lf 3195205)) (node (lf 10773348923201055662084) (lf 8560262142083443769540) (lf 1621353596925313064) (lf 125354526933016)) (node (lf 7449600047) (lf 14027432137) (lf 2023651) (lf 138552693194836))) (node (node (lf 110512261111943) (lf 1548349) (lf 4501428942933745877018) (lf 3178761)) (node (lf 1253401) (lf 55530236715013) (lf 1843297) (lf 3293521)) (node (lf 819750800968704134) (lf 6241787981) (lf 68726792429645) (lf 1376296)) (node (lf 11215841098488869093392) (lf 14698602707) (lf 17114800375) (lf 11215841098488869093392)))) (node (node (node (lf 1204359) (lf 12282388627) (lf 51682885648454) (lf 16980599003)) (node (lf 113261375774854) (lf 139101174472861) (lf 68725987057693) (lf 3195173)) (node (lf 1318945) (lf 43435608825863) (lf 59930162520101) (lf 3178861)) (node (lf 1433773) (lf 7449747535) (lf 1958063) (lf 139649252048936))) (node (node (lf 2617368583) (lf 105015642742935) (lf 136903762043093) (lf 1139548161054572732)) (node (lf 237593) (lf 11732696719620923932718) (lf 139103322218701) (lf 3260721)) (node (lf 106113677893777) (lf 57729259987013) (lf 16040648871) (lf 109960827043856)) (node (lf 11611185293) (lf 53331750395977) (lf 1007699) (lf 138551351017536))) (node (node (lf 40134925950983) (lf 136352328122520) (lf 136904298930329) (lf 1148553160883421374)) (node (lf 47832446984199) (lf 35738289143840) (lf 12913153249393756520526) (lf 3211591)) (node (lf 125355869667493) (lf 8560262142083443769480) (lf 15638241449) (lf 1277980)) (node (lf 11879702671) (lf 15101206729) (lf 2056403) (lf 136353804124246))) (node (node (lf 92919001391241) (lf 8389107771) (lf 14967070931) (lf 3260685)) (node (lf 972865490711134344) (lf 11953940565911115702276) (lf 53332555735073) (lf 3277139)) (node (lf 57727112241189) (lf 5167947789) (lf 16980484325) (lf 1736788)) (node (lf 106114751783057) (lf 6241820755) (lf 17114783959) (lf 106114751783057)))) (node (node (node (lf 565253) (lf 499749) (lf 119311441748167) (lf 16846119099)) (node (lf 7674566190327676371080) (lf 1135012671898730652) (lf 68725718491165) (lf 3260711)) (node (lf 53330676293661) (lf 118211393167559) (lf 486445941139456036) (lf 3211631)) (node (lf 1417261) (lf 7449862223) (lf 17114718415) (lf 117659958689846))) (node (node (lf 9597689991) (lf 16711688375) (lf 123709622509721) (lf 2089087)) (node (lf 237573) (lf 140200686117051) (lf 121510330736797) (lf 3277117)) (node (lf 123708011454609) (lf 468418346611163204) (lf 1108013066850189478) (lf 1245208)) (node (lf 1433647) (lf 12396576851988690042896) (lf 679987) (lf 123158724870216))) (node (node (lf 22541666230281) (lf 8254906427) (lf 9150562459341049888920) (lf 3195139)) (node (lf 100615582834835) (lf 12953559201) (lf 123710025162959) (lf 3342663)) (node (lf 30239321546759) (lf 745551) (lf 16712016073) (lf 109961632350236)) (node (lf 16040452239) (lf 5839167571) (lf 1728691) (lf 138553498501216))) (node (node (lf 7379454313395251101828) (lf 35738221912093) (lf 1810525) (lf 3293461)) (node (lf 120409073868947) (lf 125908377215173) (lf 53332622835744) (lf 3342685)) (node (lf 468400752277372964) (lf 14832771277) (lf 16980484269) (lf 2031736)) (node (lf 12953460909) (lf 121510599237843) (lf 16577650871) (lf 12953460909)))) (node (node (node (lf 11074117765) (lf 34638307581975) (lf 9076798002144061571270) (lf 68726792364093)) (node (lf 10403111059) (lf 69823350956091) (lf 139103322218715) (lf 3195179)) (node (lf 53330676293649) (lf 118210990497927) (lf 9003074085041039229124) (lf 3342703)) (node (lf 3020201997) (lf 14966989007) (lf 15906709713) (lf 138550679928886))) (node (node (lf 11208417415) (lf 12953395353) (lf 123709622493385) (lf 69827176415294)) (node (lf 10182981046451145162756) (lf 140200551866551) (lf 1826911) (lf 3309887)) (node (lf 2751766533) (lf 468418346611146760) (lf 66527500738633) (lf 109961363914776)) (node (lf 4228243495) (lf 15101206735) (lf 2007267) (lf 117661971955796))) (node (node (lf 79790579942186610048679940) (lf 16845873339) (lf 6241869907) (lf 3260675)) (node (lf 118209782161559) (lf 46734412161093) (lf 140202699579599) (lf 3260747)) (node (lf 12282306727) (lf 1794255) (lf 15638241449) (lf 125354795368476)) (node (lf 35737416605737) (lf 12470404365078758055954) (lf 16712114389) (lf 139653278580836))) (node (node (lf 9887797121271134789636) (lf 8389107757) (lf 68725718605909) (lf 3244315)) (node (lf 2214830107) (lf 117111747289221) (lf 1013431976714764448) (lf 3162467)) (node (lf 97318121824421) (lf 15906480325) (lf 130307497500845) (lf 105564391079976)) (node (lf 12953460881) (lf 990910679573217476) (lf 8523849851) (lf 12953460881))))) (node (node (node (node (lf 141838207991812) (lf 3959873587) (lf 1761367) (lf 8255135803)) (node (lf 918828891648401540) (lf 139100906021021) (lf 53332555767837) (lf 3293473)) (node (lf 990895282853224602) (lf 1026937276964839556) (lf 23757357155) (lf 3211625)) (node (lf 483373) (lf 1695823) (lf 201218077605934) (lf 125355600674856))) (node (node (lf 1543577607) (lf 12282388647) (lf 9076798001593970114710) (lf 68726725247036)) (node (lf 237587) (lf 69823216672815) (lf 123709890928845) (lf 3178801)) (node (lf 88521223381137) (lf 963883583378350214) (lf 9003074085041038983332) (lf 3342715)) (node (lf 12685025453) (lf 16040714383) (lf 130857454665904) (lf 123158187999296))) (node (node (lf 22541129293831) (lf 136352328237224) (lf 136903762026649) (lf 1148555360443678910)) (node (lf 47830433718279) (lf 35738356162593) (lf 69825498701903) (lf 3227973)) (node (lf 125905692598437) (lf 7969930299079227113608) (lf 1908965) (lf 136349643374616)) (node (lf 4058562945784431820814) (lf 114912724066449) (lf 2023635) (lf 139652204838996))) (node (node (lf 84122371432581) (lf 4362575931) (lf 14967087323) (lf 3211529)) (node (lf 2214797335) (lf 55531042086981) (lf 53332690051153) (lf 3342673)) (node (lf 1384489) (lf 7315529805) (lf 68726792429613) (lf 1490998)) (node (lf 11215908654132681342992) (lf 14430134419) (lf 2040055) (lf 11215908654132681342992)))) (node (node (node (lf 9798992004) (lf 12550824083) (lf 51682885648406) (lf 16980598971)) (node (lf 2951623176328392572936) (lf 139100905906333) (lf 68725718556749) (lf 3227941)) (node (lf 53328528777241) (lf 47833655336967) (lf 59930430971973) (lf 3244397)) (node (lf 1532077) (lf 6375989319) (lf 17114718415) (lf 105565330604086))) (node (node (lf 2617434119) (lf 9076653868811560468630) (lf 119311441764505) (lf 1139548160517701820)) (node (lf 204805) (lf 11732696719620923899950) (lf 123709890863261) (lf 3326257)) (node (lf 123708011454621) (lf 40136939708425) (lf 1108016365787955398) (lf 117657408552976)) (node (lf 15906218149) (lf 44535388905489) (lf 1007667) (lf 139650862661696))) (node (node (lf 40133315338245) (lf 4228358203) (lf 136903761928345) (lf 9408965512754617893054)) (node (lf 10256632912558071889926) (lf 35738289045536) (lf 12913288357932669026382) (lf 3227975)) (node (lf 1368103) (lf 8560262142083443753096) (lf 2040041) (lf 92369446043676)) (node (lf 12819226791) (lf 14027399313) (lf 2056371) (lf 138552827412566))) (node (node (lf 110511187435657) (lf 4362575917) (lf 14967070875) (lf 3211535)) (node (lf 1270064574820999186) (lf 117111747322053) (lf 53332622934096) (lf 3178845)) (node (lf 26940786663433) (lf 7315628109) (lf 15906676941) (lf 1753174)) (node (lf 12953460911) (lf 5704933445) (lf 17114783927) (lf 12953460911)))) (node (node (node (lf 9463472261) (lf 4026941476) (lf 122610110881991) (lf 2072701)) (node (lf 7674638256168252850316) (lf 1135012671898615964) (lf 105180088500219139439820828) (lf 3309863)) (node (lf 35736342700049) (lf 13893181639) (lf 468429893160960036) (lf 3244399)) (node (lf 3288703013) (lf 6375989263) (lf 17114718383) (lf 123157516910646))) (node (node (lf 10134560903) (lf 12282306713) (lf 136903762043081) (lf 69827243532351)) (node (lf 5704491013) (lf 106115691372719) (lf 139103053717661) (lf 3211583)) (node (lf 864779649611399312) (lf 360328107062231048) (lf 1108016365787725990) (lf 92369177608216)) (node (lf 3288719399) (lf 12396644407632502292496) (lf 67076786634802) (lf 125357748158536))) (node (node (lf 40133852274697) (lf 4501284810151336230938) (lf 9150593986187843141784) (lf 3219847)) (node (lf 118207768879251) (lf 106115557105825) (lf 140202833862871) (lf 3162443)) (node (lf 1324083581899038726) (lf 181425459019852) (lf 16712016041) (lf 116558702215196)) (node (lf 1450033) (lf 6107603027) (lf 9224480056518695862450) (lf 139653010145376))) (node (node (lf 7379454317793297612932) (lf 68723839311917) (lf 53332555817045) (lf 3211543)) (node (lf 102265051635858) (lf 117111478853765) (lf 53332488618016) (lf 3211615)) (node (lf 468396903785332744) (lf 15906513101) (lf 15906480301) (lf 2064508)) (node (lf 11879686289) (lf 119311307530437) (lf 2039929) (lf 11879686289)))) (node (node (node (lf 13221601413) (lf 34088551858214) (lf 8191327264458147414166) (lf 68727664902236)) (node (lf 12013756563) (lf 35738356211759) (lf 123709890977949) (lf 3244331)) (node (lf 10625612834976674545680) (lf 13490512007) (lf 9003074085041039229092) (lf 3252619)) (node (lf 7315234853) (lf 14966972615) (lf 130857723298000) (lf 139650191573046))) (node (node (lf 13355901063) (lf 16711688361) (lf 136904298930389) (lf 69826371108926)) (node (lf 1237015) (lf 140200551833775) (lf 53332690034775) (lf 3326271)) (node (lf 6778331173) (lf 119310502125765) (lf 66527500738601) (lf 116558433779736)) (node (lf 3154436111) (lf 123709085573265) (lf 2007251) (lf 123159530176596))) (node (node (lf 79791760533807327459983364) (lf 12819325083) (lf 8255152219) (lf 3293443)) (node (lf 118209782145171) (lf 55530505183301) (lf 1008928926708973774) (lf 3293515)) (node (lf 11342766215) (lf 14631420108) (lf 128108474212521) (lf 136349911810076)) (node (lf 26941055115281) (lf 14430150867) (lf 16980549861) (lf 139654889193596))) (node (node (lf 86321394720901) (lf 8389107741) (lf 51133398294557) (lf 3277083)) (node (lf 4093911069) (lf 125908377182341) (lf 1013431976714698912) (lf 3195235)) (node (lf 11879653543) (lf 13758931085) (lf 139104127393965) (lf 109962437656616)) (node (lf 1466419) (lf 1098999269854716114) (lf 8389615707) (lf 1466419))))) (node (node (node (node (lf 1106053) (lf 3691405331) (lf 52232641470535) (lf 13946306041455445753914)) (node (lf 918828892453732493) (lf 106115557073053) (lf 68725987057741) (lf 3326241)) (node (lf 990895282651873420) (lf 1630279) (lf 1876195) (lf 3228009)) (node (lf 483375) (lf 5436465223) (lf 2089199) (lf 136350717116456))) (node (node (lf 2617319431) (lf 12819292327) (lf 123709622509781) (lf 1139548161054703836)) (node (lf 5704491027) (lf 11732417495893935570990) (lf 139103322218709) (lf 3211569)) (node (lf 106113677893785) (lf 1646665) (lf 15637995687) (lf 83572547584016)) (node (lf 15906250925) (lf 1712209) (lf 129757943038128) (lf 125357211287616))) (node (node (lf 22541666164743) (lf 136352328237208) (lf 136904298930377) (lf 1148555360443547838)) (node (lf 47832447000599) (lf 35738221944865) (lf 69825364451415) (lf 3293509)) (node (lf 125905424130181) (lf 8560226109437932765320) (lf 16712016101) (lf 138548666662936)) (node (lf 11879702695) (lf 15101206733) (lf 2023603) (lf 123159664394326))) (node (node (lf 110511187370117) (lf 68723839311931) (lf 16846135515) (lf 3178765)) (node (lf 17593863946248) (lf 11953868503918762827780) (lf 53332690051105) (lf 3162451)) (node (lf 26940786663461) (lf 6241755205) (lf 1639370194458083372) (lf 1572928)) (node (lf 106114751783081) (lf 14698569875) (lf 16712130743) (lf 106114751783081)))) (node (node (node (lf 73733) (lf 499763) (lf 47834259308566) (lf 17114816731)) (node (lf 2951695233922430500872) (lf 864795044787617948) (lf 51132995575837) (lf 3309861)) (node (lf 35736342732817) (lf 1468216364308684806) (lf 59930162274341) (lf 3309933)) (node (lf 1532079) (lf 7449731143) (lf 17114718383) (lf 109963377180726))) (node (node (lf 4764917767) (lf 12953510057) (lf 123709622509769) (lf 9335178535360133824700)) (node (lf 5704458245) (lf 11732696719070832541742) (lf 139103322218653) (lf 3178813)) (node (lf 123705863905425) (lf 44535120453641) (lf 1108016365787955366) (lf 125353990062096)) (node (lf 15906349229) (lf 53331750363153) (lf 811091) (lf 116561655005256))) (node (node (lf 40133852209157) (lf 4094124083) (lf 9150593986187843240136) (lf 3162371)) (node (lf 10256777027746147745798) (lf 35738154827808) (lf 123710025195735) (lf 3260743)) (node (lf 30239724216359) (lf 647245) (lf 1908937) (lf 100066027552796)) (node (lf 16040452263) (lf 15101206673) (lf 1859795) (lf 139652339056726))) (node (node (lf 110512261177481) (lf 4362575901) (lf 16846119067) (lf 3244303)) (node (lf 120407060603027) (lf 125907840344261) (lf 436900847076114464) (lf 3277149)) (node (lf 57727649128487) (lf 6241755149) (lf 15906676909) (lf 1835104)) (node (lf 11879702673) (lf 6241820741) (lf 2023639) (lf 11879702673)))) (node (node (node (lf 11074084997) (lf 1499191) (lf 119311441649815) (lf 68727732019293)) (node (lf 7674638256168252833928) (lf 1564735) (lf 105181121531399715726917660) (lf 3326247)) (node (lf 53328528744465) (lf 113812943986823) (lf 486445941139210276) (lf 3285391)) (node (lf 4094042157) (lf 7449731087) (lf 16040960209) (lf 125356540198966))) (node (node (lf 11208302727) (lf 16711606441) (lf 119311441666201) (lf 69827176546398)) (node (lf 696349) (lf 140200686117047) (lf 139103053652125) (lf 3244351)) (node (lf 1351717) (lf 468414498119122952) (lf 1108016365385072806) (lf 100065759117336)) (node (lf 4228259887) (lf 14027448521) (lf 2023669) (lf 138551887888456))) (node (node (lf 40134926016521) (lf 12819341499) (lf 1794139) (lf 3227907)) (node (lf 100615582834823) (lf 869299194305052832) (lf 140202833862863) (lf 3195211)) (node (lf 1324087980348203014) (lf 1695949) (lf 16712016101) (lf 117658213859356)) (node (lf 35737416622121) (lf 6107619411) (lf 16980582645) (lf 136354743648356))) (node (node (lf 7379454317793767399558) (lf 68723839311901) (lf 68725987057755) (lf 3277079)) (node (lf 119859250946194) (lf 125907571875973) (lf 1013431976714764496) (lf 3318163)) (node (lf 468400752277372936) (lf 14027432077) (lf 139104127590605) (lf 2080894)) (node (lf 12953460905) (lf 121510599237829) (lf 1121531563521933528) (lf 12953460905)))) (node (node (node (lf 13221798021) (lf 34088551858198) (lf 9076798002144061571222) (lf 68727664902204)) (node (lf 945853788618670227) (lf 69823350956087) (lf 139103053766869) (lf 3260715)) (node (lf 10625756950164750401552) (lf 14430101703) (lf 8707908163813707907236) (lf 3187075)) (node (lf 4094009357) (lf 16040714439) (lf 130857723297968) (lf 109964048269376))) (node (node (lf 13356032135) (lf 16711688345) (lf 123709622493337) (lf 572024230268092478)) (node (lf 30238247673875) (lf 864796144299327662) (lf 69825498701915) (lf 3350935)) (node (lf 55528088969221) (lf 119311039013063) (lf 57731139051561) (lf 117657945423896)) (node (lf 7449468967) (lf 14027448465) (lf 2007219) (lf 125358553464916))) (node (node (lf 79791760605869319544422404) (lf 12550824091) (lf 6376087635) (lf 3326211)) (node (lf 118209782145159) (lf 55531042054213) (lf 1144037465621479630) (lf 3342667)) (node (lf 12282355879) (lf 1679437) (lf 15638012073) (lf 138548935098396)) (node (lf 35737416572945) (lf 14698586323) (lf 16980549845) (lf 35737416572945))) (node (node (lf 95118293082253) (lf 95509714830349899919622172) (lf 68725718605853) (lf 3178785)) (node (lf 6241394717) (lf 1026937276964864197) (lf 1013431976446263456) (lf 3228003)) (node (lf 15637749897) (lf 15906611405) (lf 1135037413527748780) (lf 116559507521576)) (node (lf 450611) (lf 1098997070630109380) (lf 8389615675) (lf 450611))))) (node (node (node (node (lf 1204357) (lf 12550856883) (lf 52232641372183) (lf 17114833147)) (node (lf 1216014783430647814) (lf 139101174472877) (lf 53332555702301) (lf 3178789)) (node (lf 990895282853224588) (lf 47834058006599) (lf 1876069) (lf 3342697)) (node (lf 163831125229612) (lf 6376005711) (lf 1958095) (lf 138549740404776))) (node (node (lf 4764803079) (lf 12282290327) (lf 119311441764553) (lf 1139548161054703804)) (node (lf 696339) (lf 11732696719620923932726) (lf 123709890928797) (lf 3244337)) (node (lf 123705863938201) (lf 44535120453701) (lf 15235342503) (lf 1179664)) (node (lf 12684992677) (lf 53331750412361) (lf 1007715) (lf 136352327729216))) (node (node (lf 40133852209159) (lf 136351657033880) (lf 123709622395033) (lf 1148555359906676926)) (node (lf 47832446984211) (lf 35738289143856) (lf 69825364418639) (lf 3342661)) (node (lf 94569275629700) (lf 8560262138234951729288) (lf 15638241481) (lf 139648178307096)) (node (lf 12819243183) (lf 14027432081) (lf 2056419) (lf 125358687682646))) (node (node (lf 110512261111941) (lf 4094124061) (lf 14832853147) (lf 3244301)) (node (lf 10805780631) (lf 11953940561512800755716) (lf 53332689952801) (lf 3227987)) (node (lf 22542605918217) (lf 7315497029) (lf 1639378441399271468) (lf 1638472)) (node (lf 11879702697) (lf 1744981) (lf 2089207) (lf 11879702697)))) (node (node (node (lf 303109) (lf 417829) (lf 51682885550102) (lf 17114816699)) (node (lf 2951695242168969052172) (lf 1135012671898730668) (lf 68725718556701) (lf 3211559)) (node (lf 53328528777233) (lf 1468220762757849094) (lf 486445941139456068) (lf 3342701)) (node (lf 12483674284) (lf 5302181903) (lf 16040714415) (lf 116560447045686))) (node (node (lf 4765048839) (lf 12953510041) (lf 136904298930391) (lf 1139544861982818492)) (node (lf 696345) (lf 106115691405495) (lf 139103053717709) (lf 3244349)) (node (lf 123708011454617) (lf 44535120437257) (lf 1071984269831225510) (lf 85772107743256)) (node (lf 15906218125) (lf 12396644407632502292552) (lf 811059) (lf 117661166649416))) (node (node (lf 40134925950981) (lf 8254890043) (lf 8265118743802991411352) (lf 3187075)) (node (lf 10256777044238822162438) (lf 12953559217) (lf 140202833862875) (lf 3293511)) (node (lf 25841275035655) (lf 745549) (lf 1908905) (lf 105563585773596)) (node (lf 16040583343) (lf 1728595) (lf 1859763) (lf 125359358771296))) (node (node (lf 110512261243017) (lf 8389140541) (lf 9224371956933029675162) (lf 3178773)) (node (lf 120409073885339) (lf 112713432342661) (lf 53332622934048) (lf 3293533)) (node (lf 216195324652584968) (lf 14027432133) (lf 16980484301) (lf 1867876)) (node (lf 11879686313) (lf 50583239802948) (lf 2023607) (lf 11879686313)))) (node (node (node (lf 13221568645) (lf 34638307680279) (lf 122609976533143) (lf 68727731888189)) (node (lf 188435) (lf 35738356244535) (lf 123709890978005) (lf 3162411)) (node (lf 53330676293657) (lf 14430052551) (lf 130307497681061) (lf 3309935)) (node (lf 7315267629) (lf 14027448519) (lf 16040960177) (lf 136351656640566))) (node (node (lf 13355786375) (lf 16711606425) (lf 136903762043033) (lf 69827176546366)) (node (lf 696325) (lf 140200686117039) (lf 9298167940976811278492) (lf 3277119)) (node (lf 3020234789) (lf 468418346611163144) (lf 1908841) (lf 105563317338136)) (node (lf 7449485359) (lf 114912858284177) (lf 2056437) (lf 139651399532616))) (node (node (lf 40134926082057) (lf 12685107355) (lf 6376104027) (lf 3252619)) (node (lf 118207768879239) (lf 1613893) (lf 140202699612375) (lf 3244363)) (node (lf 11745435815) (lf 1794253) (lf 15638241481) (lf 123155772080156)) (node (lf 26941189333009) (lf 5839151123) (lf 16712114405) (lf 138553766936676))) (node (node (lf 7379454317793767399556) (lf 4094009373) (lf 53332555816989) (lf 3326231)) (node (lf 1286173) (lf 125908377247941) (lf 8302034753247350751392) (lf 3342687)) (node (lf 468400752277356552) (lf 14832738501) (lf 139104127590573) (lf 100066832859176)) (node (lf 11879653521) (lf 9003002018649834406084) (lf 2056315) (lf 11879653521)))) (node (node (node (lf 882795696314450053) (lf 30239925518358) (lf 9076770979996205891734) (lf 68727664771132)) (node (lf 204819) (lf 69823350956079) (lf 121510733455517) (lf 3309867)) (node (lf 10625756967207516209176) (lf 118211393151111) (lf 9003056068993060733092) (lf 3219847)) (node (lf 7315365933) (lf 13893165199) (lf 1071986469257216176) (lf 116561118134336))) (node (node (lf 1122313) (lf 16711491737) (lf 136903762026697) (lf 140203773386943)) (node (lf 47830433718291) (lf 1581121) (lf 53332690001999) (lf 3178821)) (node (lf 6778363941) (lf 119311039013061) (lf 66527500509225) (lf 123155503644696)) (node (lf 4228243471) (lf 123709085556937) (lf 2056439) (lf 136353669906516))) (node (node (lf 110511187370119) (lf 9224227824150620029082) (lf 8255168603) (lf 3350935)) (node (lf 819738705199775878) (lf 46734143692805) (lf 1144036915530088654) (lf 3211601)) (node (lf 12282290311) (lf 5436448837) (lf 1941613) (lf 139648446742556)) (node (lf 11215908654132681343016) (lf 14295916691) (lf 16443547861) (lf 11215908654132681343016))) (node (node (lf 112710479126669) (lf 106115557187741) (lf 53332555767885) (lf 3211553)) (node (lf 103914654638235) (lf 954875284611965060) (lf 1013430876934635680) (lf 3309923)) (node (lf 8560081976655523119240) (lf 15906480269) (lf 1957999) (lf 117659019165736)) (node (lf 483379) (lf 1098999269653364932) (lf 8523833435) (lf 483379))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x102a3eec5f90c71 0x16a41f747df87a2 0xadc0c747e18c36 0x16a431c42b18562) (w 0x17c032800a8fc7 0x20e1bd80828fcb 0x18ae31785b70c55 0x18be2f484d90831)) (q (w 0xaec32181cd0455 0x18ac141828b031e 0x14742dc85228fcf 0xa8c0a6821a8a3b) (w 0x1a1c34d8141030e 0x193432a864f0cae 0x173c29645238006 0x172432045c58b8a))) (q (q (w 0x17741fd47e98b86 0x3d23f6c3dd0fd7 0x1fbe080810704ae 0xfe23f8c5b10815) (w 0xfea1fcc4010b76 0x10062ee86250b92 0x18923f9c1fd0439 0x10723fac5dd0c0e)) (q (w 0x170c21047f78bd2 0x1344188841b8836 0x1a4638a86908843 0x1fe63e085690f79) (w 0x1e9c3ce843f0f3d 0x1fee30386288f4f 0x1db23fec71f0da9 0xf2427a47ff825e)))) (q (q (q (w 0x200e2ec85f49003 0x144a402c12f0ec9 0x15a428c48078b5a 0x202e18b841e9013) (w 0x1024406c5a90c69 0x204617583f6901f 0x18e2409c6070c4d 0x4943a44815853a)) (q (w 0x206633980ca902f 0x1d82339c6730199 0x20763b2881b8472 0x6ee0df81bb0435) (w 0x13fa40fc2eb07f1 0x15a431548218792 0x17542ee87be9047 0x1a7c37a86da904b))) (q (q (w 0x63a413c18706a6 0xe5440748298b1a 0xc640054395871e 0x61c32f86a0901f) (w 0x20ae2d785128d43 0xb2a416c60b031d 0x12cc3f5482f852a 0x127c258835a8fd7)) (q (w 0xd1c1b783489063 0x32c32f86769067 0x20d62b7862a8cef 0x12c41fc4837896a) (w 0xae40c7483985d6 0x49c09287a28573 0x20f6093876c9077 0x3a241fc55f0c55))))) (q (q (q (q (w 0x17fc31c4841824e 0x2116304846e9087 0x1672423c4710c51 0x12841ad48498ad2) (w 0x1a7e34f81869097 0x118c426c37706b5 0x213e27e84ff0736 0x16f63f385bd0c49)) (q (w 0x3b61f280ed08dd 0x2a3f3c7e30815 0x2a428c0d701a6 0x187a068c0d501a2) (w 0x214e24480d584f6 0x1c9a42ac4650ba5 0x17e430f485783ba 0x216e14e82ca90b3))) (q (q (w 0x147a42ec29d0435 0x18442e9485f85e2 0xbac1e0834a8c23 0xd4c3fe871090c3) (w 0x16ac40a48638b06 0x21963038640902b 0x219e0b081c50b45 0x5c2434c71b0ca9)) (q (w 0x21a436b486b8276 0x2062434c3530006 0x194e00186510ca6 0x1b5a40cc1fd0425) (w 0x169c288486d8e36 0x21c6260840890df 0x86a439c5750a31 0xa2c0c7487583fa)))) (q (q (q (w 0x12d442548778506 0x197632f865c9097 0x197e1f785ad0a1d 0x146243cc2070ba5) (w 0x63a43dc3ef05ae 0xf44204487d840e 0x220614e887490ff 0xd6a441c6090ba5)) (q (w 0xcf42d148858ade 0x13ba444c323110f 0xb743ce488b822e 0x2bc398488d8f4a) (w 0xe5c2b9835a911f 0x166a448c5a30b3a 0x1902449c5a3034a 0x16dc2fa48958826))) (q (q (w 0x104e32486430826 0x225e2ec84290be9 0x22662cd88930af9 0x58244dc891031d) (w 0x224a44ec1c502f6 0x17643b4489f867a 0x228e307818e9143 0x103a452c26f0599)) (q (w 0x22a626088a7818a 0xc8c455c3970b45 0x714457c887115b 0xf411888b182c2) (w 0x22c601e88b09167 0x168c45ac1d30599 0x22de2948525072e 0x22dc19188b5110d)))))) (q (q (q (q (q (w 0x14a4292803d04de 0x17d44598765022e 0x221e29285290bc6 0xf4443817b115d) (w 0x14942f185f50a52 0x221c44b8768910f 0x1cc445085250bc6 0x228605d80e4910f)) (q (w 0xfba459c53d02e5 0x17e430d48b585ba 0x1a6e34d8186916f 0x22e600186550cae) (w 0x195632b86550005 0x221a32bc5d70a31 0x71416a4887911e 0x11b404e48bb8396))) (q (q (w 0x168c1b9857c88db 0xb7419a457d8b3a 0x22fe130861e917b 0x51a460c3e10c21) (w 0x1a8438c48c3803a 0x1c4438f8650918b 0x1e32463c5830006 0x186a464c79505ba)) (q (w 0x55c0c748cb86ce 0x233e2d3850e919b 0x187a36bc6d706a5 0x234e1f788d18b52) (w 0x175430388950be9 0x5843058878912b 0x224c0e2817b031e 0x15a428d48798b46)))) (q (q (q (w 0x235e0fd885c91ab 0xdc444881a30c55 0x63c2bd803d10f2 0x174c304860b06b6) (w 0x45c085874e8af7 0x236e2d5863891b3 0x1936327864d0005 0x1032241c48309dd)) (q (w 0x2ec207464f818a 0x237e1e8864e91bb 0x1dca470c0c101c9 0x81c12f4887910e) (w 0x238e303864284bf 0x23963d082310f21 0x22c63cf84291161 0x1ee4473c43f0645))) (q (q (w 0xd6c46b888291d3 0x1f0c3c7859d0ade 0x22ac47488970822 0x149c294803d0296) (w 0x178c2ea85f5111e 0x100c45748d78a4a 0x57447188b111ae 0xf40e581c502ae)) (q (w 0x178c2fa888f0a52 0x2312458c5d50a4a 0x18e40e085830532 0x22bc2fa48d78c6a) (w 0xf4475c40311d3 0x178c29485d50a4a 0x1dbc29e886a91db 0x52c2cd85690ece))))) (q (q (q (q (w 0xf3c43848ef83a6 0x23bc3c4887990f2 0x100c1828323072e 0xf40b0822511c6) (w 0xcf443c87c291df 0x149c18288ef087e 0x89447185f5111e 0x149401e88b102c2)) (q (w 0x23b42f185290baa 0x5ec2ea88ea867b 0x178c294803d067a 0x10fc3dc433d8a4a) (w 0x22043e14879862e 0x225c44a879f0f1e 0x52c0ac817b115e 0x17d44478529007a))) (q (q (w 0x5ee2ea85250bc6 0x113c18e84110af5 0x149c294852509c2 0x104601e81610446) (w 0x5ec20884290ed5 0x223c458833d10f2 0x175429285e30bea 0xcf62ea88e882f7)) (q (w 0xcf2208c1fd043d 0xcf62ea85f50852 0x1fe4293c13b1165 0x21e43d680570b3a) (w 0x1df43c787c31152 0x5840e588e3067a 0x5ec11d8231113a 0x52c2f183050bea)))) (q (q (q (w 0x1cc42948525007a 0x5ee2ea8613111e 0x39219ec2fb0a3d 0x1f4049457b80ae) (w 0x22562d5861e90f3 0x1d22457c1f30125 0x15c29348b1820a 0xf7c10485d29167)) (q (w 0x1e2c0ac877891d3 0x5ee0bd888691d7 0x17642fa889711cd 0x225e0318090910f) (w 0x5ea473c5d50ee5 0x10dc2fa48ed846e 0x23be0bd85250bc6 0x1494433823f02f5))) (q (q (w 0xc8c1cb88ed0a52 0x17d2433c03d11de 0x14942f188ef8896 0x219e473817b10ce) (w 0x239e0b081890af9 0x1daa478c0bb043d 0x23142c148f3886e 0x23de225832291eb)) (q (w 0x1bca47cc3db0839 0x225a3fec3530ffa 0x95c147489780f6 0x23f60ee82cc91f7) (w 0x102247fc27b0e9d 0x62c14949018b52 0x8fc0b042918522 0x240e0bd803d0527))))))) (q (q (q (q (q (q (w 0x15f2482c4431005 0x17d2483c5f50bae 0x19242db839b11ee 0x22b247bc4130c86) (w 0x184c48384370896 0x240c0c481c5007a 0x1494294817b11da 0x239a0bdc8670bc6)) (q (w 0x8fc44e85d50bae 0x1f4c22485f5046e 0x72c11b829290cf 0xa4e01e886711ee) (w 0x16dc1cd88890be9 0x72c20986430c92 0x219e01e889d02c2 0x222630688911145))) (q (q (w 0x17542eb818b0af9 0x190c22285f5057a 0x2224320839b0646 0x227443381570476) (w 0xf429485e30a4a 0x1e4c45387c48477 0x190425c823b0e7e 0xf444e83051112)) (q (w 0x14a40bd886702ae 0x1db211dc5e30a4a 0x222432042bd89a6 0x219c0ab823b057a) (w 0x149401e85e3113a 0xc8a11dc17b0a52 0x228c1cd85f5113e 0x104c32186490b6e)))) (q (q (q (w 0x178c11d815d044a 0x1dd42948525007a 0x1494294817b0526 0xb5c1fc42258bc6) (w 0xa4e1ed83fc8477 0xdce2d183730b39 0x178c2a285050a61 0xabc159818e8827)) (q (w 0xace2688418855f 0x17c406d83e3083d 0x14a606d800a8a4b 0x9fe13f8285031d) (w 0xd2a360c71f0d81 0x11c427a48678792 0x2276282852c9113 0x13f21dfc3bf09fd))) (q (q (w 0x134427e489f8772 0x126c27c48a78772 0x109447c48ad899a 0x23b616b851291cf) (w 0x58247bc57f0a55 0x8a60e582290072 0x190a481c5690c4d 0x161432049078b8e)) (q (w 0x197632e80029213 0x150c485c5ed0a61 0x15419c490d8a0a 0xae615d82b8921f) (w 0x190a488c4d30fed 0x15341a449139146 0x12941fd49158792 0xa1c140818e922f))))) (q (q (q (q (w 0x23de18288f69233 0x18da48dc5050a55 0xc6c48a491d8bf2 0x19142c688a2923f) (w 0x21b436149218c92 0x1922436c2e706a6 0x1f5a323c6470b7e 0x20a324c7b505ba)) (q (w 0x10b421040838036 0x217e2ef885e8843 0xcf244bc123112d 0x131c1ca433d8bbe) (w 0x16f630385bc872b 0xa32dc65b0005 0x196400146518ca2 0x196634b81868007))) (q (q (w 0x61a34bc699030d 0x1b4c1a941878d3a 0x1a7636a83528d33 0xd4a369c6d906a5) (w 0x1b741a946d58db6 0x1b6637383d886a7 0xf6236dc6e907b1 0x1bf428143d98dca)) (q (w 0x1b9638085028dbb 0x140a373c6fb0a05 0x1be428146e98dfe 0x1be639186048a07) (w 0x1962302c7210c09 0x1c7434c46598e3a 0xf6638e83d88d33 0x1a22281c71d0a05)))) (q (q (q (w 0x1c7c32846898e3e 0x1a5e38f86968ca3 0x1b9a34ec71f0d39 0x1c6c34546e78e3e) (w 0x1b0e38d86c28d17 0x1c12365c71b0d95 0x1c6c36c46fb8e36 0x1b7638d86dc8db3)) (q (w 0x1aa2334c7150cd1 0x1c5436646a98e2a 0xe38a80028d9b 0x1b4a0c3c715030d) (w 0x1bd433846d38e2a 0x1a0e37a86828ce3 0x1b3a362c6f50d89 0x1bd437046cf8dea))) (q (q (w 0x1bbe37a86ee8dc3 0x1b5232dc6f50cb5 0x1af435d46d58dea 0x1a5635e86948d77) (w 0x1aaa342c6bd0d09 0x17ac2de46ab8d7a 0x1af609d85148b7b 0x1bd609d882b0425)) (q (w 0x247a37ec4d506b5 0xbcc00546ff80be 0x9b4137875c8e03 0x14fc29d87b28e0b) (w 0x155c178834a8e2b 0x14c238ec3c90e37 0xa3238fc1590bde 0x18942d2860b03de)))))) (q (q (q (q (q (w 0x15642ed85690c56 0x15ac1e2859a851b 0x1c8e26786fc8e43 0xb32415c1ad0c51) (w 0x15741a4491f84da 0xd9c41349238792 0x24962888513032e 0xf5c493c30b0ca9)) (q (w 0x1eda494c40b081e 0x1d9a495c7d905ba 0x1e32496c76f0a72 0x13d2497c7950a72) (w 0xb5c1ff49318772 0x14442d3861a9267 0x18a40d2882c8b4f 0x181c32241a58c56))) (q (q (w 0x24d605e8654905b 0x19d2421c4bd1085 0x33e06789378006 0x2f449cc2050439) (w 0x24f60a6869a9277 0x13ba49fc47307dd 0x250e2398941897a 0xaaa41fc471107d)) (q (w 0x1dd2153c2a7030a 0x1ac2155c763056a 0x11dc4a046b1830e 0x18be188862e9283) (w 0x20424a2c49d06b5 0x16ac10d4811895e 0x252616e8338928f 0x1d224a5c151043d)))) (q (q (q (w 0x4a4393494d8216 0x24d60608934929f 0xc5c20c4951843e 0xaa40c386b692a7) (w 0xc024abc24b12ab 0x187a1bdc37b0036 0x196c34649598bfa 0x14a606e852892b7)) (q (w 0x25760da81b70c6d 0x257e0da81b70c75 0x204a4b0c8130ee9 0xac24b1c2b10ae2) (w 0x251c4ae49658ae2 0x1a8a4a3c1b50366 0x14524b3c1e30cb2 0x17b44a949698022))) (q (q (w 0xd6a4a9c3db084e 0x1974363496b8622 0x2192172c01105ca 0x4f44b4496d8b0a) (w 0x196c14b869e827b 0x1aae355835292d3 0x25be0da81b30441 0x188a4b8c1b50435)) (q (w 0xb8c32f4973832a 0x9944ac465f8ac2 0xd7c467861a92eb 0x14242d949778ac2) (w 0x25e62c286468a13 0x242a4bdc6550d4d 0x168a485c54d062e 0xe9c36b497d8b0a))))) (q (q (q (q (w 0xd941b5851492ff 0xa6430086389303 0x261618b852a9307 0xffa4c3c5850a9a) (w 0xa5c34d498987b6 0x263602b83369317 0x130c27883890c69 0x158c0ca861c931f)) (q (w 0x264e14c82c89323 0x1872284c6150a11 0x233e2848615919e 0x26424cac01d0015) (w 0x8aa4c8c56310de 0x114470499782ba 0x266e00781729333 0x192a4b9c19712e5))) (q (q (w 0x109c405499d8b0a 0x1c07a499f87b6 0x7ac0c749a1820a 0x269608b87649347) (w 0x108a4d3c2950c71 0x160a4d4c22b007a 0x12cc3a449ab8e26 0x26be2808512935b)) (q (w 0x63a4d8c58b10c9 0xd8c3f041ed83da 0x1c342b249b386be 0x26de0cf89b58daa) (w 0x1dba4dcc7190b05 0xd8c41349bb8a76 0x15342c2852c937b 0x9961328992937f)))) (q (q (q (w 0x264e0ea81d90d3d 0x27062c4815d0a59 0xab24e1c2ad0591 0x171c32542ad8d6e) (w 0x271e1ed8422938b 0x209a067c02d019d 0xf4c1f749c99306 0x2736305862c9397)) (q (w 0x248240ac8150439 0xac448949cf8562 0x14d2489c1f103d6 0x1c5c2c149d1863a) (w 0x15342c2837293a7 0x18d24eac5851226 0x7340c749d78afe 0x171c30585310a56))) (q (q (w 0x276631586290ae2 0xd224edc58706b5 0x277e2a689dd862e 0x27861da83c106b5) (w 0x1f724f1c60b0c4d 0x162429949e5853a 0x27a623884ee93cf 0x21361fd884d07f9)) (q (w 0x161432085c70a59 0x171c29549eb8a96 0x27ac2c2817b0c82 0x12f436a49eb8a96) (w 0x27be31c89ed8986 0x27c626184bd0dad 0x18ea4f9c3a709e1 0xf4c49f49f58afe)))))))) (q (q (q (q (q (q (q (w 0x11fc1d484f287a7 0x27de304835a927f 0x268a4fcc48909dd 0xc1421149a383e2) (w 0x14c24fec0bb13f7 0x1e624ffc4230b9a 0xc5c20d4a018902 0x205614e88149407)) (q (w 0x14c429581cd02c1 0xd2400b8340839b 0xd061818340940b 0x18d2503c3e30015) (w 0x162c44c4a098bf2 0x283603f81069417 0x1fd2507c58d0c85 0x17d2508c56f095e))) (q (q (w 0x1aac0f04a138bc2 0xcc41c584f08d57 0x17dc45f4a15874e 0x285e1bc8300917f) (w 0x159417386c50e19 0x286e0cf80111433 0x1f862b082e30fc1 0x261a50ec4d70831)) (q (w 0x89429649878bd2 0x8962f086310a56 0xd6a50fc26f0c39 0x1592510c4a3092e) (w 0x13c2511c6590e12 0x120a512c115075a 0xa7416444838222 0x28a62ec83fc944f)))) (q (q (q (w 0x238a515c05f0015 0x12941fc4a2d8bd6 0x28c62b48624945f 0x28d63048a338bb6) (w 0x28de2f385851225 0x143a51cc3c506b5 0x36420e450f8abe 0x28f62b8862a9477)) (q (w 0x28fe32686bf05cd 0x5ee295817b0a59 0x195a520c5050a35 0x107a521c5450a0a) (w 0x57c2094a4587b6 0x1514282817a8827 0x30c32e4a478bc6 0xd4c49480bf817e))) (q (q (w 0xb742894a498dae 0x11d425d84ee9497 0x9cc4b982cc949b 0x29461e484fc949f) (w 0x13e2529c5050ba5 0x13042414a55825e 0x295e17983f88907 0x267252cc3cd09f5)) (q (w 0xc4c295499d8bce 0x29762f3859114b7 0xd6a484c5e71211 0x13543234a5f8772) (w 0x176c4814a618b16 0x298e2f6841e9207 0x18aa0d5c1ab028d 0x17b44054a658512))))) (q (q (q (q (w 0x299e14486289017 0x2812534c2f107f9 0xd02535c3170792 0x177448b4341940a) (w 0x41c00980e894db 0x10741cd841e8027 0x29c62f185f494df 0x29ce1fd837707f9)) (q (w 0x17d253ac1fd0b65 0x29c253bc5e30a96 0x4ac27d4a798a8a 0x29f625183f894f7) (w 0x29fe20c803b0839 0x107a18fc31f0835 0xf1427f4a818072 0x27ae2f189ea9507))) (q (q (w 0x2792112c5850449 0x177c53449e58982 0x109c2ee881094d3 0x10ac3f5481187b6) (w 0xc644194a8587b6 0x2a1e2e486289067 0xfe2544c3c509ed 0xf7c1fd4a8b85e2)) (q (w 0x278e2b489e2951b 0xc7a547c1c70b41 0x29a218fc4d101ae 0x13344224a9187be) (w 0x2a4e01f80e8908b 0x14ca54ac29d058d 0x202a54bc5ed062e 0x1fc04a4a9987c6)))) (q (q (q (w 0x2a761da85a29537 0xd0a54fc1350a39 0x35c20d805f0732 0x2a8e2208a8a9543) (w 0x1072552c48107dd 0x173428c4aa787c2 0x147c0d585189553 0x14720d5c5bb0b9a)) (q (w 0xe9427d4aab8ada 0x2abe2f8822a955b 0x28c62ed86071461 0x23e2558c35709b9) (w 0xdbc2cf48f98be2 0x26c626a89b09567 0xb2255ac1a9028d 0xee45054ab784de))) (q (q (w 0x1fc410f4a0b86aa 0x10741908a069573 0x1672503c5ed0836 0x18ac43b858903ce) (w 0x2af61e8840c9577 0xc8a55fc5e70a55 0x2b06296852f0bda 0x2b0e1b5845706a5)) (q (w 0x14ca4cfc5ed133d 0x209a562c5850bce 0x200a563c2a10546 0x69c46148038876) (w 0x18942e3851b0cae 0x1c7a564c5691046 0x4643934acb8a0a 0x2b3e08b8730959b)))))) (q (q (q (q (q (w 0x27360c788771399 0x2b4605380b70cb9 0x2112569c48111a5 0x28b2422c49907c2) (w 0x1fc410e4a2d8572 0x9540c74ad5818a 0x2b5e3148625035a 0x1874007865d1585)) (q (w 0x287256cc2130c3e 0x214a50ec5e907c2 0x9e430f4adb8bf2 0x2b2e2a48aca95bb) (w 0x1a2c064894b0281 0x2b7e34f869b0cb6 0x9e4109819b0c45 0x6240c6828e95c3))) (q (q (w 0x87c017840c851f 0xe141864ae38192 0xa7426087e695cb 0x22760ae889c8fcf) (w 0x102a573c3171219 0x14144c3480d901a 0xf6c2138a6895d3 0x2bb62f388e295d7)) (q (w 0x14144c24aef8b0a 0x2bc61b38330930b 0x2bce2fc84c10c69 0x279a57ac5650c39) (w 0xe5c56049e782ae 0xc9c2754af78a5e 0x14b41ce832295f3 0x2bf6071840e95f7)))) (q (q (q (w 0x2bfe2ef82f107fd 0x13fa38fcafb0e3d 0xf2421c84a70256 0x2a762c58a9c95f7) (w 0x17d2580c12905a9 0x111c4104445888a 0x2c0e1fa8a429043 0x2462582c5c907fd)) (q (w 0x1bc0744b078b1a 0x2a1e54389169613 0x2c2e2ee843d094a 0x16ca586c39909fd) (w 0x13044454b0f8bfe 0xf2421c84fe9117 0xe142d488709623 0x17bc44e4b13931e))) (q (q (w 0x2c561d284f0913b 0x20fa112c54b0449 0x34c54c483f84c2 0x2c5e00e82fe9533) (w 0x169258cc5851459 0x202a58dc56f078a 0xf3427e4b1d886a 0x109448b4b1f825a)) (q (w 0x20da48bc3db0bba 0x177c1bd4b218512 0xfec08383f906f7 0x2c962ef83fa9647) (w 0x11045484b27894e 0x2a6621a8a989653 0x1bfa38ec4390e39 0x178c0bd46ff888e))))) (q (q (q (q (w 0x278e2ed89e282f7 0x1fb24f3c54f13cd 0x122c3f047ed893a 0x27562f389d48fc3) (w 0x2b22595c3b91471 0x64c4c84ac98bae 0x2aee2a78aba9323 0x1d603a800500ed)) (q (w 0x1de29785c10a65 0x2b22297c48b0cbd 0xd844bb45338aaa 0x25de24589b28cbf) (w 0x26ce239847f06a5 0x1bd445a883f0d79 0x1b942d94ac98a72 0x31c10b865d165b))) (q (q (w 0x102420587dd0616 0xfbc1e882dd05be 0x3143ef421787a2 0xd6c2c3817a965f) (w 0x2cce1e888b49663 0x251259ac3790c55 0xddc58b4945895e 0x26ca59cc51b166f)) (q (w 0xf242284b3b95a2 0x86a228c4f909f6 0x24ca126c24b049a 0x24ce2048331079e) (w 0x2cf624c84a906b5 0x2cfe1e4843909e9 0x132a5a0c53b0f11 0xfea5a1c69d0de6)))) (q (q (q (w 0x11e41f74b458676 0x81410f4b4786a6 0x232c1f74b49818e 0x13043ba4b4b8916) (w 0x43c3a44b4d8ed6 0x2c3427c410f8e4e 0x17a42698422961b 0xf1425584fa969f)) (q (w 0x116422e84ea96a3 0x117622e86da96a7 0x87410d802b0199 0xcc01b841a819b) (w 0x17fc26286348db7 0x2d5e368830c96ab 0x2d6626284c7104d 0x2d6e2dc85cd07fd))) (q (q (w 0x2d76278836109dd 0x1d0e3a1842b0f91 0x1d0c21484430e79 0x1ee421b873a8e87) (w 0x196c349815296bf 0x1d14119879896c3 0x1b4e36986ec96c7 0x26125b2c46309b9)) (q (w 0xc2c46349858a8e 0x2d7a463c871071a 0x14b23a1c5f30e86 0x2d7e28281590a92) (w 0x2d9e3e3813b0efd 0x19825b4cad106a5 0x256c0a04b6b8c9a 0xb3414b899292b7))))))) (q (q (q (q (q (q (w 0x4444fc4b6d8592 0x17c406d841c96df 0xddc59a4b7187c6 0x2c1e58388e2966b) (w 0x2dce05780a90ea5 0x2dd6097843109fd 0x6be0d781ad020d 0x1b6e06b86db01d1)) (q (w 0x124a47cc0d911f1 0x256a375c6990dd6 0x21d24adc213001e 0x2b1c413891d037a) (w 0x9e4134848b08f2 0x14e4108851496ef 0xc1c2044b7985ba 0x2b443724b7b898e))) (q (q (w 0x61c1564b7d8616 0x2dfe09f8212855b 0x2e0625f84bb0dad 0x21a25c1c2b90c95) (w 0x11041fc4b8585b2 0x31410e4b8785e6 0x17bc5af4b8983fa 0x2e2e01b832296bf)) (q (w 0x5da5c6c5430a59 0x1b2c1864b8f8276 0x130410b4b918dae 0x179c32142178bf2) (w 0x2d5e32e8b569727 0x2376115830511b9 0x193a5cac5ef0a6a 0x14625cbc21f0b62)))) (q (q (q (w 0x16ca5ccc51b1186 0x31c2054b9b87ae 0x2e7e329840c973b 0xffa5d0c8db0435) (w 0x9ac35048ed91da 0x19443394ba384c6 0x16e5b5805a8ce7 0x2dae2fd84790c35)) (q (w 0x194a5d2c05702ed 0xf45404ba7814e 0x2ea610882cc9503 0xfba5d5c5f90c39) (w 0x4ec1094bad87a2 0x2ec614a8b88975f 0x22e25d9c1ff0425 0xd9427949919322))) (q (q (w 0x25ea5dac3a90672 0x25ee0f0804d008e 0x19525dbc0570671 0x18725dcc69b02a2) (w 0x2ada5ddc5fd04d2 0x945cb4ab7822e 0x1a3a5dec0c5004e 0xa541644bbf8d2e)) (q (w 0x2efe5df81529783 0x2f0e14f82990d3d 0x2f0a5e2c3d11695 0x1541638177026e) (w 0x5c1fc4bc783ba 0x2f262568a64802f 0x84a491c06f1245 0xb7437a4bcb8326))))) (q (q (q (q (w 0x2f3e0ee891e979b 0x19525e8c4bb06a5 0x59443a4bd38192 0x84a5ebc2c717ab) (w 0x3325ecc87502ca 0xb7440340cd926e 0xa540a58874900f 0x2f6e05b8654926f)) (q (w 0xfba5eec0c90cb9 0xb9c5a34bdf947e 0x1b4c24a4b478d8e 0x2f861c68a088da7) (w 0x21925f1c4c70812 0x25b25f2c5850bce 0xd4424a496d8bde 0x11e42fd861e97cf))) (q (q (w 0xe1423986d697d3 0x13c42048b5d09de 0x158c30e4beb87a2 0x2fbe17183ee97db) (w 0x2fc632e89b306a6 0x5cc0bb81b302a9 0x126c255835a97e7 0x2fd601781728937)) (q (w 0x114609584ad08a1 0x209c38485fd15e9 0x18725fbc4790d32 0x4ac3b64bf98bfa) (w 0x2ff61b383ee97f7 0xd4a5ffc38b16ad 0xb641a94c01898a 0x654358827c9807)))) (q (q (q (w 0x159e0cf85668d63 0x131c2fc8bc506a5 0x45c2794c05898a 0xc3436789d2980f) (w 0x2fb61398bec93a7 0x1da604c4cf06b5 0xc1c43449f593ea 0x57c2984c0b85be)) (q (w 0x11ec2468868981b 0x344cd40b38166 0x34007817688f7 0x49c4108766891b) (w 0x2b162a68ac49337 0x2fca607c12d0e4d 0xb43294c118d1e 0x75e0eb869a9827))) (q (q (w 0xd4a5d3c0b7174d 0x18e41c68c158bfe 0x65c0bb4c178c76 0x302c5be8b0e9833) (w 0x29c1e882dd05b2 0x30761c685829837 0x61415086010c7a 0x1af441f86f48c7b)) (q (w 0xcac5f9483f87de 0x307e047805a97e7 0x6540ce8c2182ee 0x2b2616e8ac89847) (w 0x4ec0fe81370a45 0x10240168ba6984b 0x30a63ef8c2787a2 0x1f7413c82a30d35)))))) (q (q (q (q (q (w 0x180412586389857 0x9f40ca8170985b 0x3072617c29d0432 0x30bc43a863b029a) (w 0x18f461282131856 0x2b4432a87190d5e 0x30a40fe80c7016e 0x102401680af016a)) (q (w 0x2afa31ec7df07a2 0x30762a185850a0a 0xc1c615c6d50dd1 0x30c60938820985f) (w 0x1e2a619c5670de9 0x1e6a61ac74d0512 0x1d1c3d58c37845e 0x122c23c86d69873))) (q (q (w 0x75e0ed81d69877 0x76e3e784ad0eb1 0x15a4290c5050a41 0x12b43a84c3d8bb6) (w 0x155c28e4c3f8f62 0x16c0b94c418ad2 0x195434d81d70366 0x2ece1348bb29887)) (q (w 0x78a5f3c34d17cd 0x78e1d7808b8116 0x2f9a60fcc1f02e9 0x1af437a8b570c32) (w 0x1bc405b80b507da 0x2dc3294c4595a2 0x311e0168097015e 0x31263ef83d10812)))) (q (q (q (w 0xb4625c0970ca5 0x59c19c4c4d8812 0xa5c1b08c4f90ea 0x16cc22d86f9092a) (w 0x7f41e8813b16fa 0x5c2628c3ed0de2 0x6ec0e14c53927a 0x2b7c4c9829b029a)) (q (w 0x16cc16c8c0b0c06 0x16046288b7d07de 0x1c6432d83d1060e 0x4ec0fe80b50cba) (w 0x2f9c5ef41c3826e 0x93c37c4581869a 0x5c2628c45b17bf 0x2dc0e14c55829a))) (q (q (w 0x314a0e1c0c70192 0x84c13582631326 0x2ff41a94c5383fa 0x70c5f48c3b0c46) (w 0x19741e88c530422 0x32405b865b0caa 0x21d20e1c307018e 0x9446274bfd82ce)) (q (w 0x116c24a86f906c2 0x116e05a86f107da 0x53443a81b502e9 0xb641a9860315be) (w 0x4dc22d83ef0656 0x116e18381fd07a2 0xfbc0ca832b02ed 0x84c1278c5104fa))))) (q (q (q (q (w 0x2d40fe83d108b6 0x17ec60183ee88b7 0x2df42d9845b1876 0xc1c35783d103fa) (w 0x30ec4c0856688b7 0xb7445a8bcd0d7a 0xc1c0e1845b0276 0x195432e870f07a2)) (q (w 0x70e06380c9016e 0x116e32e86f10b01 0x21a0f1c07903c5 0x93462141bf837e) (w 0x116c5ab4567832a 0x22a2c0c0b507a2 0x934045cc2102d6 0x308c03c827d030a))) (q (q (w 0x2b9408f82e3071e 0x84c62983ef16ae 0x7f42c0813b188a 0x1974368865b07a2) (w 0x1abc35386810cce 0x1a6a0c2c0b50caa 0x16cc16382510536 0x2db408e86e903ba)) (q (w 0x7f4629826f026e 0x24f460f45818d02 0xe3c2d980790bfa 0x2d5c57286e9069a) (w 0x199c32e86d10cb6 0xd9c31146038caa 0x21d40da869a8d4f 0x180c2d981650bfa)))) (q (q (q (w 0xf440fe81370dd2 0x1abe05a865b0caa 0x9a413c8c430c05 0x160408f86af0426) (w 0x1a0432d83d103fa 0x3082301c0b50caa 0x9a408f838f1886 0x2b845ab8ae500f2)) (q (w 0x31143f0821318a6 0x70c0c286030276 0x1b443338681016a 0x2dc32e86550cb6) (w 0x32406380af03fa 0x70e2d5861a830b 0x18f43ef81850811 0xfba0c2c3d11892))) (q (q (w 0xc1c59d460395f2 0x102401686030d5f 0xb1a301c3d10fbe 0x314c0ba82110432) (w 0x2fac08c865300b6 0x25c05b865b0caa 0x1f7c1e88409005a 0x84c5ea865280b7)) (q (w 0x2fac0ff82630586 0x2dc32d86551326 0xf44204802d012e 0x16e30187df00b6) (w 0x59c046811b09e1 0x60c109887500f2 0x16cc37c8c5104a2 0xe3c3748c4b03fa))))))))) (q (q (q (q (q (q (q (q (w 0x1a04333865b070a 0x102401680970caa 0x31441288bd88ccf 0x312c0fe85b30df2) (w 0x16c4d986670dd2 0x25c05b8ad10cb6 0xb405a847308fe 0x16e3ef83d10812)) (q (w 0x1d42333cc410f39 0x1f8662089030512 0x2dc51f835f09d5 0xb402d83ef012e) (w 0x180c3ef83d10812 0x16e057863d030a 0x2b441c2835f168d 0x12041f784eb016e))) (q (q (w 0x1024016860300b6 0x16e0c283d10fbe 0x196c32a8c530ca5 0x1f7c1e88409005a) (w 0xfb461986bc8c07 0xb4568870f08fe 0x24f61e884090fbe 0x75a57ccc370e8d)) (q (w 0x1d9a59dc171049a 0x2cec0a58775158a 0x84c57284ed0236 0x2d431e8c1303fa) (w 0x1a0456886d1060a 0x2dc05386030caa 0x4ec20487df005a 0x2bc0c2893d116a)))) (q (q (q (w 0x13aa276c05b07a2 0x120445a860395ca 0xb456886d109da 0x6141e887df0812) (w 0x28c43b7405b80b6 0xcdc173418588e2 0x165443b862a89db 0x49c43284fb0b1a)) (q (w 0x1e543ac81db0bd6 0x302a31ec7cf0e82 0x20a249ec2d90616 0x1704490886504aa) (w 0x155c6208519034e 0x181c48185690bb6 0x5cc09a8c3c95cb 0x2cee329802b0046))) (q (q (w 0x16cc347820f17e5 0x2df4185845f0ca2 0x30fc59d840d127a 0x2dc25c83d115ca) (w 0x28c405a82d7014e 0x18f605a84b90c7a 0x1d9c59d893d0819 0xb5c25c83d115ca)) (q (w 0xfbc31e84bb0ede 0x29c05b83d1030a 0x18f62238a50830b 0x2bc02d81850ee5) (w 0x29461dc89f6830b 0x49c5a884fb0c4a 0x2d343e94ae5895a 0x1d7c2ed856915ca))))) (q (q (q (q (w 0x6143a387db0fb2 0x12e40578403016a 0x12b4618418580b6 0x2cee0138bf495cb) (w 0x12e44b6c96d0ec5 0x2d460118172968f 0x2d1e02d8b470ee5 0x141c41f8ae51255)) (q (w 0x10340158b50907f 0x12ec5f8892b9676 0x1d7c41f87d3097e 0x29c5a387470fb6) (w 0x61409d80b5016e 0x61602d80af07a2 0xcdc1088bc70765 0x1b7c49e80491256))) (q (q (w 0x1b5434e886d15a2 0x29c05b83d106a6 0xb240ee811c8767 0x4dc1088bc3058e) (w 0x28cc52884fa8dbf 0x20fe31e87b3187e 0x20fc528c1270e91 0xb6441fc7310eda)) (q (w 0x2d41d98ae586ba 0xee44fb8a328767 0x303c52c84fb0e5a 0x1cb4487883e8e5b) (w 0x11c402d84b9015e 0x1cc43b683d107de 0xfbc369835d06c2 0x131c05a84b90766)))) (q (q (q (w 0x61402d84c1098a 0xece3b983d1015e 0x1cb61a9898117dd 0x24ac05b80a70cba) (w 0x131426383b30276 0xece02d83d1030a 0x20b440985eb1869 0xaac57c85db0ad2)) (q (w 0x2d425c87650ede 0xa24411483f8ee6 0x2be63b2876f0e92 0x2b4449581350a41) (w 0x76c2ed856906a6 0xb5c05a83d115f2 0x2be423883ef15ca 0x131c3b980b507a2))) (q (q (w 0x12e441f84c1098a 0x1314263872c83b7 0x4ec4958ad1030a 0x2bc1e883b303b6) (w 0x6455a418580b6 0x76e1c58b9e8033 0x116c14b8bfd066d 0x132c37c838b070e)) (q (w 0x16cc36f845f0dee 0x2b4405a8c530dca 0x193433e86550cb6 0xf440fe8ae3014e) (w 0x1ba42d943b3816e 0xf440fe845f0a43 0x16cc12886f88dbf 0x9460fe88750dca)))))) (q (q (q (q (q (w 0x1b941098bdf0b65 0x116c19b825102ce 0x7f4265838b070e 0x2d436f845b8dee) (w 0xf44053865b15a2 0xa8430082528e5b 0x7f409b82110a46 0x6040438c228a47)) (q (w 0x1b942d9824f04fa 0xd7c291821304fb 0x131c075835305b2 0x7f408f872d098a) (w 0x19f456880b507a2 0xc33d864d0d5a 0x1cb605386510cd6 0x2b4405a83d108b5))) (q (q (w 0x18cc596445b814e 0xcc413e483f843a 0x148c109883f080e 0xd8422d811f01d6) (w 0xfbc22b849517ce 0x1bc405a83b30e5a 0x1934356867d15a2 0x194433580030cf6)) (q (w 0x2b8c05b805b014e 0x2bc0c283d103fa 0x8640b282c684fb 0x844186840d04a2) (w 0x1304368865b18a6 0x26cc1f782d90976 0x19545c08ad1097e 0x7f457180b7014e)))) (q (q (q (w 0x199c3d2416587a2 0xecc3f0876e8767 0x116e2c28b928767 0x84c09a83b30ee5) (w 0x16cc2fb86f9049e 0xb640b281fd0dca 0x2e044d983ef05ae 0x9f425f84c10976)) (q (w 0x2d40538ad10caa 0x7f457180b700b6 0x78a0b2c18507a2 0x308c03c8c2102d6) (w 0x19343518665075e 0x19ac09d814d010e 0x47c16e82e30ca2 0x21aa043c64d0cfa))) (q (q (w 0x21a0b5c13b0ace 0x21e16e816b0dc6 0xe4c61180790115 0x5ac0a68087070e) (w 0x4ec16e82e3023e 0x19f43328ad1016a 0x21e053864d0d46 0x22e4c084570929)) (q (w 0xf44045808707dd 0x2b4437880b50276 0x2e044d98bee810f 0x19546298087097e) (w 0x84c0538ad10cb6 0x2dc57181650276 0x2bc1e8818503fa 0x2fcc206408780b6))))) (q (q (q (q (w 0x18841b38a3f0ca6 0x1a3c10685ab07da 0xf44107892b0ca2 0x30ea045c0a7016e) (w 0xf44495865503b6 0xfbc0b2c0a7016e 0x22e1e8820f0116 0x188c0b5c3670ac9)) (q (w 0x1c3c1378ae1030b 0x2df422f85b283b7 0x2dc329840d127a 0x18f20f1c3d1014e) (w 0x1d3c3d1879d1076 0x16145c6420d8e6e 0x1912127c5e70a0a 0x103213ec5eb056a))) (q (q (w 0xd3432983af96ae 0x2b4436381e305ce 0xf4404580a7016e 0x834155899c83c7) (w 0xece2b28622841b 0xcdc17386c50e1a 0xe2c1c3840d0046 0x4dc1f680b71686)) (q (w 0x1a9c1e8892b0422 0x24ac108885917d2 0x21c1e883ed03c6 0x26d224ac0af00b6) (w 0x12fc25d862306ce 0x24ac09b8211092a 0x16c04383ed03c6 0x10320f1c3d1015e)))) (q (q (q (w 0xd4c33a838b0196 0x2dc1e88ad10006 0x12419a4003814e 0x7545fb40cb8616) (w 0x2f0c26544958916 0x1a743798495058e 0x122c22b84810daa 0x1adc08e89c2892b)) (q (w 0x148e34f81870d06 0x159e2b286dd0e15 0x148c2fe8bf90b66 0xac0ba81dd03aa) (w 0xe2c263840d0046 0x122c24083d1092a 0x132c2fc8af4892b 0x1b5434e870d0de6))) (q (q (w 0x148e24584570902 0x159e2d985670c39 0x30e42b385f70419 0x32c24a8523098e) (w 0x59409b82110006 0xfbc24084570916 0x12e4057808b03c6 0xf4404380b500b6)) (q (w 0x22d41a883ae8117 0x29c0b280030ca6 0x4ec297892b016e 0x16c05783d10116) (w 0x6d460f408b810e 0x1e456f814d10ea 0x193433281fd026e 0x59430b821282cb))))))) (q (q (q (q (q (q (w 0x47c37285b30bfa 0xe1c1c983310b02 0xfb42458c3b0716 0x196c56880b50902) (w 0x29c326867d0caa 0x2dc1e881fd15c6 0x29c32d86de82cb 0xf440fe8ae3016e)) (q (w 0x75c62a869e83c7 0x188c08d821104d2 0xd7c1b384f315c2 0x1bdc0fe83530996) (w 0x84c09b83b2841b 0x5c21c9c34d03fa 0x1a7c0a68875036a 0x17f41c9821104f2))) (q (q (w 0x78c10686e50b66 0x19f40b283ef03b6 0x196c32a870f180a 0x2bc0538ad10c9a) (w 0x2dc04380b500b6 0x22c1e881fd15c6 0x21ac0da887480b7 0x9e432d869f029a)) (q (w 0x4ec10980a704d2 0x7f405b8ae300b6 0x16e1e880870116 0x2192043c0a50165) (w 0x1462045c5e70b26 0x31c49c40a58a86 0x5960a5824e8167 0x2920edc4b917c9)))) (q (q (q (w 0x22dc3b940a58a0a 0x8363ff873083c7 0x1a7a1c9c11d0599 0x6e448e43af8536) (w 0x2b1c5a143b3837a 0x148e1168762892b 0x7f41718ae316d1 0x14be1e88745154a)) (q (w 0x2b8a2b3c05b0ec1 0xe1c198458183fa 0x160456846178716 0x1bc2ae88668c43) (w 0x19965fd87488c7b 0x159a333cae112b5 0x19d6447866b8472 0x19ee2ac81431555))) (q (q (w 0xcda351cae1104d 0x19d43b246ad8046 0x17ac15c89208ceb 0xd341a784ca8d8f) (w 0x16d42ca88648dbf 0x13ec30386290c56 0x1be605787348de7 0x1be4310c3d10c41)) (q (w 0x12ec25f835f06a6 0x29c0fe86668e5b 0x1d14297826f0b02 0x16c37c872d180e) (w 0xf441f784bb097e 0x199e14d81528a5f 0x50203dc07b003d 0x84c570868b0a1a))))) (q (q (q (q (w 0x187c1b385ab1702 0x1cb63c3826f0c46 0x1e643f0c26f0c45 0x20fe3f087729077) (w 0x2b84109850d0ac9 0x20ec137861f0b56 0x188411980e116c6 0x12fc1a986d50e1a)) (q (w 0xfbc008872d0976 0x248602d867507a2 0x84a41fc367107d 0x248429749398b56) (w 0xf441f7883f0cea 0x8cc447452f8cea 0xfbc008852f0e5a 0x14be33a805b07a2))) (q (q (w 0x14343ca85490a39 0x187c2d58213026a 0x1ddc41d826f0abe 0x19d41f782d700b6) (w 0x14344ad472d87a2 0x1f841378ae10426 0xfbc053858103fa 0x16c396883b87a2)) (q (w 0x111c584472d8cea 0x256c0c982c6907f 0x181429049218426 0x94410c892104c6) (w 0x2ec41f86490a0e 0xf445a1838b081a 0x196c3e8805b0f0e 0x94637b81fd0dbe)))) (q (q (q (w 0x101c10e8667043d 0x98c135869e8a43 0x192428386e88c0b 0x148420680bb107e) (w 0x1a4c128845f0b66 0x1d143ae865b024e 0x29c310858103fa 0x1e643e880af016a)) (q (w 0x14bc02d872d0f0e 0xf4433a83ef0022 0x117e057873e84a3 0x1434290c9390c3d) (w 0x199e3f0826f0c93 0x1a3401186c509d9 0xe2c1c38141081a 0x16ac5a18ae10426))) (q (q (w 0xd9c30f8be90006 0x38433387e104de 0xf441f78011111e 0x854297867500b6) (w 0x248a001c77304a2 0xc2c2064251888e 0x14be223863c89db 0x18f605780b50e5d)) (q (w 0xa333c0af0e81 0x2d43a4400383b6 0x13b606484ec83b7 0x1dd236fc83d0e91) (w 0x48c39340038006 0x21dc379472d8e92 0x10602080e48de7 0x20f600184810ed9)))))) (q (q (q (q (q (w 0x248e0f381ef031d 0x26cc310896d0ee5 0x12e4001883d097e 0x2b4437b483d8eda) (w 0x1bc2265c4570996 0x16042658be70c42 0x4ac3b244cb87a2 0x25b634381408def)) (q (w 0xfb441f86170f19 0x2d0c1c5840d0176 0x2944270845707a2 0x16c3bb883d111e) (w 0x1bca4e1c0030916 0x12e44e187990116 0x20f44478a5108e2 0x8cc3b0408b8006))) (q (q (w 0x22c447805b0de7 0x232045c0b50e92 0x1d424e1c1990326 0x1b7c2b3883f1336) (w 0xfb405d8617111e 0x122c5a1838b081a 0x1384001845708e2 0xc26583d1107a)) (q (w 0x2d4045883d09c2 0x2bc61480038eea 0x132e59787308117 0x16f2045c0030116) (w 0x19ac04545bd8ae2 0x1b8c1d846178eca 0x2b441af8385064e 0x13bc27583ef0232)))) (q (q (q (w 0x1f7c1e88409005a 0xc9c2408772864f 0x2c62335c0030c2e 0x38461345bd8b7a) (w 0x2b1449b8aee8dc7 0x1ca403480e8907b 0x42408c883d089a 0x31c05b865517d6)) (q (w 0x17cc20183e70dc6 0x1abc18280bb09c2 0xf4420487df005a 0x22c0018617064e) (w 0xae2193c5670cd6 0x17ec230444d9126 0x159e0e9882e88c3 0x1db2043c307010d))) (q (q (w 0x3845d3466b864e 0x64c04683928d5f 0xc1c4ad805d0332 0x30ec4678385071e) (w 0x7f441d821307da 0x1954331867f0d5e 0x9bc04b80b70ca2 0x38402d83d1016a)) (q (w 0x9ac5bf4199805a 0x256c131869e871f 0x198e61d83ee8727 0x16f208ec08d0239) (w 0x1ddc3c3874b095a 0x14c40ab88768b7b 0x176c2a485050ff6 0x2b5a2a4c5e7095a))))) (q (q (q (q (w 0x16144f38abf0b72 0x12b42f38aef0a9e 0xc143cc874d0c0e 0x16c2de8233016a) (w 0x16f605a81990176 0x153c2c281ef0b39 0x40c12d8aee8d5f 0x21d2371c877031e)) (q (w 0x1ca60a9869f052e 0x6c443b8a3d0dc5 0x15243b7838f0e52 0xc143b984ad03fa) (w 0x2dc328868f0cb6 0x6643b080a7005a 0x10242de86df00b6 0x185c3ef866b07a2))) (q (q (w 0x22c19380b50006 0x1d8a001c0b50e92 0xc3ba408b8466 0x6660dc81528007) (w 0x87410f82a302a5 0x152661785b2864f 0x54a2dec55f0a29 0x1a544dc4617837a)) (q (w 0x3419a466b82a6 0xb7c5c246e385be 0xe340de866a8e53 0x16c14e863b1742) (w 0x1f7c1e88409005a 0x2b432e47778006 0x7042c147878142 0x17e423c85488ff7)))) (q (q (q (w 0x1b94587454987a2 0x22e045888e905f 0x13ea41dc19b0425 0x22c3b0483d8772) (w 0x2574163408b80b6 0x24f41008548919f 0x195461d454985ba 0x24de1f780a7016e)) (q (w 0x24f605380b71171 0x15224cdc52f0f39 0x17e45e2893708f2 0x2dfa2a4c3d116f6) (w 0x2b0c2d986e516f2 0x6e431982a10d2e 0x87c10e868f0d2a 0x7f41e88407064e))) (q (q (w 0xd841984695898e 0x197439483530dcb 0x1a5420686e3018e 0x22c1e8858100b6) (w 0x1a5600184c7098a 0xc9c34986cf0619 0xb2a193c4c7080e 0xa744a381bb023a)) (q (w 0x24841358392823b 0x17408e81528377 0xdb434086610d1e 0x1954326865106c2) (w 0x220449b80b70da6 0x13141f681fd016a 0xc9c20680c7098e 0xc0fe85810d2a)))))))) (q (q (q (q (q (q (q (w 0x54e04583d100b6 0x7f42fc8b7715b1 0x1a4e41f87668727 0x1b3e27080b50dbe) (w 0x1a54193840d0176 0xf442c081fd00b6 0x160a371c08b0006 0x1b4c60b8b550546)) (q (w 0x185c31d46d38e32 0x6545e5461790ea 0xa840df869b011e 0xce402c86170546) (w 0x47c369836106da 0x19b434086610d1e 0x188432a864d0ca2 0x1ddc0fe805b016e))) (q (q (w 0x21c001854916f6 0x31c1e8858110fe 0x20ba02cc08b0fbe 0xb7c16e87290cba) (w 0xc5bd8059010f 0x31c1e8858103fa 0x1b3c02cc08b0fbe 0x38437187df0176)) (q (w 0x114431e408f89c2 0xe4c08fc74507ce 0x10340a980c70e6e 0x131c34a832711be) (w 0x16c2f984030972 0xf442c081fd0006 0x23c26584e10116 0x8e43d1408f8116)))) (q (q (q (w 0x237c0a9873f037f 0x16c2608695064e 0xc1e8858103fa 0x26ca0a9c08f0116) (w 0xf445bd80590c42 0x1660458b2f0006 0x6760ce81950119 0x46c0ce89c30425)) (q (w 0xa8c15084f10d36 0x26cc60b8385072a 0x1a0443f81fd08fe 0x6740df845e833b) (w 0x1954326866100ba 0x16405a80b70c42 0x2cbc3bb87df018e 0x160402d808f02a6))) (q (q (w 0x166045800307a2 0x7f414e811d0375 0x6fc11c899a811f 0x1cfc08f8736823b) (w 0xda41af808f023a 0x1ca41a9805d05c6 0x130426284c7180a 0x16c2f984030972)) (q (w 0xfbc16b80af0006 0x1a0432d8621016a 0x2dc32686610caa 0xf4402c80a70b02) (w 0x1a4c0df405d8116 0x2ec30187310dbe 0x21fc3bb87df1836 0x2d431086d100ba))))) (q (q (q (q (w 0x7f402c80af07de 0x22c00183d10b02 0x1f7a001c05b0ec2 0x162429640598982) (w 0x1761e684fe80b7 0x146a045c58f0b41 0x85a047c5690ab2 0x1e1c1a9411d8902)) (q (w 0x54e26087dc823f 0x14720cec1bd0c6d 0x24220ddc56b05da 0xa7c46741bf8972) (w 0xc9e1828408842f 0x1fca1b0c57f00ed 0xc2c4344369853a 0x16d42e0851e86db))) (q (q (w 0x2e04301887e8727 0x132e1cf8342872b 0x87c28fc1b912ad 0x14ba2c7cb890a93) (w 0x180e1e48251109e 0x185e2d183b91715 0x1cc2330c3c10b49 0x16e4112466d847e)) (q (w 0xd8618283608d27 0x18ac34ac571031d 0xebe14b83ae8d9f 0x692369c261020d) (w 0x182459541e583ca 0x2762146ca33051a 0x1d8a371c9e710ee 0x2cf456b4777846a)))) (q (q (q (w 0x20be43b86288fbf 0x5ea41fc0b50ebd 0x4e4612484f93ae 0x26cc04383ee90ff) (w 0x18ac2af86bc810f 0x8f611e8730919f 0x237e2f1855111dd 0x243a477c23d0ec9)) (q (w 0x1544222490f875a 0x22ee45d805a888b 0xd6a49bc0af11dd 0x1634516499b88c6) (w 0xa2e43b828b1373 0x2bba4e1c58700ed 0x161c2cd496392c6 0xdf61be899a94a3))) (q (q (w 0x230c17f82871669 0x150c28c851b003a 0x230e28285db0ad2 0x102a49bc9370ee1) (w 0x25942ce4aa58192 0x259651b858515de 0x276a555cb3505fd 0x276e481859d0c12)) (q (w 0x2ad63b7853b1039 0xbb41ad83b50b49 0x278c28c86091346 0x176c28285691206) (w 0x2ad629b8ab51587 0x2b7e3bd88c30e29 0x24dc56f8ab50e61 0x212255ac3e70cea)))))) (q (q (q (q (q (w 0x14ec48c87590b12 0x212614485370e96 0x212256fc5891231 0x24dc55a82cf016a) (w 0x14ec3b048498cea 0x176c46a4ab58ede 0x1cc411c884891ab 0x2b965a087d89093)) (q (w 0x14b2576c59315d9 0x230c3c14af58b26 0x51455585189187 0x176c282808f0ad2) (w 0x230c29b83e7125a 0xf9c192853f0a72 0x15a411c8740811f 0x7d448c85890b3a))) (q (q (w 0x14fc29c88c3011e 0x14dc1f38849064a 0x21ea047c9370cea 0x208c48184710b8e) (w 0x2bb233ac5db0ad2 0x212648c82870562 0xb5243dc5571585 0x148c3b041e583ca)) (q (w 0x23e057808e9187 0x268a49bcadf0b39 0x2cd44ed49e393c6 0x2e6428c81a70342) (w 0x176c2b485050a36 0x14dc0b1853b0f4a 0x23e047876493b7 0x1aba4e1c3131385)))) (q (q (q (w 0x233457a46af8ae2 0x21ca466c5e7031e 0x237c398487385da 0x2aae250862891bf) (w 0x63a46fc8df0ee1 0x171c305817b0b12 0x2bc46f4ac38ae2 0x182c4e086ce91bf)) (q (w 0x1d9a367c6290b8e 0x68c2ce48df91be 0x161c52d4adf8ae2 0x237c2ea877094b7) (w 0x2bb6057874691bf 0x1cc257ac3b506b5 0x266c3224af9846e 0x15bc51682b90b16))) (q (q (w 0x181c40986290ae2 0x6842d2499b8bd6 0x2e6428d833f1613 0x1554282833f9486) (w 0x14145218a711672 0x69c28d4a718aaa 0x155419f4b0f9732 0x2e640d0851a867f)) (q (w 0x1824250862c8343 0x2c660a583608aab 0x17942fa8237089d 0x100c1f3854b0bcb) (w 0x13842ea88df064a 0x2b0c42388b4965b 0x20dc59848478baa 0x189c3af85c70c12))))) (q (q (q (q (w 0xf443b788471026 0x2f32423c0b50baa 0x2cbe130876f0a7a 0x211e597854b108d) (w 0x2ce631584711169 0xb7409d853d0a29 0x14542af8b388a2b 0x2b44043451587a2)) (q (w 0x18a4250835b0706 0x7f455285d51586 0x1d6441b83d10982 0x23c02c80c70906) (w 0x15542e38b3080b3 0x1d6441b80590c4e 0x120c2ea85150f2a 0x2cbc2a5808f108e))) (q (q (w 0x21e287859c80b3 0x16646f8b2d00b1 0x18f425685bd0c55 0x100c1f385e5046e) (w 0xb7429e85d5064a 0x63a241c13b0a96 0x12862e3860b1382 0x120e59784830edd)) (q (w 0x2cca28ac2bf0481 0x17d42df862908e2 0x23c2ea85150892 0x120e241854b0eda) (w 0x120c28ac2610de9 0x237c02c853d05ba 0x29c429940598ede 0xf9c241c5d50ad2)))) (q (q (q (w 0x1663b8876100b2 0x213a2aac5431481 0x11122dec5c70bee 0x11407244458bc6) (w 0x164e2c9889c808b 0x3d22f2c1370425 0x1240ba40f588d6 0x211e2f689848c4f)) (q (w 0x6ea427c42b11f1 0x15344e141bb8aae 0x237e2eb8a78913b 0x296a47cc5ef1381) (w 0x17ac5c149858a9a 0x270e2f689fe9383 0x2b0a301c4470c05 0x175c19f49ff8a96))) (q (q (w 0x1b8e2a786e2867f 0x1a52222c5d50889 0x1a56314862b0c16 0xc541a24a4190ee) (w 0x16fc2e5822a94b7 0x20262ab880894f3 0x29da552c111144d 0x72c1274ac38baa)) (q (w 0x2cbe03180e8965b 0x1dc402c823f111d 0x8fe38a877a80b3 0x16455acab50005) (w 0x8fc29c87829663 0x311c438423f8e2a 0x2cce1e884c10816 0x21c45d08b190c75))))))) (q (q (q (q (q (q (w 0x69c33a4b398982 0x14142aa83d11732 0x14dc59885690bb6 0x2afa33ac0590006) (w 0x2ce2193c4b9064e 0x14145874b31853a 0xf445988b32961f 0xae2598c0030a6e)) (q (w 0x2332357caef0d5e 0x2422448c9231122 0x1dd43038585064e 0x164001853707a2) (w 0x441c18b56864f 0xfbc26d80970652 0x279c56b847108c6 0x102c2048305005a))) (q (q (w 0x1dd457789090972 0xc9c2e085c70b72 0x19d400183d10806 0x16e43ef432780b2) (w 0x10241828abf13ce 0x24242f389b10972 0x1dd43038aef0b0a 0xc29b83d1064e)) (q (w 0x18ea193c67500b2 0x173c2bf822b052a 0xc1405d853100ee 0x13042f788710816) (w 0xc9c598876c89b7 0x2222193c059011e 0xb5c20483ef0972 0x111c128852f060a)))) (q (q (q (w 0xf2405787310b9f 0x19d4001892d07a2 0x2aea3efc32700b2 0x2942444c569095a) (w 0x12a417f835b0792 0xc9c444828d0932 0x14142aa8519028a 0xafc001853707ce)) (q (w 0x176c33a8059011e 0x1db202cc7df0ad2 0x16e4314408f9666 0x98c4ad43278b8e) (w 0x10fc2fa46758306 0xae456f899a8beb 0x102a3efcaef0b0a 0x11143dd48cd8186))) (q (q (w 0x200c3e744458f7e 0x1e023eac7d50f7a 0x1e063c2877d1006 0x113a0aac02502a9) (w 0x29dc2b485331606 0x11162fa84448f0b 0x14cc3c2880314e1 0x1e162a285e30ad2)) (q (w 0x150c2b48b0f1045 0x1e3c118879e9337 0x294619388ba93cf 0x178c41285510889) (w 0x1e4c11887a2888b 0x279e2f189e71006 0x1cda538c4b314c9 0x16242d14adf8462))))) (q (q (q (q (w 0x1534367891905a6 0x12942f783c91622 0xb540f481a485a7 0x7a602c8768834b) (w 0x1b3e2f7854d0d9d 0x1774303882b0fe9 0x29040f582d48feb 0x98c4c9482b8512)) (q (w 0x2cc60fd822a9607 0xae425c89e90fe9 0x27a63038aef1212 0x8043f88bff0819) (w 0x71c0c74b3b8b62 0x27fe4ff8628838f 0x1c7e0ac85ef0e3d 0x15fc03b85c511b9))) (q (q (w 0x16a43f18635052a 0x136e2f784c109b6 0x171625284ad0ea5 0x1a7a46ec5c715ad) (w 0xc025a0c26704ee 0x22241464b4386de 0x5642a784da851b 0x2d461eb8b60968f)) (q (w 0x22a455c8b191019 0x2d5e2f188029633 0x2ae420582a316a1 0x2c6256ac0c515aa) (w 0x258a58cc4c1018a 0x15442fa48499092 0x111622287b08aa3 0x17d626087e31671)))) (q (q (q (w 0x87c4b1c02f081d 0x12cc4174b398192 0x29043a6482f8bba 0x2c6a5a8c15902ae) (w 0x14b42c3835b1246 0x16fc2e3860b0c12 0x162430b4b638a9e 0x1b8c491818f02fe)) (q (w 0x1d2414187630bde 0x9840d68213026a 0x2d445b186290c4a 0x177405484030a9e) (w 0x14420bfc325094a 0x18942af8771125a 0x16bc1078b5116c6 0x12942ee80a902fe))) (q (q (w 0x1d9a0bfc3250a0e 0x129425c817f167e 0x1294146876e82ff 0xa3621c8a8a835b) (w 0x5fe3b6817f0359 0x172c2fb89d71729 0x6b62fb89a70b8e 0xc142d183a51265)) (q (w 0x21dc37189230b12 0x1d8c3b8892d0bde 0x1d9c141854f0bba 0x17742528b630c52) (w 0x1fac1ee84de8507 0x129421c8b3f113a 0x222420186310506 0x2a42528b510e92)))))) (q (q (q (q (q (w 0x5fe0bf876d0bba 0xd6a141c1dd02ed 0x574520451185ee 0x1da40bf82488c2f) (w 0x56426d417f80b2 0x5fc2a782451113 0x227608b82c882ff 0xdb20bfc17f0491)) (q (w 0xdb619c833705b6 0x2034494838d1355 0x11c0724923881e 0x210c14f88c69253) (w 0xe9c52483d516aa 0x2d445b148c78982 0x1e4c61a84b30c52 0x177415f822d0e9a))) (q (q (w 0x1994556836c9267 0xdb625c84c5098e 0x30c4d3c6511821 0x5dc0d9836d1246) (w 0x1d6402b813b0a4e 0xb4c4cd87510e2a 0x1643a587570b8a 0x1bdc41e42d38bba)) (q (w 0x6b43f584b908a6 0x1b3c31489f70b92 0xa2425986171642 0x27c055840305a6) (w 0x5fc49985dd057e 0x2a449982470152 0xcec29542d382fe 0x18d4229857f0a9a)))) (q (q (q (w 0x17242fb83ff0fd6 0x12cc19386290b7e 0x138426087490512 0x2a420185dd05a6) (w 0xb4e02c876902fe 0x6bc04182af0349 0x114a041c289020e 0xd6c041812b130a)) (q (w 0x18241ff87eb166a 0x29c419386290b92 0x1d6c2f782890966 0xb4c41287970f7e) (w 0x5fc05480590806 0x69635f82e882ff 0x24a2022c0c30089 0x20c58241af8186))) (q (q (w 0xa240958bc90c52 0x7043f140838966 0xb4e491880d0816 0x12cc31486170359) (w 0x3141b48764835b 0xa240f2433b82fe 0x10e416b83330ea2 0x1d4a0f2c5dd07fe)) (q (w 0x13e41d281e508a2 0x12e43b685c509f6 0x394454840f0212 0x1604012802f079e) (w 0x164201816316c2 0xa540fe80c5043e 0x8541238b890546 0x27c05580a902fe))))) (q (q (q (q (w 0x258c56a417f8676 0x1d5a0f2c0c51572 0xcee259874d1112 0xe5c1808005110d) (w 0x15bc2b485a316b6 0x16241b6c1e700b6 0x1d345208abb0dc6 0x29dc11a843f16a2)) (q (w 0x2a42f18b570676 0xcee0bf85d50aa6 0x16419d82350f1d 0x2ea40bb433b82fe) (w 0x189416b850e88a3 0x14f4250850116b6 0x29043ea818911f2 0x1e043ab87850966))) (q (q (w 0x10ec21f8241088a 0x1642018a770a96 0x5fc2f185d50be6 0x13c2222c33b0152) (w 0x27c2608bb5118e 0x1d6402b853d0156 0x1d3c3a588d90ea2 0x136c2de815d105e)) (q (w 0x9043c284c10152 0x111453b854b087e 0xcec0bf85d50806 0x12cc4ff8a648677) (w 0x8c44f3874d186a 0x16419d82bf0a96 0x7a4054817f0baa 0x1b8c0ab836c8677)))) (q (q (q (w 0x10fc2a585e31576 0x12cc520858914ee 0xe5c4fb436d8baa 0x7ac31489d90b46) (w 0xdb41208b210512 0x1d5c2598a410b12 0x29dc21d854b0bc6 0x5fc2a58b190baa)) (q (w 0xdb619d82150152 0x29421cbc3690f3d 0x29041cb82890256 0x2c643a987bb0b8a) (w 0x175402c836d0a96 0x314054817f0bc6 0xa644c9417f8676 0x20ba19dc2cd0592))) (q (q (w 0x181c25987f51372 0xe5e145883686db 0x5fc3ba836d0e91 0x2e243b144458152) (w 0x11143ba8aef052a 0x5fe02c876902fe 0x111610981370d35 0x1314250c3d50815)) (q (w 0xf5462682d28a1f 0x19bc05c4553898a 0x3c10945bd8c9a 0x5fc39845bf8b7a) (w 0x18961eb8b9c82ff 0x2d74278894112fd 0x312c1eb840a8d7f 0x3ec5d746cf8b7a)))))))))) (q (q (w 0xa8c0a6887481f7 0x195407d86be8dc7 0x7f426082d30192 0x252a07dc0a30162) (w 0x1fb451c46bf8192 0x129437bc4ff161a 0x9b436f474b887a 0x1d6c42b82cc8eb7)) (w 0x1d2c09681090ec2 0x3adc17f0466 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,66527433515093),(9,544758906216522944908151144581),(11,990910679572619397),(12,11275640973),(32,144128933447737351),(34,391835709717291015),(44,16979255381),(45,1108013066850001062),(46,1013430876934242449),(58,900812294652559497),(59,130857454583974),(61,7231862353554427674757),(65,76473561115160292661584029),(67,71939646349011352927617092),(69,1062963875161702575),(71,1008876141358522422),(82,134156258156740),(89,47832917008403),(95,1842020078028251140),(101,3837314620635906121735),(102,212944427136656475319624056836),(103,3173159765939943784452),(104,100615582834820),(106,68727664771101),(118,9224371956933029240979),(122,122608030015634),(125,314467298934492062814138867741),(135,85771571437601),(142,38388006895679902000422967),(143,3320796782122099744774),(158,486445941138989061),(169,572025878663061566),(170,1324087980348203017),(178,17114636327),(181,1639370194458026028),(189,1121527164670066785),(191,16979787863),(194,110016861721360227189096492),(195,220455974060076),(204,1324092927747874822),(206,572024227046481959),(208,73753182904656193364828328),(210,14315123807345938309124),(213,8560320690527531237508),(214,5132053808845280577328575687671895),(215,391853301903335431),(221,125907840344228),(223,17114808415),(225,68726725247027),(227,105015844151468),(230,74357498213472275128451206),(235,1783457341564592145),(237,1278037),(241,138546988810332),(242,38386863152493740528181252),(244,16980279383),(246,102266461061265),(262,106113677393944),(267,572024227247915055),(274,17114800354),(276,105014636109975),(285,120960776314949),(286,16711688216),(287,1026930677478531177),(294,33539064520742),(295,17114636454),(296,1013420430365892761),(303,9224227824150620070042),(306,572025876515348512),(318,1148555358832697527),(319,106115557081245),(321,3837215523849770246152),(325,1148557005885464733),(326,1031448024491663561),(327,138551351550127),(328,138551351550108),(329,1098997070764351684),(339,1432213955031851062),(341,106115690905654),(342,4648863265240792809516),(343,106115691372716),(344,140200686117036),(345,74357239914028594649227462),(348,140200551833772),(350,140202699579488),(361,4685896380920853872644),(370,3099395317541934088198),(399,8302007728900203028615),(403,139103456428220),(413,14905541204448148529184),(414,8560320698775009263749),(415,75264340165662031079874728),(416,574473094970082798742581878982),(425,224306412503116),(432,127554489802823),(436,69823350890518),(438,1148557007496077469),(441,130857454641328),(445,1103499020117516429),(446,130307094978766),(455,55529699688493),(457,1112516666678870180),(458,8032641369271521274246567708655622),(459,1148557006959206557),(471,1819489987813892140),(473,69827377356839),(479,8302025743848334500000),(489,53332421550148),(492,14351972260597132320786),(508,120960776315076),(512,1139540462862532821),(520,3691298838),(521,1121522214585688199),(525,999917878962077846),(528,1013428127551529110),(546,14610091554244800135209),(550,9408911461860494532791),(552,3837215527698396610568),(557,17114808510),(558,14757823148216879308818),(559,123155503644757),(560,4612109407376003186714),(566,9261251928781256573075),(573,57177356419077),(577,1139547610292060328),(582,57177826205701),(586,237713202851774116047855476780),(589,123709890871453),(592,51683154124822),(613,65289669037080275546398856),(621,8560113500201029476439),(630,391858252457369607),(641,26106167395),(644,37782953708079925550268453),(647,69825095983126),(648,1031444175731146949),(650,851237510956220457),(654,1062977070777794724),(655,4648867771589668995111),(656,68725651243044),(657,12953395254),(658,972895730301067411),(659,454903697290608648),(660,118209782145156),(663,1013420430231675033),(665,1139547610292125864),(676,311980235037594166445973274646),(680,1121531563521777865),(681,38386752472039194815037444),(682,134156258156708),(691,105015239254048),(701,328785314934104086),(702,9298230997419579277484),(704,47834259185671),(711,2555799030972009993921715719315478),(713,1148545463697727663),(723,4612172464368527310884),(734,3099179118368118587396),(735,25389656046391433957097478),(738,1139534415614607388),(743,557135889237393394508434677842),(754,32988704645161),(762,8559861260686060929079),(769,1013420428419661977),(770,222105711386670),(776,74357940935341590908985522),(778,4612172464368527114300),(779,9335151500564672864413),(784,224855967047735),(786,51682885427219),(787,3837251556495415623687),(789,139104060407996),(791,9408812373322977894601),(798,10470228053),(803,140203706269886),(804,4612176966318283071548),(806,213856219611140),(807,391858252256043033),(808,216055242866692),(809,1992356458997280194564),(810,218254266122244),(811,9187541525778134745284),(812,213858904293420),(813,222652312633348),(814,224851335888900),(815,563007134804615245),(816,1062977069167222960),(817,14610384303066133938244),(818,106113677393948),(819,125354526933077),(820,3285261),(821,4095528490425907470342),(822,16711491608),(824,3318037),(825,3172948079714691497988),(826,30225543832835180099420166),(827,15089679859869974413318),(829,125907236135081),(833,3318049),(834,3350817),(836,3219749),(837,3252517),(840,3285287),(841,17114800373),(842,1139544860908814510),(843,216057927548972),(844,213861052039244),(845,217707194990636),(846,216060075294796),(847,222105241501740),(848,224854020571180),(849,309512818435961461019788066862),(851,563000536124137532),(852,3285297),(853,222852783928976735628062687248),(854,3837283095438648598535),(855,140204712583337),(856,37479061866046405634015260),(861,3350847),(862,486445941139210281),(863,391843407506776071),(864,3219781),(865,3252549),(866,3318085),(867,140202632208556),(869,3252551),(870,3285319),(871,232759024621524324023441342468),(873,990879889488969789),(874,222657145061452),(875,217709342736460),(876,14647120165776485146642),(877,8191327264454791602311),(878,26643038307),(879,88520954478620),(880,3318097),(881,69822679736361),(882,3837341644433029382212),(883,26374602851),(884,27112800355),(885,29017651170518961356374044),(887,3318109),(889,12282175528),(890,468429891147628585),(891,9335065932173967794336),(892,100065759371318),(893,3252585),(894,1148541615004664012),(895,123708548259975),(896,959377234770149510),(898,138548934615101),(906,1026930674324283433),(909,8449581680390435315848),(910,1031448024021803144),(911,70126036429850092552659078),(912,1071984270032773325),(913,140202833862860),(916,27203967239142594794635270),(918,88520953921552),(929,1121515609998917656),(933,1139534415078359193),(941,76472860084825796985413697),(955,16711491638),(963,224855832338438),(979,8006751685094735937600),(1006,69827377741886),(1007,1148557009576853687),(1008,68726725247041),(1009,69825297276990),(1010,110511187443849),(1011,4685909891719199383574),(1012,140203706269907),(1013,1139529467276443805),(1014,139102919524565),(1015,8117549265122436989068),(1016,51682885394454),(1017,4161200150),(1019,9408839395470833500310),(1020,1067469668241670228),(1021,201218077605951),(1022,192970331111500),(1023,106113677860960),(1024,1013431976714764489),(1025,1121531562716569813),(1026,123705863905344),(1027,3837377677628765970468),(1028,9335151505515361149124),(1029,972895731106521238),(1030,572017632124526614),(1031,968384434159108228),(1032,1139528917520589001),(1033,1148557009576886460),(1034,572008834085085206),(1035,106113677860892),(1036,4026982436),(1037,12953264168),(1038,10268180520),(1039,990910679573176521),(1040,1013430875927609497),(1041,139103590645948),(1043,3320765255823988736044),(1044,140203773083820),(1045,76473561092631299206938781),(1046,1148557009710989502),(1048,121510330744989),(1049,70125667499474967975755911),(1050,139102986543292),(1051,139101979771037),(1052,972894631259349149),(1053,59927410655277),(1054,1013431976714690720),(1055,139648446742613),(1056,8302007697010741919880),(1057,69825498669118),(1058,1139534415481462938),(1059,130857253396681),(1060,140204713083073),(1061,139103053660317),(1062,9002993011450579665102),(1063,999917329071923353),(1064,118207768879236),(1065,68727664812061),(1066,74357940935342691024781490),(1068,69827377725500),(1069,571992890495336480),(1070,571992890495352870),(1071,8560320698775009566884),(1072,8560262144832491298952),(1073,499949041896489006),(1074,1148557009711120606),(1075,8560302678878136598664),(1076,3320765255821304053764),(1077,468429889805295654),(1078,30226466255621554296102916),(1079,554002134774620196),(1080,572010484829143110),(1081,76473561146694288360972489),(1082,4161200166),(1083,139100905914525),(1084,62870636653085369849487502),(1085,1139536613296578748),(1086,100617327853740),(1087,38385534842797548581830662),(1088,69823350890534),(1089,76473634987712128990462130),(1090,139104127500494),(1093,4685909894469454929945),(1094,8412616123095850721344),(1095,1245269),(1096,631421359682118194211589669033),(1097,130857454665901),(1098,68725651243059),(1099,7674552683927042113669),(1100,9298230997419579539660),(1101,71939646538214769784389806),(1102,436884902144081945),(1103,1013431976446255264),(1104,83015275585544),(1105,140204578291884),(1106,68723839205408),(1107,1013428677844263072),(1108,4685909891719534927897),(1109,1071984268556165296),(1110,8302021240249377882269),(1111,7674624745369370738828),(1112,990895282450432028),(1113,454903697290608665),(1114,454914145604223049),(1115,69827377856604),(1116,2140029502323630850052),(1117,74357498213469526752092320),(1118,3837377677628094857224),(1119,138001393885276),(1120,74357940935341591244529842),(1121,12952453160),(1122,201764276387884),(1124,8412616117598292582454),(1125,563017029805252677),(1126,423386199231766535),(1127,76472675504751638831726633),(1128,68725651431484),(1129,563000536661000252),(1130,1139538264443338916),(1131,4686022485559046840364),(1133,69825297104947),(1134,9335151504415446786222),(1135,16711983320),(1136,247715573369208839),(1137,1148557009711120574),(1138,1121513960731312182),(1139,9076811516241478590614),(1140,75566940623001156706558099),(1141,864782941971464232),(1142,604181237950603167258781696036),(1143,16710631448),(1144,83016819294246),(1145,136903761535062),(1146,499942443484299308),(1147,1108013066849476679),(1148,127558516924591),(1149,1135012671898615963),(1150,292766963879641105),(1151,864776898751234109),(1152,67626274054214),(1153,139105000005820),(1154,1121531562716471449),(1155,1148553160883462334),(1156,17114808542),(1157,124259243991206),(1158,125908511408294),(1159,3837359656632179826705),(1160,9408852906269715611798),(1161,1148553160883183793),(1162,1013428676904665224),(1163,139103322169557),(1164,139101174472878),(1165,1108016365787979974),(1166,69827377872958),(1167,35737349390365),(1168,247607655189311301312015646726),(1170,2109620692289712716710386317246500),(1171,14647106647829904506884),(1173,3837314625581896466439),(1174,125357748330601),(1175,8412616117600708796470),(1176,1013431976714764495),(1178,1787959290313760772),(1179,9335115478365394935984),(1180,8254881828),(1181,34088551653395),(1182,382837857251065862),(1183,436895898267099168),(1185,572010485097603104),(1186,139103053717710),(1187,69822679752751),(1188,3837377677628564643848),(1190,85768416796697),(1191,106113677893648),(1192,14646962519995230396420),(1193,122060220833993),(1194,4648867771589467684908),(1195,4648867771589669011500),(1196,68725651243067),(1197,30225359324858747822686214),(1198,69827176046639),(1199,69825296998447),(1200,1139544861982556286),(1202,140204712984769),(1203,2361444477154332344336),(1204,160951247718107404027761311748),(1205,981902929958609095),(1206,14315123785353289572356),(1207,30239858483222),(1208,247725470584791078),(1209,68725651152941),(1210,68725651284027),(1211,68725181653069),(1212,17114579134),(1213,1480737233094692327419541605974025),(1214,140203303502000),(1216,468429892825489444),(1217,69825297129531),(1218,135255098515657),(1219,140202900906185),(1220,1098999269787607236),(1221,14610114074992051601452),(1222,3837283095438648746009),(1223,572024229395554336),(1224,2535558722512147150374194114510852),(1225,1819489987478298665),(1226,108312969494662),(1227,9076653868811560542358),(1228,247720521641435143),(1229,1139544861513056424),(1230,140204511576254),(1231,118211795820694),(1232,66498963705999737037619333),(1233,12953534641),(1234,105559626096665),(1235,257507850182719048199786512388),(1236,4990022472863264925714901640593543),(1238,139103053717532),(1239,1022374296796299300),(1240,1148557009711014095),(1241,1837521980522930254),(1242,4021840617514677665836),(1243,4021840617514677665853),(1245,125352446599209),(1246,32946549363266367393218604),(1247,1148553160077942950),(1248,9408965508355497320620),(1249,8560289167529297100950),(1250,9408947493957323702462),(1251,9076798001594171441302),(1252,314465183056012789434441646124),(1253,50583642480708),(1254,76473561164703735578198173),(1255,1148553159809441964),(1256,9076870065235657613478),(1257,4095528504721639063558),(1258,140201491505345),(1261,9334917258952988688425),(1262,8560262145932204253320),(1263,972895730972303496),(1264,14631444681),(1265,1139536612759666865),(1266,4686035998007800373303),(1268,9408979005407866134560),(1269,140204444467297),(1270,1824027674583752780),(1271,14942434723934132338750),(1272,1783495277937418316),(1273,436900846203641888),(1274,8560181054195440009278),(1276,563003286043754525),(1277,9076798001593969721415),(1278,9076798001593969074199),(1280,9297978721614351212598),(1281,999917878962102422),(1282,8560262142083443769477),(1283,999917878961684612),(1284,69827377872990),(1285,9408974512256620175567),(1286,8117490733720645378193),(1287,1148555360443285679),(1288,140204712829133),(1289,1148554810553598168),(1290,3837359659931050475552),(1291,1067478469435760772),(1292,32946918275626545650696196),(1293,4021840609817693560893),(1294,1148538315999994054),(1295,68727664902209),(1296,123709890928846),(1297,4021840609816753848364),(1298,436900845800595473),(1299,571992890830938144),(1300,1121515068766961860),(1301,905307647540011140),(1302,1148557009173799084),(1303,1139534415280120004),(1304,140204712960220),(1305,139105000005852),(1306,139103590645979),(1307,17114341553),(1308,123709689569486),(1309,74357129233564152391721113),(1310,139102986404013),(1311,30225949719762040749342724),(1312,1139544860908699805),(1313,136905037226180),(1314,9076770979996407218326),(1315,136905171443809),(1316,232759931426677612220204130308),(1317,3837377684775725768740),(1318,563003285842878496),(1319,563000535318634528),(1321,9224480056518897189042),(1322,8302034753247350628505),(1323,990910679573143685),(1324,1013431976714305681),(1325,70125372315538792245166215),(1326,1148545463496597705),(1327,123709689569484),(1328,140202833731774),(1329,972895731106496662),(1331,9335178535359059861661),(1332,1031443076219551945),(1333,8560302678879076163717),(1334,1139534415280120018),(1335,9076770979996205965462),(1336,1139540462392582301),(1337,1098997070630109389),(1338,67076786634807),(1339,16712106200),(1340,1130507972356915350),(1341,8302034753246813757597),(1342,1013428677710028996),(1343,9076798002144061571207),(1344,9076770979996205637767),(1345,1013430876934611104),(1346,1139528917520195737),(1347,76473561115164142496030908),(1348,8302034753247350726816),(1349,1031445275444158665),(1350,1098999269854716051),(1351,1071986467646464175),(1352,1031443076219478163),(1353,972865490711134217),(1354,571992890830938160),(1355,1071984269093052582),(1356,118210990121107),(1357,62871706577752443885592712),(1358,1148545462221480112),(1359,1062977070777794597),(1360,534855084371945943980223701127),(1361,1031445275242733721),(1362,4685909879624235933725),(1363,9076798003793396162710),(1364,9003074085041039106244),(1365,9335178535358992711837),(1367,7932955736241568268438),(1368,1144037465621381325),(1369,8781713156154913759408),(1370,1026913082138091605),(1371,563003284097843225),(1374,47834460635158),(1375,1148548762434289862),(1376,71939646574247416033493126),(1377,16980582616),(1378,140201223045286),(1379,38386715538020300621275180),(1380,76469022657601430123782185),(1381,125907370434729),(1382,79171347292193),(1383,83569393803297),(1384,27448221702),(1385,563003285440069692),(1387,9335178535359059845294),(1388,309521885564076002679063724038),(1389,69827377766429),(1390,68727664771117),(1391,1121496922730266648),(1392,68725651161133),(1393,391858251249369095),(1394,9371972902526926135401),(1395,125908511432870),(1396,140203102232777),(1397,125908511531209),(1398,139648178307157),(1399,17114833086),(1400,4021858626415561875526),(1401,572025879535558743),(1402,119860794851529),(1403,71939646574249065300934790),(1404,16711606296),(1405,1013427027637182621),(1406,423386198426525721),(1407,1031445275242807497),(1408,7121298999746992775313),(1409,1819489987679625257),(1410,1130537661654278340),(1411,9408979023550479843517),(1412,1062977069368320165),(1413,1139534415078588569),(1414,1013430876934627488),(1415,9003074085041038925992),(1416,1013430876733251744),(1417,4685909891720273322016),(1418,114905475432480),(1419,954875284611965093),(1420,8559861260686060871705),(1421,1139538264174731440),(1422,968389382095708310),(1423,1013431976445812881),(1424,139101979811997),(1425,544758907139085352216846139549),(1426,1031445275444158674),(1427,8449622214436684710045),(1428,1031441426146336915),(1429,15101280465),(1430,140203102036143),(1431,7969714099905612619909),(1432,9076653868810755031091),(1433,572010484829167670),(1435,995412079304810661),(1436,423386197420032007),(1437,3210057756037655609348),(1438,139103322218702),(1440,222105442828317),(1441,1026935627428962436),(1442,73752592523266994701131973),(1443,824251649064968279),(1444,47832447107091),(1445,563017029335531597),(1446,139652338819167),(1447,9408852905719624155286),(1449,53332421533776),(1450,69826371084375),(1452,38386900045993434027507756),(1453,124809335447748),(1454,53332622811168),(1455,130857253134505),(1456,1697280620208058318852),(1458,1144037465621504206),(1459,1026938374059638821),(1460,405370700942639110),(1461,68726725238869),(1463,563003286044024861),(1464,999917878961954963),(1465,14228357145),(1466,8302025743298779947161),(1469,572004986935435337),(1475,990909029500002437),(1476,47832917008409),(1479,468429889805295624),(1480,3320765255824928464902),(1481,140204511707326),(1482,589327770019236242009468158039),(1483,3210048751038498021398),(1484,73753182904656193364787368),(1485,549493036447842323),(1488,572008833883758630),(1489,224854490456110),(1490,3837251556495415607321),(1493,69827377856572),(1494,50583374045252),(1495,55529364144169),(1496,105009199374361),(1497,8389091364),(1498,3837359658831538552840),(1499,3837283095438514528281),(1500,143617668984422448746939432964),(1501,8389492795),(1502,391843405828792327),(1503,2140029502325107515398),(1504,105007723020320),(1505,1819524072808636460),(1506,563017029469773901),(1508,1139540463197888669),(1511,292756517915172881),(1512,15052980065543490486348),(1513,14647106637931078631428),(1515,2398355985748178837541),(1517,218258762514438),(1518,15089828495700107870212),(1520,572025878461669447),(1521,572025877991931983),(1522,17114833118),(1524,68725584339004),(1526,563017030409134125),(1536,15053115173532311601228),(1540,1148541615004565708),(1542,9076843043636752343175),(1546,1837538475210555468),(1547,15053115172981817532478),(1548,4021858607171692167176),(1550,17114636486),(1557,450414394603061324),(1558,69825297096763),(1565,1783494178157273166),(1568,1139536613296603300)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506315,get4 s2506315 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506315 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28bc58582d70a29 0x266c3bc87a513b6 0x10f425285dd0466 0x1d6e0bf875b045e) (w 0x1d243ba826d144d 0x4243ad8763100a 0x1dc40bf874b024e 0x2dec49588688e97)) (q (w 0x80400882db0aa6 0x4ec5d786f50b62 0x8ec37a45538a7e 0x24ac3298b3a8477) (w 0x154c2d882010022 0x154e09d8baf0dea 0x194e05180b10cb5 0x29da3a5c74b0ed9))) (q (q (w 0x5fc2ee874b0886 0x154e29d85528e97 0x2d023a5c74b03d1 0x176c2aa46538ca6) (w 0x17542248a768eb7 0x1e060fe8bae8bab 0xbc42ab8aa914d1 0xb923c2c5dd0ad2)) (q (w 0x21243b247978402 0x150c58747d58bba 0xd6a402c5690feb 0x17744244825953a) (w 0xf3c2d688ec905f 0xa1c1588b068b5b 0x1e2c136874c90af 0x17742598a6690d3)))) (q (q (q (w 0xfd451a8510910f 0x15a45238a430b0e 0x1af2444c5dd14ee 0x157c1ff86bd85ae) (w 0x231e314862b0b92 0x7f437186bf0ca5 0x129416886f691b3 0x24644d1808a8def)) (q (w 0x133c484408b8502 0x1a5648c86948503 0x10f43f688850801 0x26c2200c731094a) (w 0x91a442c7750bce 0x1bdc54348ed842a 0x180a37bc4a50bba 0xa8434f4603825e))) (q (q (w 0x9b44d686289247 0x17743b08baf04c2 0x24a60fe876f0c0e 0x15c42598a2d10d1) (w 0x177413088130c52 0x24ac32d48138c0e 0x7fc10080111326 0x4ec5d786f50b62)) (q (w 0xb1c3b088698a76 0x2bbc2c282951026 0x204e3ea8929105e 0x27a41b681110eb1) (w 0x24a440987cf0f2a 0x157c09e436d8faa 0x3ec3a485bd14e2 0x14ec3b287750ece))))) (q (q (q (q (w 0x2ce40bf80e10ec2 0x1642018b4d0c4a 0x1ac424640fb83fa 0x236461686250b7a) (w 0x7f435f84c10dc6 0x3ee07d874a827b 0x5fc358c22f0ec5 0x1dbc1b680fb0eca)) (q (w 0x1d7c25988c681f7 0x2b945d7826104da 0x204e0fe85dd0f12 0x21c41c681bd11e9) (w 0x22044c187e30c76 0xe3c40984c1053a 0x21a448f438f83fa 0x1d22409c11104da))) (q (q (w 0x9842ee8763035a 0x13040bf80e10aa6 0xe3c3ba87611026 0x1d2c07d81ad86da) (w 0x13ca07dc76f06da 0xb2a1b6c3a9090e 0x4443a4438f83aa 0xa0e02a8282890f)) (q (w 0xfec07483df1455 0xb9423888ce8aa7 0x204e02c8b5d09de 0x2d32417c7d50ee9) (w 0xb9428a486997ca 0x102c49580971026 0x2d7427784710b5a 0x4ec29d85dd00b2)))) (q (q (q (w 0x4f407088ec85cb 0x16430981fd175e 0x154a09ec53b0be6 0x17743988441170e) (w 0x102c05d80e30212 0x4ec29d85dd0b5a 0x1ac44a687308a2b 0x130417285150966)) (q (w 0x1d8409e8765064a 0x1db43b780fb105e 0xb2414a8aee81f7 0xe344e9413d84c2) (w 0x236c10d8871037a 0xa7406487e30c76 0x3ea172c4c10fce 0x3ee3b6876f035a))) (q (q (w 0x20120d6c29f071d 0x25121c7c8230bba 0x278c2d0408b8116 0x240c2fb86350afe) (w 0xe943b285690116 0x13041c7847109d6 0x1682045c0fb105e 0x162c3ba4515962a)) (q (w 0x74c1d285a106b6 0x44413082cd09e6 0x12bc24e8569135a 0x17744b0838f08e2) (w 0x121c27744af8ad2 0x12cc23884af0982 0x1db407d808b071e 0x3ee31285bc8117)))))) (q (q (q (q (q (w 0x196a1c7c44114d1 0x154e30284af8156 0x16b65d787970de9 0x2ce2358c62517b9) (w 0x189432e86b10fe2 0x1e5e58984f08d63 0x1e5a3f3c4410fd5 0x76416647978982)) (q (w 0x1fec31a427184e2 0x20162d487e30ff7 0x1024205802d1721 0x12ec23b84ee9027) (w 0x231e29f8766905f 0x8e4045c4e10115 0x233e5a387628473 0xe9c5ae86b106a5))) (q (q (w 0x2c4277847709e2 0x18a413085be88ef 0x11dc3ba86070b7f 0x177402c81fd1672) (w 0x13bc238862501c2 0x1ac63ea87aa88ef 0x3c0da819312d1 0x7f410982cd0592)) (q (w 0x1d7c3f387b68fab 0x9b431485c90c0e 0x2ce435887d504c2 0x11c431285dd03fa) (w 0x11de11c847709de 0x4443a484b30b7d 0x16430385dd0eca 0x8e423b862501c2)))) (q (q (q (w 0x11de3ba81fd1672 0x3240de8b7b0cd5 0x20545d0863b0fc6 0x22c0b18765053a) (w 0x1d922dfc4770472 0x8e423b85bf05ca 0x1eac357878a85cb 0x8e617282390116)) (q (w 0x18a223bcaef0ee9 0x17743ba8607027a 0x4f627784710472 0x1d2415d84b31481) (w 0x1dd42ee876308ee 0x8e4172813d0222 0x22e172808b119e 0x21a209ec0c717a5))) (q (q (w 0x22e04584b90806 0x14d211cc2970d2d 0x27c32e42bb8b8e 0xbc41a242e58156) (w 0x22c0bf44778ab6 0x156e2ad885e8117 0x16fe3d285390f39 0x1db2335c3dd06b5)) (q (w 0x221420046af8116 0x19d60ff86748803 0xc8a358c1d31529 0x1f56295852d007a) (w 0x10023f1c29f058d 0x1d2c35780e10c62 0x16f2045c17f0116 0x22c3b84401812e))))) (q (q (q (q (w 0x15c08b80e48d5f 0x152c482817e8e97 0x18e2357c6af0bc6 0x2c723f3c6010542) (w 0x226c295481581b2 0x171c306860f11f2 0xad42c28a371726 0x1a4c2a58a1290d3)) (q (w 0x221650e89e08d27 0x106244dc4810c3d 0x18aa467c3db084a 0x161c48d48d985a2) (w 0x23b6502800a91b7 0x16f2482c14d1771 0x195436b8c3b08fa 0x24a608c84f09237))) (q (q (w 0x27c055890512a1 0xf40b0493383fa 0x3ca4a0c52d0a56 0x3fe04c825701fe) (w 0x1d8a400c4991001 0x2234198494b86d2 0x24ba4a5c94b0f3a 0x252c3ba494d8822)) (q (w 0x165457b814b129a 0xc14193862b0b32 0x29fc05d80ff01b2 0x17b44848aa70832) (w 0x29541d283e1108a 0x182427a84f91466 0x1643b588010932 0x106418283309297)))) (q (q (q (w 0xf8429c82dd0bda 0xe9439c873d0e82 0x28cc400805909ea 0x25364a584990c12) (w 0x16642ca82270a59 0x3fc06f83270c56 0x17b45538a7f0132 0x13e427a83e1108a)) (q (w 0x14e44a440df8932 0x1cac3e387af00a6 0x28cc1e6894d01be 0x126427a83a50c12) (w 0x3fe400894b00b2 0x37c113cac30f91 0x2a9a06fc0ff00b2 0x37c11385ed01ce))) (q (q (w 0x126427c805901fe 0x37c3f6876881bf 0x3944fe833681bf 0x89e045876881ff) (w 0x1c9a086c10d179d 0x26a2089c7650226 0x52400f800b01ba 0x21431485db05fa)) (q (w 0x62c12d825704ba 0x17c4304835701e6 0x265c0c7401f87c2 0xa1c51e4085855e) (w 0x3c404d808501e7 0x7e03a801f0132 0x1264098812b045a 0x109421885f1108a))))))) (q (q (q (q (q (q (w 0x1d626680df085a 0x211452c85f1003d 0x37c21684250862 0x7e11684cd0932) (w 0x268c2b882af05a9 0x7c1448bc901de 0x89a00fc075108a 0x133c13e407580b2)) (q (w 0x7e00f876a810b 0x1d404dc2310ee1 0x22c04d401f803e 0xc4420c40758ed2) (w 0x3c621286f68137 0x177405480830ea9 0x20f2041c0f10e7a 0xdfc1ad80f189a2))) (q (q (w 0xa245e4812b020e 0x5da098c0a90ea6 0x4ec02b85270366 0x4c405485c48293) (w 0x1d404187b90e76 0x245c3b54075803e 0x146c0d48b988107 0x6a602c876a8263)) (q (w 0x10b404d422780ea 0x18f403a409b89a2 0xd6a12bc4ad00eb 0x7c078825d906e) (w 0x95c03a82890256 0x219200fc22f044e 0x229c59e40758bd2 0x2dd2078c431025e)))) (q (q (q (w 0x13e42668b0d1472 0x3c6218812f01e2 0x37a113c3c516e9 0x11a426e40df899a) (w 0x2afa12bc41b083e 0x1022143c591063a 0x39217eca0906c2 0x25d434d4361801a)) (q (w 0x134c41643cd949e 0xf412744698bd2 0x9e42f2403d983a 0x3ee07d86ce8b2b) (w 0x2722e2c47506a5 0x2761f1820901b6 0x22e22f2c96f0595 0xd840728203004a))) (q (q (w 0x24ec2f2821d0442 0x88600187a08407 0xd8602c808b0f75 0x23b22f2c26f0425) (w 0x17b454c84351502 0x15a43ad46cf862e 0x1b961b286e48def 0x13223a9c36b0dd5)) (q (w 0x134c03a44c98ffa 0xfe423886228eb7 0x240a3e4c2d70a1a 0x2dc06647ed8c0e) (w 0x2f6a3fec1fd014e 0x128c1df4801814e 0x20b625383f8877f 0x13e245cc4d311cd))))) (q (q (q (q (w 0x2332473c4cd092e 0x124c32d83d5098a 0x2ac05780a9013e 0x10f441646ef8dde) (w 0x23362688a7e905b 0x2afa476c4cd14fd 0x171c306860f1122 0x224648485850a9e)) (q (w 0x1942481c5a90819 0x22545d74651813e 0x46608c88fc912b 0xfba47ec4810fb5) (w 0x12142794949900e 0xc7446d494b8752 0x15462ec8550929b 0x254653482f10355))) (q (q (w 0x3921a5c9e10695 0x3fa4b0c0470056 0xc74159496380ae 0x10841ad42b38bda) (w 0x25be2518a8292d3 0x229c4b788e706b5 0x67c0cb82cc92ff 0x238602388e0932f)) (q (w 0x24124cdcbd109dd 0x27c05589a984d2 0x7f410f88190b2a 0x17960fe85e49357) (w 0x1a94061804103c1 0x6d434f86970cb6 0x2e92020c2cd0592 0xe1c1d841e18a7e)))) (q (q (q (w 0x41a1d8c4f309de 0x872080c10111f6 0x23c407445498a92 0xba20b3c03f02ce) (w 0x1334553435f86be 0x23c624f83fa8d4b 0x13ca47dc275144d 0x19824d6c48112ee)) (q (w 0xbdc53e46618ae6 0x7460e880889363 0x1941db84cb112d 0x1784483817a876f) (w 0xa142c4857c8997 0x23dc204428584fe 0x24644f1457d9412 0x17b44a641eb83d6))) (q (q (w 0x225e2b580a48bc3 0x19520e8c3a303a1 0xc02026c04d008e 0x5142ad43018bbe) (w 0x156e2f88a3a8747 0x23de60e803d0645 0xfea483c5eb139d 0x21b248cc3f90602)) (q (w 0x2ac2436c3ef0022 0x7e4580494d86aa 0x162c26c80749373 0x17862a185e093a7) (w 0xcc23fdc7fb0c71 0x130c1d38635071a 0x18d608b82cc871b 0xcc419c8027061d)))))) (q (q (q (q (q (w 0x130c1d384ea93af 0x276e2f489ce93b3 0x289a4f0c32114c5 0xc5423b49e3822e) (w 0x17b420e431580c2 0x279e251835a88ef 0xb2a4f4c4b91511 0xa7410189e3032a)) (q (w 0x1c3f74195822e 0x2b5c0e78864800f 0x73e2ee86070c8a 0x1942101c8291381) (w 0x68c0e346518156 0x16d44df41c784aa 0x2a43aa42558b72 0x70446247558e7a))) (q (q (w 0x2d543ee87fb185a 0x30323f7c5f9098a 0x215218dc5ef0636 0xf94308482987ca) (w 0x15c29f833487cb 0x17bc1908c0c8c23 0x220e1f0888290ab 0x23163be80590efd)) (q (w 0x14624fbc70f02d5 0xe024fec5df0a22 0xf741fe40198032 0x14dc0ac82fc8703) (w 0x218a4ffc00307a2 0x18dc0db839108ae 0x287c1b582c70c72 0x6de13788590bf2)))) (q (q (q (w 0xb2431181b51379 0x18e65278975059a 0x15a40528b370ded 0x284e2d884ec937b) (w 0x22e2513c5df14a5 0x66410f48b98bd2 0xb841984199843a 0x28ae36a83890aca)) (q (w 0x1b9445b836315e1 0xe2435686548dcb 0xf541eb88271456 0x1c3c504840f0812) (w 0x1a7c350869b16b2 0x7060e08a0887af 0x176c43946ad8fba 0x23762dc88dc90e7))) (q (q (w 0x236a042c60d0109 0xf8447648db8a86 0x210621e884087c3 0x21a245ec5391179) (w 0xb744a448698bd6 0x2440e4808891db 0xf244be4091812a 0x14842af8a9e8393)) (q (w 0x9bc16b83ed0fc2 0x131c61d87729293 0xc1416b83ef0812 0xf4402c82510a5e) (w 0x1cd42fc8a748a5f 0xf4402c852f0e8a 0x1a76263869c9457 0xd6c4ff8bc508aa))))) (q (q (q (q (w 0x2b2c3a283130bf2 0x1bec02c8a2b0466 0x58c2a087030dce 0x6ec00183250a0e) (w 0x224452e8c0888ab 0x133c4484a2d8e8e 0x28bc310879a945f 0x944119831306b6)) (q (w 0x14140dd8455145a 0x141c0b185410e0e 0x9460018537064a 0x1f6c3cd85e50f55) (w 0x16430182330a5e 0x27fc5e2869c88ab 0x1d143a385f91456 0x13144ff452f80b2))) (q (q (w 0x1d143a3852f1456 0x93a22ac05908aa 0x4d422a897d02f2 0x1bec1e4853704a2) (w 0x58c2a087030dce 0x2bc28383250006 0x2ec59885b282f3 0x17e448e8abd052a)) (q (w 0x1643b9425187a2 0x9445e28c2a88ab 0x10242638b550bf2 0x94602c877307a2) (w 0x662b580190375 0x14be270866509f5 0xf2427a8447111d 0x138436f888e8c07)))) (q (q (q (w 0x13dc22382488d3b 0x11c4247852f0d3a 0x12e426284c710da 0x11542fc8bc50afa) (w 0x14dc1e885f30bde 0x141c1e483250006 0x1be2297c1790a0a 0x16cc27b844703fa)) (q (w 0x30ec25c86dd0d3a 0x141c1e483251026 0x11c429785f9178a 0xf441f7848f08f2) (w 0x2dac2af80a4891f 0x14dc2be88130b6a 0xf445f185050006 0x21b423886028a5f))) (q (q (w 0xb5c29784b9098a 0x2f142838325091e 0x1dcc1e88be30bf2 0xbb444b448f80b2) (w 0x2dac50d89ca8a5f 0xd3e1a7847917d2 0x14dc1ad8a5d0ee9 0x15f624785050006)) (q (w 0x167c29681c51281 0x180c2c2883e8c07 0x14bc2da80190956 0x14dc2be82ed0ad6) (w 0x5e428283c90006 0x16142cd457d891e 0x15ac00c84ab107e 0x17bc4c2835b05da)))))))) (q (q (q (q (q (q (q (w 0xf2400185370afa 0x5e624781790a0a 0x1dd4140c60d0501 0x5e624781790afb) (w 0x1d1a247c6550cc5 0x142c4e54603904a 0xc23c8b6b069e 0xf241e885ce88f3)) (q (w 0x287c2b18bc28b9f 0x173e2e787308cc7 0x5e62e781791569 0x5e22e7c5f9143d) (w 0x714296469d815e 0x1b7e2f385c71146 0x16141408b2b1125 0x23dc49646e78a6e))) (q (q (w 0xc34e840309aa 0x8fc59688a28df7 0x161444889090c8e 0x1a7400186e70df6) (w 0x1b9e61585b2847f 0x2f145f184c516d1 0xc29b83d105fa 0x56c01084550b56)) (q (w 0x1e6c1198aec8df7 0xc142bf82508467 0x141c5658b5f0bde 0x1c0e26286d484a3) (w 0x16cc3748b7b05fa 0x1e343cc85f9178a 0x16411986fb04a2 0x141c001853707a2)))) (q (q (q (w 0x2f8c381423382b6 0x2f142d986e905fa 0xc29b83d10bf2 0x7f40ad850708aa) (w 0x1dd434e823f0466 0x231c0014233847e 0x8ce11987610d3a 0x94638c8c010ff5)) (q (w 0x1a7400182331259 0x1a7449680028467 0x22dc56e856485fb 0x29c568891b0e1e) (w 0x1d8a374c5f9016e 0xc29b84030e3e 0xbf428282330d3a 0x13b4001853f0ec2))) (q (q (w 0x13b634e876707a2 0x17e45f18bc5023d 0x8fc1e887b7069e 0x1a7427682fd0a0e) (w 0x2f8c3c38250823f 0x13b42fc8bc507a2 0x2b4050848e869f 0x1e6c32783070652)) (q (w 0x14fc1a787890e3e 0x14dc1e88403023e 0x8cc11f869d0006 0x28627682fd0a0a) (w 0x1ba2056c23f0ee9 0x17e45e283d117c6 0xa740db411f8a0e 0x13b4050811e8467))))) (q (q (q (q (w 0x942050c0ad05fa 0x2843b940ad982a 0x66c40c40a180b2 0x187a08fc2791756) (w 0x1ef20cdc5fb08ae 0x5c211fc7c700b2 0x134c53f425192e2 0x134427b42fd8bd2)) (q (w 0x134449843298776 0xeee1c58be0869f 0x282222bc0fd10b1 0xcd21c4c389070e) (w 0x1b4a1afc33706be 0xdc427e448f88e2 0x14f45c744ed89f2 0x141e03280e889ef))) (q (q (w 0x280a327c4a714ad 0xc8c0e6469d886a 0xc8e2c284ca839b 0x2442265c6531031) (w 0x194e21880d307c6 0x251c0ca80c10aa5 0x278c14e893b10b6 0x13043564195822e)) (q (w 0xb6c32f83388aa7 0x1b4e17c83f88cbf 0x19020f6c1f303d9 0x5442f41f38b6e) (w 0x2eb2374c5cd0356 0x1a844fb46fb8902 0xd4c2b28b6a8e07 0x177c2aa471f8e1e)))) (q (q (q (w 0x1e1e29f898c8aab 0x21a2412c07d115d 0x1c841ad48af8a86 0x27f2390c5850502) (w 0x18e427945798af2 0x73c4e989448c73 0x13ac1b1861a839f 0xa6c32c4911890a)) (q (w 0x167e2b5859e9237 0xfe20e7c5e9039d 0x534128493186de 0x227e26a889e84a3) (w 0x250241ec4d51079 0x179c2c285050a86 0x125c2678a549283 0x17745828886928f))) (q (q (w 0xd961b288ca92e3 0xd6a465c08b0ee5 0x1fea466c3e1119a 0x1094473498d8bfe) (w 0x272e50986be91cf 0x1a607480690485 0x2e4059829b1315 0x504346868b0ce2)) (q (w 0x2ce407d40b3801e 0x19c65eb881881f7 0x2782346c4a30da5 0x2f8c409498b81ae) (w 0x6a43b948138982 0x16545d78a2293c3 0x27de057876893c7 0xa124ffc0af0f85)))))) (q (q (q (q (q (w 0x165c0d04285859e 0xb3e306835a8343 0x2b1a2cbc0af0f75 0x17e408f87dd1222) (w 0x135c076880e9407 0x9a44ac40ed8c1a 0x26ae09d89aa92b3 0x13e609584a709f1)) (q (w 0x1434509c3671431 0xfbc57085210c46 0x120444d85a9016e 0x1af41fc450d83fa) (w 0x192a35ec4710c32 0x128c40f42bb8576 0x207e1008b9a8c97 0x281250cc4d30d8d))) (q (q (w 0xf24216854d062e 0x286e13d872e940b 0x1d72515c27b1755 0x1da2516c7450152) (w 0x7c43304a2f8142 0x41c2a682848cc3 0x12ac04080190256 0xbbc1e4822d16e6)) (q (w 0x5e439e4019803e 0x153443340818e76 0x5e6177844700ca 0x202142ca2f0ed5) (w 0x6650281790032 0x6421c84a314ad 0x214530835a8033 0x9ec42c4081856a)))) (q (q (q (w 0x7c3a487750ee6 0x193c52b8471010b 0x13fa0bcc0810872 0xa12177c4fd08c6) (w 0x66502801902f2 0x2c442388afb0109 0x13840548664810b 0x2161428081010a)) (q (w 0x286a0bcc4e10419 0x8362fc861f045e 0x11c4106822f0e89 0x7c3ba81791622) (w 0xa14040808515f6 0x206352835a803f 0x36c29286a512d5 0x25a2042c5f1085a))) (q (q (w 0x17c421680dd07c2 0x374042800a81bb 0x2aba00fc019003e 0x14942e8800b006a) (w 0xabc18b880b13be 0x10b41e4854d0cc2 0x10e432540858a52 0x7c042828501bb)) (q (w 0x25fa00cc7670032 0x6c4d0401f884a 0x182c3048569142e 0x177c4c4408592e2) (w 0x83635982a482f3 0x1daa1f0c47115fd 0x223c3b441e983d2 0x1496045876a888f))))) (q (q (q (q (w 0x1cc2294c3610f89 0x1a5c10645d196e6 0x120e4448482841b 0xcee0d686050675) (w 0x1da45b783f51161 0xfd606d8099169a 0xd6c1f9846d11d1 0x26541b783f505fe)) (q (w 0x16943fa8131003a 0x8942f1851b067e 0x5ec11a81a10b0e 0x762eb85450a0a) (w 0x113a098c3e506b5 0xbec17a835b1182 0x15ac0c781310016 0x175c2f1801d0ada))) (q (q (w 0x5ec2c388f909c2 0x2bc07085450a0a 0xec5e0822a803b 0x178c00e815f0826) (w 0x1dd200ec11704de 0x74521855f0b9e 0x1daa00ec505044a 0x26543ba885515e6)) (q (w 0x63c2b686570a36 0x15fc00e8209040e 0x14140bd88f9044a 0x1d1a00ec5d70a8a) (w 0x5ec2bf823715e6 0xee28282250a8a 0x23cc3b9801d0e61 0x237c3b9801d0076)))) (q (q (q (w 0x7411a8482803b 0x1d8c11887650ec6 0x18342bc835a803b 0x10bc06f403b9146) (w 0x5ee21d876c82bf 0x5ec3b68449088d 0x7600e85d714ee 0x5ee09d86bd0b4d)) (q (w 0x1e7a0d0c23715bd 0x11c444a4207815e 0x81c39b422b8476 0x16142e38b92840f) (w 0x27da19fc225046b 0x1db41f2c5e31006 0xfce3b18af90a96 0x27c32d8bc3156d))) (q (q (w 0x2fb408b81af0156 0x1d8c11b844687eb 0x104a223c5d90827 0x104e2238a770852) (w 0x8dc227c17f0ed5 0x104e20987730ec6 0x14f42938961134d 0x27c236c0ab00ae)) (q (w 0x1ee42a887af0907 0x2d9c47280af022e 0x742f1877f0f8e 0x120a293c77707e6) (w 0x1df43d684838276 0x81c05781170f7a 0x7429384290866 0x8dc53b877707e6))))))) (q (q (q (q (q (q (w 0x81e3b184470462 0x684240826f1129 0x81c39987410e86 0x29dc3bb83f3003a) (w 0x1d8c2098447046e 0x81e18383d68343 0x23d211bcaf90ec5 0x2bcc5f68bb3131e)) (q (w 0x17e408b81ad0276 0x1ef42a887b2860f 0x178c2f987a7060e 0x68411b80af003a) (w 0x111c53b82310826 0xcea183c3f30ec6 0x12bc19d43d78daa 0x45c0d780e5012e))) (q (q (w 0xfd43bd41af80ae 0x1e0c3be87790aa2 0x17e43bb801d0bc6 0x104c0d08237015e) (w 0xfd61f987630462 0xfd418381af0ec9 0x6843b1823107e6 0x11b43db41a1846e)) (q (w 0x1f0c09d809f0aa2 0x742f187890fb2 0x1d9408b80af0eee 0x8dc3b182310342) (w 0x2c54449401d87e6 0x161419182b90972 0x1d9408b801d13d6 0x1d8c11883f30a96)))) (q (q (q (w 0xc7403b401d846e 0x12ec25040778b0e 0x6be2148a768343 0x8c61ad88310da5) (w 0x8de064830b081d 0x2204183c02b0ff9 0x86a185c29d06d2 0xc1e0fe821d060e)) (q (w 0x220405d814b1385 0xa743b2432386d2 0x1da21f9c01d0eea 0xcfa1fac0590d5e) (w 0xfce11e83f3052a 0x19c2209c1511279 0x17543b9842984de 0x1cc43b6801d07e6))) (q (q (w 0x104a219c66d0ec2 0x1b8c43a85951766 0x1dd43cf813b03fa 0x178c2a586931006) (w 0x1de400e844907e6 0x1cc43b6866d0866 0x237c3d24413847a 0x1db421984490826)) (q (w 0x1ea2209c23d0e62 0x112421984131586 0x8f611e87310eda 0x84c209c2791351) (w 0x29c05b84128867 0x11261ee88f0888f 0x287a214c4290ec1 0xfcc214446d90de))))) (q (q (q (q (w 0xfce00e866d11de 0x19b400e82150481 0x8fa120c8ef057e 0x8fe56184370886) (w 0xfcc2c38a470fae 0x90211ec241047a 0x8fe1f987d7047e 0x15d452183770a65)) (q (w 0xfcc336877306b6 0x1dca11ec23f047a 0xfcc22583779586 0xfcc1bb44298482) (w 0xbfc2b48a4286ef 0x141bb84430ee6 0x8542f18429039a 0x90400e83f30cda))) (q (q (w 0x141411e835706b2 0x237a0e6c23f0a8a 0x90411f81cd086e 0xddc1858742839b) (w 0x1dcc1fa88ef003a 0xfd43b9423d87e6 0x1404525423f87e6 0x73409d853d044a)) (q (w 0x1dcc462823d0eea 0x1d0c33683f30886 0xddc21b823f0f5e 0x2bd20e6c4290e62) (w 0xe44264422586e2 0x1e7c02c87a0847b 0x9061d58352847f 0x87a098c20b0261)))) (q (q (q (w 0x1fca105c1fd0866 0x17640d742ff926a 0x6be3b581cd13ee 0x5341abc9330d35) (w 0xd660fe80c5043e 0x18720d2c6990349 0xd621bbc2791076 0x7321acc1fd0b2a)) (q (w 0x2c643b643e587ca 0x1dd400e81af039a 0xcfa1f2c54b07ca 0x6bc1f2801d1762) (w 0x115c47d401d839a 0x2bc39b41af84ea 0xcfe2538a8c839b 0xfda1f2c2971235))) (q (q (w 0x158436b43f38a22 0x2c4571865512b6 0x188c2d485fb0146 0x7f413d8ae10c3e) (w 0x187c1c2890087eb 0x2a6a1fbc27b07ea 0x21b2214c12903f2 0xf445e2861b0a16)) (q (w 0x16dc2e483fc8867 0x10de2db8b0487fb 0x2a82221c54d152d 0x26dc45b43118622) (w 0x17e424086e51136 0x722225c4c3097a 0x2a3c32141c98a9a 0x12fc4f944578b1a)))))) (q (q (q (q (q (w 0x12be23a84ee8943 0x1da225dc43d0d19 0x64c49c44c98006 0x9ac4cb82cd143e) (w 0x149e06b899e8a17 0x1f72299c01d0f7d 0x8f62fc8637047a 0x15161c483bb066d)) (q (w 0xd6a2a5c2a110fd 0x12241fa457586e6 0x12fc1fb84ea87eb 0x27721fac48907ea) (w 0x177c1f943f7885a 0x271a1f9c42507b6 0x109c31745798bd2 0x10b4159458787b6))) (q (q (w 0x233438083f88b4b 0x3741ed83fb0b6a 0x26423745cf885a 0x173c1ad84cd154e) (w 0xfec2da85b70136 0x2661ed842d01ba 0x128c24b85a506b5 0x148204cc3db0132)) (q (w 0x2b1c48e409b84f6 0x183426b864081bb 0x126c099446f8bd2 0x168427a84fd03da) (w 0xc741ad8573078a 0x62c2e38535082a 0x286448486470452 0x134c2c282811122)))) (q (q (q (w 0x7b629e88ec8267 0x1462114c1371831 0xbb6176856b0aae 0x19d4490826b177d) (w 0x13d62e18a28882b 0x287c2d2c36b0ac9 0x209a2e7c26f0c3e 0x155c1a545d5931e)) (q (w 0x175e1f2896c8697 0x176605b83071032 0x71e47181c70b39 0x178e137894915a5) (w 0x16922fdc7ed0f8d 0x60c5d98bbb0276 0x1d3413d87988b4b 0x1f94220871a8c0b))) (q (q (w 0x2a8c1ee82251652 0x2a439f4225871e 0xf74534438f8eae 0x177c045852f096e) (w 0x2bac3aa462f89c2 0xe3a317c2250c5e 0x29a21c7c62f044a 0x2a44005462f8dd2)) (q (w 0xbc4033862e8c6f 0xe3c38e863700cf 0x15421c7c7710aae 0xe3e1c782f109ea) (w 0x184176871d096d 0x29a43c289510b9a 0x177c1c780050702 0xbc41fc855705e2))))) (q (q (q (q (w 0x2c1da83148703 0xbc41ef835b0356 0x127c53481ab8aae 0xc561c08a8b0962) (w 0x127c18a80670695 0x155c17883811516 0x1cc408a872680cf 0x2bfa18ac22509e6)) (q (w 0xf2c18a847107ba 0xed41e0835b074a 0xd2e1f084f2862b 0xe0613783e10a41) (w 0x1db21c7c8b70ee9 0xc560338439062a 0xf0603384390ed9 0x186005806114b5))) (q (q (w 0xe6c4e789c10489 0x218a1e5c58b068a 0x11d4454880d0776 0x54c45b82a3090a) (w 0x157c3b980c50982 0xf3c57f43df8ad2 0x11c424284751026 0xc941ef8745116e)) (q (w 0x8942b4855f0782 0xe0c3358afe87bf 0x28243ee82a310c6 0x170c4c2866a87c3) (w 0xf04282834b096f 0xf8427184e50ad6 0x22dc238848508ea 0x19c21383df0f96)))) (q (q (q (w 0x15a42b5855f0782 0x2ac26081e48697 0x177c1a580a483cb 0x7144be434b85e2) (w 0x155c3ba8941049e 0x71610a834b062a 0x17921efc5c11389 0x109c3b543e1826a)) (q (w 0xf740d544e380ce 0x1dd40b284108357 0xf7627180c50696 0x7d457f849f0c05) (w 0xf841fa87370e5e 0xe8c0d583dd0e8a 0x22c282885f05da 0xd2c0e2816309c6))) (q (q (w 0xf042ab82250bbe 0x80c148825e8357 0x127c2318467120e 0x1cc20e2c2b90c1a) (w 0x6ac2914203844a 0x22c259875484bf 0x19c21382250523 0x1e641c0878a8697)) (q (w 0xbc42ef80a48703 0x17dc30d87728747 0x1c143a743dd88e2 0x2a4030835b093e) (w 0x23a42e981fb0426 0xe041ee85170bbe 0x5140d583f1026a 0x97c1d1855f0ad6))))))))) (q (q (q (q (q (q (q (q (w 0x19c18a82030696 0x1ea2030c2f10aae 0x1dd445b87cb1116 0x109c1c080610bd6) (w 0x19c1f884710356 0x97c1e0834b0406 0x18609a83a30abe 0x270425c811309dd)) (q (w 0xd6c1e5858b00da 0x171c238843f038a 0x2d344d284ee80db 0x1b6238842700da) (w 0x1b43cc87e10f15 0x15ac030839310be 0x97c1a583a30abe 0x894178867b0406))) (q (q (w 0xf0418a80670aae 0x190a030c4710356 0xae40e2835b0b16 0x11c445b87750b8e) (w 0x157c2b687630ee6 0x6ec620885f0a3a 0x6ac2ab82f10726 0x166c2af81e280db)) (q (w 0x51c00a8345073a 0x18418a855705e2 0x44e036877508e2 0x136c2f78223144d) (w 0xd6c41884650eaa 0xfc41e087750226 0x109c2ab852f044a 0x922089c5df00ce)))) (q (q (q (w 0x7141ad839b120e 0x541a2852f0226 0x155c17885df028e 0x19c21f8225062a) (w 0x2c2200ac06100da 0xc542ab80150ada 0x109c112829100da 0x560d5876300ce)) (q (w 0x2d6c57f82ed096d 0x1dc400a82f10bbe 0x190a00ac067087e 0x11417240618572) (w 0x102c06282a480cf 0x218c05683d50d76 0x9e013865c80db 0x1752056c3ad1251))) (q (q (w 0x121423a819704ca 0x287c08b8217059a 0x44e2fc826f10b2 0x19644f681c11085) (w 0x2764384870d136a 0x92c0cf86190aca 0x226c24088b71222 0x1c820cbc5f90fba)) (q (w 0x64c40c419f8a86 0x6ee218855a8357 0x108a0e0c0af060d 0x36e2f883e301b6) (w 0x71643a802b0fe5 0x9bc0fe8ae10bb1 0x7ee2d58ae083c7 0x9bc3f0864915a5))))) (q (q (q (q (w 0x14fc31342038902 0x97e25488348447 0xfec2e482d10c51 0xa4625285dd161a) (w 0x1494148843b0ee1 0x7a2148c291084a 0x1cc414882a581e2 0x7600e87708573)) (q (w 0xa4615c829113ed 0x1dac35780590a65 0xb46148835a8573 0x12a42b788d909fd) (w 0x10bc0af8b2b05a2 0x17420afc2b90ee2 0x16d445d42b99642 0xc9c3148599031e))) (q (q (w 0x2f241448a7b01de 0x1824079863d0256 0xd6c24c84cd108a 0xae43b481a90522) (w 0x25bc1ad40ef854a 0x3bc04580828257 0xa6c11c408382be 0x25c0cc87f30d1e)) (q (w 0x21d2000c1fd0002 0x1152077c2a3033a 0xfb44ba411d823a 0xcc4006802682bf) (w 0x47c491400d8672 0x28043c740278546 0x1f0c02c87cc8333 0x35623880d480b3)))) (q (q (q (w 0x1d820cec53d0455 0x243438a41a983ea 0x8e654c800a83eb 0x1152148c3a71369) (w 0x4743ca42a58df6 0xae63e787d90f66 0x89e1ad84ab044d 0xb4613d84890c45)) (q (w 0x161447b8a371155 0x2422176c543183a 0xbc626c82870b8e 0x2e5a183c3e90a11) (w 0x14ac29683050296 0x159c1b94315818a 0x4ec23643458c86 0xa640ec86a08697))) (q (q (w 0x6b45d182c9059a 0xe061c888f4835b 0x7141c8c00f0801 0x1db21cec7f30727) (w 0x2b343b643a3959e 0xf2e04c87688783 0x12ba1eec5db1011 0x25141ff43e18336)) (q (w 0x15743b043e38bba 0xfc60918b2e87d3 0xc421dfc439077d 0xf1c2144311886a) (w 0x18e031807a8803 0x115203dc2b7141d 0x14f40a44429978a 0x10be2ed89bc8293)))))) (q (q (q (q (q (w 0x1152030c5eb00c1 0x17e410b443b88f2 0x10fe29c865e842f 0x1fba231c0af0ff9) (w 0x5ec115446586a2 0x7be0f7876082f7 0x1d82233c5590ec1 0x8b43b0446d8a9e)) (q (w 0x7de0fb8760845b 0x1d820f3c1e70ec1 0x5f43b0406f80de 0x55e0ab876082fb) (w 0x1d820adc15b0ec1 0x50c3b0415982b2 0x5160a287608287 0x51a0b0c16302c1))) (q (q (w 0x58c038414782c6 0x1ce0b1807280e3 0x91a124c1630491 0x58c121424782c6) (w 0x90e219845482c7 0x8a613c82291755 0xd1a219c1590a61 0x1e7a23cc43500de)) (q (w 0x12663d2879d044a 0x1fea252c3ad066d 0x72c0b044a993da 0x23b41088ad28957) (w 0x10ca25bc2dd0902 0xac4c844338bde 0x22cc0a484f71766 0x24aa015c0570276)))) (q (q (q (w 0x136e10985ad0b62 0x19544c985a50799 0x2ac387809f0cb6 0x18e2033c067008a) (w 0x66e27983870336 0xf3601780ab16c1 0x269a1fbc3c907ed 0x58423644e39256)) (q (w 0x16142e3852b0a6a 0xa2455544f59212 0x79c0c744ff8c12 0x123c37a451783de) (w 0x14f409d82dd03da 0x123e24087e083db 0xc604a80310125 0x1a5c5d9800f0281))) (q (q (w 0x20c452b40958d12 0x287424f80ec8a3b 0x8aa076c5870a3a 0xfe224fc53b04de) (w 0x261a17bc4b105ee 0xcf2291c8150b9a 0x5162338505028a 0xc02149c2fb0525)) (q (w 0x2d941fd83f9002e 0x7dc1e04301929a 0xcc01b8a44867b 0xf0629d886a8067) (w 0xe2e206838b0815 0x2702205c6c305d1 0x14141ee45259146 0x5cc021896687bb))))) (q (q (q (q (w 0x132c051890510d6 0x4ec128827704ce 0x99e0fe80b10f02 0x1e7a13bc5e910ad) (w 0x1d3c24e852b816a 0x9dc4e98a311096 0x2844295452f8fda 0x212c3a7852f06b6)) (q (w 0x1fb413b89d31462 0x15bc0e3862a84ef 0x1614236846f06b6 0x1d3a0e3c9d30bd2) (w 0x1e7c1cb852b816a 0x9845d7452f9422 0x14ac25a8837038e 0x1e7c297878b03fa))) (q (q (w 0xd6a0e3ca110f4a 0x21ec21744b588de 0x14ae2b489371046 0x2b22297c289107d) (w 0x14aa299c13b100e 0x2120f5c1eb0a86 0x221c1448a710966 0x16a042c0a90ebe)) (q (w 0x2c5a02dc46d02ae 0x145c28c88d51636 0x208c51982590b8e 0x96623385db0ad2) (w 0x16c0f38501010d 0x7ca043c46d0b12 0x224c36f41e78b6a 0x145e2c2897d03e7)))) (q (q (q (w 0x134c53082cf0c89 0x251c1ad45198bd2 0x14ae21e812f12de 0x125e24b84cf09f5) (w 0x6a44be837314bd 0x133e2c2828108da 0x13d429a8039169d 0x171c2c287e90bce)) (q (w 0x168201cc4d31212 0xd6c27ac3c50ae6 0xffa01cc039063a 0x128c1e285a106f2) (w 0x1724307835b1346 0xa0422d8a610b6e 0x22b411343c58b0a 0x1552113c12f114e))) (q (q (w 0x13f21ffc1430ada 0xefc1e484970dfa 0xe8426f43bf8872 0x25bc27e82ef1132) (w 0x15dc0a1851a85df 0x8843cf41438bb6 0x29c1f6800c8443 0x80c24081e2892f)) (q (w 0x128e379876283c7 0x137e0a0868b0e15 0x274c2b88b3d0c55 0x63c12d884489f7) (w 0x97c27d858d06b6 0x1dcc234875b13a6 0x137c2e7425b84c2 0x13ee050876a89bf))))))) (q (q (q (q (q (q (w 0x9de3b982770edd 0x146e10185e30f29 0x18ac26b85710d8d 0xa2c4e9884b06b6) (w 0x137c5d9428b872e 0x6d405582ad0bfa 0x45c28586350592 0x17ec3b9439784de)) (q (w 0x137e130826f08aa 0x3ec28584e515c1 0x179400781fd0166 0x14f6088882e8167) (w 0x8e22a7c81b0e61 0xc5c1f4847905ea 0x28c20adcae702b6 0x178c3b64479885e))) (q (q (w 0x154623c846d0ee6 0xd6c1b9833d0689 0x1dcc30389d308de 0xcf623685850bce) (w 0x1e4c464819911a5 0xc1c46941998c26 0x1f3c16e85390c2a 0x7f42f281e30f62)) (q (w 0x1bcc39841e384de 0x9bc0f18199060f 0x2bc2018551067a 0x274c0e384b4868b) (w 0x1d920e3c5850f52 0x22143674345868a 0x1614221846d086a 0x12d64c385cd062e)))) (q (q (q (w 0x9bc37c850d08bd 0x110c0ac8325067a 0x7341a284b50b0a 0x1f5219ec345096a) (w 0x16741de837d11ba 0x2b439581f70b46 0x1f1c16e8539010e 0x2bbc43284790972)) (q (w 0x11543b987c50f5e 0x7de23685850bce 0xa1a2c46d0bc5 0x1cf439c86670a72) (w 0x2bc1a281990de6 0x175a0ccc1f704de 0x2b8c29c892115c2 0x29c05b800307a2))) (q (q (w 0x78c0fe85e50a1a 0x2bc24083450332 0xcf40fb826f0eda 0x1bcc10186668333) (w 0x143423683450a36 0xc944f0826f0eda 0x1c7a0ccc33d0332 0xb640638ae10cba)) (q (w 0x16041f78abd05be 0xc14475838303fa 0x1e9460e824f11ee 0x1e841e8879d0a72) (w 0x1e2c37981cc818f 0xb8c1ca41cd8332 0x200436887070a82 0x7342c083ef0c42))))) (q (q (q (q (w 0xf4424080c7064a 0x88411f87a10f52 0x31e19e81990f46 0x171c28b82871471) (w 0x66614084d31212 0x18439181ef09e9 0x56429685c70c82 0x73623685850bce)) (q (w 0x11b4063819909f5 0x11bc178835a818f 0x17dc0df41e38b0a 0x1dcc240861b09d6) (w 0x16744b283a50abe 0x1614236876d12fa 0x31c26780c70352 0x6fe0f48772818f))) (q (q (w 0x1614236837303c5 0xf9433741e38352 0x2e600780b9073a 0x2cc09f80018002) (w 0x31e06387688167 0x2ce1fa80b30bc9 0x4fe1658b030591 0x226a0f4c1231419)) (q (w 0x1a6a0fbc2690bfa 0x886053865512b2 0xa1e282854710e5 0xd6a048c0730121) (w 0xb7e2e4860d0566 0x132a171c04902e5 0x16f2178c1fd04a2 0x1dca19ec1fd0d7e)))) (q (q (q (w 0x2bbc3da434595de 0x1f5a1b9c0c70a7e 0xdf6063853b15de 0xe0e3b1828b0e91) (w 0xdf21cac76b0ee6 0xe0a1b9c37315d2 0xdf63b58773016a 0x2ba43e7438388aa)) (q (w 0x88c326439d8f62 0x284c15687090372 0x57c247813702d6 0x23441f785210406) (w 0x9bc24080b7014e 0x5ae574879482bf 0xf965708a13091d 0xe0c063863102bd))) (q (q (w 0x5ac3c6415f8eda 0x116c45f82d482d7 0x2ba43ce42d5946e 0x1dba1fac8690f4a) (w 0x117e3b18765115e 0x21ac0bb81b902a9 0x1adc348845f0276 0x31c318815f054e)) (q (w 0x14fc29d83f482ab 0x31c3b181550a6e 0x147c0b7415582be 0x188c2ca80430422) (w 0x26b41b385ab0236 0x2dc40082e70852 0x120405a80af054a 0x1a0c001853b0a7e)))))) (q (q (q (q (q (w 0x1acc35c86b50d82 0x18c40aa876b054e 0x1db40af8383018e 0x55614a83448087) (w 0x1c0a0afc0a71209 0x80c2478ad30b2a 0x2b4a153c26f03fa 0x5520c2c481030a)) (q (w 0xa6c14b80c7054e 0x9dc3b543678086 0x92c0af427788aa 0xdcc13b878110d6) (w 0xa541b384550ed6 0x92e0638043016e 0x54432d86b90551 0x60409b8171014e))) (q (q (w 0x31c05b824b0306 0x1dac1b986310086 0x5c614a836708aa 0x2dc01180af0ce5) (w 0x8442864023814e 0x8c0ba816f0a7e 0x29c2ca89050822 0x8e05b81fd03ee)) (q (w 0x25e1028097043d 0x2b4c31180111425 0x100c011416f8902 0x8e0b88043018e) (w 0x25dc27584b91339 0x70c2fb86bf147e 0x147c5098b490c36 0x120414a863102de)))) (q (q (q (w 0x44001853b0a7e 0x1afa102c0c7054a 0x1034214830d0b56 0x1b3409e82e70716) (w 0x1acc35b86b50d82 0x8140c181810552 0xa9429f853b0022 0x8c3b5800307a2)) (q (w 0x31c318836702e2 0x122c51140238086 0x1db2021c61f0c3a 0x11a43b940238046) (w 0x134c4bc4171852a 0x81614a80230303 0x8e10284fb0045 0x116c0e4854d03e5))) (q (q (w 0x1daa0f9c3c90b0a 0x14dc0cc41818302 0x8140f987ae840b 0xe52125c0c70a7e) (w 0x9bc3b682cb0222 0x1d940018023058e 0x1d8c117888e84ef 0x9bc1a2427784ee)) (q (w 0xb1a154c023058e 0x7dc0af42e784de 0x2dc3b6815f90ea 0x42416a876486cf) (w 0x1db425c848109de 0xaa6154834512f2 0x1dcc3b1828b090d 0xa2e01182cb0eda))))) (q (q (q (q (w 0xb5631882ab0ec9 0x1ca2145c2a90516 0xb9c16a43838092 0xa2e15480230516) (w 0x2f9426b825d090d 0xf4255425d93a6 0x9bc3b942d5849e 0xb1c130825d0717)) (q (w 0xe563b680230596 0x17a42c288650ee5 0x1f5c0f687b4881b 0x13c408780f30212) (w 0xe941e3837506e2 0xac448985730b42 0x52c16a8443038e 0x31c10a85e910ea))) (q (q (w 0x136426b863f06b6 0xd9c0e3c40d0972 0xa2c06382a90046 0xc3b5876d072a) (w 0x1dcc12e876a83db 0xb1c13082730eda 0x7b400180230596 0xa2e001837c84bb)) (q (w 0xd12154c2b10ec9 0x71e001876b038e 0x116a1b3c1fd0b29 0x120456e85f70552) (w 0x7b40c88023038e 0x6463b6827704ba 0x644011825b058d 0x8c17380030ed6)))) (q (q (q (w 0x134c27682de83db 0x606001818084b7 0x7b43b2425d8322 0x97431882ab03db) (w 0x1074073825a84bb 0x1fa448485e90862 0xe2073c4d30b0a 0x7b41588a37056e)) (q (w 0x8540c085850502 0xc0c8876b04ba 0x14dc2f1876e8303 0x11e43da41918a76) (w 0x16e43ef41ed95d2 0x7b438a87d7130e 0x31c29d853f0a6e 0x5ac1ce819103db))) (q (q (w 0x31c0c0853b0a7e 0x8c26f82c68323 0x64406381810a76 0x14dc1fa816a8323) (w 0x96e063853b0a7e 0x307422d839b059d 0x1e343ca897913aa 0x17dc121425d8f16)) (q (w 0x102425c84bf133a 0x12041528c1d060a 0x97443487a30f4a 0x90e1e884550a6e) (w 0x1d9212ec2d50f29 0x90c12e827790d2 0x14ec29f85370876 0x90e12d876b018e)))))))) (q (q (q (q (q (q (q (w 0x288a0c8c1810322 0x16ac2d881c31696 0x52c0b0821b0362 0xf610a824f007a) (w 0xf20b0c9bb018d 0x1dcc126848104e6 0x58412787ed0296 0x14ec01182c704c2)) (q (w 0x64406381810eda 0x111c4248772807b 0x14b440c87a50b72 0x21d40a58169049e) (w 0x60429d85370046 0x179c01e8191018e 0xf2422640238b0a 0x16140cc825d0f5e))) (q (q (w 0x31c29d853f0a6e 0x8c0c080a10496 0x58616a87c6807b 0x92c01e82150332) (w 0x14dc29d80230142 0x1c7a011c0c70302 0x26b427983b1074e 0x1b843848185058a)) (q (w 0x25d434f86590d42 0x774101803d8902 0x25520b4c1d903aa 0x7dc0af81b5054e) (w 0x57e2408973016e 0x25cc0ee81d50079 0x176c3ef403d8902 0x15bc16285148303)))) (q (q (q (w 0xa5425c835b0ce2 0x274c577807508de 0x8c3b9858503a6 0xc3b580c70516) (w 0x1d40aa81c680eb 0xd6a03ac76d0516 0x5562db860d112e 0x13ac1ad83a50b3d)) (q (w 0x2aca0c2c4b909ae 0x228c0aa835b0ada 0x1d8c2c9899d0c1a 0x12042a185e1030a) (w 0x55601181d30b0a 0x1dac0aa827705a9 0x31c011807502d2 0x1cda0aac5430006))) (q (q (w 0x6163c5879d0a46 0x15343c6822f0e71 0x2bc2af81850b3a 0x1dbc25b813b0b4e) (w 0x1dac240858503a6 0x31c011807502d2 0x18c40af81550006 0x1d603a8023018e)) (q (w 0x9bc44a83ed0de9 0x1d603a876c82ab 0x14ec29f81ed02d5 0x6043e3415f818e) (w 0x14dc0af87910ee6 0xd120afc0c70a76 0xa5443a416182c2 0x57c10a816106e6))))) (q (q (q (q (w 0x1d40b6853b08aa 0xf20afc0c70046 0x31c01180750a76 0x58603a824302be) (w 0x5bc43a81b512ad 0x12040b08973007a 0x14ec29f863102be 0x31c011807502da)) (q (w 0x1d6c3b9403d8eda 0x2843b5803d0b0a 0xa0401c4075807a 0x1dba01cc1890b0a) (w 0x150c063807502aa 0xf4102803d0332 0x276a03ac03d09f6 0x161432382b50072))) (q (q (w 0x27ec308415f89a6 0x31c0dd81330e62 0x134c2c287e90bd2 0x7240af888d0f3a) (w 0x6642a1802303a6 0x1d401e80a10ed6 0x1cdc18286108267 0x228c0e580e70a6a)) (q (w 0x1e7444681330072 0x191c2a185c702be 0x16140cc81c91212 0x17a4063802303a6) (w 0x28403a876b09a6 0x19a011c769007a 0x4ec26d403983aa 0x45c01c8634807b)))) (q (q (q (w 0xcb4450857880cf 0x14c4bd4075860a 0x209c14b876280a7 0xf843b381b51296) (w 0x9bc452850b0592 0x2dbc244819a818f 0x27c02940e784ea 0x8a07fc3a701fe)) (q (w 0x1cc2099c773039e 0x39a0afc023109e 0x10ac12240e78222 0x17cc3f980bb0fee) (w 0x58614a802307b6 0x104414a814b0575 0xc7421180bb0fe6 0x8c1ed85e90b22))) (q (q (w 0x5ae17c843682d3 0x25aa0b6c6eb0d45 0x3b621380ed1072 0xa540a583df1581) (w 0x107405d821d0822 0xf6c2f4842b1316 0x5a40fe802312a6 0x142c14d80fe82df)) (q (w 0x9bc55b82cd018e 0x1cc43b28767022e 0x17a43b9876302de 0x11b42c281cf07b6) (w 0x1db4011895303c6 0x1794073800081ff 0x24d420840018e6e 0x2c0a2892c82df)))))) (q (q (q (q (q (w 0x10ac4c5841d01a6 0x8c4a983db0bd2 0x22940c980008303 0xe5a000c7350bca) (w 0x3fc318878d0a72 0x175a0c2c02312a6 0x2adc05587670a72 0x6142f288a50326)) (q (w 0xf9c0c083a30002 0x4cc011895303c6 0xec4ce418181fe 0x14142f0816102ae) (w 0x1e7429c87a5049e 0x3fc29b81810f16 0x1db4011895303c6 0x60c4da8bba8077))) (q (q (w 0x55e116876481ff 0x1d920b0c47107f1 0x1dcc398876d156e 0x56429683df052a) (w 0x17a42c2846d03c6 0xec011884f039e 0xec23681988077 0x6062ef82928077)) (q (w 0x4fa0c2c05708a1 0x76405e865b075e 0x45c0c2857b1332 0x213205ec0ab0a7e) (w 0x5a44ce85b70c1a 0x2ec3b187f3052a 0x10ac1ed85e9083a 0x59404b413f8046)))) (q (q (q (w 0x39c3c080b90e82 0x8c1f3826f0bca 0xdbc4c4409786ce 0x15cc39785a10962) (w 0x11bc2fb835b10a6 0x1614484816903ce 0x25c39b89cf03e2 0x17a4011813f0e6a)) (q (w 0x102a04bc1330076 0xe9c30886d70056 0x1d44a583e1013e 0x45c2bd80ab12c6) (w 0xf6c1f385e904de 0x1d9401d853f0046 0x24ec055802a80eb 0x14fc3b1876f0fe6))) (q (q (w 0xec4bc829505aa 0x254c09980970ece 0x1d439840978046 0x8c04b884f0266) (w 0xad44bc40758ece 0x1d3a03ac09700ea 0x1d0205cc759093e 0x2a439b8133893e)) (q (w 0xff413e40b98172 0x3b41798a2d0172 0x29fc20c8b710016 0x213c03a8427002a) (w 0xec1ed85e9012e 0x1d63b68023039e 0x1fca04bc1cf0f31 0x22e405d809702e2))))) (q (q (q (q (w 0x1e2a04bc02300ea 0x674302826f09f2 0x194c00581810f2a 0x10941ed82fd0e6a) (w 0x12ec28c40b98c26 0xf6c17e86530016 0x3b60118075084a 0x25c01180b900e9)) (q (w 0xa5407640b98076 0x2884592874081db 0x3b439b82b3093e 0x1d4212803b07b6) (w 0x1fcc14a83c50046 0x22e405d80970172 0x13f204bc02300ea 0x3943c38109074a))) (q (q (w 0xec04b80b980ae 0xc1445c80bb084a 0x8c2f48075119e 0x8c03a80990ece) (w 0x109401d80b902be 0x233c18288b90176 0x1d9c03a80230bd2 0xee01180750132)) (q (w 0xd6c3b98a110045 0x1d601d84d909ae 0x214204bc51102f1 0x1c9c3a480690462) (w 0x17cc07380ad0e5a 0xec26b84d90972 0x134c3b680230856 0x1a603a87650076)))) (q (q (q (w 0x1cdc39f83a30001 0x134c03a83e700d2 0x31a000c0230076 0xc941d1876d13e6) (w 0x12e4000876501c2 0x603a803b09a6 0x24c0e8817d0b45 0x153c00040698062)) (q (w 0x2e615e803a815b 0x253c03f80690801 0x1d2439383c70352 0x2e405680a9144a) (w 0x135c1ad84b90002 0xc1c000c03b09b2 0x6d41d386aa80d3 0xb3428584f1095e))) (q (q (w 0x1d9413783a3113a 0x135c1ad835d09a6 0x2894070807509b2 0x1db4034803b0972) (w 0x4116803b09a6 0x9bc4c982cc8003 0x1b5438485a50eca 0x135c1ad835d0d32)) (q (w 0x11d427883a709b2 0xec25c800109de 0x115c13f406980ea 0x29cc59183790b6e) (w 0x1d24056c12507f2 0x8c1ed85e90856 0xc9426c84d706b6 0x11c427883a513f2))))))) (q (q (q (q (w 0x2e601d84b909de 0x224039816b00f5 0x4a403f80930062 0x1cbc39281f90802) (w 0xeb423880690172 0x13c427789f9074a 0xd6c25c85e90046 0xc9401d84d909ae)) (q (w 0x1dba034c0750002 0x121c11584b1012e 0xd6c215876504de 0x1cc1d1873680e7) (w 0x12c449880ac80e7 0x2344230829080f7 0x3e41b3826709d6 0x1d8c13d848905a2))) (q (q (w 0x10ac03d822f0e92 0x12e401183db0bd2 0x136426b835b06ba 0x429f83250076) (w 0x1a40398731057e 0x429f84d300ea 0x8c01d84d909ae 0x1d4015876e80d3)) (q (w 0x13bc04f8471012e 0x12e4011857b0156 0x1a401d84d709b2 0x242039c0010a7e) (w 0x1fc2588031000e 0x1c9c3a483c703f2 0xd6c084810b134a 0x1a4512807301c2)))) (q (q (q (w 0x135c26c84b90046 0x1e00083250076 0x9b43e88a850ead 0x1c3b6406984de) (w 0x1ce2003c03b09a6 0x2182039c7451022 0x1d9c03fc3e900de 0x135c1ad80230856)) (q (w 0x1cc4003803b09b2 0xbdc24f87b28123 0x2b64fc87508127 0x135c1ad84b90126) (w 0x10ac003803b09b2 0x1d4003879d0046 0x2e613788fe8127 0x24c112849f0edd))) (q (q (w 0x31e03a80230856 0x1d3c09d84890135 0x1c1f380c70932 0xd6c21580931072) (w 0x8c01d84d909ae 0x54099409380ea 0x1c39c842700e6 0xec26c84d706b6)) (q (w 0x24404987370046 0x17a403d80ac80e7 0x135c1ad84b907b6 0x10ac003803b09b2) (w 0x1cc03a89d50046 0xec26c84d706b6 0xeb 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1148536110600233000),(1,66527433515093),(3,140202161938505),(6,15089905070641024368658),(9,544758906216522944908151144581),(10,15369674953),(11,990910679572619397),(12,1013416031312355400),(14,120),(15,123709488275616),(17,17114497145),(19,1819524076835168311),(21,2535558722512700516656063845646340),(24,7674638256168252833927),(25,9076770979996406718599),(28,37782141889186903737237529),(29,140202632470649),(30,257522056758416179546114457641),(32,14456672959355533238530143528209760260),(33,309521885748574968614087933996),(34,391835709717291015),(38,1787969185918369801),(41,180754056774254434499455762441),(44,1144053407936053374),(45,135255098253352),(46,1013430876934242449),(48,1148555359906357420),(49,7231862353554964619397),(51,37782510923156367098585113),(52,67707778957721768603164733),(54,172881887341040183034081192766661128994841),(55,110511187370024),(56,7379346223155702169641),(57,77076953965141960413151256),(58,77076953789501574945701912),(59,127557778923686),(63,7969952819276588195880),(64,74357239914028594380767382),(65,16980385985),(66,76776124557406934372696089),(67,9076586271381272428584),(69,139102516093015),(71,1008876141358522422),(74,14499703846867797639208),(75,8449599697538193727694),(76,123709488275657),(77,68725651046429),(78,118209782169747),(80,123703179010133),(82,134156258156740),(89,309514329482582530414248001560),(92,105563586273341),(94,36573585040491342805147673),(95,1842020078028251140),(101,3837314620635906121735),(102,212944427136656475319624056836),(103,3173159765939943784452),(104,100615582834820),(106,121504424476701),(109,999917328065290387),(110,314474552969038610054706028588),(111,1139534415481471191),(115,68725986828317),(119,69827176095791),(120,1139534415212847257),(121,139102986444973),(122,122608030015634),(125,232759024621528839717965201412),(127,4612136427873383317563),(128,76170444067899767403028620),(134,35736879603729),(135,85771571437601),(137,572025878662881305),(140,436884902009708561),(142,4685909891720541708343),(143,69827377422381),(149,8302016736649616670880),(152,74357940935334443680751763),(158,1787976884513071108),(161,9335097462319832473640),(162,125908376657960),(163,94569074032681),(164,454903697693286425),(169,572025878663061566),(170,4612154448319676424233),(171,12281446440),(172,12282290216),(173,1031442525657964584),(176,118761551593565),(177,136352328237097),(179,534838459649020275948580544521),(182,20771134768315858466097421907078266908),(183,1787959291186192388),(189,65289853135174709732483113),(191,16979787863),(192,1031443076353794181),(195,220455974060076),(202,572010483352526873),(203,38388006909196199044751433),(207,140203102314702),(208,53332421566486),(210,30226466282644251840389124),(213,32989040222253),(214,1842042070945308704),(215,572025876515315741),(219,69827377504318),(223,14363033724),(224,47284704755767),(226,4161200135),(230,140202833535016),(235,1783457341564592145),(237,1278037),(240,4464440855001540362265),(242,4685909891718528172057),(244,8117490733720444018833),(245,139103590580417),(247,11879686184),(249,140202833682622),(250,64987142393719795766599721),(251,68725986992187),(253,68727731879981),(257,563005485268770881),(259,172884213794311043373163362363622946095148),(261,37780961189472647168278532),(262,2361467000100808409132),(267,572025876515356719),(272,37782326446697984313835524),(273,4464440855001540378631),(274,125908377215129),(275,8302007728899263537305),(276,4686036001853272301576),(277,65289853135172510507565097),(278,12953509928),(281,69827377504311),(282,17114620094),(283,423386198628032519),(284,968384431072002180),(285,66498890031568349148184617),(286,38388006891177951707627582),(287,1139528367697559616),(288,15052948532648913477649),(291,136351656902697),(292,136352327991337),(295,17114636454),(296,3837170492802037260324),(298,140204175859878),(299,628947897159993720095716720790),(300,76473007712841930940940328),(303,139103322087612),(306,572025876515348512),(307,3837377666082014568477),(312,292758717542432797),(320,17114603739),(321,3837251565841264443409),(322,123709421158521),(323,139103590523081),(326,1031448024491663561),(327,138551351550127),(338,53332153114692),(341,106115690905654),(342,4648863265240792809516),(343,106115691372716),(345,1013428677844287695),(348,628942456993733378521336307797),(360,68726725287965),(361,4685896380920853872644),(369,3837251552646923583495),(370,27447730182),(374,1148543813423792321),(375,42208100607864294487784918638227226784),(376,3837170487853496639494),(383,1787963140617740292),(384,5152286703870708534383358827364489),(389,4685860351023786680344),(392,7933032307332046069895),(394,74357719601438144193814553),(397,1044959371854274695),(399,8302007728900203028615),(401,70125888860399999233040439),(403,139103456428220),(404,68010194893611054184792209),(413,1819524072808456224),(414,215426956307194586132662861828),(415,9003024536647970824339),(416,574473094970082798742581878982),(421,4612172464368527089705),(423,1013430876934693071),(425,224306412503116),(427,2140070035821533929497),(428,4612077863484497666073),(431,802216581217963555740656402436),(432,1139533859148005463),(434,68727664648261),(435,68723168092201),(436,69823350890518),(438,436891499951816733),(443,68727664427053),(445,1103499020117516429),(448,499951789333135404),(449,222854899623056136559195734025),(452,69827377635407),(453,16911966269),(454,38387896246746154290192452),(455,139646366220380),(456,3099219652964190969862),(457,25389729855890675002966039),(459,311998672521564486079806242841),(473,69827377356839),(475,534852666298923245296348700805),(477,69827377619015),(479,1148541614333436064),(480,544991083470594086),(485,123709488177236),(486,2619644846042465378322),(489,53332421550148),(491,38386715538020300755378208),(492,14351972260597132320786),(494,139103590490308),(497,1139527817807642820),(498,20771215915287851732650079484765421572),(500,15638011944),(504,7969700589106730508421),(505,69219305198682468769243342),(507,1044958823038132360),(508,120960776315076),(511,125908376985640),(520,3691298838),(521,37781182613454676386004996),(522,2028401911310469227452160886849542),(525,999917878962077846),(528,1013428127551529110),(532,67076048461901),(535,1139536614638911688),(537,1044959371652948008),(541,544985588530061384),(543,4612231009512804917256),(546,14610091554244800135209),(548,1098998720098902173),(549,2576175536109344584606522509172806),(551,16980295832),(552,3837215527698396610568),(554,8322211925),(557,17114808510),(558,14757823148216879308818),(561,387356301359243270),(562,4686035994709265457196),(563,15638241320),(566,1908776),(571,999917878962176150),(573,57177356419077),(577,3726571095351693148185),(582,57177826205701),(586,237713202851774116047855476780),(587,15089905077788655353929),(588,7084238830028674629696),(589,123709890871453),(591,65289853135181856356442153),(592,436896997912944672),(593,10268098600),(594,3837359656632313847816),(596,122417242824667388726329420),(605,1013427027905290373),(612,116556353568855),(615,140202833616936),(625,2109586025131581115385582433927172),(635,454903697760395272),(639,1139544860841746589),(641,26106167395),(643,7969898751338826875013),(644,37782953708079925550268453),(645,68723839180832),(647,69825095983126),(648,1031444175731146949),(651,140204578767056),(654,7969952819826344042629),(658,9408911456361258533036),(659,968391031363149959),(660,1139533865389334624),(661,9408852904619844051097),(663,9372085506265733644373),(665,76469022671121025300242473),(670,436899197473005597),(674,4686036001855554265096),(676,38083524775852071021019158),(677,38385719310238285677346822),(681,572025878663061551),(682,129757741752484),(698,1071984269294420144),(702,15101288574),(711,2555799030972009993921715719315478),(715,123159530176537),(722,1639378990081204265),(734,3099179118368118587396),(735,8412616123098266935360),(738,15053106167432971141196),(752,15369691343),(753,8560320643241886785601),(754,68723839262756),(762,8559861260686060929079),(776,4464440867097980248089),(779,9335151500564672864413),(786,51682885427219),(794,436884902009765913),(806,213856219611140),(808,26373988358),(810,218254266122244),(813,222652312633348),(814,224851335888900),(817,122106193817089299280568383),(818,106113677393948),(820,3285261),(827,15089679859869974413318),(833,3318049),(834,3350817),(842,1139544860908855470),(843,216057927548972),(845,217707194990636),(846,999917328266371222),(847,222105241501740),(848,224854020571180),(850,9076811514592278274198),(851,563000536124137532),(852,3285297),(854,69827377741871),(856,797206957395509303),(863,391843407506776071),(865,3252549),(866,3318085),(869,3252551),(874,222657145061452),(875,217709342736460),(876,14647120165776485146642),(877,8191327264454791602311),(878,26643038307),(881,69822679736361),(882,4686036001855420047430),(883,36875927252429983414059058),(887,122408425141372623522463769),(889,12282175528),(890,468429891147628585),(891,16980418724),(895,123708548259975),(898,138548934615101),(906,1026930674324283433),(913,140202833862860),(916,27203967239142594794635270),(933,3578997148809330630678),(937,32946770778245046251143196),(960,55529364185129),(971,572010484829118496),(996,65289853135170859092639781),(1002,74357719601438152717877448),(1006,69827377741886),(1007,1148557009576853687),(1009,571992890830880815),(1011,69825297080375),(1013,1139529467276443805),(1016,51682885394454),(1017,4161200150),(1020,1067469668241670228),(1021,1648387290794016846),(1023,106113677860960),(1024,26642915334),(1026,1648387288914878542),(1031,968384434159108228),(1033,314474552489423269086462836808),(1034,968389382095954073),(1035,106113677860892),(1036,4026982436),(1037,12953264168),(1038,10268180520),(1039,67076786675731),(1040,1013430875927609497),(1041,139103590645948),(1042,7674624745370176069774),(1043,3320765255823988736044),(1044,74357940935342691024519315),(1045,76473561092631299206938781),(1046,1013427027301343385),(1049,70125667499474967975755911),(1052,972894631259349149),(1054,1148541614803247264),(1056,8301994186211859808392),(1057,69825498669118),(1059,130857253396681),(1061,139103053660317),(1062,9002993011450579665102),(1063,999917329071923353),(1064,118207768879236),(1068,69827377725500),(1069,571992890495336480),(1070,571992890495352870),(1073,499949041896489006),(1080,572010484829143110),(1082,4161200166),(1083,139100905914525),(1084,62870636653085369849487502),(1086,100617327853740),(1088,69823350890534),(1089,76473634987712128990503090),(1095,1245269),(1098,563005484933021737),(1103,1148541614534811808),(1113,454903697290608665),(1114,454914145604223049),(1118,4464566976134219612168),(1121,12952453160),(1123,109959283810345),(1125,117106310848599),(1129,563000536661000252),(1131,4686022485559046840364),(1133,135255299842246),(1136,328793011515498503),(1139,1013430327111753888),(1142,3837377681477190885412),(1147,1148543813423841480),(1148,127558516924591),(1150,9372080965826292457557),(1153,67625804152854),(1154,17531453724441157293981700),(1156,17114808542),(1157,124259243991206),(1158,125908511408294),(1159,3837359656632179826705),(1160,563017030140936269),(1162,1013428676904665224),(1163,139103322169557),(1164,66498890031626630177816708),(1166,69827377872958),(1167,35737349390365),(1170,2109620692289712716710386317246500),(1171,14647106647829904506884),(1173,3837314625581896466439),(1174,125357748330601),(1175,8412616117600708796470),(1178,1787959290313760772),(1181,34088551653395),(1183,436895898267099168),(1185,572010485097603104),(1186,139103053717710),(1189,563003284903239712),(1190,139653010940109),(1193,122060220833993),(1194,4648867771589467684908),(1195,4648867771589669011500),(1196,8389361723),(1198,69827176046639),(1199,69825296998447),(1200,328784215422476295),(1203,2361444477154332344336),(1207,1013428677710028960),(1212,17114579134),(1216,468429892825489444),(1217,69825297129531),(1218,135255098515657),(1220,1098999269787607236),(1221,972895731106128007),(1222,1648387288914944078),(1223,572024229395554336),(1225,1819489987478298665),(1226,108312969494662),(1229,123314012683421475182051360),(1237,4612140912229073756182),(1239,1022374296796299300),(1240,1031448024223228109),(1241,1837521980522930254),(1242,4021840617514677665836),(1244,869299194304897169),(1245,125352446599209),(1247,1148553160077942950),(1252,314465183056012789434441646124),(1253,391853303446970375),(1254,76473561164703735578198173),(1256,9076870065235657613478),(1258,140201491505345),(1259,98531291608713162979352644),(1260,572010485164662857),(1265,309517955854104914440478900265),(1266,4686035998007800373303),(1267,1013431426824708302),(1268,8302025743848334164063),(1270,1824027674583752780),(1271,14942434723934132338750),(1272,1783495277937418316),(1274,8560181054195440009278),(1275,1736729),(1278,71335183677961896652873934),(1279,139652204838937),(1281,38388006895683750626705463),(1283,999917878961684612),(1285,9408974512256620175567),(1289,4021840607618468773892),(1290,3837359659931050475552),(1295,68727664902209),(1297,4021840609816753848364),(1301,69827377856541),(1303,123709286195287),(1305,139105000005852),(1312,1139544860908699805),(1314,9076770979996407218326),(1316,232759931426677612220204130308),(1318,563003285842878496),(1333,8560302678879076163717),(1334,1139534415280120018),(1335,9076770979996205965462),(1340,1130507972356915350),(1346,1139528917520195737),(1353,972865490711134217),(1354,571992890830938160),(1356,118210990121107),(1362,4685909879624235933725),(1371,563003284097843225),(1378,140201223045286),(1379,38386715538020300621275180),(1388,309521885564076002679063724038),(1389,69827377766429),(1390,68727664771117),(1392,68725651161133),(1393,391858251249369095),(1401,572025879535558743),(1405,1013427027637182621),(1406,423386198426525721),(1421,1139538264174731440),(1423,1013431976445812881),(1424,139101979811997),(1427,8449622214436684710045),(1433,572010484829167670),(1436,423386197420032007),(1441,1026935627428962436),(1442,73752592523266994701131973),(1444,47832447107091),(1445,563017029335531597),(1446,139652338819167),(1449,53332421533776),(1452,38386900045993434027507756),(1453,124809335447748),(1456,1697280620208058318852),(1458,1144037465621504206),(1469,572004986935435337),(1475,990909029500002437),(1476,47832917008409),(1482,589327770019236242009468158039),(1493,69827377856572),(1495,55529364144169),(1497,8389091364),(1498,3837359658831538552840),(1499,3837283095438514528281),(1501,8389492795),(1502,391843405828792327),(1503,2140029502325107515398),(1505,1819524072808636460),(1521,572025877991931983),(1524,68725584339004),(1526,563017030409134125),(1547,15053115172981817532478),(1550,17114636486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506315 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1cc03a89d50e71 0xec26c84d706b6 0x1c3b34073800e 0xd0c20b80e880eb) (w 0x20e4087806b0786 0x8c215807505d6 0xec26c84d706b6 0x1ce03987310212)) (q (w 0x109c25c816109dd 0x136426b835b05d6 0x1d603a80230076 0x1d9c3a484271071) (w 0x136426b835b0216 0xec011807300ea 0xec269876d000e 0x128a01dc775000f))) (q (q (w 0x1cc440e84030616 0x257c16540738076 0x1d636a89c91786 0x64c10985ab0ff5) (w 0x1c5c03a826b059a 0x250c27883a70daa 0x1cc3b44075927e 0xa244dc407393ee)) (q (w 0x1dcc56d874880f7 0x24e14e81c08123 0xb6416e83eb0dcd 0x2732056c1fd001a) (w 0x176c2b480c78286 0x84414140ed9096 0x6b44d940f98232 0x26ca085c4c309ca)))) (q (q (q (w 0x139c1eb410f892e 0xcda092c4bd0752 0x23b2094c3310706 0x3e439341338276) (w 0x13a408740f980e6 0x1112087c10b00ea 0x16ac14f82c11002 0xcc41c68c170612)) (q (w 0x13a408783ed092e 0x11fc08580751306 0x5cc09a80628217 0xcac010802f0016) (w 0xf3c1f782d70e52 0x4a4182842301b6 0x17c425c84bd024a 0x4dc4e4402181b2))) (q (q (w 0x88c024814f02ee 0x1b5436b89931002 0x4dc0bb40639306 0xf4c46b82c3065e) (w 0xea403185ff1086 0x2764010807509d6 0x1cc07c810b014e 0x1d92010c7630076)) (q (w 0x843b18063845e 0x860ed8767111e 0x100c057830b0075 0x1f6206dc02100eb) (w 0x1eac299852f1046 0x1ec39340f98fb6 0x544171407b8eca 0x2b1c4d981370cba))))) (q (q (q (q (w 0x1a02085c47f08e6 0xce408d80491002 0x243c08583a7142a 0x2bc05381c107da) (w 0x120406d80f9016e 0x1cc003840308e2 0xd4a024c0f70042 0x13ac25e8633015a)) (q (w 0xb420840ad93b2 0x65c22582210826 0x2b206dc859023e 0x2b648783ad05b2) (w 0xa54056807b0ee5 0xec05384030382 0x4cc05380b701b6 0x12403a803b0dc6))) (q (q (w 0x76c3b3802100e6 0xe32024c7690043 0x4e44da86c505d2 0x16945d98baf0e1a) (w 0x60c0ff8bbb04d2 0x1d623a84850bf2 0x11b42b48505018d 0xc3c32886c880f7)) (q (w 0x2b647e87c2814f 0x31e26684d107e5 0x1a6a06dc431044d 0x24d407cc26904f2) (w 0x10b421080808217 0x28c05880cc8103 0x17344c240cd83fa 0x10d406c881504ae)))) (q (q (q (w 0xc7a087c3170bda 0x25644aa41258862 0x236c1da83408253 0x31a099c54d06aa) (w 0x31e42784d113ce 0x163a09bc26d1549 0x14b209fc0c503fa 0x57e282815908ce)) (q (w 0x5421c83bf05dd 0x1d4c30e41618792 0x2d6a0b2c5f910b2 0x95429685cd168a) (w 0x17ac2c28159158a 0x80c1f2416987d2 0x120405b826f11a6 0x21e4018808882d7))) (q (q (w 0x40414781a300fa 0x1c8c58f4031820e 0x1f6096843d12de 0x2263a282250fad) (w 0xd4a080c47512b1 0x2ac25080bf1296 0x2fe08b8a4d0e96 0xd7a044c0890f69)) (q (w 0x2efc0b7412d805e 0x5c6470816f8d36 0x19e20bcc1c5177d 0x12f43f980eb126a) (w 0x18043f382a104a6 0x27c0548819001e 0x2d4c1ec40eb83fa 0x50434385030b66)))))) (q (q (q (q (q (w 0xe1401680a68283 0x262416b8611176e 0x1eec3ab85dd0966 0x14fc07280af0152) (w 0x74294836100ae 0x196c0968172814f 0x187c34f82110d8a 0x4b600e853f12b2)) (q (w 0x364eb800d0da1 0x139408b83770251 0xf3411b89611206 0x2ac04f81b916c2) (w 0x7f40628b89043e 0x1a6c4aa82fe8253 0x5f60fe895915c2 0x87410581510a95))) (q (q (w 0x2ac04f80e30822 0x245c3e1415183fa 0x249c19a4183815e 0x24720c2c1a50dae) (w 0x62610687dd0702 0xd9409083ab0665 0x256438785a48323 0x65e4e5835905ca)) (q (w 0x844107814f15b1 0x257426381e102ea 0x15c00e853f0d5a 0x1c320a7c5f9013e) (w 0x2eec2d2836b0dde 0x15c09681890333 0x17e404f80ab032e 0x2d64169412d829e)))) (q (q (q (w 0x4ec015843f1766 0x14fc0a78229025a 0x27c0558057003a 0x2904193805a8057) (w 0x1d242f684b30512 0x1dcc096c5dd0ed6 0x6543b6414f8152 0x1ee20a7c14f0eca)) (q (w 0x2bc0cac01d00e6 0x53e3b1814f0337 0x17cc12280830ee5 0x72041c14f003a) (w 0x6763b5814f8076 0x1f0c3e980210f99 0x1daa010c01d0046 0x20c0ce403b8076))) (q (q (w 0x39406783348107 0x1b5c4f8898c819f 0xea4067804d0e26 0xf8c16b8a15001a) (w 0x85408b80ab013e 0x1dc1ed81570eda 0x20c3b9846d02b2 0x363b5801d00e6)) (q (w 0x27dc0d1c9170ee5 0x1f7a006c76b001a 0x53c3e587cd0bba 0x696192802108da) (w 0x7343e681830fb5 0x36041800d034a 0x24ec0e281b30829 0x7f414e888110b6))))) (q (q (q (q (w 0x4b6054812c8107 0x14143a7805b01d9 0x4b42df80a90bc2 0x17b429b801d064a) (w 0xda4071808281db 0x12cc02d807a8107 0x20c497874d0a0a 0xc942ee80ed0152)) (q (w 0x342f6801d0a72 0x21f4441407b8ee6 0x14141ff809711f2 0x17740ac80770bda) (w 0x1dcc03b8945125a 0x14dc192807b02b2 0x66c3b5800d003a 0x1ee217825880ef))) (q (q (w 0x242447b839b1839 0x1dd400386070f8e 0x1f6c00087ca8107 0x7429c83250106) (w 0x1f6c00387ca8003 0x3403b80008107 0x360bf87728003 0xba406740018002)) (q (w 0x243203bc6c5013e 0x5cc308814b060a 0x1bdc052813505ae 0x15c29f85db0ad2) (w 0x742f98246812f 0x16244e840a58002 0x1a54193861706b6 0x12cc27f8b210512)))) (q (q (q (w 0x17742f687590f4a 0x20ac07982ae819f 0x17743a484b301db 0x33c24181090eca) (w 0x2a410a801d012e 0x2ed42418076819f 0x33c08b833b0156 0x7429f805707ce)) (q (w 0x14fc1928049042a 0x3b41244077803a 0x177405487570966 0x1dc05385970212) (w 0x7400085f3014a 0x245c4fb40778ed6 0x1de3b980770ed6 0x7405e80850f55))) (q (q (w 0x45c0674085864a 0x1f64042879b0906 0x20c00380970fa6 0x429f80770042) (w 0x63b58325003a 0x1dac00e80070305 0x7403b80830002 0x8605582d28003)) (q (w 0x138a000c00d0001 0x52c5ca400d8b62 0x12e42e385cb1166 0x160c25e80dc80ef) (w 0x17e44a5898f0ff6 0x27c2748140810b 0x17e440c88590156 0x201204bc11f03fa))))))) (q (q (q (q (q (q (w 0x29636c845d06a2 0x61c36e85b3013e 0x21404b826901f2 0x47c0fe80950e22) (w 0x1c4204ac5f901de 0x47c04288e10ca2 0x1fea04bc5f901de 0x1b9419b89ed0712)) (q (w 0x2561f38094814f 0x11c0178719014d 0xa840138bbf0d42 0x25c07187f30822) (w 0x3bc08f80950a72 0x2560cd85f9003a 0x1db2053c0ab02e1 0x2eaa04ac001012a))) (q (q (w 0x1fea05ec2790ac6 0x1d8a067c71313e2 0x44c0ab4095812a 0x25600080950eda) (w 0x62204bc151012d 0x4ec0a480dd9766 0x7429f80570452 0x404b876281db)) (q (w 0x5d204bc76d012a 0x3ce2fc895d0766 0x6244ac81f700e9 0x15c07982290226) (w 0x1eea03ac01d0a7e 0x2bc09a855f0aaa 0x6243e78bb31776 0x15c079822901da)))) (q (q (q (w 0x3b603a801d0a7e 0x410a80750ed9 0x7a03ac095012e 0x7e27087650cca) (w 0x8cc04ac0a913ee 0x1d8c3b5800100ea 0xcd2096c157012f 0x2fb434d804d125a)) (q (w 0xb5c219876f060a 0xfec1fc85b90bbe 0x11b40db8299013e 0x17e419283db084a) (w 0x9bc42c8471042e 0x1dac0578769003a 0x1d40008097025a 0x1d404a876a809b))) (q (q (w 0x13dc161848280eb 0x21641b582991446 0x1d41378a1f036e 0x8a40798097042a) (w 0x17e4026853f00ae 0x642026c01d0002 0x131c24a8683008e 0x9c32d8961079a)) (q (w 0x27c28784110042 0x3145c480ef0156 0x17e40f280a9023e 0x8602680010ec6) (w 0x9e5dd875312b1 0x3b2010c1570041 0xc0154047832e 0x11c270801d0a7e))))) (q (q (q (q (w 0x8602680010042 0x592015c1130ed9 0x38c2d8850f16f6 0x1bbc5e1850b06ee) (w 0x21641b581b70152 0x13842fc8a1f04de 0x13401080af0056 0x11e0ce80218002)) (q (w 0x2adc14b829b014d 0x9bc2f286350326 0x4a43b6404d822e 0x1dd411684cf0ec6) (w 0x11c01080010eca 0x14c202833480eb 0x27c3e485091492 0x2ecc5dd89590156))) (q (q (w 0x6d429c82ad03fe 0x1284285894b072e 0x13455b8635149a 0x1db400e826f022e) (w 0x17cc22987750046 0x84000801d064a 0x13603a80470806 0x8d2029c0210ee9)) (q (w 0x179c5c48315052a 0x7bc03040758b0a 0x14b450585c70aea 0x1d43b1815902be) (w 0x14c2f385850502 0x11c309804d08da 0x1dc22d404d8002 0xbb415589790ede)))) (q (q (q (w 0x1dd42c287630eca 0x840008325032e 0x14e023804d0806 0x2eba01cc03908a1) (w 0x23da006c13b001a 0x1d243b784a7107a 0x3408487750046 0x27c05f876d0072)) (q (w 0x9bc0cb80a90156 0x13429f805700a6 0x401080470806 0x1d92000c01d064a) (w 0x9a4075400d9186 0xfe41bd83fa8043 0x1cc201cc3db084a 0xb6c25440018002))) (q (q (w 0x17e425283390776 0x127434a4047875a 0x14142b4805b13fa 0x17742f6846d0bc2) (w 0x6ac54a404d83d6 0xe4c10e405384d6 0x15e0fe82a11766 0x20640e280930721)) (q (w 0x9bc14e8369035e 0x1214353833080c3 0x15402340758752 0x19fc38880850236) (w 0x2b6c37186970d3e 0x7429f813b1766 0x25741d983c0808f 0x220203bc5f9003a)))))) (q (q (q (q (q (w 0x27d2042c29d02f2 0x2204191814b0972 0x43b34093853a 0x109c3f58748812b) (w 0x2bc054876907b6 0x1dcc2278773012a 0x1ebc22a87ac812b 0x1404485876a812f)) (q (w 0x10440a580a50b66 0x61c34d80c10e22 0x7f404f816f0d2e 0x17e40778021023e) (w 0x25405780ab0ece 0x1e5a010c00d0002 0x29626083bb15fa 0x294431810100d9))) (q (q (w 0x154c57987dd1222 0x2542fc80210982 0x5ba010c0950226 0xea036c955038a) (w 0x5f2053c01d0042 0x2ef459c80e509ca 0x27c20881b916c2 0x7f45c480c50156)) (q (w 0x25401080a7001a 0x2fe01187c2801b 0x2ac14b809f0081 0x45c2858ab704de) (w 0x1dd40b487628083 0xab44ac84710ece 0x18d428581b50082 0x341378117156e)))) (q (q (q (w 0x8405380af017e 0x3600e80950002 0x1712010c02313fd 0x543b74041890a) (w 0x306020899a814f 0x1eb2075c1fb15b9 0x7e3d887af003e 0x1dac00f83cb0ed9)) (q (w 0x2bc0548001001a 0x1d9400c8762803f 0xfa40b040ed8eda 0x394084876d0ece) (w 0x1da42088bbf004a 0x31408f82a10546 0x2bc20186131712 0x77c046812081df))) (q (q (w 0x19a4354868500f2 0xe1c24986ed0de2 0x1b430e802706d6 0x16a42078377027e) (w 0x2b8c01780e508b2 0x2d84012802902fa 0x31407784110372 0x27c07681fd1712)) (q (w 0x405780ab0152 0x7400f800d012a 0x6457d874c803f 0x1024061830c804b) (w 0xd4426283d50a1e 0x6dc3778662804f 0x2eac1b585f90ede 0x11c4146826f10b2))))) (q (q (q (q (w 0x1da4014c26f10b2 0xac3b3801d0142 0x129c0b48774805f 0x7ca036c7490ec6) (w 0x1b43ba8b89052a 0x28405f80a90ece 0x7c017876d003a 0x7e0008095001a)) (q (w 0x43b383cb0ed5 0x1daa00fc0af003e 0x7c3b6402f8132 0xbc3b3400d801a) (w 0x37200fc9f70002 0x4ec017c077017a 0x27ba03cc7c700db 0x2ecc106869f0ac2))) (q (q (w 0x1dbc09d807702f6 0x744dd84270bf2 0x1dc05e876e80ef 0xac00a80790eda) (w 0x26ac08587808057 0x54371876f0156 0x344fb802b00ef 0x43b3801f012a)) (q (w 0x4ec24f802e803f 0x643d2402b803a 0xac01480150f2a 0x6621c801d09c2) (w 0x1b8c08f82a106ad 0x59200cc0191712 0x38c2d8850f17c6 0x72014c33b13c6)))) (q (q (q (w 0x6600c802b945e 0x6641b586ef0051 0x9bc42c8a1f042e 0x1d9a014c0a90bf2) (w 0x254006801f0032 0x1b43e740198002 0x2bc01487bb002a 0x218c36580268053)) (q (w 0x13040528911019e 0x9e2fc855315e6 0x9c3dd80770051 0x9c3d84029815e) (w 0x400f80190052 0xec00cc00d012a 0x943b2401f803a 0x7405080bf027e))) (q (q (w 0x127c11580a904f2 0x28405f84390a76 0x28405f80a7003a 0xdac01e4025803a) (w 0x1d9a013c34b112a 0x3400c801f004a 0x9a012c001012a 0x9e137801d0a76)) (q (w 0x5413780670f9d 0x3404a8001004e 0xa61f38025003e 0x4ec44a89810079) (w 0x1d92017c01d0a76 0x19540eb40678052 0x4540558177008a 0x26e43b6872700a2)))))))) (q (q (q (q (q (q (q (w 0x4fc3a480670556 0x2ecc017826104f2 0x4ec29d80a9013e 0x7c00c800d012a) (w 0xa41f38025003a 0x3600a876f0002 0x1d9a00ac0210039 0x6400a8001001a)) (q (w 0xd3c12f835a8003 0x3606f84ad10ee 0x552000c0010e61 0x200ac01d0a76) (w 0xfdc3b640198de6 0x403785370ed6 0x1daa00fc01d125a 0x2010c00102b6))) (q (q (w 0x145c48440259036 0x2c4d881308053 0xffc1ed818f1316 0x178421885df028a) (w 0x1162f6850500b6 0x1d92028c4a30001 0x19e000881b0466 0x7400380510eea)) (q (w 0x27a431d406d8ed6 0x49c24d857f06b6 0x2ec3ae852d0d4a 0x22041b480b50296) (w 0x20c3cc87c1053a 0x11440d807b0f52 0x17b400e85050bc2 0x18b2022c0010862)))) (q (q (q (w 0x20641308069085e 0x63c3d181350c16 0x15a402681430dee 0x1e4c3e8805b0bb6) (w 0x1dac2f6806d008a 0x14dc00085050042 0xfda00fc01f0032 0x1d8a010c46d00de)) (q (w 0x13600086f30466 0x2d4043800d0e99 0x1e543cc878f05ba 0x842f684310f1a) (w 0x332006c0010de6 0xa740e2800101c2 0x2c6c13086b080b7 0x49c549406984be))) (q (q (w 0x1f5c3e0875d117a 0xd6c02d80690f6a 0x2ec182831d0d4a 0x68c00683690126) (w 0x11b42f68431009a 0x53c00e80010042 0x943b2400d803e 0x1db43b5800d003f)) (q (w 0xee426a8028801b 0x94033878a8043 0x640ad8045009a 0x1dac006800108ce) (w 0x743b580070eea 0x8cc3b9400d8eda 0x7c006801d0116 0x2843b4801980a2))))) (q (q (q (q (w 0x7e00e800d0eda 0xd6a012c0630001 0x245403f83130afa 0x28405f843d00de) (w 0x2132014c01d0002 0x282c3ea85b90b9a 0x1dd414085e70b0a 0x10f4201846d0052)) (q (w 0x28400f80bf0116 0x7400680010eda 0x1dd4010819e803f 0x643b6801f08ce) (w 0x36006876d0056 0x3400080e10165 0x741f3808b0ee6 0x6600e803b00a2))) (q (q (w 0x407083910425 0x10ac1ed8476803f 0x18ec25c8b4d0043 0x7c1318085037a) (w 0x4dc029885d038a 0x3400087f30176 0xa7431881fd07ce 0x7a00cc01900a2)) (q (w 0x3ea014c1fd0192 0x84c007800101c2 0x643b2400f83fa 0xeb402583388033) (w 0x440d80188057 0x1e7c08e879c8033 0x22d415c404593ca 0x1eac3db83d10bc6)))) (q (q (q (w 0x138402287c3015a 0x184c00e82150046 0x11600c800d0ed6 0x17d40e284630329) (w 0x1dcc11f8059053a 0x34011846d008a 0x1eaa022c01d0032 0x7f401187c302d6)) (q (w 0x10a4409404b803a 0x1e7c3d083d10876 0x7402585f90466 0x17d418587b88097) (w 0x1dcc11f8059053a 0x11419283e90096 0x8c006800101c2 0x64039801d0032))) (q (q (w 0x36000881b003a 0x128a00ccb330f1d 0x1d8a006c001001a 0xf6c593404580c2) (w 0x742f981628097 0xe645b2404d801a 0x254c1798b870686 0x10d40244051862e)) (q (w 0x27440740538856 0x13745b2846b170e 0x291400e8007109e 0x406c83db14de) (w 0x46439340598be2 0xfc4082826100b7 0x1774048800d0002 0x24641fc83fb0036)))))) (q (q (q (q (q (w 0x253426e8b6508d6 0x213c00e800700b2 0x406c83db14de 0x6e3b2804d0be2) (w 0x400e8007021d 0x7400d8049009a 0x7543f1401b8eda 0x6c0a74059801a)) (q (w 0x6e00e800100a6 0xdac11e82990085 0x545f48bab10b2 0x5602c800d0bf2) (w 0x1c200dc01b0ed9 0xe400b8b430062 0x20b4536803314de 0xf6c04c804b094e))) (q (q (w 0x49c21880e9001a 0x7a41ad40178002 0x409384310652 0xdfc2dd89cc8063) (w 0xd6c20f818b031a 0x49436d803701ea 0x40c01880710012 0x262568013020e)) (q (w 0x3a402f85070471 0x406c81270862 0xe2a009c01b009a 0x1a9400682610012) (w 0x10c406c80e90be2 0x52004c001024e 0x13843b487730452 0x34004803f0806)))) (q (q (q (w 0x3a42f880170026 0x4093843101b2 0x28ca00ac01b009a 0xa543b7814b14f2) (w 0x77416384f702ea 0x1743934017801a 0x542568767002e 0x3a401f80130012)) (q (w 0x49c218804d01b2 0x260a780010036 0x407080450ee5 0x36435280c68027) (w 0x1da4238823b0ede 0x1d243b980b510b2 0x10c438280130be2 0x3400480010036))) (q (q (w 0x43400640138806 0x245c05a8768802b 0x2400d80130e92 0x1d9400e84030076) (w 0x17c01a81f48013 0x34000801d006e 0xe642f682568027 0x1c18c841b0692)) (q (w 0x406b801d0a6e 0x178412b40178026 0x5c38a85ed0642 0x35c00e8007001a) (w 0xbd43b740178002 0x19411c401b868e 0x8e2019c0010063 0xe6412b403594d6))))) (q (q (q (q (w 0xcc18b869d0692 0x740038001002e 0x4c41940178a6e 0x14dc04080350a6e) (w 0x5c00080d90be2 0x231c00080d90be2 0x134004800d003a 0x4c21a87668027)) (q (w 0x34004853f0002 0x76c3b44009803a 0xc4442383028027 0x281c12b894d0742) (w 0x10d400280d70a4e 0x26ba002c3170bda 0x52c3b785310276 0xb5c17a80bb0822))) (q (q (w 0x1534099834704ae 0x14418b85ed001a 0x140188a990016 0x400e8007086a) (w 0x3543a440178ec6 0x5c09780db1042 0x1dcc2fc80010012 0x24000801701e2)) (q (w 0x5e00e84030076 0x4019c22f0011 0xc400d4017802e 0x2a6418b80050016) (w 0x14dc0008435000e 0x7400680170a76 0x10d437f8034800b 0x400b8537000a)))) (q (q (q (w 0x14024801c800b 0x4e06d8012802f 0x29bc010830101d1 0x6e21583db0bda) (w 0x2a14018c2670e91 0x2c0c087730ede 0x3400482bf01a6 0x1dca01ac0010856)) (q (w 0x845b283fb0bba 0x17b400e800714de 0xd4000842b07b6 0x421583db1316) (w 0x11c3b7402189c2 0x205c00d88510302 0x340708adb0ece 0x2415f801d000e))) (q (q (w 0x1384000842b000a 0x841b384030076 0x4aa003c01d001a 0x29bc3ff876d0d4a) (w 0x421585ed0012 0xd6a00dc00707b6 0x4bc15984bb11ce 0x6c069876d0016)) (q (w 0x10ac1ed898b0012 0x5c003c0070002 0x1db40098008802f 0x1d8c0008007002e) (w 0x1d9a003c0010066 0x34003853f000a 0x232c3b54005803a 0x102003c005003a))))))) (q (q (q (q (q (q (w 0x21c45f1802d0cee 0x278c2d882010fe2 0x21645d589110532 0x154c2fc81530982) (w 0x9bc006800101c2 0xb8449585bc8013 0x2ebc37a85b10402 0x3400080e10276)) (q (w 0x407080568027 0x1fcc0e2801e802f 0x143b5401b83fa 0x103c1dd8a02803f) (w 0x195423d82190342 0x130400b86250d36 0xd9c3718adb02a6 0x8600681fd0d7e))) (q (q (w 0x1dbc00082250ecd 0x1d9c2f389be805b 0x52c28985010eea 0x255c09e88750022) (w 0x1e0412880f90a92 0xd9c0fe802d0276 0xafc00f8021001a 0xac4b3402d87ce)) (q (w 0x152409e8011091a 0xd9c0fe826901f2 0x121407f402b801a 0x6844aa84bf12b2) (w 0xac014801b001e 0x3e010800d06ce 0x46c4a584a10181 0x6d433e817500aa)))) (q (q (q (w 0x21d409c865d0c9a 0x3c0a682511692 0x7f435f800101c2 0x944015400f801a) (w 0x7f4006813b0f02 0x1d420384ea8037 0x1c3c208856506c6 0x2c44ac865d120a)) (q (w 0x122413d82d10146 0xd9c016801b001e 0x8400681fd0d7e 0x3e1f382bf003e) (w 0x6e3b382250edd 0x1d9c00d8afb0061 0x8615f800d0002 0x151419c824112cd))) (q (q (w 0xf54008804f091a 0x1b7440f85b3067a 0x7f400b869b0d42 0x341b385f90dc6) (w 0x612008c00101c2 0x59c23e84910a8a 0xbc405180b110b2 0x1afc000801104f6)) (q (w 0x5b2008c00d03fa 0x2ecc2328561040e 0x4ec3c0826702f6 0xafc1f380210022) (w 0x10f4097836703fa 0x1b8c000800f0eda 0x14aa008c01f001a 0x10f40978775113e))))) (q (q (q (q (w 0x44007876d0002 0x3e3b18007009a 0x7a008c005037d 0x3e00e800f0992) (w 0x34417983b70a39 0x5e220806b01d2 0x1db4003826f00b5 0x20942924021801a)) (q (w 0xef40ae839b073e 0x161447b824f183a 0x89409180050eea 0x1db400380090002) (w 0x8400f800f042a 0x9c00b87b28013 0x7c001800f001a 0x5e0008123003a))) (q (q (w 0x2400b80130edd 0x7c003826f0006 0x263a48021003a 0x170c420803711b5) (w 0x14441fd80d10016 0x129c19f844905f6 0x2421e800f105a 0x1dbc3a485df0002)) (q (w 0x74000843d093e 0x260048007001a 0x24005c025001d 0x16bc0ff89248013) (w 0x4ec01e8baf069a 0x39c48f808903aa 0x38429e826d0222 0x22c00680030002)))) (q (q (q (w 0x4e00e801f0012 0x9ec017822f0931 0xc0078001000e 0x7400f8009001a) (w 0x32a009c76d0026 0x7fc32e8baf05d2 0x209c36180b10146 0x12840ea83530dae)) (q (w 0x44448f836d04e2 0x34001853d04da 0x7400f876d0012 0x157c2aa40138026) (w 0x1e9404d813505a2 0x2e43b68489112a 0x1ea4006800901ee 0x4c00e801f0116))) (q (q (w 0x4c117800e8027 0x994511400f8002 0x85c24880fd04e2 0x9ec0068a2b10b2) (w 0x3c21e822b0eea 0x1c006827b0002 0x5439340078012 0x3c003807d0012)) (q (w 0xc3b4800b0002 0x6a001c01d003e 0x74000853b0a7e 0x44000c003001a) (w 0x1a6c4008768800f 0x13040fe86bf0fce 0x3400c811f0dc6 0x1dd4003801f0002)))))) (q (q (q (w 0x1e00e80010046 0x1400382850ed9 0x1db2003c01d0002 0x10ec2fc8b4b1026) (w 0x1eb43db83d10142 0xc29f80970f5e 0x740008023001a 0x20a43164009800a)) (q (w 0xd6c0d382090c12 0x261417a8147132a 0x11543fc83dd0dee 0x1dcc14385db0a76) (w 0x141418d85ef0002 0x740068009000e 0x2600f80030a6e 0xe3a005c0010ed1))) (q (q (w 0xa9407580b71426 0x14fc00f800b0902 0x8c00680030a76 0x26004801d0002) (w 0x243b68a2f003d 0x23a004c01d0002 0x1ef43e387d90142 0x8c00382150012)) (w 0x14001853b0002 0x1d001a 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h15 h26 h28 h44 h51 h58 h59 h64 h79 h92 h120 h128 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u115 := (R (R (R Z3974 u15 15) u51 51) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2506315 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 (R u26 Z1245 26) 57),(R Z2169 u74 74),(R u57 Z3118 57)⟩,⟨Z291,Z1530,Z2341,Z3471⟩,⟨(R Z719 u74 74),(R Z1761 u97 97),Z2488,Z3774⟩,⟨(R u21 Z1044 21),Z1957,(R (R (R Z2827 u51 51) u53 53) u56 56),Z4025⟩⟩,⟨⟨Z88,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2221,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u10 Z463 10),Z1566,Z2365,Z3525⟩,⟨(R Z801 u15 15),(R u115 Z1811 115),Z2592,Z3871⟩,⟨(R u85 Z1103 85),(R u101 Z1998 101),(R (R u120 Z2909 120) u128 128),Z4069⟩⟩,⟨⟨Z146,(R u92 (R Z1441 u90 90) 92),Z2264,(R Z3258 u128 128)⟩,⟨Z520,Z1609,Z2388,Z3633⟩,⟨(R Z906 u17 17),Z1865,(R (R Z2670 u51 51) u56 56),Z3932⟩,⟨(R u21 Z1144 21),(R u120 Z2049 120),(R u121 Z2936 121),Z4122⟩⟩,⟨⟨Z177,Z1500,(R Z2299 u173 173),Z3351⟩,⟨Z565,Z1728,Z2435,Z3694⟩,⟨(R Z983 u81 81),(R u37 Z1907 37),Z2770,(R (R Z3963 u15 15) u79 79)⟩,⟨(R Z1205 u56 56),(R u121 Z2102 121),(R u121 Z3026 121),(R Z1205 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1277 121),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3137 121)⟩,⟨(R (R Z352 u69 69) u79 79),Z1542,Z2345,Z3489⟩,⟨Z777,Z1772,Z2548,Z3810⟩,⟨(R u85 Z1060 85),(R u37 Z1961 37),(R u120 (R u115 Z2839 115) 120),Z4033⟩⟩,⟨⟨(R u1 Z100 1),Z1384,Z2252,(R Z3207 u128 128)⟩,⟨(R u26 (R u10 Z471 10) 26),(R Z1577 u15 15),Z2369,Z3548⟩,⟨Z817,Z1821,(R u115 Z2639 115),Z3906⟩,⟨(R u85 Z1108 85),Z2022,(R u57 Z2924 57),Z4077⟩⟩,⟨⟨Z151,(R u92 (R Z1446 u90 90) 92),Z2268,(R Z3262 u128 128)⟩,⟨Z532,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2404 u15 15),Z3644⟩,⟨(R (R Z931 u81 81) u90 90),Z1869,(R u115 Z2677 115),(R (R Z3940 u15 15) u79 79)⟩,⟨(R u85 Z1158 85),(R u120 Z2054 120),(R u121 Z2940 121),Z4130⟩⟩,⟨⟨Z184,(R u26 Z1507 26),(R u101 Z2313 101),Z3376⟩,⟨(R Z613 u74 74),(R Z1737 u33 33),Z2450,Z3703⟩,⟨Z993,(R u37 Z1912 37),(R u120 Z2790 120),(R (R Z3970 u15 15) u79 79)⟩,⟨Z1216,(R u10 Z2124 10),(R u121 Z3037 121),Z1216⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R u26 (R u10 Z1305 10) 26),Z2198,(R u121 Z3150 121)⟩,⟨Z401,(R Z1549 u90 90),Z2349,Z3503⟩,⟨Z793,Z1796,(R (R Z2563 u58 58) u178 178),Z3820⟩,⟨Z1076,(R u37 Z1972 37),(R u115 Z2849 115),Z4055⟩⟩,⟨⟨(R u65 Z115 65),(R u92 Z1427 92),Z2256,Z3211⟩,⟨(R u26 (R u10 Z476 10) 26),Z1583,Z2373,Z3602⟩,⟨Z823,(R (R Z1839 u44 44) u164 164),(R u115 Z2644 115),(R (R Z3919 u15 15) u79 79)⟩,⟨Z1129,(R Z2034 u56 56),(R u57 Z2928 57),Z4105⟩⟩,⟨⟨Z158,(R u21 Z1462 21),Z2273,Z3319⟩,⟨Z541,(R u92 Z1644 92),Z2413,Z3651⟩,⟨Z944,(R u37 Z1879 37),(R u115 Z2681 115),Z3949⟩,⟨(R u85 Z1171 85),(R u57 Z2067 57),(R u121 Z2944 121),Z4139⟩⟩,⟨⟨Z190,Z1514,Z2329,Z3418⟩,⟨Z663,Z1752,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3749⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1933 101),(R u120 Z2794 120),(R (R Z3978 u15 15) u79 79)⟩,⟨(R u120 Z1223 120),Z2144,(R u121 Z3041 121),(R u120 Z1223 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1358,Z2217,Z3178⟩,⟨(R u65 Z443 65),Z1557,Z2358,Z3519⟩,⟨Z797,Z1800,Z2588,Z3825⟩,⟨(R u21 Z1082 21),(R u101 Z1986 101),(R u120 Z2897 120),Z4063⟩⟩,⟨⟨(R u65 Z128 65),(R u92 Z1437 92),Z2260,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u10 Z481 10),Z1592,Z2382,Z3611⟩,⟨(R u26 Z897 26),(R (R Z1844 u44 44) u164 164),Z2661,Z3928⟩,⟨(R u21 Z1140 21),(R u120 Z2045 120),(R u121 Z2932 121),Z4114⟩⟩,⟨⟨Z162,(R u85 Z1482 85),(R u37 Z2281 37),Z3323⟩,⟨Z548,Z1723,Z2425,Z3666⟩,⟨(R u115 Z971 115),(R u101 Z1895 101),(R u120 Z2686 120),Z3953⟩,⟨Z1193,(R Z2086 u33 33),(R u121 Z2975 121),Z4147⟩⟩,⟨⟨(R Z272 u5 5),(R u26 Z1518 26),Z2335,Z3445⟩,⟨(R u10 Z672 10),Z1756,(R Z2484 u128 128),Z3765⟩,⟨Z1016,(R u101 Z1937 101),Z2798,Z4019⟩,⟨(R u120 Z1228 120),(R Z2165 u74 74),(R u57 Z3106 57),(R u120 Z1228 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u57 Z1248 57),Z2170,(R u57 Z3124 57)⟩,⟨(R Z296 u69 69),Z1536,Z2342,Z3473⟩,⟨(R Z720 u74 74),(R Z1763 u97 97),(R (R (R (R Z2511 u17 17) u33 33) u51 51) u53 53),Z3794⟩,⟨(R u21 Z1046 21),Z1958,(R (R (R Z2829 u51 51) u53 53) u56 56),Z4026⟩⟩,⟨⟨(R u1 Z90 1),(R u92 Z1369 92),Z2222,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u26 (R u10 Z465 10) 26),Z1571,Z2366,Z3545⟩,⟨Z814,(R Z1813 u97 97),Z2593,Z3872⟩,⟨(R u85 Z1104 85),(R u101 Z2000 101),(R (R u120 Z2910 120) u128 128),Z4070⟩⟩,⟨⟨Z147,(R u92 (R Z1442 u90 90) 92),Z2265,(R Z3259 u128 128)⟩,⟨Z521,Z1614,Z2390,Z3635⟩,⟨Z922,Z1866,(R u120 (R u115 Z2674 115) 120),Z3937⟩,⟨(R Z1154 u151 151),Z2050,(R u121 Z2937 121),Z4123⟩⟩,⟨⟨Z178,(R u26 Z1501 26),(R u101 Z2304 101),Z3352⟩,⟨(R u10 Z566 10),Z1729,Z2437,Z3696⟩,⟨Z989,(R u37 Z1908 37),Z2771,(R (R Z3965 u15 15) u79 79)⟩,⟨(R Z1206 u56 56),(R u121 Z2106 121),(R u121 (R u115 Z3027 115) 121),(R Z1206 u56 56)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u121 Z1280 121),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3138 121)⟩,⟨(R Z375 u136 136),Z1546,Z2346,Z3491⟩,⟨Z790,Z1774,Z2553,Z3813⟩,⟨(R u85 Z1062 85),(R u37 Z1969 37),(R u120 Z2840 120),Z4050⟩⟩,⟨⟨(R u1 Z102 1),Z1393,Z2253,(R Z3208 u128 128)⟩,⟨(R u26 (R u10 Z473 10) 26),(R Z1578 u15 15),Z2370,Z3551⟩,⟨Z819,Z1822,(R u115 Z2641 115),Z3908⟩,⟨(R u85 Z1109 85),Z2024,(R u57 Z2925 57),Z4078⟩⟩,⟨⟨Z154,(R u21 Z1449 21),Z2269,Z3263⟩,⟨(R Z533 u15 15),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2406 u15 15),Z3645⟩,⟨Z936,Z1870,(R u120 (R u115 Z2678 115) 120),Z3943⟩,⟨(R u85 Z1166 85),(R u120 Z2056 120),(R u121 Z2941 121),Z4131⟩⟩,⟨⟨Z185,(R u26 Z1511 26),(R u101 Z2317 101),Z3384⟩,⟨(R (R Z640 u5 5) u15 15),Z1749,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3742⟩,⟨Z995,(R u37 Z1913 37),(R u120 Z2791 120),(R (R Z3971 u15 15) u79 79)⟩,⟨(R u120 Z1217 120),(R u10 Z2126 10),(R u121 Z3038 121),(R u120 Z1217 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),Z2201,Z3158⟩,⟨Z403,(R Z1552 u90 90),Z2351,Z3505⟩,⟨Z794,(R u115 Z1797 115),(R (R Z2565 u58 58) u178 178),Z3821⟩,⟨(R u21 Z1077 21),(R u37 Z1973 37),(R u115 Z2850 115),Z4056⟩⟩,⟨⟨(R u65 Z116 65),(R u92 Z1428 92),Z2257,Z3227⟩,⟨(R u10 Z477 10),Z1584,Z2374,Z3608⟩,⟨(R Z824 u79 79),(R (R Z1840 u44 44) u164 164),(R u115 Z2645 115),Z3922⟩,⟨(R u21 Z1130 21),(R Z2035 u56 56),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4106⟩⟩,⟨⟨Z159,(R Z1470 u157 157),Z2274,Z3320⟩,⟨Z542,Z1646,Z2414,Z3661⟩,⟨(R (R Z959 u17 17) u51 51),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u115 Z2682 115),Z3950⟩,⟨Z1182,(R u57 Z2070 57),(R u121 Z2945 121),Z4140⟩⟩,⟨⟨Z191,Z1515,Z2330,Z3424⟩,⟨(R (R Z665 u69 69) u79 79),Z1753,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3752⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1934 101),(R u120 Z2795 120),(R (R Z3979 u15 15) u79 79)⟩,⟨(R u120 Z1224 120),Z2145,Z3052,(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2218,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z449 65),Z1558,Z2359,Z3521⟩,⟨(R Z798 u15 15),(R u115 Z1801 115),Z2589,Z3854⟩,⟨(R u21 Z1083 21),(R u101 Z1995 101),(R (R u120 Z2906 120) u128 128),Z4064⟩⟩,⟨⟨(R u65 Z129 65),(R u92 Z1438 92),Z2261,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z512,Z1597,Z2383,Z3612⟩,⟨(R u26 Z898 26),Z1846,Z2662,Z3929⟩,⟨(R u21 Z1141 21),Z2046,(R u121 Z2933 121),Z4115⟩⟩,⟨⟨Z163,(R u85 Z1487 85),(R u37 Z2284 37),Z3325⟩,⟨Z554,Z1724,(R Z2430 u79 79),Z3668⟩,⟨(R u115 Z972 115),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2689,Z3958⟩,⟨Z1194,(R u121 Z2093 121),(R u121 Z2977 121),Z4167⟩⟩,⟨⟨Z284,(R u26 Z1519 26),Z2336,Z3446⟩,⟨(R u10 Z683 10),Z1758,(R Z2485 u128 128),Z3767⟩,⟨(R u92 Z1020 92),(R u101 Z1938 101),Z2799,Z4022⟩,⟨Z1235,(R Z2166 u74 74),(R u57 Z3111 57),Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z1251 57),Z2181,(R Z3129 u53 53)⟩,⟨(R Z297 u69 69),Z1540,Z2343,Z3475⟩,⟨(R Z722 u74 74),Z1765,(R u121 (R u115 Z2516 115) 121),Z3795⟩,⟨(R u21 Z1050 21),(R u37 Z1959 37),(R u120 (R u115 Z2837 115) 120),Z4031⟩⟩,⟨⟨(R u1 Z91 1),(R u92 Z1372 92),Z2250,(R Z3205 u128 128)⟩,⟨(R u10 Z466 10),(R Z1574 u15 15),Z2367,Z3546⟩,⟨Z815,Z1818,(R u115 Z2630 115),Z3895⟩,⟨(R u85 Z1106 85),Z2011,(R (R u120 Z2911 120) u128 128),Z4071⟩⟩,⟨⟨Z149,(R u92 (R Z1443 u90 90) 92),Z2266,(R Z3260 u128 128)⟩,⟨Z522,Z1620,Z2394,Z3639⟩,⟨Z925,Z1867,(R u115 Z2675 115),Z3938⟩,⟨(R u85 Z1156 85),(R u120 Z2051 120),(R u121 Z2938 121),Z4124⟩⟩,⟨⟨Z182,Z1504,(R u101 Z2310 101),Z3372⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1734 u33 33),Z2439,Z3697⟩,⟨Z990,(R u37 Z1910 37),(R (R Z2776 u53 53) u56 56),(R (R Z3966 u15 15) u79 79)⟩,⟨Z1213,(R u121 Z2109 121),(R u121 Z3029 121),Z1213⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R u26 (R u10 Z1294 10) 26),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3143 121)⟩,⟨(R Z376 u136 136),(R Z1547 u90 90),Z2347,Z3495⟩,⟨Z791,(R (R Z1788 u33 33) u51 51),Z2560,Z3816⟩,⟨(R u85 Z1066 85),(R u37 Z1970 37),(R u120 Z2841 120),Z4053⟩⟩,⟨⟨(R u1 Z103 1),(R u92 Z1425 92),Z2254,Z3209⟩,⟨(R u10 Z474 10),(R Z1579 u15 15),Z2371,Z3598⟩,⟨Z821,Z1825,(R u115 Z2642 115),Z3910⟩,⟨(R u85 Z1111 85),Z2029,(R u57 Z2926 57),Z4103⟩⟩,⟨⟨Z156,(R u21 Z1452 21),Z2270,Z3317⟩,⟨(R Z534 u15 15),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2409,Z3647⟩,⟨Z941,(R u37 Z1873 37),(R u120 (R u115 Z2679 115) 120),Z3945⟩,⟨(R u85 Z1168 85),(R u120 Z2057 120),(R u121 Z2942 121),Z4132⟩⟩,⟨⟨Z186,(R u26 Z1512 26),(R u101 Z2322 101),Z3385⟩,⟨Z651,Z1750,(R (R Z2457 u44 44) u176 176),Z3746⟩,⟨Z996,(R u37 Z1914 37),(R u120 Z2792 120),(R (R Z3972 u15 15) u79 79)⟩,⟨(R u120 Z1218 120),(R u10 Z2135 10),(R u121 (R u115 Z3039 115) 121),(R u120 Z1218 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1341,Z2205,Z3166⟩,⟨Z405,Z1553,Z2353,Z3506⟩,⟨Z795,Z1798,(R (R Z2567 u58 58) u178 178),Z3823⟩,⟨(R u21 Z1078 21),(R u37 Z1974 37),(R u120 Z2888 120),Z4057⟩⟩,⟨⟨(R u65 Z117 65),(R u92 Z1429 92),Z2258,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u26 (R u10 Z478 10) 26),Z1586,Z2375,Z3609⟩,⟨Z883,(R (R Z1842 u44 44) u164 164),(R u115 Z2646 115),Z3924⟩,⟨(R u21 Z1131 21),(R u120 Z2043 120),(R u121 Z2930 121),Z4112⟩⟩,⟨⟨Z160,(R u85 Z1475 85),Z2276,Z3321⟩,⟨Z546,(R Z1656 u128 128),Z2416,Z3663⟩,⟨(R (R Z962 u17 17) u51 51),(R u101 Z1889 101),(R u120 Z2684 120),Z3951⟩,⟨Z1187,(R u57 Z2076 57),(R u121 Z2973 121),Z4145⟩⟩,⟨⟨Z192,Z1516,Z2332,Z3427⟩,⟨(R (R Z670 u69 69) u79 79),Z1754,(R Z2482 u128 128),Z3756⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1935 101),Z2796,(R (R Z3980 u15 15) u79 79)⟩,⟨(R u120 Z1226 120),Z2154,(R Z3099 u128 128),(R u120 Z1226 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2219,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z455 u74 74),Z1560,Z2361,Z3522⟩,⟨(R Z799 u15 15),(R u115 Z1808 115),Z2590,Z3866⟩,⟨(R u21 Z1084 21),(R u101 Z1996 101),(R (R u120 Z2907 120) u128 128),Z4067⟩⟩,⟨⟨(R u65 Z130 65),(R u92 Z1439 92),Z2262,(R (R Z3237 u59 59) u191 191)⟩,⟨Z515,(R Z1600 u79 79),Z2385,Z3613⟩,⟨Z899,Z1849,Z2663,Z3930⟩,⟨(R u21 Z1142 21),(R u120 Z2047 120),(R u121 Z2934 121),Z4116⟩⟩,⟨⟨Z165,(R u85 Z1490 85),(R u37 Z2287 37),Z3327⟩,⟨Z558,Z1726,(R Z2432 u79 79),Z3670⟩,⟨(R u115 Z980 115),Z1905,(R u120 Z2692 120),Z3959⟩,⟨Z1199,(R u121 Z2096 121),(R u121 Z2978 121),Z1199⟩⟩,⟨⟨Z287,Z1524,Z2339,Z3469⟩,⟨(R u10 Z684 10),(R Z1759 u97 97),(R Z2486 u128 128),Z3769⟩,⟨(R u92 Z1035 92),(R u101 Z1939 101),(R Z2804 u117 117),Z4023⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z2167 u74 74),(R u57 Z3112 57),(R u57 (R u26 Z1239 26) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z1274 121),Z2188,(R u121 Z3132 121)⟩,⟨(R (R Z326 u5 5) u15 15),Z1541,Z2344,Z3488⟩,⟨(R Z723 u74 74),Z1770,Z2541,Z3800⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1960 37),(R u120 (R u115 Z2838 115) 120),Z4032⟩⟩,⟨⟨(R u1 Z92 1),(R u92 Z1375 92),Z2251,(R Z3206 u128 128)⟩,⟨(R u26 (R u10 Z469 10) 26),(R Z1576 u15 15),Z2368,Z3547⟩,⟨Z816,Z1819,(R u115 Z2636 115),(R (R Z3897 u15 15) u79 79)⟩,⟨(R u85 Z1107 85),Z2016,(R u57 Z2923 57),Z4076⟩⟩,⟨⟨Z150,(R u92 (R Z1444 u90 90) 92),Z2267,(R Z3261 u128 128)⟩,⟨Z528,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2399,Z3641⟩,⟨(R (R Z930 u81 81) u90 90),Z1868,(R u115 Z2676 115),Z3939⟩,⟨(R u85 Z1157 85),(R u120 Z2053 120),(R u121 Z2939 121),Z4125⟩⟩,⟨⟨Z183,(R u26 Z1506 26),(R u101 Z2311 101),Z3375⟩,⟨(R u92 Z597 92),(R Z1735 u33 33),Z2444,Z3701⟩,⟨Z992,(R u37 Z1911 37),(R (R Z2777 u53 53) u56 56),(R (R Z3969 u15 15) u79 79)⟩,⟨(R u120 Z1215 120),Z2117,(R u121 (R u115 Z3036 115) 121),(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R u26 (R u10 Z1296 10) 26),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3144 121)⟩,⟨(R Z377 u136 136),(R Z1548 u90 90),Z2348,Z3500⟩,⟨Z792,(R (R Z1791 u33 33) u51 51),(R (R Z2562 u58 58) u178 178),Z3817⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1971 37),(R u120 Z2842 120),Z4054⟩⟩,⟨⟨(R u1 Z104 1),(R u92 Z1426 92),Z2255,(R Z3210 u128 128)⟩,⟨(R u26 (R u10 Z475 10) 26),Z1580,Z2372,Z3601⟩,⟨Z822,Z1831,(R u115 Z2643 115),Z3918⟩,⟨(R u85 Z1112 85),(R Z2032 u56 56),(R u57 Z2927 57),Z4104⟩⟩,⟨⟨Z157,(R u21 Z1456 21),Z2271,Z3318⟩,⟨(R Z538 u15 15),(R u92 Z1643 92),Z2411,Z3649⟩,⟨Z942,(R u37 Z1875 37),(R u120 (R u115 Z2680 115) 120),Z3946⟩,⟨(R u85 Z1170 85),Z2064,(R u121 Z2943 121),Z4133⟩⟩,⟨⟨Z187,(R u26 Z1513 26),Z2325,Z3412⟩,⟨Z654,Z1751,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3747⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1932 101),(R u120 Z2793 120),(R (R Z3973 u15 15) u79 79)⟩,⟨(R u120 Z1221 120),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 (R u115 Z3040 115) 121),(R u120 Z1221 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1353,Z2214,Z3168⟩,⟨(R u10 (R u1 Z408 1) 10),Z1554,Z2356,Z3517⟩,⟨Z796,(R u115 Z1799 115),Z2574,Z3824⟩,⟨(R u21 Z1080 21),(R u101 Z1985 101),(R u120 Z2889 120),Z4062⟩⟩,⟨⟨(R u65 Z118 65),(R u92 Z1430 92),Z2259,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u26 (R u10 Z479 10) 26),Z1588,Z2379,Z3610⟩,⟨(R u26 Z894 26),(R (R Z1843 u44 44) u164 164),Z2647,Z3925⟩,⟨(R u21 Z1133 21),Z2044,(R u121 Z2931 121),Z4113⟩⟩,⟨⟨Z161,(R u85 Z1481 85),(R u37 Z2278 37),Z3322⟩,⟨Z547,Z1712,Z2420,Z3665⟩,⟨(R u115 Z969 115),(R u101 Z1891 101),(R u120 Z2685 120),Z3952⟩,⟨Z1188,(R u57 Z2080 57),(R u121 Z2974 121),Z4146⟩⟩,⟨⟨Z193,(R u26 Z1517 26),Z2333,Z3430⟩,⟨Z671,Z1755,Z2483,Z3757⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1936 101),Z2797,Z4018⟩,⟨(R u120 Z1227 120),Z2164,Z3105,(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2220,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u26 (R u10 Z462 10) 26),Z1562,Z2362,Z3524⟩,⟨(R Z800 u15 15),Z1809,Z2591,Z3868⟩,⟨(R u21 Z1085 21),(R u101 Z1997 101),(R u120 Z2908 120),Z4068⟩⟩,⟨⟨Z141,(R u92 Z1440 92),Z2263,Z3257⟩,⟨Z516,Z1606,Z2387,Z3632⟩,⟨(R u26 Z901 26),Z1855,Z2667,Z3931⟩,⟨(R u21 Z1143 21),Z2048,(R u121 Z2935 121),Z4121⟩⟩,⟨⟨Z176,Z1496,(R u37 Z2290 37),Z3328⟩,⟨(R Z559 u79 79),Z1727,(R Z2434 u79 79),Z3690⟩,⟨(R u115 Z982 115),(R u37 Z1906 37),Z2753,Z3960⟩,⟨(R Z1204 u56 56),(R u121 Z2100 121),(R u121 Z2980 121),(R Z1204 u56 56)⟩⟩,⟨⟨Z288,Z1529,Z2340,Z3470⟩,⟨Z700,(R Z1760 u97 97),(R Z2487 u128 128),Z3773⟩,⟨Z1038,(R u101 Z1941 101),Z2806,Z4024⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z2168 u74 74),(R u57 Z3117 57),(R u57 (R u26 Z1242 26) 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
