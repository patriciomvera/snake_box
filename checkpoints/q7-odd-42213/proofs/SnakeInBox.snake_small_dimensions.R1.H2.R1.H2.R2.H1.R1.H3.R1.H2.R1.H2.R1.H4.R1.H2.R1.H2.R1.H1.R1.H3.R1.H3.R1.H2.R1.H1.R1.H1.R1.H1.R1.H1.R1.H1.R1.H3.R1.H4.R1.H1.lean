import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2611480 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244397) (lf 57349) (lf 57349)) (lf 4228259887) (lf 14966972615) (lf 1639371844329504812)) (node (node (lf 95117487743109) (lf 2080894) (lf 95117487743109) (lf 95117487743109)) (lf 34088551759894) (lf 52232641470487) (lf 2023651)) (node (node (lf 118209782145159) (lf 139654620758136) (lf 118209782145159) (lf 118209782145159)) (lf 1432179320012849198) (lf 68725987057693) (lf 141304358756543)) (node (lf 56628003282983) (lf 1646665) (lf 1859683) (lf 3227943))) (node (node (node (lf 13221601413) (lf 1179664) (lf 13221601413) (lf 13221601413)) (lf 8781505959783715618958) (lf 53331750363153) (lf 69826572574799)) (node (node (lf 2951695242168969052172) (lf 123157382692916) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 1482905) (lf 9076798001593970114710) (lf 16577781975)) (node (lf 102265051635858) (lf 17248542881) (lf 139103322218701) (lf 17249067233)) (node (lf 819750800968704134) (lf 128107668906181) (lf 56631493189671) (lf 3178813))) (node (node (node (lf 13355835527) (lf 116558433779736) (lf 13355835527) (lf 13355835527)) (lf 11879686289) (lf 123709085556881) (lf 131407143362735)) (node (node (lf 5704458259) (lf 117661166649416) (lf 5704458259) (lf 5704458259)) (lf 12685107355) (lf 123709622395033) (lf 16980598971)) (node (lf 1318945) (lf 14295834821) (lf 69825364451415) (lf 3227907)) (node (lf 11342766245) (lf 5436448837) (lf 66528037642343) (lf 3162439))) (node (node (node (lf 40134926016521) (lf 126454307012636) (lf 40134926016521) (lf 40134926016521)) (lf 837769598330101906) (lf 14698602707) (lf 132507192107185)) (node (node (lf 10182981059645553131524) (lf 131955757547606) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 16980091067) (lf 16846135515) (lf 141304224653533)) (node (lf 1351717) (lf 56630687883271) (lf 53332690051105) (lf 3277079)) (node (lf 4094009381) (lf 8707854109071898083468) (lf 132506789404841) (lf 3227987)))) (node (node (node (node (lf 1204359) (lf 3211631) (lf 1204359) (lf 1204359)) (lf 7449468967) (lf 16040714383) (lf 16175177901)) (node (node (lf 918828891648401540) (lf 116559507521576) (lf 918828891648401540) (lf 918828891648401540)) (lf 105015642742935) (lf 51682885648406) (lf 2056403)) (node (lf 2214797335) (lf 1432213954964668462) (lf 105180088500219139439820828) (lf 9445881521099733975230)) (node (lf 30239724199943) (lf 44535120453641) (lf 15906709669) (lf 3162411))) (node (node (node (lf 1543577607) (lf 123154966773776) (lf 1543577607) (lf 1543577607)) (lf 26941055115281) (lf 101553310987325458780586000) (lf 69826438094895)) (node (node (lf 7674638256168252850312) (lf 138550545711156) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1384601) (lf 119311441764505) (lf 17249018073)) (node (lf 2214830107) (lf 2105521) (lf 121510330736797) (lf 141304224686305)) (node (lf 1384489) (lf 8560262138234951729288) (lf 468430992672604198) (lf 3162431))) (node (node (node (lf 1122313) (lf 131951596797976) (lf 1122313) (lf 1122313)) (lf 16174686353) (lf 8265082710607389065360) (lf 1144046262788145326)) (node (node (lf 1946361861) (lf 136352864600136) (lf 1946361861) (lf 1946361861)) (lf 16845856923) (lf 9150562459341049888920) (lf 1144052860663316666)) (node (lf 53328528744465) (lf 13758931077) (lf 12913288357382577635406) (lf 3326211)) (node (lf 385069) (lf 7315497029) (lf 66527500754985) (lf 3293511))) (node (node (node (lf 110511187370119) (lf 139648446742556) (lf 110511187370119) (lf 110511187370119)) (lf 4094074917) (lf 5704933445) (lf 8892402629997261095088)) (node (node (lf 30238247673863) (lf 126458870415456) (lf 30238247673863) (lf 30238247673863)) (lf 12685058205) (lf 9224371956933029675162) (lf 1153060609606779068)) (node (lf 1315075283132653572) (lf 118211393167559) (lf 436900847076114464) (lf 3211553)) (node (lf 7315365933) (lf 7449747535) (lf 16712081641) (lf 3293533)))) (node (node (node (node (lf 4630585349) (lf 3309935) (lf 4630585349) (lf 4630585349)) (lf 11879702695) (lf 62128917192783) (lf 16980484301)) (node (node (lf 113811198713999) (lf 131952670539816) (lf 113811198713999) (lf 113811198713999)) (lf 12282405017) (lf 119311441748167) (lf 1728691)) (node (lf 17593863946248) (lf 17114325175) (lf 139103322218715) (lf 141304359002361)) (node (lf 10847144907794660253702) (lf 468414498119122952) (lf 127558517031076) (lf 3309867))) (node (node (node (lf 2617434119) (lf 138548129792016) (lf 2617434119) (lf 2617434119)) (lf 11216124826914795126824) (lf 114912858284177) (lf 140203907735783)) (node (node (lf 679955) (lf 117659958689846) (lf 679955) (lf 679955)) (lf 1116992775226982552) (lf 136903762043081) (lf 8389615707)) (node (lf 6241394717) (lf 46734412161093) (lf 9298167940976811278492) (lf 17249018097)) (node (lf 57727649128487) (lf 745549) (lf 131407143297191) (lf 3309887))) (node (node (node (lf 40133852209159) (lf 1277980) (lf 40133852209159) (lf 40133852209159)) (lf 3557187603) (lf 6107603027) (lf 62129856946225)) (node (node (lf 5704458245) (lf 123159530176596) (lf 5704458245) (lf 5704458245)) (lf 68723570860061) (lf 6376104027) (lf 68727731888189)) (node (lf 10805813401) (lf 47834058006599) (lf 140202833862871) (lf 3178765)) (node (lf 1433773) (lf 14027432133) (lf 62129453998121) (lf 3244363))) (node (node (node (lf 110511187370117) (lf 1638472) (lf 110511187370117) (lf 110511187370117)) (lf 103366241173668) (lf 121510599237829) (lf 1007715)) (node (node (lf 47832446984199) (lf 139653010145376) (lf 47832446984199) (lf 47832446984199)) (lf 16980091037) (lf 53332555816989) (lf 69827243663455)) (node (lf 11342749829) (lf 118210990497927) (lf 53332488618016) (lf 3326241)) (node (lf 12684992677) (lf 7449862223) (lf 15638012073) (lf 3318163)))) (node (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (lf 11745419407) (lf 44535388905489) (lf 1957999)) (node (node (lf 44533509529617) (lf 100067638165556) (lf 44533509529617) (lf 44533509529617)) (lf 2039991) (lf 8191327264458147414166) (lf 16712130775)) (node (lf 1270064574820999186) (lf 1564861) (lf 139103053766813) (lf 141304358969569)) (node (lf 127004935774343) (lf 119310502125765) (lf 61029942616135) (lf 3244337))) (node (node (node (lf 10134560903) (lf 92369177608216) (lf 10134560903) (lf 10134560903)) (lf 11879702673) (lf 123709085556937) (lf 140203907735727)) (node (node (lf 12013756563) (lf 136351656640566) (lf 12013756563) (lf 12013756563)) (lf 4228341811) (lf 123709622493337) (lf 8255135803)) (node (lf 990879889489084556) (lf 1459212463857246212) (lf 69825498701915) (lf 3162371)) (node (lf 468400752277372964) (lf 1794253) (lf 9076843046387410583718) (lf 3195205))) (node (node (node (lf 40133852209157) (lf 109961632350236) (lf 40133852209157) (lf 40133852209157)) (lf 12148170899) (lf 12470404365078758055954) (lf 508967238281003056)) (node (node (lf 5704687645) (lf 138552693194836) (lf 5704687645) (lf 5704687645)) (lf 68723570745373) (lf 6376087635) (lf 68727664771132)) (node (lf 15100813469) (lf 47833655336967) (lf 1008928926708973774) (lf 3244303)) (node (lf 1417261) (lf 15906480325) (lf 15638257865) (lf 3178833))) (node (node (node (lf 6198790635083801870468) (lf 1884262) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 34638307581975) (lf 120960574963908) (lf 811059)) (node (node (lf 118207768879251) (lf 139653412798566) (lf 118207768879251) (lf 118207768879251)) (lf 139100905906333) (lf 68725987057749) (lf 69827176546398)) (node (lf 810742502202318980) (lf 127008023044231) (lf 9445746397716005191840) (lf 3260709)) (node (lf 15906218125) (lf 14027448519) (lf 1941613) (lf 3228003))))) (node (node (node (node (node (lf 141838207991812) (lf 3260781) (lf 141838207991812) (lf 141838207991812)) (lf 7449485359) (lf 16040714439) (lf 1639378441399271468)) (node (node (lf 95118293082253) (lf 98967321215016) (lf 95118293082253) (lf 95118293082253)) (lf 12282388647) (lf 47834326425623) (lf 2023635)) (node (node (lf 819738705199775878) (lf 139654889193596) (lf 819738705199775878) (lf 819738705199775878)) (lf 11732696719070832541742) (lf 68725718556749) (lf 140203773386943)) (node (lf 30239321546759) (lf 44535120453701) (lf 23757373539) (lf 3260711))) (node (node (node (lf 13221798021) (lf 100065222246416) (lf 13221798021) (lf 13221798021)) (lf 1450033) (lf 62127843385361) (lf 69826572574767)) (node (node (lf 6493974569610265067656) (lf 126455917625396) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 2039989) (lf 123709622509781) (lf 16577781943)) (node (lf 119859250954395) (lf 1548449) (lf 123709890863261) (lf 141304224751857)) (node (lf 1035923583082487942) (lf 8560262142083443769540) (lf 61029808136231) (lf 3244349))) (node (node (node (lf 11208417415) (lf 117657945423896) (lf 11208417415) (lf 11208417415)) (lf 16174686381) (lf 132505178579089) (lf 140203773255855)) (node (node (lf 3557007379) (lf 123158724870216) (lf 3557007379) (lf 3557007379)) (lf 12819325107) (lf 136904298930329) (lf 17114816731)) (node (lf 18143888220177) (lf 117111478853765) (lf 69825364418639) (lf 3252619)) (node (lf 11879653543) (lf 6241787981) (lf 62129454243913) (lf 3211591))) (node (node (node (lf 40134926082057) (lf 131951865233436) (lf 40134926082057) (lf 40134926082057)) (lf 1482805) (lf 14430134419) (lf 141303419363537)) (node (node (lf 1237015) (lf 136353804124246) (lf 1237015) (lf 1237015)) (lf 139100906021045) (lf 14832853147) (lf 139104127525053)) (node (lf 29140078370853) (lf 12027664488512367419398) (lf 53332689952801) (lf 3244315)) (node (lf 3020201997) (lf 1695823) (lf 136904835915977) (lf 3277139)))) (node (node (node (node (lf 9798992004) (lf 3244399) (lf 9798992004) (lf 9798992004)) (lf 4228243471) (lf 1712209) (lf 139104396091597)) (node (node (lf 918828892453707908) (lf 117659019165736) (lf 918828892453707908) (lf 918828892453707908)) (lf 9076653868811560468630) (lf 47834259308566) (lf 2056371)) (node (lf 1677910025) (lf 12819325111) (lf 105181121531399715726917660) (lf 9445881521099197104318)) (node (lf 56628540203047) (lf 44535120437257) (lf 15906414757) (lf 3195179))) (node (node (node (lf 2617319431) (lf 126453501706256) (lf 2617319431) (lf 2617319431)) (lf 62125695672361) (lf 101553901283135817486237712) (lf 13503521126143398363182)) (node (node (lf 7674638256168252833928) (lf 139650057355316) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 2039977) (lf 123709622509769) (lf 1153058410315186392)) (node (lf 33537319477275) (lf 2105505) (lf 139103053717661) (lf 17249050865)) (node (lf 26940786663461) (lf 8560262142083443769480) (lf 495453140528185382) (lf 3211583))) (node (node (node (lf 13745036271623) (lf 136349643374616) (lf 13745036271623) (lf 13745036271623)) (lf 1466419) (lf 8855378520966094717072) (lf 1144045712428351662)) (node (node (lf 3557007385) (lf 138551887888456) (lf 3557007385) (lf 3557007385)) (lf 1548349) (lf 9150593986187843141784) (lf 2072701)) (node (lf 1297054836503805968) (lf 14295801989) (lf 123710025195735) (lf 3350935)) (node (lf 483373) (lf 5167947789) (lf 57731273269289) (lf 3342663))) (node (node (node (lf 110512261111943) (lf 1376296) (lf 110512261111943) (lf 110512261111943)) (lf 32988906012708) (lf 6241820741) (lf 9445818464107209818288)) (node (node (lf 47830433718279) (lf 131956428636256) (lf 47830433718279) (lf 47830433718279)) (lf 16980091061) (lf 1810525) (lf 1139548160517701820)) (node (lf 1315079681447600132) (lf 127007486189767) (lf 53332622934048) (lf 3244321)) (node (lf 11879686309) (lf 6375989319) (lf 16175145161) (lf 3342685)))) (node (node (node (node (lf 303109) (lf 3342703) (lf 303109) (lf 303109)) (lf 12819243183) (lf 53331750412305) (lf 16980484269)) (node (node (lf 113261375774854) (lf 136350717116456) (lf 113261375774854) (lf 113261375774854)) (lf 16711606453) (lf 122610110881991) (lf 1126035161941164210)) (node (lf 14563942553) (lf 17114325167) (lf 123709890977949) (lf 141304359002353)) (node (lf 10847144912193109417990) (lf 468418346611163144) (lf 129757540286628) (lf 3326251))) (node (node (node (lf 4764917767) (lf 139647641436176) (lf 4764917767) (lf 4764917767)) (lf 11216124826914795126800) (lf 132506252353743) (lf 132507192058063)) (node (node (lf 3422740499) (lf 123157516910646) (lf 3422740499) (lf 3422740499)) (lf 4228358203) (lf 119311441666201) (lf 8389615675)) (node (lf 4093878285) (lf 42336097181701) (lf 9298154428528259072156) (lf 17249018081)) (node (lf 26940786647049) (lf 745551) (lf 9076870068535266394310) (lf 3326271))) (node (node (node (lf 40134925950983) (lf 92369446043676) (lf 40134925950983) (lf 40134925950983)) (lf 3959873587) (lf 5704933395) (lf 62129856716849)) (node (node (lf 5704687641) (lf 126458065109076) (lf 5704687641) (lf 5704687641)) (lf 33538661785629) (lf 6241869907) (lf 68726792364093)) (node (lf 123705863938201) (lf 56630151028807) (lf 140202833862863) (lf 3244301)) (node (lf 1532077) (lf 14832771277) (lf 66527500509225) (lf 3260747))) (node (node (node (lf 110512261111941) (lf 1736788) (lf 110512261111941) (lf 110512261111941)) (lf 1499191) (lf 990910679573217476) (lf 1007699)) (node (node (lf 10256632912558071889926) (lf 131956831289446) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 103915996946589) (lf 68725718605909) (lf 69827243663423)) (node (lf 12148121765) (lf 127007083520135) (lf 123710025212065) (lf 3178789)) (node (lf 11611185293) (lf 6375989263) (lf 136905372803273) (lf 3342687)))) (node (node (node (node (lf 11074084997) (lf 3342715) (lf 11074084997) (lf 11074084997)) (lf 16040452263) (lf 62128917192781) (lf 69826572574823)) (node (node (lf 1771031555610981269512) (lf 109963242962996) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 12282306713) (lf 9076798002144061571222) (lf 17114783975)) (node (lf 120407060603027) (lf 1564849) (lf 123709890928845) (lf 17249067257)) (node (lf 127005875364007) (lf 119311039013063) (lf 57731273252903) (lf 3260721))) (node (node (node (lf 11208302727) (lf 98966247473176) (lf 11208302727) (lf 11208302727)) (lf 16174686383) (lf 132505178579145) (lf 132507191861423)) (node (node (lf 945853788618670227) (lf 138550679928886) (lf 945853788618670227) (lf 945853788618670227)) (lf 8254906427) (lf 136903762026697) (lf 13946306041455445753914)) (node (lf 990895282853224602) (lf 117111747322053) (lf 53332690001999) (lf 3187075)) (node (lf 468396903785332744) (lf 1794255) (lf 9076870068535266164902) (lf 3227973))) (node (node (node (lf 40134925950981) (lf 116558702215196) (lf 40134925950981) (lf 40134925950981)) (lf 12550856883) (lf 14430150867) (lf 4169459615997977296944)) (node (node (lf 5704687621) (lf 139652204838996) (lf 5704687621) (lf 5704687621)) (lf 11658617006051033448476) (lf 8255168603) (lf 563017030879117372)) (node (lf 10805780625) (lf 56629748359175) (lf 1144037465621479630) (lf 3178773)) (node (lf 3288703013) (lf 13758931085) (lf 15638257833) (lf 3293521))) (node (node (node (lf 7379454317793297612932) (lf 1966192) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 34088551858214) (lf 120960776315076) (lf 679987)) (node (node (lf 118207768879239) (lf 136355548954736) (lf 118207768879239) (lf 118207768879239)) (lf 1564735) (lf 53332555767837) (lf 69827176546366)) (node (lf 1368103) (lf 963883583378350214) (lf 9445746397716005126304) (lf 3309861)) (node (lf 8707709976289488437388) (lf 14966989007) (lf 68727060930637) (lf 3309923))))) (node (node (node (node (node (lf 1106053) (lf 3309933) (lf 1106053) (lf 1106053)) (lf 4228243495) (lf 13893165199) (lf 16980517101)) (node (node (lf 112710479126669) (lf 100066832859176) (lf 112710479126669) (lf 112710479126669)) (lf 12819292327) (lf 52232641372183) (lf 2023603)) (node (lf 963870385950048390) (lf 1432213954964701238) (lf 68725718556701) (lf 9445881521099734106334)) (node (lf 56628540153895) (lf 57729259987013) (lf 1892579) (lf 3309863))) (node (node (node (lf 882795696314450053) (lf 109960827043856) (lf 882795696314450053) (lf 882795696314450053)) (lf 26941189333009) (lf 62128917192721) (lf 69826438291535)) (node (node (lf 7674566190327676371080) (lf 131953475846196) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12148088985) (lf 119311441764553) (lf 16577650871)) (node (lf 119859250946194) (lf 2105533) (lf 139103322218653) (lf 141304224751841)) (node (lf 1035927981128999046) (lf 7969930299079227113608) (lf 495453140528414790) (lf 3277117))) (node (node (node (lf 13355901063) (lf 123155503644696) (lf 13355901063) (lf 13355901063)) (lf 11879653521) (lf 132506252353737) (lf 1144046262788341966)) (node (node (lf 5704491027) (lf 126457259802696) (lf 5704491027) (lf 5704491027)) (lf 12819325083) (lf 136903761928345) (lf 17114816699)) (node (lf 53328528777241) (lf 13490495621) (lf 12913153249393756520526) (lf 3260675)) (node (lf 11879653541) (lf 7315529805) (lf 62129454243881) (lf 3227975))) (node (node (node (lf 79791760533807327459983364) (lf 136349911810076) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4094074931) (lf 14698569875) (lf 9445818464107210014928)) (node (node (lf 30238247673875) (lf 138552827412566) (lf 30238247673875) (lf 30238247673875)) (lf 139100906021021) (lf 14967070931) (lf 1153060609606910172)) (node (lf 24741763391493) (lf 12027736546106405347334) (lf 53332555735073) (lf 3277083)) (node (lf 7315234853) (lf 5436465223) (lf 136904835915945) (lf 3178845)))) (node (node (node (node (lf 1089541) (lf 3260783) (lf 1089541) (lf 1089541)) (lf 7449600047) (lf 53331750412361) (lf 139104396091565)) (node (node (lf 1216014783430647814) (lf 123156577386536) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1499317) (lf 51682885550102) (lf 1859795)) (node (lf 18143619768329) (lf 17114325179) (lf 105181121517887267174711324) (lf 9445881518900173848766)) (node (lf 56628540137479) (lf 468418346611163204) (lf 129757943185604) (lf 3244331))) (node (node (node (lf 4764803079) (lf 131951059927056) (lf 4764803079) (lf 4764803079)) (lf 62125695639569) (lf 123709085573321) (lf 13503584177088541343790)) (node (node (lf 1204243) (lf 109963377180726) (lf 1204243) (lf 1204243)) (lf 2039961) (lf 136904298930391) (lf 2056315)) (node (lf 6241361947) (lf 1153025970829394080) (lf 139103053652125) (lf 17249050849)) (node (lf 22542605918217) (lf 8560262142083443753096) (lf 128108608413863) (lf 3244351))) (node (node (node (lf 22541129293831) (lf 138548666662936) (lf 22541129293831) (lf 22541129293831)) (lf 3691421747) (lf 1728595) (lf 1974385)) (node (node (lf 5704491033) (lf 139651399532616) (lf 5704491033) (lf 5704491033)) (lf 33539064504349) (lf 9150593986187708924056) (lf 68727732019293)) (node (lf 1297089471455658008) (lf 954875284611965060) (lf 140202833862875) (lf 3178761)) (node (lf 483375) (lf 7315628109) (lf 66528037642313) (lf 3162443))) (node (node (node (lf 84122371432581) (lf 1474612) (lf 84122371432581) (lf 84122371432581)) (lf 12148170917) (lf 50583239802948) (lf 9445818464106941382832)) (node (node (lf 47832447000599) (lf 136354475212896) (lf 47832447000599) (lf 47832447000599)) (lf 12684992669) (lf 53332555817045) (lf 1153060608667254972)) (node (lf 11611218085) (lf 113812943986823) (lf 436900847076114464) (lf 3277089)) (node (lf 12685025453) (lf 7449731143) (lf 16175145129) (lf 3211615)))) (node (node (node (node (lf 565253) (lf 3252619) (lf 565253) (lf 565253)) (lf 11879702671) (lf 53331750395977) (lf 15906480301)) (node (node (lf 1187857) (lf 138549740404776) (lf 1187857) (lf 1187857)) (lf 1499305) (lf 119311441649815) (lf 17114800375)) (node (lf 972865490711134344) (lf 140200551866551) (lf 139103053766869) (lf 141304359002337)) (node (lf 127005338443943) (lf 468418346611146760) (lf 129757942939812) (lf 3178801))) (node (node (node (lf 4765048839) (lf 85772107743256) (lf 4765048839) (lf 4765048839)) (lf 11879702697) (lf 123709085573265) (lf 132507192058031)) (node (node (lf 10403111059) (lf 126456051843126) (lf 10403111059) (lf 10403111059)) (lf 4094124083) (lf 123709622493385) (lf 8523833435)) (node (lf 6241624093) (lf 46734143692805) (lf 1826911) (lf 17248952545)) (node (lf 57727112224777) (lf 181425459019852) (lf 9076870068535266394278) (lf 3350935))) (node (node (node (lf 40133315338245) (lf 98966515908636) (lf 40133315338245) (lf 40133315338245)) (lf 3691405331) (lf 6107619411) (lf 62129722499121)) (node (node (lf 3557007365) (lf 131955623329876) (lf 3557007365) (lf 3557007365)) (lf 68723570810925) (lf 8255152219) (lf 68727664902236)) (node (lf 10805813393) (lf 43435608825863) (lf 140202699612375) (lf 3260685)) (node (lf 1532079) (lf 15906513101) (lf 16175145191) (lf 3293515))) (node (node (node (lf 110511187435657) (lf 1753174) (lf 110511187435657) (lf 110511187435657)) (lf 34638307680295) (lf 120960776315090) (lf 1007667)) (node (node (lf 10256777027746147745798) (lf 136354877866086) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 139100905971885) (lf 68725718605853) (lf 69827243532351)) (node (lf 11611185285) (lf 127008023109831) (lf 9445746397716005191888) (lf 3195173)) (node (lf 15906218149) (lf 7449731087) (lf 132506789159081) (lf 3162467)))) (node (node (node (node (lf 13221568645) (lf 83572547584016) (lf 13221568645) (lf 13221568645)) (lf 16040583343) (lf 53331750395921) (lf 62129856897103)) (node (node (lf 2951623176328392572936) (lf 116560312827956) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 16711606425) (lf 9076770979996205891734) (lf 17114783959)) (node (lf 120409073885339) (lf 1564833) (lf 139103322218709) (lf 141304358904033)) (node (lf 127005338427527) (lf 114912455614601) (lf 61029808365639) (lf 3309873))) (node (node (node (lf 13355786375) (lf 100065759117336) (lf 13355786375) (lf 13355786375)) (lf 11879686313) (lf 114912724066449) (lf 140203773452495)) (node (node (lf 1946361875) (lf 139650191573046) (lf 1946361875) (lf 1946361875)) (lf 4501284810151336230938) (lf 119311307448473) (lf 17114833147)) (node (lf 990895282651873420) (lf 13758963909) (lf 69825498701911) (lf 3195139)) (node (lf 468400752277372936) (lf 14631420108) (lf 9076870067985174806694) (lf 3293509))) (node (node (node (lf 22541666230281) (lf 117658213859356) (lf 22541666230281) (lf 22541666230281)) (lf 12282388627) (lf 14698586323) (lf 508967238012370992)) (node (node (lf 10182836931263069306884) (lf 123159664394326) (lf 10182836931263069306884) (lf 10182836931263069306884)) (lf 11658900734477227884572) (lf 4501428942933745877018) (lf 68726725247036)) (node (lf 15100813465) (lf 56630687948871) (lf 1843297) (lf 3277077)) (node (lf 4094042157) (lf 15906611405) (lf 136905372803303) (lf 3342673))) (node (node (node (lf 9887797121271134789636) (lf 2031736) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 34088551858198) (lf 1761367) (lf 67076786634802)) (node (node (lf 118209782161559) (lf 138554572243056) (lf 118209782161559) (lf 118209782161559)) (lf 69823216705591) (lf 68725987057741) (lf 69827176415294)) (node (lf 30239724216359) (lf 1035941177416278150) (lf 9445746397715736690848) (lf 3326245)) (node (lf 1433647) (lf 16040730831) (lf 68727060930605) (lf 3342691))))) (node (node (node (node (node (lf 1204357) (lf 3342701) (lf 1204357) (lf 1204357)) (lf 3154436111) (lf 16040845519) (lf 16175177933)) (node (node (lf 112711552966797) (lf 109962437656616) (lf 112711552966797) (lf 112711552966797)) (lf 16577388711) (lf 51682885648454) (lf 2056419)) (node (lf 1253401) (lf 1432213954964701230) (lf 68725718491165) (lf 9445881521099734106302)) (node (lf 56627600613383) (lf 40136939708425) (lf 15906709701) (lf 3326247))) (node (node (node (lf 1105927) (lf 117657408552976) (lf 1105927) (lf 1105927)) (lf 62125695688745) (lf 101553901350691461298487368) (lf 69826438291503)) (node (node (lf 7674638256168252850316) (lf 136351522422836) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16711590057) (lf 136903762043093) (lf 2039929)) (node (lf 1286173) (lf 1450145) (lf 139103053717709) (lf 17249050873)) (node (lf 1035927981531652230) (lf 8560226109437932765320) (lf 495453140528414758) (lf 3309885))) (node (node (node (lf 13356032135) (lf 126454038577176) (lf 13356032135) (lf 13356032135)) (lf 16174686377) (lf 132505178546321) (lf 1080995317645164718)) (node (node (lf 5704687635) (lf 131954818023496) (lf 5704687635) (lf 5704687635)) (lf 12550824091) (lf 8265118743802991411352) (lf 16846119099)) (node (lf 53328528777233) (lf 14295867589) (lf 12913288357932669026382) (lf 3293443)) (node (lf 8560081976655523119240) (lf 6241755205) (lf 66527500755017) (lf 3260743))) (node (node (node (lf 110510650499207) (lf 138548935098396) (lf 110510650499207) (lf 110510650499207)) (lf 3557187621) (lf 1744981) (lf 9445818464107210014896)) (node (node (lf 47830433718291) (lf 139652339056726) (lf 47830433718291) (lf 47830433718291)) (lf 12685058221) (lf 16846119067) (lf 1153060609606910140)) (node (lf 29139809902597) (lf 12027736550504854511622) (lf 53332622934096) (lf 3178785)) (node (lf 4094009357) (lf 6376005711) (lf 128108608430249) (lf 3277149)))) (node (node (node (node (lf 73733) (lf 3285391) (lf 73733) (lf 73733)) (lf 4058562945784431820814) (lf 62127843434569) (lf 132507057627309)) (node (node (lf 113809185431687) (lf 126455112319016) (lf 113809185431687) (lf 113809185431687)) (lf 12282405033) (lf 423386199232135190) (lf 1859763)) (node (lf 2214797321) (lf 12819292335) (lf 123709890978005) (lf 9408965512754617893054)) (node (lf 10846928735012546469894) (lf 360328107062231048) (lf 129757943185572) (lf 3260715))) (node (node (node (lf 2617368583) (lf 136349106503696) (lf 2617368583) (lf 2617368583)) (lf 11215841098488869093392) (lf 132505178595529) (lf 13503584176538181550126)) (node (node (lf 188435) (lf 116560447045686) (lf 188435) (lf 188435)) (lf 16711491737) (lf 123709622509721) (lf 8523849851)) (node (lf 4093911069) (lf 1613893) (lf 8265136760400524181660) (lf 141303956250849)) (node (lf 26940786663433) (lf 647245) (lf 127008828350631) (lf 3277119))) (node (node (node (lf 22541666164743) (lf 139648178307096) (lf 22541666164743) (lf 22541666164743)) (lf 3959857203) (lf 5839167571) (lf 62129856946257)) (node (node (lf 3556974597) (lf 117661971955796) (lf 3556974597) (lf 3556974597)) (lf 68723570860085) (lf 1794139) (lf 68727732019261)) (node (lf 1297089471455658000) (lf 1630279) (lf 123710025162959) (lf 3211529)) (node (lf 163831125229612) (lf 6241755149) (lf 66528037642281) (lf 3195211))) (node (node (node (lf 110510650499205) (lf 1490998) (lf 110510650499205) (lf 110510650499205)) (lf 12685058213) (lf 121510599237843) (lf 9445818463007429755056)) (node (node (lf 47832446984211) (lf 138553498501216) (lf 47832446984211) (lf 47832446984211)) (lf 16980091053) (lf 68725987057755) (lf 2089087)) (node (lf 12148088997) (lf 127008023060679) (lf 53332622835744) (lf 3293473)) (node (lf 15906250925) (lf 5302181903) (lf 16712016073) (lf 3293535)))) (node (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (lf 12819226791) (lf 62127843418185) (lf 1135039063399170220)) (node (node (lf 26940249612297) (lf 139649252048936) (lf 26940249612297) (lf 26940249612297)) (lf 1499289) (lf 9076798002144061571270) (lf 16712130791)) (node (lf 1270046982634954770) (lf 140200551833775) (lf 121510733455517) (lf 17249067261)) (node (lf 127005875314855) (lf 114912455614661) (lf 1892455) (lf 3211569))) (node (node (node (lf 9597689991) (lf 1245208) (lf 9597689991) (lf 9597689991)) (lf 132503030849705) (lf 132505178595473) (lf 140203907735759)) (node (node (lf 12013723795) (lf 131953610063926) (lf 12013723795) (lf 12013723795)) (lf 8254890043) (lf 136904298930389) (lf 8523833403)) (node (lf 846764701413228684) (lf 1459208065542299652) (lf 53332690034775) (lf 9482770506747171700960)) (node (lf 216195324652584968) (lf 1695949) (lf 8781695141208057757862) (lf 3178821))) (node (node (node (lf 22541666164741) (lf 100066027552796) (lf 22541666164741) (lf 22541666164741)) (lf 12550840499) (lf 5839151123) (lf 508967238281003088)) (node (node (lf 5704491013) (lf 136353669906516) (lf 5704491013) (lf 5704491013)) (lf 68723570810909) (lf 6241869851) (lf 68727664902204)) (node (lf 123705863938193) (lf 56630687899719) (lf 140202699579599) (lf 3211535)) (node (lf 12483674284) (lf 14832738501) (lf 16712016103) (lf 3342667))) (node (node (node (lf 110512261243017) (lf 1835104) (lf 110512261243017) (lf 110512261243017)) (lf 30239992635415) (lf 118761551708356) (lf 811091)) (node (node (lf 10256777044238822162438) (lf 138553901154406) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 139100905971869) (lf 53332555767885) (lf 69826438225983)) (node (lf 12148056197) (lf 118211393151111) (lf 8302034753247350751392) (lf 3227941)) (node (lf 15906349229) (lf 4058707078566841466894) (lf 9150666052579047833768) (lf 3195235)))) (node (node (node (node (lf 11074117765) (lf 85771570872336) (lf 11074117765) (lf 11074117765)) (lf 16040452239) (lf 62128917192777) (lf 62129856897071)) (node (node (lf 2951695233922430500872) (lf 117659824472116) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 1482921) (lf 9076798002144061472918) (lf 17114783927)) (node (lf 120409073868947) (lf 2105535) (lf 123709890928797) (lf 17249067249)) (node (lf 127005875298439) (lf 119310502125705) (lf 61029808365607) (lf 3326257))) (node (node (node (lf 11208351879) (lf 109961363914776) (lf 11208351879) (lf 11208351879)) (lf 132503030833321) (lf 132506252353741) (lf 140203773452463)) (node (node (lf 3556974611) (lf 116561655005256) (lf 3556974611) (lf 3556974611)) (lf 12819341499) (lf 136904298930377) (lf 16980599003)) (node (lf 990895282853224588) (lf 112713432342661) (lf 69825498701903) (lf 3219847)) (node (lf 468400752277356552) (lf 1679437) (lf 1908841) (lf 3342661))) (node (node (node (lf 40133852274697) (lf 123155772080156) (lf 40133852274697) (lf 40133852274697)) (lf 12550824083) (lf 14295916691) (lf 508966138500743216)) (node (node (lf 10182981046451145162756) (lf 126458199326806) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 12685107357) (lf 14967087323) (lf 141304224768237)) (node (lf 15100813457) (lf 56630151012359) (lf 53332690051153) (lf 3211543)) (node (lf 7315267629) (lf 15906480269) (lf 132506789404873) (lf 3162451))) (node (node (node (lf 86321394720901) (lf 2064508) (lf 86321394720901) (lf 86321394720901)) (lf 30239925518358) (lf 52232641470535) (lf 2056439)) (node (node (lf 118209782145171) (lf 139654083887216) (lf 118209782145171) (lf 118209782145171)) (lf 69823216672815) (lf 53332555702301) (lf 69826371108926)) (node (lf 25841275035655) (lf 1035945575865442438) (lf 9445746396616225063072) (lf 3211559)) (node (lf 3288719399) (lf 14027448463) (lf 62129722466349) (lf 3178861))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x121a482c357090d 0x22da483c35d0a76 0x1bf2484c8b50b82 0x113c244490b8d5e) (w 0x1b54339846c921b 0xc3418981d6921f 0x244633986fc861b 0x244e03480710015)) (q (w 0x125a48ac3db0111 0x9fa48bc69d0aae 0x123248cc5a90cf2 0x5f413d491b86ae) (w 0x1e340b481cf05fe 0x1d0439d87430ee6 0x16d248ec0030e72 0x9c248fc6850d1e))) (q (q (w 0x1c12490c69102de 0x1b92491c6830d12 0x249e35f89258c0a 0x4e409f82c10249) (w 0x24a633a827c8273 0x11d2495c67b0911 0x9f2496c6e50d12 0x1af4372492f849a)) (q (w 0x24ce34e849a9263 0x126424d86a106f9 0x1264341849e926b 0x127e2a783690933) (w 0x69a49bc34308ed 0x1e0a49cc217050a 0x1c444984783901e 0x229430288a89277)))) (q (q (q (w 0x235430288d8927b 0x250633f86e4927f 0x229c44d84bb1139 0x1af438b86e8914f) (w 0x251640c87ce9287 0x251e15682a91125 0x21da401c80f1005 0x1af4374494982ba)) (q (w 0x253617589429297 0x19724a7c7210af1 0x17c42c649518b82 0xa5c154888492a7) (w 0x20f414a883892ab 0xdbc2dc495592aa 0x25661b7849c92af 0x251c41c82ab1095))) (q (q (w 0x256e33986f8928f 0xa7c41c495d890e 0xcec239495f8542 0x258e35e86e692c3) (w 0x252a4b2c3710931 0x54442849678e2a 0x25ae3af80f292d3 0x75a4b6c75f01e9)) (q (w 0xaa4429423d847a 0x25c6154886a92df 0x81e105820704f5 0x15fa4b9c33b08f5) (w 0x18143764975888a 0x25e634586e692ef 0x25ee15082a91105 0xed43c887f10fa9))))) (q (q (q (q (w 0xfd44ae497d839e 0xdc400543f587de 0x25fe17586e892bb 0x1e4e0e7874b0f25) (w 0x75a4c0c45b08e9 0x14ac23a49838d82 0x145c29483bc930b 0x14b430586ec930f)) (q (w 0xcec294847a9313 0x97612e800a8677 0x11e218ac31503ad 0x5bc1a082710d22) (w 0x26360a988769317 0x1bf24b2c54b12c9 0x1afc274498f8d6a 0x264e29085749323))) (q (q (w 0xef24cac6050ccd 0x1e440e749978a32 0x2666201864a8f23 0x266e26f83d70779) (w 0x1196232811b09d1 0x26761ba836b1181 0xa8c0d081d504c1 0xd2c005499f8556)) (q (w 0xef42708693016e 0x24d423a847707ae 0xb5c36c49a188b6 0x11d24d2c5011347) (w 0xf5c2c649a7930e 0x26a626f83bd07ba 0x11d24d5c3470779 0x22fc22d89a11352)))) (q (q (q (w 0x16b4023869706f6 0xf741de49a18b5e 0x117419d83bc9353 0xd0423b49ad934e) (w 0x26c603a8114935f 0x11da4d9c5f90b1d 0x266c23a49b58696 0x1abc36c499b88ee)) (q (w 0x26e61ea858c936f 0x181c33449bb87a2 0xd1c23949bd8816 0x266c49a49bf877a) (w 0x266e1a08590926b 0x1a4a4e0c45d0779 0x2dc49a46c78d8e 0x24d622d8283133e))) (q (q (w 0x18ac1da89451011 0x271622d89a69387 0x1c124e3c04706f6 0x18440e49c98d7a) (w 0x273640a87409397 0xce24e7c0030f1a 0xed43e6873b0f6e 0x16440fa861693a3)) (q (w 0xbd40eb49d38b1a 0x2756275847885eb 0x1f4217ac2e305e9 0x27361da8003139a) (w 0xc39e873f12d5 0x25ae1a589d28e7f 0x121a4ebc24d04d5 0x17e42c649d98a7a)))))) (q (q (q (q (q (w 0x2776308858c93b7 0x9ea4efc6110b1d 0xbe40eb49e1849a 0x14b44cb42e585ca) (w 0x278e35f8464932f 0x1d2210cc2190125 0x26cc36a47498e96 0x96e12d86928e97)) (q (w 0x279639d87b7066d 0x121a4f3c3b50f9a 0x1abc36a49e9889e 0x27b60b0859093d7) (w 0x1b524f7c6bf0d25 0x18441de49db93b6 0x27ce24986aa93e3 0x34c15189e9113d))) (q (q (w 0xd3c29a86ab0926 0x227e41b85ad0d2e 0x1d2a4fac41f0ae1 0x183c1de49f789f2) (w 0x27e6336866707f2 0x85c0d081c113ed 0x227c382870d0d5a 0x16c42d680470d2e)) (q (w 0x13e44ed489f8b5e 0x1aac24984c70732 0xa1438687070d5a 0x19924fbc4670aba) (w 0x227a4fdc66d03de 0x16c42d6869713ee 0xaac0d0489f8b5e 0x27f610b828513ef)))) (q (q (q (w 0x12ec1bd84010e1a 0x27fe02388cf0d56 0x1aaa4f9c9f30e19 0x27fc500c873094e) (w 0x1004361855893ff 0x11f44fe870d0e0e 0x11c2ae869713fe 0x23524fec5b10b5a)) (q (w 0x27fe25d839b0cda 0x6824fcc9f903ad 0x27f20e1c2110386 0x1b140eb489f913e) (w 0x27de14c89f693fb 0x280e2e8841f0725 0x222c4708a0580c6 0x27dc10881950cda))) (q (q (w 0x12ec1bd88c107f2 0x16c4023834f119e 0x27de2d686970d56 0x2812503c0ed10dd) (w 0x3b42464a09869e 0x22bc25d88ac9417 0x14f450588851412 0x93413f4a0d869e)) (q (w 0x22f4508c0ed141f 0x28244414a0d941a 0x1a9c453ca0d114e 0x283629e8a0a9413) (w 0xfe433688ff116e 0x84450489ff06f6 0xd3c14c82a30342 0x1b5a504c04702f6))))) (q (q (q (q (w 0x107c2b74a138bfa 0x1aac50489f6942b 0x27de2d685b10d2e 0x27da504c5d10379) (w 0x16b434b8a010556 0x4424fbc89f106e 0x10942b74a0181c6 0x28660668854942f)) (q (w 0x1d2a50dc5f90da9 0x16b445586af0382 0xa9c06984f90b5e 0x1d0c3a080028e97) (w 0x287e0698836943b 0x85c0d04a2193ee 0x85c108832c9447 0x1b2427380ba944b))) (q (q (w 0x9b40bb86930016 0x6844368a2783aa 0x74c3644a298d96 0xd3434981790772) (w 0x28a401182830526 0x1b542fc858f0b1a 0x243a514c6cb0d5e 0x163c2c885f9065e)) (q (w 0x22ac14981a1144e 0x13e423386cb1452 0x1aac2638491092a 0x119c2d7855d0d2e) (w 0x27dc3a58a210702 0x11c2d68837113e 0x28ae16586d8944f 0x122a516c05d0221)))) (q (q (q (w 0x28c62278a2f81da 0xa4c1b788bd11ce 0x28ce1a788ab119a 0x1574263839913b5) (w 0x276e35784f908ce 0xdbc24a84911451 0x289c3558a3313b6 0x119c27c874b1442)) (q (w 0x11c34b889f13ee 0x1d2e41b85af0b5a 0x1b1a44fc3d10699 0x8c0bc46c788c2) (w 0x27de3c9881293b7 0x1802510c3c90da9 0x1f3439d8a278ffe 0x6540eb4a29876a))) (q (q (w 0x28d6069886c9467 0x20da4e7c9cf039d 0xf641a64a37946a 0x75414981a09473) (w 0x9641dc86930d92 0x8c005834d08c6 0x28ee023858d0b1e 0x286e35784f91435)) (q (w 0x286c2c7816f1475 0x16b434b86ef146e 0x1b2c1b784670b5e 0x28f60a485709437) (w 0x163c0b7871b1475 0x1a4c35686d49477 0x5dc005846304b2 0x185a12cc5f9008e))))))) (q (q (q (q (q (q (w 0xa4c0d081d10e62 0xa9c12c859107b2 0x96636580471476 0x220a153c0d31155) (w 0x1c6c1534a3b81a6 0x16b434b8a1b04b2 0xdbc23388370b5e 0xe3212cc74b09f2)) (q (w 0x1e340e74a1b883e 0x290633c827a947f 0xed2521c0630721 0x19cc36c47d18fa2) (w 0x8c1a64a4588da 0x9bc0f88178948f 0x8c1a683d70dda 0x29260e084670b1a))) (q (q (w 0x9b40bc8007133d 0xef435f86930506 0x11c52481f50c22 0x1a5c35584910382) (w 0xdd41b785af0b5a 0x9b606688588383 0x5a20e0c7270381 0xc39c873b0ee6)) (q (w 0x267e0698a188923 0x7ea50cc0b904c1 0x277c1de4a498106 0x9c2525c46113bf) (w 0x28144354a4d8496 0x293e1558837069e 0x163a4efc6bf13bd 0x293c4384a518c26)))) (q (q (q (w 0x277c3494a4f86de 0x16bc2d686970506 0x16bc2d68a4b06ea 0x265443d49df86ea) (w 0x68410885b10d52 0xaac52789df008e 0x1bf20e0c5ad0382 0x1c9c35549df8cea)) (q (w 0x7062d686970382 0xa525c4f708d9 0x3a439dc73b0e72 0x9640e0887e949f) (w 0xc4f287388383 0x1ce60a2856a84b3 0x12324f2c53d13d1 0xcbc23649e981c6))) (q (q (w 0x276438d888094a7 0x1d2c43a844f069e 0x44252ac1c110fe 0x1eac1804a5781d2) (w 0x2764388888094b3 0x295443a834f089e 0x113c2454a5b8382 0x297e35e870694bb)) (q (w 0x21a2530c0ed10e9 0x288c52f4a6381b2 0x9cc51888e70556 0x299614c88b09447) (w 0x68445e821714bd 0x288e51182ab0532 0x2992533c29910dd 0x11c2d88a2313ca))))) (q (q (q (q (w 0x21d24f2c34f0d2e 0x288c4f28a65941a 0xd3c0e08a5514b6 0x20dc2d880470d2e) (w 0x1d0406780028383 0x73c3c687418e86 0x27fc1fc837a8e87 0x23fa3c6c64d0cda)) (q (w 0x282c4e489e58a7a 0x27fc45b837b0802 0x1aac23e878d069e 0xdbc25d88ce93ff) (w 0x27fc3c688e0919f 0x2814460478d8d56 0x12ec3c688a71116 0x1aac1a786a7094e))) (q (q (w 0x24fc333478d94be 0x233c45f8a0511aa 0x222445788db141a 0x68410b8a5f0f1a) (w 0xaac15182990386 0x5ec34b834f0d56 0x20dc2d885ad008e 0x21ca0e1c6cb0382)) (q (w 0x13ac23a478d8382 0x233e28a83bc914f 0x24fe23b847507ae 0x70a4ffc527119d) (w 0x7400541c38e4e 0x288e0bb800a9417 0x2956245867b04fd 0x2c52dc34b0b21)))) (q (q (q (w 0x29560768a5494d3 0x269c4298a0510c5 0x269e1a782ab0e62 0x1cc444a8a0511f9) (w 0xd3c4d389a50556 0x1a4a44ac45b094e 0x268444a86ad126a 0xdbc1ba84a708b6)) (q (w 0x20dc2d780470d2e 0x29943c681c30382 0x26b20e0c34f106e 0x2256023837b0976) (w 0x29a0e0c1c110dd 0x129c4e349358106 0x239a44ac89506de 0x38c13f49a194aa))) (q (q (w 0x22541ba89a0934f 0x5ec1a780cb10d2 0x21bc38d878d106e 0x14f42b341c18382) (w 0x70614c81c08f1b 0xeb244ac34b08f5 0xd0423949a18682 0x222c29e8896935b)) (q (w 0xa8c0e0886c938f 0x7043a5887e8383 0x276c2c641c18386 0x70615681c08387) (w 0x18aa3a5c1f70c2d 0x13141bd4a6593ee 0x29ae22d849a898b 0xb2616482c70d25)))))) (q (q (q (q (q (w 0x29b62fe82d50dad 0x25161da89450fd9 0xa740d04a6f8a92 0x364428429d855e) (w 0x29c620f887a855f 0x2202539c41f0acd 0x291c2c74a758a7a 0x100426286aa94ef)) (q (w 0x1aaa262c9f30e1a 0xdea261c8f10986 0x85c14e4a798802 0xa7602384c3098a) (w 0x21144598a5511b9 0x1004355837b097e 0x68410b89f30e1a 0xaac023834f02f6))) (q (q (w 0x1a5c2d685b10382 0xe6430a858c897f 0x100435583bd06f6 0x1c1c38686c313fa) (w 0x12fc0cd828513e6 0x16bc2d680470d2e 0x28c446d42858b62 0x130e34b86aa897f)) (q (w 0x12b425b84bf11cd 0x23c445e834f0986 0x70414e8285109e 0x12fe34b85ad0b62) (w 0x12dc262c0d311b5 0x12fc14988ab0d56 0xa74142884f11e2 0x7042d885ad0d2e)))) (q (q (q (w 0xa4e30a8178850b 0x163a14ec3d90b1d 0x12fe30b89d313b6 0x21da2d6c32f08f5) (w 0xa1444087190382 0x16be00d83ac850b 0x199a4f9c45b08ed 0x2822518c66d07aa)) (q (w 0xdac2634a0980c6 0x19dc2d244c786ea 0x197253ec48b14f7 0x33442b4a7f8c36) (w 0x2a0e30d86f89503 0x175c542c5850b71 0xc3c0eb4a878d2e 0x20c09f430b8616))) (q (q (w 0x2a262a78496861f 0x2a2e230854b092d 0x1c22546c0ff0015 0x2a3e35283110aa2) (w 0x2a46031805d1049 0xb7e16f82ed03ad 0x1ee2549c32f0b25 0x100c32447b99032)) (q (w 0x1894313897c952b 0x2a6633b85a8952f 0x169254dc1850b55 0x10e42bf4a9d8ce2) (w 0x1be2550c521153f 0x10cc2be4aa38d5e 0x10cc2a7857c954b 0x152c2898578954f))))) (q (q (q (q (w 0x2aae1a785bc9553 0xe52556c4eb08f5 0x2ac60308aaf8846 0x2ace0bd834f0b71) (w 0x19b255aca990915 0x29aa55bc4450bd6 0x1c845474ab98946 0x174c2e488c4951f)) (q (w 0x2af62fc85929577 0x85c14480430341 0x2afe30286e68513 0x2a8a560c03d0b71) (w 0xcbc1ca4ac38c36 0x2b1e1ea857e958b 0x16e23a4c7490005 0x16142ea8ac98d42))) (q (q (w 0x2b3603083949597 0x2b3e47f822d1065 0x16aa568c3570915 0xc5c18a4ad386ae) (w 0xc5e1a78486862b 0x24ca56ac3730755 0x1408249338aa2 0x186c32c4105800e)) (q (w 0x17e435686ea95af 0x2074116884895b3 0x2b764fe870695b7 0x2b7e22285df0755) (w 0x2b86463822d1049 0x11d2571c61b0b55 0xb840eb4ae58a3a 0x16142d94ae785de)))) (q (q (q (w 0x2bae35786fa95d3 0x27f256fc37315bd 0x2bb638687090c72 0x231a577c5fb13cd) (w 0x164a578c5d30b9e 0x2bd63728af38d0e 0x1c2e385867f0e19 0x862386c0211229)) (q (w 0x12ac24f403f807e 0xb1e1638a188433 0xfd224fc4a913e5 0x1d1c00143f58a86) (w 0x1cf639e80028e8f 0x73a001c7450005 0x1e2c0e747458f12 0x73e3c781ce8f13))) (q (q (w 0xed23c5c7cd0769 0x1f4c1da478f8f9e 0x1f3e3ea83b48f9b 0x11621dac7d70769) (w 0x1f8c22c47d38fc2 0x11663ef84588fab 0x160a3ebc7f90b05 0x1fdc2c147df8ffa)) (q (w 0x1f8e3fd85828fc3 0x1aea2c1c7f50b05 0x205c3d446bb9036 0x1f0640b87c08f53) (w 0x1e2a3a2c8170e89 0x205c22c478b902e 0x160e40b858288b3 0x1cf23bac8190ee9)))))))) (q (q (q (q (q (q (q (w 0x20643c4473d9032 0x1e3e40c878e8f13 0x1dda3f0c8190fc1 0x20543c04777902a) (w 0x1eee40a87ba8f03 0x1f4a3e2c8150f89 0x20543eb47d3902a 0x1de640787788faf)) (q (w 0x1d523fac80f1019 0x203c3cd4755901e 0x1f1e40787c68f37 0x73a001c80f0005) (w 0x203c3e641cf901e 0x1dbe3f8876e8f9b 0x1f223dec7f10f79 0x1fc43ed47c98fe2))) (q (q (w 0x1fa63f887e88fb7 0x1d1a3f7c7f10fdd 0x1fc43e747478fe2 0x1ece3da87b28f9f) (w 0x1e1a3bec7b50ef9 0x1ed43b847878f6a 0x1e7e3da879e8ee3 0x1b723dac5d11561)) (q (w 0x11dc275868d157a 0x1a456f47f188f6 0x117c1a1800a8fef 0x1fe628e847508f6) (w 0x1fee22285eb1341 0x17ac22283450759 0x65c35185b88ffb 0x181c21f8664901b)))) (q (q (q (w 0x20562a983bc901f 0x7dc37448178a9a 0x11142fa83aa9033 0x226c1ab88a29037) (w 0x26861ac8a1c922b 0x2866244848d08ae 0x11e2558c4330ae9 0x186437d4abd865e)) (q (w 0x114c22889cc95bf 0x2be620f839495ef 0x1bb437481ef1305 0x6040c389ce83df) (w 0x273e35e87089307 0x2bee120823903ad 0x263a57ec0e51439 0x106c1da4aff8a72))) (q (q (w 0x1a2424e4b018822 0x2c1657d88229607 0x3dc583c0030ec1 0x2c26084827c81ef) (w 0x2c2e3e788050c05 0x394586c25504f9 0x2c46276846c961f 0x13b4589c5390ad5)) (q (w 0x2c5e34e89ce962b 0xc1618281cd0611 0xc2643783111101 0x9f258cc5550779) (w 0x1240df4b1b8cf6 0x2c7e0e787a4963b 0x2c4a3aec0030eb9 0x6142d44b1389e2))))) (q (q (q (q (w 0x2c8e1b489169643 0x1d1a4b0c52712c1 0x2b6437c4b25817a 0x19d413d4ad98cae) (w 0x2ca60c1827e964f 0x1be03f806f0155 0x15c2595c717139d 0x3a457e4b2d8836)) (q (w 0x2cbe031811095fb 0x2082598c61b0cad 0x1e8416d4b3382aa 0x2cde15b8b358e8a) (w 0xc1c59cc1cf0f5d 0x1b5259ec2b31677 0xcb259bc6dd166e 0x129423a4b3f85f6))) (q (q (w 0x2d0e35986d89683 0x1d1c3bd4b4585a2 0x1a743874b4782d6 0x2a360808a8c9693) (w 0x2d2e10082030df5 0x2d3610082030dfd 0x2d2a5a7c71712c5 0x2c9e10081ff164e)) (q (w 0x8cc5a8c7450f29 0x10ac3c587d896a7 0x2d5617e827a8fb3 0x2d5e350836f092d) (w 0x126a5aac25316a9 0x27225acc45b094a 0x5845264b5b8e26 0x2d763898b16949b)))) (q (q (q (w 0xa025afc6790b51 0x9ea5b0c20103fe 0x77436e4b638402 0x1e763de879c96cb) (w 0x16a2070c75d01c1 0x18c447b475d8066 0xbac174886696cf 0x1d76018875c96d3)) (q (w 0x2b225b5c2fb04f5 0x19b2564c5df06de 0x10343e84b6d8c62 0x22ec39588b696df) (w 0x30405e850c96e3 0x1f443e68a1d0fce 0x2dd618086fa96e7 0x1ba25a0c45b1681))) (q (q (w 0x2de61388b778d16 0x1adc37e4b7b85d6 0x1c5c39588fe96fb 0x23f438f890296ff) (w 0x18c43854b7f96fe 0x2e0e1b785b29703 0x11e25c2c6310bbe 0x18c1c94b8788b6)) (q (w 0x15bc1f486f89713 0x10341c94b8b8a7e 0x2e3e05780e0971b 0xa2a5c8c4210729) (w 0x13c52b4b938336 0x2e5e00981ba972b 0x25625b2c1df16c9 0xcb25ccc45b094a)))))) (q (q (q (q (q (w 0x14d424c4b9b8e3e 0x18aa5cec0e3069e 0x14fc37e4b9f9016 0x2e8e35b86fa9743) (w 0x2e96439852b10a1 0x2e9e23b83d70a61 0x20c25d4c60d12c5 0x243a418c81f0a56)) (q (w 0x28a25d5c3c1078a 0x1ac436c4bad83d2 0x18d40cd85b4975f 0x2ec618a87088337) (w 0x11b25d9c45b0941 0xc345764bb588a2 0xc3456e4bb78e3e 0x2b7638f82430476))) (q (q (w 0x28c25dcc1850375 0x18c456e85df0c62 0x116c5ab4bbb8e3e 0x186437c4b57894a) (w 0x2efe31983bc977b 0x2f06217843b0779 0x1f3a5e1c6c10dcd 0x1f425e2c53f0a72)) (q (w 0x2c425e3c53f0a72 0x129c23a4b1188a2 0x18bc32c4bc988b6 0x90c11d81d69797) (w 0x38c1a784a0979b 0x2f461b483bc979f 0x16e42d9821b0341 0x19c22383aa97a7)))) (q (q (q (w 0xeac00e83a297ab 0x2f6610e864697af 0x12625edcb171392 0x2a5eec3710202) (w 0x21409f4bdf88c6 0x2f8e1fe864897c3 0x2e425f2c7cb06cd 0xfac2b74b9180be)) (q (w 0x28aa5f3c40d071a 0x1ef44024a2b8d5a 0x545f4c601066e 0x1240e34beb83d2) (w 0x2fbe0d381c697db 0x2bf45f8c18d04fd 0x2fce3c88a3f0e8e 0x2fd61f483e50b49))) (q (q (w 0x2e125fbc555092d 0x18642d34b858d3a 0x1b6435686710e1e 0x16cc14285b497f3) (w 0xdf2142c6950dde 0x143c1de4bfb8806 0x4925ffc51b17fb 0x1d145134c01816a)) (q (w 0x524210856e944f 0x2a400c808a9807 0x22c0554019814e 0x10b42be408b80ea) (w 0x301e200837e980b 0x297a604c0690015 0x147423d4c0b8d3e 0x1a6c3188adc981b))))) (q (q (q (q (w 0x2b0601d8ac0981f 0x126a608c6070cdd 0x16c40d14c1381fa 0x297a2d8c0470436) (w 0x109432f4c158e2e 0x126c200837c982f 0x18741a985a49833 0x307630d86fe9837)) (q (w 0x307e44385c7111d 0x2412610c6810b21 0x5cc2c74a999532 0x17344484c238c12) (w 0x309e2c58478984b 0x7062d981c10b69 0x1632614c5850b1d 0x1272615c5d70b0a))) (q (q (w 0xd0423d4c2d88b6 0xbc42958942985f 0x186411186589863 0x107620e86009867) (w 0x1a5c2eb85850381 0x30de0768488986b 0x1d2261cc6210df1 0x286461dc0e701d6)) (q (w 0xfda61ec7d1076a 0x18841a883f587ea 0x30fe197847287ef 0x26b2620c695139d) (w 0x12d461749ad896a 0x260625189809887 0x1bb2557c05f155d 0x11143374c458a3a)))) (q (q (q (w 0x13bc29b856a988f 0x312e222857c9893 0x16143494c4d8956 0x31463998578989f) (w 0x15d2629c4b908e9 0x11ea62ac4450956 0xdac2d94c578686 0x316e34d863d18b3)) (q (w 0x317634d86310e09 0x18dc62fc5530e15 0x318e350849c98c3 0x1bb2632c1f502f1) (w 0x1a844ac4c6785e2 0x31a617886e892b3 0x1b9a635c52b0dd5 0x31b630986bd05de))) (q (q (w 0x15f2637c77702d1 0x100424e4c71886a 0x18443764c738936 0x310263bc52118eb) (w 0x12dc5724c418e22 0x11d41eb847698f3 0x2e9e5d3847498f7 0x1aaa63ec24d0cf9)) (q (w 0x130a2eec6970bba 0x5642bd44c38bae 0x125c022849a98ff 0xdde1bb84989903) (w 0x1a64256872f0d55 0x3216302858e9907 0x1aaa137c26f0b1d 0x24b460686830b0e))))))) (q (q (q (q (q (q (w 0x17c0884c7998f2 0x1c145ec8708990f 0x452644c69517b3 0x10bc1d64c8b8656) (w 0x323e16086e8991b 0x324633f86891901 0x15e2563cac70dd9 0x310a649c72d02ba)) (q (w 0x10e42bb4c958a3e 0x326619e83a4992f 0x186c5754c9b8872 0x327e123866e993b) (w 0x259610c89650779 0x2f0a650c45f08e9 0x84c3354bc38c0a 0xdde07d83768427))) (q (q (w 0x25923fec0710ff9 0x1a407d83711936 0x326e0fc861692cb 0x1642651c45f135d) (w 0x152c4c84ca58b0a 0x32a60248114994f 0x32ae2a686c309d1 0x32b61fd83fd0e15)) (q (w 0xf5423986890dc9 0x11846404caf87a2 0x32ce34b8c4e9963 0x2afa4acc46312b1) (w 0x19b265ac6bd05ee 0x18ec3334cb7885e 0x32ee1be84969973 0x30ba656ccad0cd5)))) (q (q (q (w 0x118424d4c2f897a 0x32fe346858c997b 0x1a342c88c650b19 0x330622283ac98cb) (w 0x1af430287130dc9 0x331628e84729987 0x331e28e87151261 0x64a535c6a514d5)) (q (w 0x7cc0bc4cc98f02 0x2e162c28b8483e7 0x2f7a665c92b04fd 0x1a8424c849b06f2) (w 0x8f611a823c97bf 0xeb4201803d06fd 0x1a6c2d94ccd8746 0x16dc350837a999f))) (q (q (w 0x13441da4cd18b6a 0x1a845cc4cd3879a 0x96e351825a9733 0x335617e82ff12f9) (w 0x276a66bc4b70d55 0x1a1c2c7858d03e2 0x1c8c30289770dca 0x336e2c2880c99b3)) (q (w 0x105c36a83c70719 0x4342b74cdd8bf6 0x170c60d4cdf8726 0x31c06d87489837) (w 0x291627c8a4499c3 0x329e2888461194d 0x338e21684390779 0x33962e385cd11e5))))) (q (q (q (q (w 0x9f2605c3151815 0x75a673c0ed1256 0x1ba437281f7057e 0x4c3a48cd2857f) (w 0x334e13586d90dae 0x2fde34e846117ed 0x1b624d2c6af1349 0xdbc5424ce985aa)) (q (w 0x16fc57885c911e6 0x33ae30a8592950b 0x5a266dc5db19b5 0x1d1c3bb80f11652) (w 0x1b72676c791147e 0x33be16a826b03ca 0x3c413f80350915 0x33ce1f2836499e3))) (q (q (w 0x122267ac4eb136d 0x5cc528495b92b6 0x116c25289ae99ef 0x18c434d8a5e99f3) (w 0x2e0e2c28b8299f7 0x1c2a67ec3c90719 0x340630c8cff8a6a 0x1c3c681c6890941)) (q (w 0x1abc29e86f89a0b 0x342634d87089a0f 0x33462db83f919a1 0x26ba685c3830acd) (w 0x100c1bd4d0d897a 0x195a688c5b51a1f 0xd0423c4d138c32 0x2036688880c9a2b)))) (q (q (q (w 0x333265bc637196d 0x3b46654d178682 0x346e3d983b49a33 0x24924bac4c112e9) (w 0x52c2b74d1d8e52 0x2cb627b8b2c9a3f 0x11e2690c713157d 0x18e45734d238d12)) (q (w 0x349e1fd857e9a4b 0x1432694c6b50cf9 0x12d42bf4d2b8786 0x19cc4ec4d2d888a) (w 0x15ba697cb8b07ca 0x17a43554d318816 0x256607c89589a67 0x2b92563c521158d))) (q (q (w 0x1c2269ac45b0946 0x147c23a4d378d5a 0xf7e1ef8c9a9a73 0x33ea636c71718d9) (w 0x12f46514c9b8e26 0x2566259895899f7 0x1fda3fdc4b50ff5 0x1a5c0e047f78982)) (q (w 0x32be1e98cae8383 0x32d23fec4c10ff9 0x14544934cb58e26 0x1fe625a87f8924f) (w 0x2a124b2c4b312c9 0x1a6c5dd4a858b9e 0x2f6e34e8bda9777 0x16ea1fbc54307ed)))))) (q (q (q (q (q (w 0x33622dbc5b70d02 0x140c5d545bb8bd2 0xfde20783f69757 0x336627684f70769) (w 0x309a592c0c91649 0x1ba43768b790d12 0xbde17b852b16f3 0x20fa60fcabb183d)) (q (w 0x19f24e5ca911396 0x13c0dd4a918fbe 0x1c544e44c27830e 0x34f6076890c9a77) (w 0x291a1ecc3d90dd9 0x39c2454a4787ae 0x35061ab8d3f88ae 0x350e15982b504f5))) (q (q (w 0x804520ca410b4d 0xd5c2d24d458406 0xe342268abc9a8f 0x39c2444abd890e) (w 0x147c0ac857e81cf 0x352639a8445096a 0x151a6a5c35d1399 0x12826a6c78f0fda)) (q (w 0x11b26a7c69d08c2 0x9646a8c3b509e6 0x95413f4d538e92 0x28842364d5581de) (w 0x1d6c06e4d578a06 0x76c0b540dd8e76 0x34c0608b469ab3 0x6f40dd81db01a2)))) (q (q (q (w 0x29d443a4b4780c6 0x1a0c29a870914eb 0x51c4284d5b8d12 0x10844634d5d9042) (w 0x349c2bc4d5f884a 0x1a742a884a09a4f 0x10fc291857a9ac3 0x134c26c85669ac7)) (q (w 0x7fc104865c9acb 0x30e63398c389acf 0x2c2a6b4c4a31989 0x35ae32b865d03be) (w 0x3d23eac4d90fa9 0x3d613e827b0062 0x35b601c803d0931 0x35be350836f1515))) (q (q (w 0x35c635a85410df1 0xd92494c9290df5 0x150c4be4d738f96 0x10d41de4d758a82) (w 0x1b926bcc4411aef 0x1a3423c4d7b8c26 0x15bc1e1856a9afb 0x360626f85589aff)) (q (w 0x360e3a387850321 0x34ac6c2c7cd0fcd 0x361e26f855a9a57 0x16d25c1c5d91705) (w 0x36262c281970bb6 0x362e0fa81eb0cd1 0x19723a6c73b0e99 0x5541964d8d883e))))) (q (q (q (q (w 0x364633c85a69b1f 0x36560c28d9384fe 0x2782636cc6d0619 0x126a6cbc18b05fe) (w 0x366623186a501fe 0x30521ecc3d707b1 0x32c42d4d259a4a 0x15fa6cec0d31b37)) (q (w 0x4fa6cfc15d095e 0x29aa0fbc1f903ee 0x1f9428440fd81fa 0x135e26b8a6b8f16) (w 0x124613580130921 0x1b457d80810145 0x368e0ba85949b43 0x188437c83e70cad))) (q (q (w 0x150c1a884869b4b 0xd6467087de9b4f 0xde42dc4da986ae 0x26c26d5c6a10332) (w 0x2bc06e49b18966 0x14ec29b87d081bb 0x36be101862a9b5b 0x11ea6d8c3150e1d)) (q (w 0x2aaa6d9c343097a 0x3b413e4aab82f6 0x5ec2de4db5849a 0x36263518d889b6f) (w 0x16ca6dcc5d50b69 0xd926ddc5b5008e 0x1f426dec7d10f8a 0x167c13d4dbf8fae)))) (q (q (q (w 0x37060c289e08b3f 0x25f2549c1611525 0x6140de4dc38bfa 0x371e37b82809b8b) (w 0x1c1a6e4c3570719 0xd3c2db4dcb8d36 0x373e0318ac49b9b 0x27a26b9c7491ae5)) (q (w 0x28ba4f4c28b069e 0x163a6e8c27f0cf6 0x115c33e41c38386 0x37563eb867c9ba7) (w 0x30526ebc0ef0911 0x147c2bd4c158d36 0x277e4ef827a9bb3 0x376e0768b1b145d))) (q (q (w 0x2f1a6b4c45b1ad1 0x1d243e54ddd943a 0x25b26f0c3631bbf 0xd5c54c496d8e7a) (w 0x1d363a680649533 0x2ad61b080f11569 0x378e35884f30da9 0x2d7e0c28b5f04f5)) (q (w 0x6fa6f2c1850501 0x31c39f4de780c6 0x37ae35786d69bd3 0xd5c2e18cdf0919) (w 0x13bc54b4cdf883e 0x241433b8d469bdb 0x37c620f878c9bdf 0xdf26f9c4170cbd))))))))) (q (q (q (q (q (q (q (q (w 0x2fc5f94df58082 0x2fc4e64df7819e 0x37ee127826a9bf3 0x2d4a6fec7c506cd) (w 0x189437c4b5596aa 0x1efc19c4dff8a7e 0x15044e64e018e92 0x38162798bb49c07)) (q (w 0x10541ca83c70ae1 0xed43b8814e9c0f 0x382e310865c9c13 0x6f2706c0630729) (w 0x60c50e4e0f840a 0x1a845c14e11947e 0x1ac426886d49707 0x15bc2778b009c27))) (q (q (w 0xb3c36b4e158ad6 0x188c51f4e178d66 0x386e0ee897c9c33 0x387632e81df0cad) (w 0xaf239cc5010e71 0xac6e84e1f8232 0x1dfa710c0ed005a 0xf0c32b4e238f12)) (q (w 0x642712c5fb0daa 0x17ec32b4e239c46 0x355a714cb011c4f 0x14946334e2b889e) (w 0x5ec1404e2d8e5a 0x38c62758df09c5f 0x2a0c719c6710b4d 0x83432e4e358c36)))) (q (q (q (w 0x38e60788a1c9c6f 0x169a55ac18d1569 0x9aa71dc205041a 0x3d271ec9e10356) (w 0x7a432f40f5960e 0x38fe06d8a1c960f 0xb4720c0350379 0xf9c32e4e4386ca)) (q (w 0xcc06e4e4587e2 0x391e227890d090e 0x122a724c017037d 0x3c43a44e4b87d6) (w 0x393e38a89ce9c9b 0x122a728c25908d9 0x394e61d874906c2 0xed419b84d11769))) (q (q (w 0xcdc6a84e558f7e 0x135433e4d518f7e 0x39661f68aa29caf 0x142a72dc543090e) (w 0x8140dc4e5d8766 0x398667984869cbf 0x1d24245804f1c81 0x13cc5d74e639876)) (q (w 0x399e2688b729ccb 0x6ec0df81ff0325 0x39ae29183bc9cd3 0x1740df4e6d8a26) (w 0x39be01a81ba80bb 0x39c6075804f0916 0x22f2739c7ab060d 0x32d642b88b7196a))))) (q (q (q (q (w 0x5ac0de81c90325 0x21da73ace691ab2 0xa344594e778e5a 0x39ee146886e9cf3) (w 0x39fe4868e7d81da 0x39c2740c15910ed 0x1df473187491ab2 0x7840ee81be9cc7)) (q (w 0x390a741c6b305b6 0x1de41b08e711ab2 0x1f2c3d087a50e76 0x35640dd47799cc6) (w 0x35cc3bd81851b8a 0x293473847a58e8e 0x1bdc6c84a4d99e2 0x35cc0c2828104fe))) (q (q (w 0x140c5b48d91949a 0x13442a38e7b076a 0x398c3f9848b07d6 0xed2721c44f04c6) (w 0x13447218e0d0786 0x122c1f580cd08d6 0x98c06880c11cc6 0x364473d4e43889e)) (q (w 0xf242a389eb16d2 0x122c1f583370762 0x98c73187f30f7e 0xed26c8c44f08da) (w 0x78c04f4e718a82 0x94c3c88229037e 0x39c42a384db0cfa 0x53c73a817d011a)))) (q (q (q (w 0x1d5c3b4877f0ef6 0x1f7c39e8747168e 0xcc41c183590222 0x11b46c8806306ae) (w 0x122c1f580cd1c86 0x3440608e630fe6 0x6f20f1c44f04c6 0x1c2a1c1c1bb1ab2)) (q (w 0x1c5c65a8b479a26 0xc2414688bd1176 0x169c1068306996b 0xa0413f867904a6) (w 0x1cf46b987ab030a 0x122c5b48cb5149a 0x1b740878e82949b 0xf2452685710daa))) (q (q (w 0x122c19b87790782 0x1de61318e630f7e 0x1de4526c3310769 0x14f429b8cd908da) (w 0x122c1f58e6303c6 0x33406880c11cfa 0x98c2278e7f0a6a 0x441c3825883c7)) (q (w 0x78e0f1886a8ef3 0xc1a5b4c6751aad 0x1eac3d382db0392 0xb7265ac73d0e8e) (w 0x344e0ee8b1f963e 0xed20f1c1e31469 0x15042a186af1c56 0x132421683bc9ab3)))))) (q (q (q (q (q (w 0x15ec2bc86110d7e 0x149471682f10dd2 0x9626c8c1590e5a 0x18142254e438782) (w 0x28941454ac7958e 0x1ba4196867f03de 0x11141d14a258e5a 0x15341de4e638bbe)) (q (w 0xcd41a889cc9ceb 0x10a611684289cf7 0x39f611586030cad 0x226273fc2a110d9) (w 0x28fa741c2a1052e 0xa4445e4cc99992 0x39260088e488523 0x20da742c3ed1b79))) (q (q (w 0x3a264368e878542 0x52c30188030ed9 0x67c2dc476d8cae 0xfb473e865c833f) (w 0x2e5e0078b969007 0x6fa73ec0d70e7d 0x213a745c00f0026 0xa3445d42918522)) (q (w 0x3a3e0f18e869d1b 0x20da748c225147d 0x9e44c74e9383c6 0x1dec19883831cf6) (w 0x113c24380330e8e 0x3a3c436498f921a 0x3a5635a83b49d1f 0x3a5e37f86fd07da)))) (q (q (q (w 0x37a274cc1df037d 0x243422784870066 0x36a46944de981b6 0x31c22783311cf6) (w 0x11142f583a29a53 0x263a74ec4c11d37 0x263e2278487070e 0x22da512cb771449)) (q (w 0xd5c7344b77852e 0x2843a64e9f870e 0x7740f381bf1d43 0x2340b1826b03cf) (w 0x370417f82fd147e 0xcdc1d783c11ae6 0x1d6467087bf1a52 0x93406380db143a))) (q (q (w 0x3a8e17e8b7c9a53 0x3a9612681631239 0x1f7c33e86ad0dd1 0xb740ee81b9030a) (w 0x3a8c752826b0596 0x534694846d09d6 0x1dac3d18de9049a 0x36c0638ce1143a)) (q (w 0xcc0f1872d01b2 0x1b2c486844f090e 0x28fa753c8771d1e 0x3aa648582d505fe) (w 0x3a8c752826b10fe 0x93407780db143a 0xcc7538e8f1bd2 0x78c227890d090e))))) (q (q (q (q (w 0x39f60578e7c9d4f 0x1e3c3c189071cd1 0x13dc079875f0ec2 0x54009846d1622) (w 0xcc73e8e47001e 0x2434057844f090e 0x159c4c78e428ebf 0xcc06e84fb08da)) (q (w 0x2434057844f090e 0x20446d747838ebe 0x1adc3c987cf0456 0x1bfc37e8e9707da) (w 0x2d3413c818509ee 0x3a2c0dd846d1622 0x1e0c00780150026 0x121c48681e30ebe))) (q (q (w 0x1bf23afcea7089e 0x6e23c1c6b70566 0x263e13c82dd03ba 0x18ac27b8df11ae5) (w 0x1bfc74b817d07da 0x3aa44c78dc113c2 0x1e8c7518ea504d6 0x36c6708a1d1026)) (q (w 0x3646f4824d01de 0x121c01981e30ebe 0x1d7e753890d089e 0x196a4c7ce8d1151) (w 0x2c4611381bd0412 0x17543188585199d 0x390e14b884c9b5f 0xd5c6df4e7d9176)))) (q (q (q (w 0x109c0504e8d86a2 0x1960de865900ca 0xa2a050c7e30cf9 0xbc442b4e978d3e) (w 0x3aa614b88bc9d4f 0x89c51f4eab909e 0xf343014ead8456 0x140c27987d08c07)) (q (w 0x8a61148e909d5f 0x3a4630285eb0b29 0x8a40ff874d0375 0x37ea758ca1d147e) (w 0xa5c41d4dfb859e 0x3a0c41b4eb3851a 0x39761d78e5c9d6b 0x109e213809d0465))) (q (q (w 0x109e21384290cad 0x6e2214cea10379 0x6e2750c9831d62 0x1aec0ee867d0b42) (w 0x1e8c75082d505ba 0x78c6f44eb7943a 0x3ae6057873e9bd3 0x3aee04e86570465)) (q (w 0xd5c1da87870325 0x78c75a478786a2 0x6b41ca4de99bd2 0x5f451f4ebd93c2) (w 0xebc72e8e509d7f 0x3b0615b86ba9ca3 0xbc44344ec389aa 0x350c75681b89d8b))))))) (q (q (q (q (q (q (w 0x3b260be81b89d8f 0x1aec1e182bb1d79 0x1fac23584d50a16 0x8040de4ebd81b2) (w 0x1ae4676817d13c2 0x11b41c38331076a 0x93422781631d7a 0xe1c0df4ebd86a2)) (q (w 0x3b0c16e846d03ba 0x113c75e826b056e 0x11b21c3c0d9049a 0xe1c75786b1149a) (w 0x113c1268da90cfa 0x28743a483510f46 0xe1e07780f101b6 0x29363a487eb1ca1))) (q (q (w 0x10a2032c07d00c9 0x194728c3cf0786 0x1d243ee8207041a 0x1cf43a78a1d0ea6) (w 0x19f42ce80649d7b 0x33b404682bb1ca2 0x1d4c3a487dd1d7a 0x1cf43a78a1d0eb2)) (q (w 0x109a032cd73030a 0xf0c75d442780fa 0x19f42ce8427079e 0x6cc676808d0576) (w 0x1f7430180651a8a 0x1d643a98749100e 0x5346b981850f32 0x232032ca1d0ed6)))) (q (q (q (w 0x167432b43cf8416 0x27415d82330cfa 0x10a46a281b319da 0x9641e083c90796) (w 0x58c0a6806508da 0x6143cc876b049a 0x29346b98dc1079e 0x28743ac844f01b2)) (q (w 0x7746a18eb080cb 0x61403281b904d6 0x113c1268a4d1ae6 0x3afc214406581b2) (w 0xfbc33e807d0d66 0x35cc67987e3075e 0x1d4c3a487cb0e8e 0xf2436e409d943a))) (q (q (w 0x3abc6a9846d0797 0x80451f43cf943a 0x19f40d586b313c2 0xf3c1ae87e3013a) (w 0x113c126816304d2 0x109e06c8747143a 0xb547588ea10139 0x534213826b059e)) (q (w 0x28743b5844f049a 0x36c1c3806501b2 0x19607880ef03c6 0x27613d82bb0cf9) (w 0x113c24380651d1d 0x1966f4875f121a 0x11b21c3c6750da9 0x338466c44279a16))))) (q (q (q (q (w 0x121c019842706a2 0x347a213c44f121a 0x278403e81ad013e 0x3b0c15d81cb04d6) (w 0x3ae4126867d0d76 0x241c1f283ef0fc6 0x28743b587530e8e 0xfbe2438033015e)) (q (w 0x1aec76182bb1c79 0x1f8c75c824d0cfa 0x1d1c66c890707de 0x13dc05780db19c2) (w 0x121c01980d909da 0x21621f7c90d089e 0x180e7488abf05e2 0x36c12c83c10acd))) (q (q (w 0xcc1f7846d015e 0x109c486844f090e 0xfbe0f1875f00ca 0x33841f283c11aa1) (w 0x13e4236856701b6 0x121c019842707de 0xfbe032844f121a 0x22ac4548cc31149)) (q (w 0xa464a68290884f 0x263c1488eb31131 0x109e74384268523 0xf941f6876d0add) (w 0x8ac1168af91b7a 0x121c1488185084e 0x3c00981bf0376 0x78c2278e470002)))) (q (q (q (w 0xfbc23584f709da 0x19427d84f909d6 0x5475c40018ebe 0x51c3a642918066) (w 0xebc1e087a50ad2 0x391c1488d0b04b2 0x11b424380150066 0x78c227890d015e)) (q (w 0x600083ef00ca 0x19619883591cf5 0x39ba148c4c11895 0xa40dd43ef805a) (w 0xfbe1f7848b0062 0x20d2213cb771091 0xf2432f474f9b22 0x7e00f81f28ea7))) (q (q (w 0x7ce58087530769 0x2caa3a9c3c91615 0x23c23acc69f0622 0x252a3afc7170e5a) (w 0x1a7c75388570a4a 0x21dc1848eab1656 0x14d406c8e7d0ebe 0x1e9638b8a748edb)) (q (w 0xc24595869f10dd 0x1db443f853514ea 0x1db600081e308fa 0x21ba3a7c74f1089) (w 0x3643a787dd852e 0x78c23e84670d4e 0x1db4000853d0a6a 0x6146b9474f90fe)))))) (q (q (q (q (q (w 0x834316476d84fe 0x1f8c0c28dc10b56 0x136c72a867d1b52 0x113c12683b30762) (w 0xaec35d48a99026 0x27842d587df0cfa 0x3b0433e490d849a 0x6140d687df04d6)) (q (w 0xfc45268393121a 0x9342a383eb07ce 0x27b4135490d8fe6 0x16ac30f83071a86) (w 0x165c0c28dc10bee 0xe046d485810fc6 0x22a472a867d0c9a 0x24341d983b109b6))) (q (q (w 0x1ebc3a38ce101b2 0x93419780c70006 0x1adc15e494b889e 0x58c134891d05fa) (w 0x1bdc2d5491d849a 0x79a4c7c1851b82 0xadc16e81c9011a 0x2364c787df0cfa)) (q (w 0xcc41e0891d04d6 0x15042a18119076a 0x9340a6894b1a52 0x1d9c67080d9089e) (w 0xc3b2873b0f42 0x79e063873d0eae 0x338406c844f1219 0x1bd4548490d818e)))) (q (q (q (w 0x252e13f827d030a 0x252c242838d0119 0x53408c891d04d6 0x142c72e83c3121a) (w 0x1a9c0f3846d09a2 0x1d9c67087eb01b2 0xc3b2873b0f42 0x4063873d0eae)) (q (w 0x113c1268cf101b6 0x1db2046c1e30e9e 0x180c43d41e7890a 0x180e3188dca8a17) (w 0x196c5bf850b10fd 0x9ac4f081610356 0x73415b82bb0c5e 0x1f7c33e86ad0d76))) (q (q (w 0x52a15bc813049a 0x18b4596865f045a 0x6146e085ab041a 0xf041e481e7056e) (w 0x3364236832f0662 0x14ec29e85371b5a 0x28744098767011a 0x3640638ce10e76)) (q (w 0x33c406d800103c6 0x2363a7844f049a 0x16aa0f3ce450c01 0x3a7c24542b78302) (w 0x1b6c1e482590e7e 0x1dfc132867508d6 0x113c13383ef0e7a 0x392a132c0c701b6))))) (q (q (q (q (w 0xfbc50e8eaf0e7e 0x142e06380db089e 0x113c133826508da 0x36a426d867c84cb) (w 0x36c39f848b00ca 0x36e2032c44f018e 0x196e34d85850c62 0x1aee34f83110e11)) (q (w 0x9a41678eb71ae5 0xec439f83cf0916 0x35640328337075e 0x36c06c8ce10f7e) (w 0x1962278265018e 0x1aec384869b1169 0x180436e43cf8612 0x201433e86b31d5a))) (q (q (w 0x1edc3de87bb0b06 0xe4c0de85ab066e 0xfc424580290062 0x36c6a683eb07ce) (w 0xfbc134816308d6 0x26dc73283cb089e 0x11ac03283ef04d2 0x4046844f04ca)) (q (w 0x280c30046db83c6 0x1f3c1ac8053100a 0x14dc36e83c913ce 0x58c13486db0a76) (w 0x36c235806507de 0x113c0f18001011a 0xfac079848a80cb 0x338400183b50ec2)))) (q (q (q (w 0x3ce06380db089e 0xfbe1ac80530721 0x1b6e30087d71001 0x18040c3836115c5) (w 0x1abc33e86d70fae 0x1e3c40287ed0a8e 0x13e42278eaf0f9e 0x1b5a39fc50309a2)) (q (w 0x1aea36dc67d0db6 0xf3a3a7c8b30e3e 0x1b6c356874f0e3a 0xc1470f43cf884e) (w 0x1f5c3d68763147e 0x195c11386cd0cfa 0x3aac0de85ab079e 0x150c24580290062))) (q (q (w 0x1cfc1f583e707e2 0x142c0b1826901e6 0x11b427c84d10a06 0x78c063826500ca) (w 0x23406c80010a6a 0x8042144065889e 0x1f4676817d13c2 0x1cec3a8824d02c6)) (q (w 0x3cc368826a81e7 0x2a6c3ef867d0d66 0xfcc1f8838d029a 0x140c75783eb07ce) (w 0x338406c84f908d6 0x31c39d8767143a 0x36c227824d19e2 0x6141348ec681e7)))))))) (q (q (q (q (q (q (q (w 0x22a433e87df1cca 0x31c50e874709b6 0x33c46708d5901b6 0x1e420a6c44f049a) (w 0x9a416782291d92 0x15c467786dd0296 0xed42a383c10792 0x1b72114c7f3049a)) (q (w 0x9ac0b181b303ce 0x6e20d9c3af049a 0x1e440be89e10402 0x1acc0d9826905aa) (w 0xe4c54d87df0cfa 0xfac1f383f1066e 0x11b40a68229075e 0x201c6ac876701e6))) (q (q (w 0x1cec3a38a1d0f7e 0x40f180c719c2 0x33c406d808d01b2 0x6032844f049a) (w 0x196378861b0141 0x1aea046c7bd0ef5 0x28645588990d7a 0x282079c6870b19)) (q (w 0x1632050c8ab0e2e 0x3bc586414d8baa 0x79e30981788367 0x186433c8b6b0e15) (w 0x8a60c28a9b0b52 0x99629085110779 0x5321e7c17b0cb5 0x2534436414d8b0a)))) (q (q (q (w 0x109e129867c87e7 0x19f204ec2530139 0x89c32f442984ea 0x3a2226dc6570c5e) (w 0x60d481e30002 0x109a0f1c9eb10fd 0x252441b44278d66 0x1b36756865c8a17)) (q (w 0x2baa368c0290379 0x353236dc209040a 0x1a7c5d846f199aa 0x1d3e1268cf08e7f) (w 0x1d4603b85f51981 0x3a4a3abce8110a1 0x21aa3b0ca37053e 0x63b082a90002))) (q (q (w 0x17b40b686090b29 0x1a7c18a8aec8ec3 0x1fb614f886c8edb 0x119c4508d91133d) (w 0x34c41e48a981a6 0x19d4135490d9132 0x25262ed8ca4923b 0x228642280d31141)) (q (w 0x206a48ec91d0db1 0x122a40dc4c100ee 0x13043a8494b86b2 0x212406988a48ea3) (w 0x20d406c883a931f 0x3c44a549ed933e 0x26364c688509297 0x4424a4c16f1291))))) (q (q (q (q (w 0x8fc0eb404b8096 0x100c3824a4d846e 0x1562571c37f0802 0x2c364e78a5f080e) (w 0x1bb2595c4f910fd 0x2a0441e4b7783e2 0x2ec6146886c9503 0xf541d34c4b90de)) (q (w 0x342e35884dc994b 0x17d622285f50cd9 0x11b268fc29510dd 0x187c32e4d299d5e) (w 0x356610281909aa3 0x1d22006c00d0e91 0x1bea6d4c0c101a2 0xf0c1ca4db98c46))) (q (q (w 0x387e0f2826a9bd3 0x24942f6860501e5 0x29663c48a5881e7 0x38f642680f31091) (w 0xe32722cae712ed 0xaa441b43c38786 0x179468885b89c8f 0x344654a85b48bcb)) (q (w 0x20da725c28f10d9 0x5457c4e51819a 0xcfc1d24e55801e 0x39444284e5d8872) (w 0x39be0f48b349ca3 0x443e4e7b841a 0x3a060b68a509cfb 0x19aa743c6350b69)))) (q (q (q (w 0xf141c64e8f8c76 0x2a7630d8a9c9d27 0x3a7e30285ed0b1d 0x163a750c61303ad) (w 0x36a41da4a399472 0x3ace30d8d469d63 0x370a75bc53d1215 0x3aee3588dc38bf6)) (q (w 0xbc442a4ebd8db2 0x3afe10486fa90ab 0x1652760cd671b05 0x3a7a761c607067a) (w 0x28cc7434ec78b0a 0x3b2634386c103ae 0xdfa765c36d0779 0x3b361d483ad07f2))) (q (q (w 0x16a2767c6190b6d 0x5ec13f4ed18056 0x3b561028b3c9da7 0x3b666da8ed784fe) (w 0x3b6e0a484250ae1 0x15fa730ce610acd 0x10ec3374edd887e 0x1241a783a69dbf)) (q (w 0x179634b85e49dc3 0x3b3a6a5c3611a95 0x1ad45414ecf869e 0xb2c09f4ee38a82) (w 0x8d611a81ee9dcb 0x10cc773c43f0779 0x7065de81c09dd3 0xe525dec1671d49)))))) (q (q (q (q (q (w 0xab441b4ea5882a 0x3bb62eb88b49dd7 0x1c22777c4211599 0x18fc3834ef198da) (w 0xbc44308ae7061a 0x280a779c6bd05de 0x101c4e74ef580c2 0x21b277bc6bd0e0e)) (q (w 0x343c5e94ef985d6 0x28b60a48a2c9a1f 0x34c151c2a310d9 0x34f44374efb9dd6) (w 0x258c306830c9dfb 0x18cc3364eff9936 0x39f677d8e7c9e03 0x276c1a682ef07b1))) (q (q (w 0x17542c6858f0046 0x21f24edc5850c0a 0x79c2c84f039df6 0x5dc2c841e78b1a) (w 0x10c2dc4f05868a 0x3c261ec834c9e0f 0x27c44b14f0b82ee 0xef4217866e9e1b)) (q (w 0x163435f8bcd067a 0x181455f8bc31e1f 0x98c4ed85bf0b0a 0x2652788c4671cfa) (w 0x2652789cae70c6a 0x2f0c5e649958b7e 0x2f3431a89949e2b 0x3c441708ae7132b)))) (q (q (q (w 0x173c4b84f119cfa 0x2bc44434f1790f6 0x21ec2e7886a9e33 0x39f47818f111e37) (w 0x214c2e788629e23 0x20dc1548f109e3b 0x2f0c3438f0e9e23 0x2182787c605157e)) (q (w 0x23cc78782f101b2 0x3c7e2df888f0b9e 0x23fa788cf1110f1 0x3c4a790c8970b9e) (w 0x18fc60a4f23979a 0x2c3260acc6d15ce 0x31b44a189cf09be 0x18fc2da49cf8d36))) (q (q (w 0x1634785889a9e4b 0x16143028f0f0b1e 0x3c4473e85bf08ce 0x20e42e788489e4f) (w 0x22942e788829e53 0x39f47938f1a9e57 0x3c8c7954f279e06 0x16fc79382e105d6)) (q (w 0x3c8e7888f031cfa 0x21b2763c16f1d8d 0x3c8c78881a912be 0x211c15088a29e47) (w 0x3c2a788cf111e46 0x276c2c7858d05d6 0x307c44885850c0a 0x3c242c64f0b8b7e))))) (q (q (q (q (w 0x161474f860502e2 0x21ec2df84671d3f 0x3c2415488469e13 0xe042e985cd1e16) (w 0x91c7894f0988ce 0x3c2443c887b1e27 0xe042e985cd1e16 0x39f42df84671e22)) (q (w 0x1cac78b4f099e06 0x223c2e788f29e23 0x39f47888f289e47 0x39f6784872b1e06) (w 0x39f2784c7171101 0x1cac43d4e479c8e 0x20fc78788489cfb 0x221c78788909e23))) (q (q (w 0x3cae78788709e4f 0x16fc78882a91e4d 0x17242e08e7d0002 0x3cb67238f030002) (w 0xbc406c896f1069 0x3c0c00085c91e5a 0x25ec41d496f9c8e 0x172479682eb12de)) (q (w 0x25be7238f030002 0x25bc78185c70001 0x34442dc496f9c8e 0x3446308896292f7) (w 0x3c3a508c1851421 0x173c43d8e478bd6 0x23144ed8af09e1f 0x24edc5c90352)))) (q (q (q (w 0x2292787c8711e1e 0x21ea796c8a3132a 0x2b9c1708f1f132a 0x2b9c4ed8f2d0002) (w 0x172478782e105d6 0x423381a90b9e 0x8d611a832c932b 0x243608382951219)) (q (w 0x276e51d82951df9 0x3bf614f828d1109 0x276e4ca8d3d13b6 0x21aa454c1071151) (w 0x11f44544f0f9a3e 0x22a64ed853d0a6a 0x22340668d9110a5 0xa7c083847d08ce))) (q (q (w 0x14f429a89951152 0x28d44b748a993b6 0x31b46848f22946b 0x3c9c35e864d0b82) (w 0x414f85bf112e 0x276c4548a350a6a 0x3bec4b78f03132a 0xbac178899e9153)) (q (w 0x263a454c96f1152 0x28ec00081070b9e 0x34f429e88a0931f 0x24344c748a1820e) (w 0x1cac781896f1142 0x21ea486c8a90e5a 0x22324c7c0010b9e 0x3bf469e853d053e))))))) (q (q (q (q (q (q (w 0x3c0c4b7890d131e 0x2436454872d0e56 0x3c84153c29f054d 0x1cac781800112de) (w 0x22a648688a90e2e 0x3a7c333863515cd 0x2294451893d048e 0x3c2c06985bf0d96)) (q (w 0x42e985cd0b8e 0xe044b784671e06 0xa545b8490d9152 0x174c2e688a11122) (w 0x1cac3968f030002 0x22a44b786cb121a 0x119c14f8f0a9143 0x42e685d30702))) (q (q (w 0x1cac14f8890921b 0x42e985cd121a 0x228645488a11e06 0x2dfc785829f1469) (w 0x3c0c00085d30b9a 0x119c45483811142 0x28cc79248a18d96 0x2772454c69b03ae)) (q (w 0x10bc780490d867a 0x146628c86e892df 0x199a4c7c60d03ad 0x31620f6c60d03da) (w 0x18e460549958c66 0x3b3a17cc2e505f2 0x14944f649db82f6 0x28d62ea8c2893bb)))) (q (q (q (w 0x70634386ad0381 0x3bda51dc6c11d41 0x14b43724b71862a 0x39d42bc452d8c22) (w 0x1a1c0e14c299a4e 0x171456b4c598dca 0x3a7e5de826a9a13 0x3702750c04f0221)) (q (w 0x28ec3764efd85f6 0x79a51dc2e50dd2 0x3c0e0028f01869a 0x29463098b7714a1) (w 0x9aa5bbc0531405 0x14c0de4f0b82c6 0x35be2558d6e9e3f 0x3f26a7c5551a9d))) (q (q (w 0x49c4b440fd8952 0x3b0e2f58ec29e43 0x26520cdc6a30335 0x170456b49958bbe) (w 0x37162e48dc495af 0x3bca6d8c69f1b61 0x1c4c17c4ef38e2e 0x35160c58d4485f3)) (q (w 0x32d23c3c3590f0d 0x2bdc6a94cb58566 0x1de601687789aa7 0xef26d0c15b1b41) (w 0xcf41de452d8a5a 0x105c02d89cc9e4b 0x17442e588f2939b 0x1bb4360898e9e4f))))) (q (q (q (q (w 0x1992172c2e50dd2 0x7a432c498f999a 0x3cb60c18dbc999b 0x17441c689cd0721) (w 0x3a761978e9c939b 0xe9a4fbc9f70c5d 0x61413f4f2f8076 0x44402483a69e63)) (q (w 0x3cd610b865a9e67 0x16142eb863d0509 0x9b6136883e850b 0x218279bc18510f1) (w 0x211a79cc847019a 0x23e279dc8390b92 0x3c6279ec8970b92 0x1b9a612caf1184a))) (q (q (w 0x18c418a860d03da 0x7b635e87131936 0x21cbc397113d 0xdcc005489f9e36) (w 0xa2c17d86fe9e33 0x16e42db868f0c32 0x2764244834f01c6 0x121a79fc53d0d46)) (q (w 0x1a1c37445998b32 0x22942e088a29e83 0x3d162e0887a9e87 0x3d1e4248077118d) (w 0x23127a4c2a51091 0x1aaa7a5c8c70b82 0x134c2434f4d8976 0x33ce3e487cf19e6)))) (q (q (q (w 0x335a7a7c0eb0911 0x1afc3724f518e4a 0x3d5645088729ea7 0x3d5e1a084b51819) (w 0x3bda7acc5270779 0x14ac6334f5b8622 0x3d7660a894298cf 0x7be196823903dd)) (q (w 0x8e635e88191261 0x115440cc7491601 0x15bc2088d7313b2 0x22845d24f5f8a7a) (w 0x3d86697856e974b 0x159c73084551601 0x92e125828a9cc3 0x39a27b1c3ed1ae5))) (q (q (w 0x17644cd4e6982ce 0x76c32f4f658b0a 0x1a8c4064f6783ca 0x5c452d480d832e) (w 0x247c4f44f698b0a 0x1be417d86190b6e 0x14f479f86731222 0x149442d491f8d46)) (q (w 0x1ad426e49e98a3a 0x1e4279fc54108aa 0x247a166c2cd05a6 0x376a169c1970bb6) (w 0x3b449486191b9a 0x360a6e6c0ed1c5e 0x276c4ad4e2f88ae 0x3dae5068ccb13b7)))))) (q (q (q (q (q (w 0x332c24482ff1c5d 0x3daa717c0ed19ce 0x130a7b5c53d01da 0x14747ae4f6d896e) (w 0x3dc62eb8f6a9edf 0x12327b9caa10779 0x3c413f8f75806a 0x3db63928f6c9eef)) (q (w 0xef262cca5118b1 0x173432b4f7987f2 0x16d420183bc9ef7 0x11e451983470b72) (w 0x19fc34486c10d7e 0x3df628e85db0b0a 0x15ec09f8d770111 0x35de28e8c450c26))) (q (q (w 0x2e7a7bfc0cb10a1 0x12344ad8a1907da 0x1ba43098f7c973f 0x22cc753852b1c5a) (w 0x373a7bec29510ae 0x11543e88479082e 0x3e062448a19089a 0x35dc20084070b65)) (q (w 0x5644d5834b0b0e 0x11e44c283d90996 0x1ba47a086890d7e 0x2144178852b18ce) (w 0x34521ecc6a308fa 0xbc429586e90d12 0xac26bbcf5710be 0x32c7be8d7707b2)))) (q (q (q (w 0xe661cc85b287b3 0x1be426586190bce 0x1a243568479130a 0x14ac7a086e90cfe) (w 0x11f416988571d4e 0x3e02169c53d0aba 0xfdc6f8810909d6 0x34526bbc53d142a)) (q (w 0x3e062448f7d889a 0x3d7a7c1c8590a7a 0x2fc06780eb0212 0x3d7c5d28f829ebf) (w 0x214c4318f1d1aee 0x2e9606780cb0b2e 0x132c30c83a10731 0x1ab423c89850df2))) (q (q (w 0x14ac7a086e90d12 0x11f43518ba505e2 0xb4c158853d0aba 0xe62169c0cb07b2) (w 0x1be426586190bbe 0x1a243568479130a 0x14ac7a086e90cfe 0x14f4169885105e2)) (q (w 0x32c23e83d90aba 0x7ba169c8a110e6 0x4fc0fb870d0616 0x345426541f785e2) (w 0x26140fb81590733 0x319c374868908f2 0x235c43282f10a56 0x228423e82d31172))))) (q (q (q (q (w 0xe8673b82d38196 0x12221ecc10f0729 0x26146bb844d1ebe 0x14f4067847d0996) (w 0x3d7c7c0470d8b9e 0x14f42cb870d0702 0xa54435887b0a56 0x3dfc437872b0e5a)) (q (w 0xb4c45083a110e6 0x2be426585ac85a7 0xe861c080630ba2 0xe42169c2d310f9) (w 0x3ac75045ad8782 0xfb422a87d88e1b 0x1234516848912b6 0xb4c43647d98a7a))) (q (q (w 0x1ba40fb8d2285a7 0xbc439681591c5a 0x83448841f78a56 0x21965cf895b0912) (w 0x8d25cfc18301c1 0xcbc1c7885905e2 0x8d63968479096a 0x102c11a8d9110b5)) (q (w 0x1cb44f4857b0af2 0x12340a0853510ee 0xd42268111141a 0x6a46c1874f0056) (w 0x3b413f88a108fa 0x36d417f82fb049a 0x2e960b18cec846b 0x32c13982350561)))) (q (q (q (w 0x165c691c0bf019e 0x3dd471742d385a6 0x21b26bbc0ed1996 0x3db443b42d385a6) (w 0xa644594d9185a6 0x3bb40e04e2f9eda 0x215c753852b0dd2 0x14f439385970532)) (q (w 0x3d5416980cb1c5e 0xb4c7b88d908383 0x38320e0cf550382 0x70443642d38ba2) (w 0x21a47b7885e8383 0x2e961268ba49b23 0x38be42f8f5710b1 0x220273bc4650779))) (q (q (w 0xbe44c441c18382 0x3a866188f7e9313 0x70645088730382 0x21b2776c68d1219) (w 0x11542444f1d8382 0x37a7afc5411eab 0x386206fc73b0eb6 0x105c32f865d0bfe)) (q (w 0x9aa2ffc7d11d5a 0x20da3adc0df0026 0x115c6eb4e199e3a 0x15bc5898b6e9baf) (w 0x115c2444b6f9afe 0x2782756c0df1d72 0x324a7b6c2ff02fa 0x6f27b7c4890a6a)))))))))) (q (q (q (q (q (q (w 0x4527b8c22d00c2 0x2b9422f8c0d1416 0x1cb44964a0b8972 0x4545058ac10b0e) (w 0x1a343418c0d0a3a 0x38640ae84b915ca 0x2b942268f6e925b 0x38c70c84b90a3a)) (q (w 0x3c4594492d925a 0x1bf424080649417 0xbf435b8ba304fa 0x9345058bbd0e8e) (w 0x24b649688769653 0x15fc69389271dcd 0x57439484b90a3a 0x30c06a8746981b))) (q (q (w 0x1a7c7ad42cd859a 0x17ac65f89ae9eb7 0x11ca65fc6050682 0x3bda7b7c51508ba) (w 0x305477f4ef798da 0x3dd61fd866a9dff 0x2c3634f89271619 0x3cc2750cea1106d)) (q (w 0x33fc54c4f31849a 0x32fc57388710c72 0x6146e082fb157e 0x1af4154886b0b92) (w 0x21ba54ccea110f2 0x157423e8309161a 0x32b42ac4b0d8dde 0x330c38585150dc6)))) (q (q (q (w 0x2a6458645598c72 0x121a586ceff1533 0x2f342ac4cad8cee 0xbbc1708ae7061a) (w 0xcb22acc55d08fa 0x2d3c306830d0226 0x208421088708227 0x357438585350ad2)) (q (w 0xc3408982490cc2 0x250c5a784eb0c1a 0x21ec25e8c310ab2 0x32c43441139d42) (w 0x156455f456985e2 0x3b451645598d7a 0xbbc1868d249287 0x33fe22e8692945b))) (q (q (w 0x31a22f9c5f31e99 0x1afc4d54d258a56 0x21a2079c92501e6 0xb320fbc0cb03ee) (w 0x3bfe1268f6d1416 0xb845738bcd1d1d 0x3a3e2a68c5c979b 0x3a045268cb903ad)) (q (w 0x17b430286870d82 0x91c65c8ae6949b 0x3d361898c5e9973 0x3ca7c0c7811015) (w 0x3e0e28e8925149a 0x214a4b0c4bd12c1 0x21827c2ca110196 0x39d46494f879b22))))) (q (q (q (q (w 0x331c308851d0972 0x3e140658f869927 0x30c4377883710de 0x61452a4e758eb2) (w 0x3d7445189151f0b 0x39d441b88830142 0x11744d6854d0dde 0x25346638c9313e2)) (q (w 0x11746294e758a3a 0xd5c52a4f878a3a 0x5746934a55830a 0x190c7a64f898972) (w 0x3d3628e896715ce 0x15d41fe892318a5 0xac2629c5530972 0x7dc45e4f8b84e6))) (q (q (w 0x7de42788ab1f16 0x8f40bd8bed0721 0xcbc2c3858b06ae 0x38bc6c8886104fe) (w 0x3b412680cb08f2 0x1c2c30c8a7c847b 0x3d7418688a3122a 0x8e437780ed047a)) (q (w 0x215a11ec94d1862 0x8f4050858b8196 0x1d644a68c310dde 0x8f66728f4a8143) (w 0x26b441b80a11eba 0x324c4f8845d0a9a 0x1474663896705c2 0x245621685748143)))) (q (q (q (w 0x25367c38c530779 0x25dc2dd868704dd 0x9be2f48605124a 0x33124b3c52b10bd) (w 0x19fc7a84bed8d12 0x12dc28e8c7898a7 0x1ba42c38bec98f3 0x1ba4629851d188a)) (q (w 0x23125f6c4b70a3a 0x311679388c70b8a 0x224444385c3111d 0x27ec18a4c53988a) (w 0x364617e87909927 0x3a2a680c2fb1a01 0x1e0c6eb80df1a26 0x282c29e8f6d1dfe))) (q (q (w 0x5144234d13849a 0x13fc2b84e2f90c2 0x30ea77fc41509ff 0x5144284f278192) (w 0x25ba7a8c8371e97 0x1934089496f8bbe 0x3e2e2ac88809f0f 0x282c6eb82fd1d3d)) (q (w 0x35742b74e9f849a 0x319c5e6840b086e 0x1a2430284791356 0x14f449289770d7e) (w 0x2df45de4f8d9f16 0x375c74f826b1416 0x2f344ff4b7d849a 0x186478a866a979b)))))) (q (q (q (w 0x2f3455f86ad0df2 0x13ac2b3840b0c0a 0x21dc7c5853d1f1a 0x2bec0488018979b) (w 0xc34321870a8033 0x2b9a048c2ef15ce 0x6617782e10032 0x11d2321c15b03dd)) (q (w 0x51442443998732 0x3864717861b10c6 0x20d40a3881c9d3f 0x113418b83a49f1b) (w 0xc5e4b084bd00ea 0x1d227c7cbcd10f5 0x375c1268a0b01aa 0x11cc25e883c9f23))) (q (w 0xd0452f86830196 0x2c047c888ad061a 0x15bc32c86191816 0x24c42fc8239142a) (w 0x297e2e7856b09e2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,220453289377796),(6,224859053506566),(12,626460531658893264570367049873),(15,98967322140813),(31,13825794191),(37,144128933447737351),(46,3837138962656105013265),(50,122106193763040056035655730),(55,62871559003799854209179781),(69,34564065999672052511452006068327161988),(70,2662693),(72,9445881522747390681277),(78,441397847418920998),(80,348491518001450539732610600783514677542999),(110,1918587497651042828292),(111,3099179118368118587396),(112,3099287206958198734852),(115,423386199231766547),(121,77380587593326034985533609),(122,212944427136656475319624056836),(123,3173083187703512612868),(126,999917329071923353),(130,117659959222405),(137,5192928284427428109352279919484981),(156,8117549265122436989068),(166,132506990731460),(205,8892375605650314944687),(207,74357498236005667501957255),(217,47832917008403),(224,76473081297118850762317849),(225,8707908162161353261224),(231,220455974060076),(241,138546988810332),(243,76473118397796776538341508),(246,9408979020804318355639),(247,77380587498733948458238097),(249,1010193228048634083570570797104),(251,5152358511949105500407566865465470),(259,30239925592079),(265,77380144857966262831538351),(268,1013428127551529110),(276,633902377325937933076073472041),(282,23112760162755658137958217277160759193004838895620),(284,1153061709319733421),(286,1080990367828877417),(293,9076653868810755031091),(300,2804229396311381688324),(301,9224412492627606724791),(302,100617327526020),(306,139103322218702),(310,900805697582309448),(311,9445872513350387859624),(322,140204444541135),(324,105014636109975),(328,77380144799411770624311449),(329,8744680027829260558468),(334,1044959372122824868),(337,2039860),(339,1144007222541066265),(343,10469679157),(347,4058752127206894723113),(351,9445872513898734149806),(355,100067639189659),(356,1108009767241474203),(358,274748717414981638),(361,4169324488765286457369),(367,12685000861),(370,9445872508950931685533),(378,139100905971886),(379,1153060607123431581),(380,9408979020801432281245),(386,174830805049398),(388,12818825270),(389,12819292332),(390,17114325164),(391,8117414164280642871441),(394,140200551833772),(395,42041156034988563493830550429704634455),(413,972894631259349149),(443,8191327264457945718919),(449,88255421988844984502124548),(451,68726725247027),(459,954878033323925636),(460,74961665948361610772496536),(464,337597330832112948921198766833554386395161),(474,224306412503116),(481,3837341644433029382212),(485,563000536124137532),(487,140203907670055),(492,3837283095438514462745),(495,138554573168781),(503,3837314620635906121735),(505,140204712886324),(506,38387453479846891496267846),(507,572019280922140745),(526,110016382146549456971333649),(531,563003834994483255),(532,4501446951832817950759),(556,14351972260597132320786),(562,9224371956933029240979),(584,18135842874295424141901830),(588,999917878962077846),(591,118211795779737),(607,623994323909315712178925699240),(609,140754200355032),(610,1144030862040801305),(611,69823731201487537983512728),(619,29017651143494064922656795),(621,7423673909982550660257605707481129),(639,436893149487693853),(645,10805313560),(652,9445872513898667016349),(662,9445872513898600054941),(684,77380661434357070223384663),(692,9372085504062481932313),(705,26106183779),(709,819740897712709657),(716,4095650118955552137298),(719,4095641109555126394930),(726,3837287601237500936200),(727,70125667467947571225600133),(728,131404995559591),(731,1071984270166769830),(733,9335174030110164943016),(750,1153058409979633880),(754,616563963369094323334083297414),(761,9445854497302610878665),(762,77380144857960215047700649),(767,8032148673972031706720393975250985),(769,9445881521099398504638),(801,77380587498733948458180753),(813,140203907670182),(861,1153061709118423223),(867,9076816018191838306482),(870,119687825601462085639159849),(872,3837138962656239214599),(877,69827377356839),(888,237713202851774116047855476780),(901,1153061708313116862),(902,391835709717291015),(924,563003286043729945),(925,213856219611140),(926,216055242866692),(927,9445881521098123042988),(928,1787958190802092038),(929,17531379946473710038433798),(930,213858904293420),(931,222652312633348),(932,224851335888900),(933,1135039063399170237),(934,21761550277852453192908804),(935,391858251249393671),(936,8892344063958235553945),(937,4575283472122610491436),(938,3285261),(939,10805313564),(940,140204712902839),(941,207992062442818172810028007430),(942,468430992672219143),(943,141304223744096),(944,132504305901737),(950,9445881516150320717996),(951,3318049),(952,3350817),(954,3219749),(955,3252517),(956,342312608973602825),(958,3350821),(960,3252519),(961,69825297096763),(963,222855504012178968679329153063),(964,216057927548972),(965,213861052039244),(966,572010485164728400),(967,216060075294796),(968,222105241501740),(969,224854020571180),(973,3285297),(974,2662705),(975,3350833),(978,1157564206817222751),(980,3187007),(985,3350847),(986,508946894631018513),(988,3219781),(989,3252549),(990,3318085),(992,3187015),(994,3252551),(995,3285319),(996,3318087),(998,220458121805900),(999,222657145061452),(1000,217709342736460),(1001,14647120165776485146642),(1002,14757823148216879308818),(1003,26643054691),(1004,21103766303147813216090663786872250390),(1005,3318097),(1006,1253430),(1007,27381252195),(1008,26374619235),(1009,27112816739),(1012,3318109),(1014,1384500),(1015,3318111),(1016,7969952814326302613564),(1018,3285359),(1019,8892371098750474723463),(1020,1139534415078695046),(1021,1085491219550249096),(1022,1085491218744549509),(1025,7383104139014942495836986222895145),(1030,574474002033391393988452622470),(1031,9445818464106941522125),(1034,1148541615004664012),(1035,140202833862860),(1036,34155733477832071730741252),(1037,8892344063958369771673),(1048,8154420226473410658320),(1066,1139514621653581852),(1074,314470623664994976676645617668),(1098,120960776315013),(1103,1080956277666537557),(1104,16979255381),(1107,118761551708253),(1108,77077581330138582339649705),(1127,1139532216055480524),(1154,463922444504809545),(1155,463924093772251215),(1156,8855473083358559150134),(1157,69827377741886),(1158,1139538264241840329),(1159,563009333223923780),(1160,69825297276990),(1161,110511187443849),(1162,77379554490089514531938505),(1163,9408812373322977894598),(1164,3837386676579804168214),(1165,463922444504735766),(1166,563000534983155748),(1167,70126220757660545743331415),(1168,116011094679721),(1169,1153061708313116883),(1170,1153060609606951132),(1171,1153060609002791125),(1172,572017629976780822),(1173,51682885394454),(1174,9335092949921024442455),(1175,34088551882774),(1176,1153061709319864540),(1177,9408852906269715611798),(1178,62870636653085369849487502),(1179,972894631594893445),(1180,126456656355462),(1181,1148557009912430812),(1182,1067452076055724084),(1183,1139529467276443854),(1184,1153060609405583580),(1185,3579060193706555678737),(1186,192970331111500),(1187,8053391384),(1188,127006747828393),(1189,391858252457369607),(1190,633902378470181065532005515417),(1191,9408852909568586088608),(1192,4464621033075656753200),(1193,1062973770363863209),(1194,3624206360),(1195,74357498236005668642955430),(1196,1040449724912705683),(1197,572017632124526614),(1198,968384434159108228),(1199,12147032088),(1200,9335011883480142913689),(1201,1153061709319864508),(1202,1013428127148482695),(1203,9335061429123893952540),(1204,10805780508),(1205,76171182117836391251017861),(1206,3172948079714691497988),(1207,9445818460256972906672),(1208,1253416),(1209,990910679573176521),(1210,77380144799410671112683673),(1211,1153060609002799292),(1212,1153060608666992819),(1213,628947897750361596845895303334),(1214,3320765255823988736044),(1215,1153060609606779061),(1216,123709823836373),(1217,31131979875570177766735876),(1218,1139529467276443805),(1219,121510330744989),(1220,77380661434357069687218333),(1221,8117526769666369167529),(1222,88520954478620),(1223,42540184510209612712206304548660781252),(1224,9335052421375286984858),(1225,77380587521269540660576461),(1226,9076883578784056991945),(1227,139103053660317),(1228,1144045712428294318),(1229,1044959372659728548),(1230,1040445326731427912),(1231,98966516178969),(1232,14647106647829904506884),(1233,563017029805056029),(1234,572025878662783005),(1235,83016819294246),(1236,130306960736462),(1237,119861063303365),(1238,1013430876733325513),(1239,118761551708361),(1240,7933005263191407771793),(1241,127558516768877),(1242,118761551708293),(1243,69827377725500),(1244,1044959372391325892),(1245,127558517137613),(1246,8892402627796425637969),(1247,8117549295912521187534),(1248,117112150016204),(1249,33854018585810625662386222),(1250,972895731307888797),(1251,9371909852130196578344),(1252,9445881522749001547998),(1253,900803498021822473),(1254,2292135137996457148764911801876486),(1255,77380661434351573404401852),(1256,3320792278522472734724),(1257,9298240004618700030148),(1258,117112082825309),(1259,32989040255012),(1260,572010484829143110),(1261,574473998380395573308752715798),(1262,9335065932721307189333),(1263,572008833883758630),(1264,34088551882790),(1265,9335052421375286550675),(1266,9372026914934182633559),(1267,3320765255824928448516),(1268,1139534415614607388),(1269,69827377856604),(1270,98966516727893),(1271,9335160511064878760114),(1272,139104127500494),(1273,118761685950660),(1274,508960090381426720),(1275,38085258954455229361668140),(1276,5192893617573409720037767491485870),(1277,9445818464106941382829),(1278,140204578291884),(1279,139103053717710),(1280,83015275585544),(1281,4169401049959085973512),(1282,4169401049959085973529),(1283,100061396803607),(1284,4169292949822187552793),(1285,391843407506776071),(1286,4685909891719534927897),(1287,30240126844950),(1288,3800421122591875735577),(1289,563017031214399533),(1290,508960090515644448),(1291,508960090515308561),(1292,14647138180724011745284),(1293,4169432588350818664516),(1294,218254266122244),(1295,10201243701),(1296,563017029805252677),(1297,99516876472454),(1298,5192923324204900807452214141649046),(1299,4132561606655657492524),(1300,4132561614353581309996),(1301,138001393885276),(1302,1148557009711145149),(1303,391858252256043033),(1304,9445818464106941358256),(1305,1040433780048076967),(1306,132506990731428),(1307,12080840789),(1308,70126036420842894237401220),(1309,1153060607593136285),(1310,436899746758729745),(1311,217707194990636),(1312,4058752127206357917734),(1313,3837251568591855493145),(1314,563003285440069692),(1315,995412079304810661),(1316,71333560125763489279221905),(1317,436895898602676292),(1318,9445872514449899380905),(1319,14351814601070975533060),(1320,9445872504003532390573),(1321,108308070047826),(1322,3800421132487614603289),(1323,247715573369208839),(1324,283758665985802284),(1325,1044959372659425413),(1326,47834460635158),(1327,1569466270612888125851372273763303104872542130549341552669),(1328,117651435364375),(1329,1144000075715485749),(1330,33854018585804027250196524),(1331,2039862),(1332,8560307180826013089926),(1333,29017651170518961356374044),(1334,563017031214342189),(1335,4649007398023202455628),(1336,131947905556553),(1337,508960090515800137),(1338,139652338819167),(1339,71335183664443400249737413),(1340,1004420378071195782),(1341,495453140528291910),(1342,4058752127208035762198),(1343,4685981958661636489264),(1344,819740904289640502),(1345,572024230469492830),(1346,74357793311820262300000297),(1347,136904701427878),(1348,74357239914028594649227462),(1349,9076811514592278274246),(1350,118209782145156),(1351,1148555359034204343),(1352,1837535725022232626),(1353,129757539246117),(1354,1144046262788087982),(1355,38387490413869084560539692),(1356,348491518001453017123957158025600703324213),(1357,4058752127206894788649),(1358,4686026999605779816518),(1359,77379554481080115515695264),(1360,77380587521266241387438240),(1361,69827377872990),(1362,77380144799411771631329440),(1363,77380144799408473029337248),(1364,77379554476576516559077533),(1365,9076870067985173766183),(1366,118761551593565),(1367,4169432575156343218193),(1368,77380144799411771899838671),(1369,9076843046387409543207),(1370,468430991934283783),(1371,9445818464106471563440),(1372,9076811516241478590614),(1373,1035937873579024425),(1374,544757996422807953489852440646),(1375,1153060609606951100),(1376,9076843046387410083975),(1377,572025879736934494),(1378,887266306565939208),(1379,348491185369895898923806418571888220700816),(1380,8892371099301170454694),(1381,1085494518219325606),(1382,3837283095438514528273),(1383,9372026932528314458153),(1384,463918595878494230),(1385,4058752127208035786790),(1386,70126220906302428157116551),(1387,4686017992406793510960),(1388,5131994380165357688429141639807056),(1389,8855121781692070961176),(1390,1148553161084879025),(1391,131400163344446),(1392,8855337954475728314409),(1393,633902378359595182179548192902),(1394,1139534415280120018),(1395,16980091054),(1396,1108016365787996358),(1397,69827377872958),(1398,77380661402831873436532908),(1399,309519165997544756919897989124),(1400,1080973869852729385),(1401,138004548583588),(1402,9445872506202152796324),(1403,3136320334185749331972),(1404,4169432588350818648072),(1405,12483698833),(1406,1787959290313760772),(1407,69825498669118),(1408,1837530776884428881),(1409,9261373529272213880982),(1410,837769598127751184),(1411,4169432579004164341805),(1412,279253416822448153),(1413,4575283472122610548780),(1414,42540468506036744737866906074901831733),(1415,34088551653395),(1416,34156139369251540314693640),(1417,572010485097168925),(1418,572010485097603104),(1419,9445881522747390746814),(1420,1148540514956067020),(1421,45633893752854),(1422,617050326775963684),(1423,4575067281746162974748),(1424,3837386691973973729321),(1425,9408812373322977894601),(1426,222653050986502),(1427,69822679752751),(1428,2576145820408806596963043438116868),(1429,138544975421525),(1430,508960089911697440),(1431,328785314934104086),(1432,4685981960860727042128),(1433,10805813264),(1434,2250764014361342476316),(1435,37782916774036839080493084),(1436,175375997321260),(1437,567488191557648428),(1438,567488191758975020),(1439,1153024870512328767),(1440,120960709206217),(1441,68725651243067),(1442,68725651234845),(1443,633902377326325248144136011856),(1444,9408965508355497582782),(1445,69827176046639),(1446,69825296998447),(1447,140204713017532),(1448,167679415926828),(1449,4132331908230449299472),(1450,314470621930798349222781698064),(1451,1040453574143418569),(1452,9076798001594171465878),(1453,9408979023553701462238),(1454,9408979020803647135934),(1455,3837386676580274069545),(1456,30239858483222),(1457,247725470584791078),(1458,68725651152941),(1459,9408974517205159870566),(1460,562996688169050163),(1461,105007051849766),(1462,77380661380308928101482672),(1463,119688342051743856322674717),(1464,77380661434359818600505516),(1465,307037240588845604125068541956),(1466,96114288681857373186736174),(1467,4169401049959085973511),(1468,9445872497405589946549),(1469,1153060607593193636),(1470,38386863152496490314113065),(1471,141295700902000),(1472,9445881516150925017278),(1473,130857387614409),(1474,1148550411634532553),(1475,120960709206212),(1476,3837283095438648746009),(1477,572024229395554336),(1478,3837359659931050491912),(1479,3099287206958534279172),(1480,3837359656632179695633),(1481,74357461157846294518423702),(1482,247720521641435143),(1483,57177356419077),(1484,1040449725718405270),(1485,9408924949568290160800),(1486,972895723387936791),(1487,207990551248609640027076575236),(1488,572024229395554366),(1489,69826370846779),(1490,1764713253186938012756388855562244),(1491,76170591758970140204089500),(1492,9445881522748665594029),(1493,68725181653069),(1494,4132561614353581310013),(1495,68725651497020),(1496,1499188),(1497,9076798001594171441302),(1498,50583642480708),(1499,1148553161084747948),(1500,3837386668332527419400),(1501,1148550411634450633),(1502,314454301432251563378183651334),(1503,1085498917339742412),(1504,132505782591689),(1505,1153060609002537147),(1506,1824027674583752780),(1507,1783495277937418316),(1508,136903963369685),(1509,7423673909982550660257605573017646),(1510,9445872508951200440407),(1511,9076798001593969074199),(1512,981902929958609095),(1513,609136625549358428175966994566),(1514,72846340893919642727358599),(1515,8560262142083443769477),(1516,633902378359595187678180262094),(1517,633902378470248625024578281678),(1518,8191327264457543311495),(1519,8523395679932774531204),(1520,8117490733720645378193),(1521,1144046262788169902),(1522,15053002578593220976646),(1523,3837359659931050475552),(1524,33853944681730844303654916),(1525,4132561606656597205053),(1526,9445872513349314060476),(1527,4706088535477877643381044008779910),(1528,463901001544548359),(1529,2089231806845254059076751080964100),(1530,468430992672694351),(1531,1148538315999994054),(1532,42374132388109497791028127430919815206),(1533,1076486768202145926),(1534,1013431426489106636),(1535,123709890928846),(1536,119859250946199),(1537,436900845800595473),(1538,77379554490087314904653984),(1539,1035950524204638342),(1540,905307647540011140),(1541,9445881522748464226476),(1542,1139543211977121945),(1543,140203907670193),(1544,9445818460806795862192),(1545,74357129233564152391721113),(1546,140204712976573),(1547,4169450606599229276177),(1548,4990042280206309504225034221305990),(1549,508963389319012425),(1550,572019281996005438),(1551,1035937876733272169),(1552,135805256892580),(1553,1085495068713197741),(1554,1080973873006977129),(1555,3837386660635610390535),(1556,77380661308244735987122336),(1557,136905037242564),(1558,9076770979996407218326),(1559,120960574890137),(1560,140204712829085),(1561,1076457625304793192),(1562,136905171460193),(1563,423386199232012313),(1564,572019281391935567),(1565,1842020078028251140),(1566,232759931426677612220204130308),(1567,990910679573217349),(1568,1148557009912316094),(1569,123709823819977),(1570,1080990367828746281),(1571,77380144848956865694474416),(1572,563003285842878496),(1573,442420),(1574,77380144799411771564171424),(1575,1126035162276708530),(1576,9187491980684071469216),(1577,1080990367829262441),(1578,77380144799411771899830473),(1579,990910679573143685),(1580,633901773380113488207689449640),(1581,9408884439714182586569),(1582,9445881521099398504670),(1583,9445881514501254799550),(1584,9445881516150522241214),(1585,8523368657784919343254),(1586,8560239617486827618436),(1587,1153060608667197597),(1588,1153060609606779037),(1589,9335178530960543547549),(1590,17114833087),(1591,1787953244006555652),(1592,77379554490087314904318097),(1593,9076770979996205965462),(1594,1153060607593390268),(1595,1153060607928934588),(1596,1153060609539711189),(1597,118761551708365),(1598,549493036112338997),(1599,9445746397716005126301),(1600,9076798002144061571207),(1601,1121528813937500375),(1602,1139543212446990500),(1603,328780366661992465),(1604,633902378359608698477062373582),(1605,1157543861758902408),(1606,72846340893922941463986312),(1607,9445872513898734117019),(1608,1130525566757953671),(1609,633902378027517761154866208951),(1610,123709353959581),(1611,68010268698602297154412704),(1612,7969930301278451712136),(1613,1148557009375518910),(1614,572025879736934462),(1615,9445818463007429755049),(1616,120960776315027),(1617,118761551634579),(1618,71637415024765417651994760),(1619,1139534415481462938),(1620,972865490711134217),(1621,9408852908469007302810),(1622,54432134520902),(1623,9445872495206566863053),(1624,9076798003793396162695),(1625,1126036811544150194),(1626,311979932732311739251640287236),(1627,77380661380308926490812592),(1628,633901773564598946640956989609),(1629,4990042282019735149658621567631494),(1630,9076798003793396162710),(1631,1139543211373142217),(1632,72846340934460285912645768),(1633,140204713058524),(1634,9335065929974743187652),(1635,1148557009039925461),(1636,30829748465705265861550086),(1637,423386197419933718),(1638,4169459613796068098093),(1639,9408911461862038323398),(1640,589329584920792349826102902918),(1641,2535603286540910613948541442342918),(1642,38386715538020300621275180),(1643,9445854497302006997205),(1644,1837521980522930254),(1645,127006882062505),(1646,37783433377475084505653318),(1647,34155954870293305093595161),(1648,224855832567814),(1649,123709689569481),(1650,1080990362527146057),(1651,423386197889835033),(1652,563017029805056045),(1653,1017926228882333860),(1654,1764713253186827332293595865694212),(1655,563000534513369133),(1656,391858251249369095),(1657,67294236325151776657194310137004228614),(1658,121504558719036),(1659,1139538264241643693),(1660,14430150857),(1661,117111478493331),(1662,4021858626415561875526),(1663,9224480046622621474994),(1664,1153061699789250623),(1665,9261373532570748764310),(1666,631423777755100336306609701014),(1667,572025879535558743),(1668,4685981960860659482665),(1669,4612109407376003186714),(1670,117112082866329),(1671,40878608940755437874414784485063458950),(1672,1153061709319610556),(1673,172884047539382191080055301821002311606296),(1674,120960574963913),(1675,591805464962424588981860171977),(1676,423386197419933721),(1677,175378145067084),(1678,1139548160853287132),(1679,1384502),(1680,1148557009979580604),(1681,42041865849984028104662701788673515545),(1682,1153060609606721693),(1683,9445746396616225054880),(1684,14610384303066133938244),(1685,307037240588872628475169177628),(1686,77380144799410671918325920),(1687,4685909891720273322016),(1688,114905475432480),(1689,1153058410315260120),(1690,139103322169557),(1691,9445881518899099844731),(1692,1013428677710069917),(1693,9408979023553500029150),(1694,423386199433338905),(1695,47833453633555),(1696,463918595274121235),(1697,33539064520742),(1698,468430989786751023),(1699,4058752127208774099017),(1700,1085491219550249117),(1701,31133160660864922755940356),(1702,4649011904371877331020),(1703,1148538315932745878),(1704,4169432591649823129647),(1705,309510702373046268248740380676),(1706,47832447107091),(1707,563017029335531597),(1708,10847144917140509089798),(1709,9445696852070775922783),(1710,85771571437601),(1711,1080973868241920017),(1712,9408852905719624155286),(1713,77380144799411770892746909),(1714,53332421533776),(1715,508963937866604583),(1716,1139534415213011140),(1717,307043285955930541509908742220),(1718,999917878961578119),(1719,1040455223679312073),(1720,69826371084375),(1721,30830486416546749686530052),(1722,38386900045993434027507756),(1723,314467601055266492132563820548),(1724,123709689569425),(1725,1153060609606779053),(1726,124809335447748),(1727,53332622811168),(1728,1008928926910300366),(1729,30829305680793252013326340),(1730,191870819483724),(1731,1144037465621504206),(1732,130857387352233),(1733,8892402627796626940069),(1734,4169459613798484222000),(1735,9445588753034396278929),(1736,14905541203348301398060),(1737,4058752127205888016406),(1738,4058752127205888040982),(1739,572013781216305199),(1740,999917878961954963),(1741,954848888547090457),(1742,116558701961241),(1743,9445746396616157954201),(1744,6862968002277859770501),(1745,1062977068563013765),(1746,4686022496006420889679),(1747,572004986935435337),(1748,224855832338438),(1749,8560329705974398263431),(1750,1783478785128718412),(1751,140203907670214),(1752,9408965508355497320620),(1753,990909029500002437),(1754,391847256133115929),(1755,9076870067985174806567),(1756,572024230469156911),(1757,9076870068535266394247),(1758,30830929165428868883472390),(1759,459421593857802316),(1760,463904850171043881),(1761,37783101318059662709833774),(1762,4464575966839121977352),(1763,4685972946511357853718),(1764,3837386685927331012676),(1765,9445881521099197178046),(1766,70126220505415531538866201),(1767,7268485583388174262297),(1768,3210048751038498021398),(1769,549493036447842323),(1770,1787996129121157170),(1771,51682885427219),(1772,77379554490085665703985309),(1773,391851654649405465),(1774,38386973868998523199995908),(1775,179771359150084),(1776,25994783138088232987705348),(1777,68726725238869),(1778,463904850170945558),(1779,3837251556495415607321),(1780,3837341644433029365768),(1781,69827377856572),(1782,2576175538225075449395465706487852),(1783,4058752127208505663561),(1784,4685981954812607651913),(1785,4169450606597887303728),(1786,1035941177416278159),(1787,255033179546553315131432206361),(1788,27203708975707365537005572),(1789,68723436593188),(1790,14647174208971610841094),(1791,572024229798355023),(1792,3099395315889243996164),(1793,314465485176787228646323568644),(1794,68725584339012),(1795,3837359658831538552840),(1796,29017540436006922503815184),(1797,4685981958660092977200),(1798,3837283095438514528281),(1799,3837206520499544596488),(1800,143617668984422448746939432964),(1801,68726725271643),(1802,15053106176229332729888),(1803,68726724976693),(1804,1139537711398584407),(1805,27203708975711765798461486),(1806,508967238012370989),(1807,490925348289396781),(1808,391843405828792327),(1809,30829748429675369062522886),(1810,4612235519711716900941),(1811,4612194985665400275021),(1812,1010196855158192875277879296077),(1813,563017029469773901),(1814,139104060448925),(1815,8486204919017993150497),(1816,8154032899861215109193),(1817,554003234286264358),(1818,4685981958661636603942),(1819,4169432579004298559535),(1820,14647106637931078631428),(1821,468430992672546863),(1822,633891798266078374155336417304),(1823,1787975784867184646),(1824,3837242549296160636935),(1825,138550747037720),(1826,1153060609002799278),(1827,1153060609002643644),(1828,468412297619251205),(1829,12282306612),(1830,15089828495700107870212),(1831,9408979023552627589310),(1832,10470228053),(1833,123616465476733266517180420),(1834,508963939007668229),(1835,441403896880578610),(1836,572025878461669447),(1837,572025877991931983),(1838,68010047270111171421732997),(1839,3837206520499544596516),(1840,67797240130366780028640221297373675526),(1841,72846304040972138493558980),(1842,68725584339004),(1843,307037845162435875881913204740),(1844,5963285945831363350983996258435077),(1845,1013431426824650909),(1846,123709890871453),(1847,4021664959535279095836),(1848,15053115173532311601228),(1849,1765480327390117934),(1850,631425892895628778644754399319),(1851,75566055071188231870718099),(1852,123157449801782),(1853,33551713168274343802077212),(1854,17249050736),(1855,1253428),(1856,1139538264241578153),(1857,10268098612),(1858,33551455035462749084246022),(1859,74357830281905344559308966),(1860,426008),(1861,57177826205701),(1862,3652860698394811244615),(1863,77380661420846272550281435),(1864,1139543210366369956),(1865,4021858624766025973828),(1866,1837538475210555468),(1867,9408695262138332397718),(1868,4021858607171692167176),(1869,8892344072204908544196),(1870,8892344063958369640517),(1871,42041703590708408739568731712958160929),(1872,1148557007495823413),(1873,69825297080375),(1874,3837359658831538847752),(1875,1139514621787815964),(1876,139648245415990),(1877,139646432886808),(1878,232759024621524324023441342468),(1879,1783494178157273166),(1880,3320796782122099744774),(1881,38387564205356127328329801),(1882,3624304664),(1883,572025878663061566),(1884,243207575561093124),(1885,37783470270965980770811950),(1886,309519165997553764118347333678),(1887,572024227046481959),(1888,2292169807571370176393482675994628),(1889,132504910110884),(1890,1144053406257627164),(1891,1139543212379513001),(1892,626473529050466816413817733289),(1893,981896882443313287),(1894,574473699433001609407595872390),(1895,1044962118283944007),(1896,3837386691973973352455),(1897,91812912316438),(1898,567488191758958631),(1899,38083487882363923601915926),(1900,2555799030065094259274660068925462),(1901,508960090381033489),(1902,77380144799410672119685280),(1903,77380144848956864352297136),(1904,8560226109437797523465),(1905,572019281995980887),(1906,990879889488969789),(1907,1085491219885859022),(1908,132506252427473),(1909,2039832),(1910,1139538263235207369),(1911,3837359656632179826705),(1912,9445881522749270048990),(1913,9408979023550210687004),(1914,4169401049959085973521),(1915,1153061709319946447),(1916,16980090932),(1917,2039893),(1918,860244157368016937),(1919,436891499951816733),(1920,5132024102214232180264296217116804),(1921,5132024102214232180264296217116807),(1922,1044959371854258309),(1923,74357498236005667501695111),(1924,17249050750),(1925,270245118056177705),(1926,9445881522747122237628),(1927,442408),(1928,633901773232341336545229864984),(1929,77380587593332633263120553),(1930,1153060609002537137),(1931,131951663980649),(1932,1040442028197036164),(1933,131952670613609),(1934,9335092931777203462169),(1935,3837251556495415623687),(1936,10805813401),(1937,8855473075661977755750),(1938,119860593500357),(1939,1842020078296702999),(1940,8855193843688987762712),(1941,9445872508951737106504),(1942,2069028632356399463574783756935207),(1943,70125372288515545213755527),(1944,463901001746030614),(1945,574467049787519346382024679446),(1946,1148550411634335919),(1947,126447528517671),(1948,1035913686403563605),(1949,8486258962214796730392),(1950,9371981909726180876393),(1951,572007736318550042),(1952,1153060608063275196),(1953,8855473082259047522356),(1954,131949516365927),(1955,8855198339041673674776),(1956,1080963427713548312),(1957,85768416796697),(1958,9445881522747592057039),(1959,423386199231766535),(1960,85772108308513),(1961,1153060608667255003),(1962,51683154124822),(1963,139103322153161),(1964,1139532216391082190),(1965,1153061709319626935),(1966,140204712976604),(1967,69825095983126),(1968,4685909895568966672416),(1969,33551454954395203388096516),(1970,127007888842916),(1971,508963937866588197),(1972,1044962121438535813),(1973,70126220505421030774726681),(1974,571987392802971689),(1975,1139531116745236676),(1976,4169432575154531385361),(1977,633901772974222062692798636192),(1978,77380144857966263838302384),(1979,423386197420032007),(1980,119860794851527),(1981,4464621033075992297545),(1982,120960574890067),(1983,10469416985),(1984,3006759),(1985,9445872508951267549353),(1986,3800421130838347161625),(1987,5192928284428313571137741824647221),(1988,9445746396616023728281),(1989,77380587593322180855472215),(1990,5756068777312087449624),(1991,9445872499604612579415),(1992,123616133435325098217512989)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2611480,get4 s2611480 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2611480 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22a7c8cf911601 0x208c456815b1b66 0x184411c82970117 0x20f27c9c2231262) (w 0x345441f4f958196 0x27c422e80cb1f2f 0x24c47c98f951eb6 0x285452f8f91024e)) (q (w 0x13c42b784250816 0x37a52fc86d0ad6 0x1d3c6eb80ed1d16 0x302c22a8ea70912) (w 0x1b2c32c86191a56 0x37a605c5cf1142 0x282c0b381ab1a32 0x3d6e6eb824d04d6))) (q (q (w 0x302a5b8c69f16e1 0x215416588a11eb6 0x133c1de8b711d4e 0x22843658a5f1a56) (w 0x15bc2088d7f0ad6 0x24c430885f90472 0x3e447554a5f85d6 0x21a445584f10ad2)) (q (w 0x15bc52f82f105d6 0x31b438545698ad6 0x297e2e786570c32 0x282c06a80c31031) (w 0x14dc52f886f049a 0x206629a86bd0e7e 0x186454d84851b25 0x21b252fc1850e16)))) (q (q (q (w 0x24c42fc82eb1032 0x206623e8a750472 0x28440c28d5501bd 0x2182605c24d1416) (w 0x3aae1788ef30d36 0x302e0c28b971815 0x3a9a42ac2eb10a9 0x8e439f8eab1816)) (q (w 0x3b1442a88a10d7a 0x173c2b485351032 0x3aaa2b4c86b1f1e 0x2441de48199816) (w 0x29d42b585351817 0x1454293847d0ad6 0x1e422b4c56909d6 0x19c435c8dc11c76))) (q (q (w 0x3e4422a84dd1cc2 0x4a40988567083e 0x1f0c3a4874702c6 0x9ac0b38dd70e7a) (w 0x4a62e7824d1416 0x1c2a26ec8a11031 0x1864101862f1dfa 0x158c40886570cbe)) (q (w 0x4a43a385350a76 0x9ac0b38a0b0186 0x37a094c5cf049a 0x4a440c46b99bae) (w 0x17e42e782cb1142 0x22c41e41299262 0xa5c7a8408b960a 0x102c20f808b1023))))) (q (q (q (q (w 0x5140a381310ace 0x2044753408b8472 0x22e17082f10116 0x14d42b18309168d) (w 0x4a449885f90116 0x3be449886110b9e 0x64410408b9102 0x14ac20580911b02)) (q (w 0x24200cc9ff0a4e 0x27fc00c85670a6a 0x50423e84dd028e 0x159a048c4eb0b9e) (w 0x51c60585350032 0x1454275814108fa 0x2dc475340198a4e 0xbbc048801913fe))) (q (q (w 0x15a404588811df2 0xe9200cc86b1f1e 0xd0425e808b80ea 0x20844388f510802) (w 0x102c0a3847d1b02 0x107c27585350ace 0x24627585350ace 0x31b41968c330e15)) (q (w 0x14ac4b185f90122 0x21440a086bd0dd2 0x24635e86e90a56 0x273c6368a5f10f1) (w 0x1cfc29a847d10de 0x258c309856b0a6a 0x173c35e86e909d6 0x4a600c886b1f1e)))) (q (q (q (w 0x21ac7c785cf0121 0x20ca00cc1290032 0x24647f8acf182e 0x2202094c41f1589) (w 0xa5c41b40198032 0xaec180423990de 0x8e215dcc1d1506 0x214429e8b7d0196)) (q (w 0x21ac43682cb05e2 0x2a11cc01905d6 0x36cc7b783a51d96 0xbbe03a8cfb062e) (w 0xc5e54186731209 0x13761a084bd08e5 0xbec321882d1abe 0x1ba434486ad0dfa))) (q (q (w 0x14562b5856f09d6 0x345435384cb08e9 0x15ac27586e90d12 0x14f428a853d08fa) (w 0x14565e680190472 0x14f42e78d1316f9 0x137432188248ad3 0xbec1cc86e90d12)) (q (w 0x1ba434486ad0dfa 0x28542b58a1709d6 0x14f4353847d0a2a 0x2cfa1ccc2390032) (w 0x15a43ee45158446 0x41c45086cb10d6 0x7bc41546439cfe 0x1bf442382fb0292)))))) (q (q (q (q (q (w 0x50437486ad1506 0x2c043d982ba83df 0x30746b88205030a 0x159c7178e9f1c6a) (w 0x38640f784eb0a56 0x61471a41ef8a7a 0x7bc17b8f508e7f 0x21ec321886b0b9e)) (q (w 0xe6411c8019179a 0xd0425e82ee8033 0x6600c887683df 0x30f211cc61b1b29) (w 0x106c27f42ef8192 0x13fe6c2850c8733 0xbbc1da8f270fb1 0x2c4c6bf856f1a5e))) (q (q (w 0x1e92177c53d028a 0xbbc424450d88fa 0x375c72642ef96fe 0x190c4958f768c87) (w 0x2dca3eccdd70e92 0x32461d8111009e 0x2f402787489023 0xed40648c3b0222)) (q (w 0x1c5c42781450732 0x3d8240cc6cb16fe 0x81415d48258a7a 0x6215dce35183a) (w 0x18aa416c55d0e56 0x24444b1c6f9041a 0x7bc41949118ce6 0x1cfc15d41ef919a)))) (q (q (q (w 0x15bc20887cd0f5e 0x36f23e6c56b09e2 0x273e24384890066 0x226c2b482971159) (w 0x41c45086cb0ad3 0x113426e82a1142a 0x1c5c0f787cd139e 0x21ec50a84250822)) (q (w 0x15bc27584f10816 0x16c19c41ef8ad6 0x137620f8a03071a 0x136c31781c91615) (w 0x1edc40484dd06ae 0x107c6b5878b0f1e 0x7be28681ee89bb 0x206250bc5d90759))) (q (q (w 0xed252fc56b09e2 0x273c2268f971022 0x107c2088a5f0f9a 0x15bc17784eb09e2) (w 0x1f360f786cb0ad6 0x14f429d85371031 0x15ba0f7c1ef0f9a 0x15a23e6c82d14e2)) (q (w 0x41c45086cb0542 0xa344564569985e 0x231441f8e1901da 0x58458e83a69023) (w 0x20661a08f650bb2 0x30ec0c980570379 0x204440c884701da 0xd943c287cb0ad2))))) (q (q (q (q (w 0x21ec541865319e6 0x8341a780330f9a 0x2bfc6b884870912 0x3d8469584550d6a) (w 0x15bc275840b1e12 0x7bc45086cb0ad6 0x157400c886b105a 0x64e2ae80190a1a)) (q (w 0x640c9850d1afd 0x1b8461741938aba 0x3c8c1a085850b1a 0x22da0f7c5bf184a) (w 0x3864794828d1ed6 0x2dfc3958f2303de 0x64c2df85cf0b92 0x157400c86cb10d6))) (q (q (w 0x107c09885668327 0x16c50c880a83df 0xcbc1e68af909b6 0x1154241847909ba) (w 0x2af41ab8351089a 0x143620f856709d6 0x52c33e87e10ed1 0x41c04a8ea9049a)) (q (w 0x17e454981be812b 0x20cc0488061159a 0x1f6475c4091959e 0x136c57c881300b6) (w 0x1bac26e85f9078e 0x24404a86ad09aa 0x23e42c2850d0912 0x22ac1a8835906ae)))) (q (q (q (w 0x21a417882a1157a 0x41c45086cb03de 0x24620f856709d6 0x16c50e876b0295) (w 0xf1c1f78af90f6a 0x25622a845709fe 0x1e2402d822b0379 0x3dc40a543ef8e7a)) (q (w 0x9e417e83ef0ed2 0xae433e43ef9bae 0x1d9c3f087a90602 0xae6083814b0ed2) (w 0x164c2ca85850bed 0x6fc19785f902c2 0x8b40308acd0cbe 0xfbc4ef44d58702))) (q (q (w 0x188c0d7805b1d72 0xf1c32b865f15f2 0x121c1ac84ff079a 0x159c1fb80950912) (w 0x1b2c4508107083e 0x8341f782b8835f 0x6bc35a8aff1ae2 0x121c244835909aa)) (q (w 0xfdc18b81ef012a 0x39f420f85670122 0x64c35388a10d96 0x1cac38b886b020e) (w 0x1c5c53a855d0032 0x2462ae801908fa 0xe420d7ca1d0ed5 0x24141ab844d187e))))))) (q (q (q (q (q (q (w 0xae62268c3683df 0x38641468985116e 0x18c29581ef11e6 0xbbc424853d10c6) (w 0x132c365889116fe 0xe0423e86a70122 0x7be2ae80190e56 0xa344c282b91109)) (q (w 0x337c429888f1c32 0x11f441c89c7028a 0xbbe0a288368573 0x157423e83a1109d) (w 0xfbe20f856709d6 0x113404a8dcf08e5 0x31aa04ac4eb083e 0x1a2423d85b30b0e))) (q (q (w 0x2b644c286190d06 0x20d442382f10b0a 0x254243834f0742 0x13ac1f783f7062e) (w 0x107c45086cb0ace 0x132c00c87170572 0xe042ae847d0d4e 0x21a429583a0812b)) (q (w 0xbbc04a853d109e 0x6438b81ef0572 0x1a9c04884cb0326 0x2461c0855d08fa) (w 0x2562ae8e7d0031 0x7be21e84310779 0x12f41a0844d08ed 0x35c468d82ba8573)))) (q (q (q (w 0xaee30d873f120e 0x159c205808b1041 0x121c1a78c2f09d6 0x21c41a084bd0572) (w 0x1e940c981470122 0x22e2ae801908fa 0xd0425e852b08f5 0x2a0a0a3c8cd10d2)) (q (w 0xd3c43089d90ce6 0x10c41d683a50bb2 0x14ac41889ff00ea 0x12f41a086cb185e) (w 0x1094556856680eb 0x21c41a084bd00ea 0x1c5c0458147012a 0x14f4048855d0032))) (q (q (w 0x6438b808b028e 0xaea03ac0910aba 0x22e29e8a830ce6 0x186c045841b15b1) (w 0x11344c241478a7a 0x14f40a388110912 0x231c265852b05e2 0x11f44438859119a)) (q (w 0x6439587170d4e 0x3c2400c42b98aba 0x386443c42bb8aba 0x113450384888743) (w 0x20dc1d0828d08f2 0x21ac42882f1028e 0xae404a82bb0682 0x64c03a809105de))))) (q (q (q (q (w 0x16142ec858c828f 0x106c0458e2f0743 0x14ac370856710a6 0xd0415d814709d6) (w 0x24417782b9012a 0x64c03a855d0032 0x6423e871714ea 0x1cac78d40758aba)) (q (w 0x6603a855d0032 0x1d61a784851e65 0x3452045c5d310e1 0x3e1c54c40919382) (w 0x19b431a8e44812b 0x15bc2b5840b09d6 0x1cac04a41478e56 0x1cac7c540959102))) (q (q (w 0xae615480188327 0x15bc2b584f11601 0xbbe3958c9e8577 0x12f41f7c5f10759) (w 0x41c7a388c70682 0x12f403b83ee887b 0x3bc71c43ef8682 0xe34008833889bb)) (q (w 0x1a1c2de40118726 0x1436009816889e3 0x1b2c5bf8b0d10f5 0xae475045698dde) (w 0x2dfc08985688dc3 0x1d22089c6ef0d96 0x3a922b4c0cf017e 0x1643bf878f002a)))) (q (q (q (w 0xd5c1a88d830322 0x1b843f646eb806a 0xae441b46e18032 0x1d6e126875a8f4b) (w 0xfb42d180cf1ae5 0x256c44047cb806a 0x3b42468dd70f96 0x24447c081908f97)) (q (w 0x22044ad83ed0b46 0xd424480190352 0x1e123e6c0ed091a 0x2a0c0c883650f92) (w 0x1bac3e688811872 0x81401a867308aa 0x332c6eb848d0912 0x1b8400c81a919ce))) (q (q (w 0x11f453a87a501da 0xd041d341918dc2 0x11fc2d246e18be2 0x64443746eb8cee) (w 0x1e162f8899a8323 0x6443d2c2950031 0x156415488488323 0x640c885c10e2e)) (q (w 0x22ac04a88fe8f93 0x2560c885c10b2e 0x32e471e843b119d 0x3c44302834105de) (w 0x1b2c39582b9107e 0x6442e385bf0b82 0x34c421e42b98032 0xae42e385c11092)))))) (q (q (q (q (q (w 0x25215cc1910032 0x25615c853d0f92 0x211a15cc7170ab1 0x29347ac443d9c32) (w 0x3c4c55f8977124e 0x64443c872b0b7e 0x156604a887b0032 0x33ec1a08f190751)) (q (w 0x1f267b484bd00ee 0x173400c85bf10e2 0x10f42ac88790322 0x32c4304095812a) (w 0x3d0c43d85c1087b 0x3c740c88c310572 0x332a2acc095020e 0x3b40c885c70f96))) (q (q (w 0x10ec46780f28f97 0x226c72382ef1972 0x17042df86cb127a 0x35c2079c72b0b8e) (w 0x102c27f866d0c32 0x15bc2b58d7f0196 0x2204079853d1ec2 0x228436582470e56)) (q (w 0x3ce0c885bf0032 0x3d0c484853d0f95 0x6442e080f311fe 0x156404a81071e3a) (w 0x32c05f823481e7 0x22d445188f9019e 0x64353855901e6 0x25604a81071e3a)))) (q (q (q (w 0x3ce45b85cd1159 0x257a11ac5cd10e1 0x1cac79545598352 0x171c0c885bf05d6) (w 0x623e5c0950322 0x3daa3e6c0950ab2 0x21e40c981910b7e 0x91c29e81468327)) (q (w 0x1f340c988bd116a 0x6442df80190572 0x170442441478f96 0x166c2464193908e) (w 0x3d140c842b99996 0xa9441f47cb90f2 0x1a4a3e6cf490b9a 0x22a417182571242))) (q (q (w 0x23fc3ecc6bd0d36 0x17343ec88cc9023 0x33dc3e68f6b1022 0x5bc3e585851eca) (w 0x1f2e0c885bf0032 0x25242e683411159 0x51c3e58909116e 0x2560c88019012a)) (q (w 0x6440a3c5c710e1 0x319c2238d5c8f97 0x21e43e5872b05de 0x6430281910b7e) (w 0xaa470c47cb812a 0x15663e580190ab2 0x15640838ec71e39 0x25822acc0190f96))))) (q (q (q (q (w 0xea41fc83bd1dda 0x12f403b83ef1ede 0x170443147cb8682 0x44c4f247cd90c2) (w 0x44e0c885c10572 0x44c6188d2311f1 0x64c0a280ed0f9a 0x242414f8f430f96)) (q (w 0x16fc00c86a7047a 0x2562ac80950322 0x218a089c23510f5 0x44a11ac8590b9a) (w 0x25414f8e190f92 0x15640c885bf0032 0x8f43e581928033 0x1e9400c40958b7e))) (q (q (w 0x228c2e3889a8033 0x211c2e3883e8323 0xae61ab8a428327 0x21c22acc01910ed) (w 0x11e443c832f0572 0x3474344886b106e 0x307c2ac851d181a 0xd042f5898e8f4b)) (q (w 0x1e9425a84450c0a 0x1e9623e85590e52 0x102c62c85f91ef5 0x33123e4c57b0b02) (w 0xe34482832f089a 0x15fc2bc840b0a6a 0xd5c28e815d0972 0x647a68e748f9b)))) (q (q (q (w 0x351c28587c88fb3 0x7dc18b861b0a6a 0x6435387cd1092 0x3d4a3e4c7d90a3a) (w 0x32bc32b83bd0bf2 0x3e2425c857f0816 0x231c41f861b02ba 0x147461287c9119a)) (q (w 0x340f347c98fb2 0x16ac2c08187076a 0xcbc1e083f71a8e 0xd5c15c8d411712) (w 0x21ec438861b1ae2 0x1f643e4810703ee 0x2532006cc250d4e 0x21e20f3ccc70c22))) (q (q (w 0x1a9c3d285f7001a 0x1564396886b0ab2 0x14741758b78801b 0x1cb42ac800d03ef) (w 0x30ec3df400d8ab2 0xeb401e83a28f4b 0x347ab85588f93 0x24a437a8428801b)) (q (w 0x1f6658d8ad08853 0xe42408c1db15ad 0xd842464819802a 0x115c073482d81d6) (w 0x3ac1b08a7c81cf 0x2867a680a09063 0x17c43e548338032 0x147438a81e6910f)))))))) (q (q (q (q (q (q (q (w 0x79e2ac8881106e 0x1c5653e82790b55 0x1c52448c72b1f05 0x21c41ab887b0c36) (w 0x20dc0068891110e 0x1f3244dc55903ce 0x226c4aa47cd8e5a 0x231a44dc00d0352)) (q (w 0x351c43847cd8f9a 0x1f3430d86fb0ce2 0x20dc0068891110e 0x79e0f385591136) (w 0x224446187cb1089 0x79c2df80950b8e 0x28204ac00d0032 0x220400c875f1122))) (q (q (w 0x1bdc53e40a18ab2 0xd5c0768db51236 0x105c02c839283cf 0x63c3bf878f0e7a) (w 0x16ac33886fb040a 0xfdc4188d711a8e 0x2840f3887b0c36 0x22440d483571a82)) (q (w 0x224441940a18ab2 0x63c7ab88cc831f 0x21ea0c7c0190ebe 0x1bac21441e79122) (w 0x186c38a895b0b42 0x9346da827f03ce 0x1564050818f01da 0x1bdc24640a19a3e)))) (q (q (q (w 0x63e0768ddb14fa 0x3404a80a10fd9 0x2547ab823c812b 0x3600685591122) (w 0x21e204ac16f10d9 0x8b402e40a1801a 0x79e05780de80bb 0x7dc05080191259)) (q (w 0x662ac872d0ab2 0x2860bb834b0b25 0x7de2a884ab092d 0x1b140cd89f90b65) (w 0x303c6e586870d86 0x66e188871f0c62 0x125a214c5c90b49 0x2f5a2acc45b0946))) (q (q (w 0x18cc57446eb8bd6 0x1d7e39a8c7e8c67 0x2a3e5c15918a1 0x5f470847cd97ae) (w 0x3abc27a80de9067 0x1802443ca1d0fa2 0xf9c65648918792 0x2bf413f489b97ea)) (q (w 0x93405f80cf1066 0x16cc02381a09153 0x1afc37448cf8b6a 0x248645088749213) (w 0x1afc191c3230dd1 0xe4a494c5110af2 0x21ca496c111179e 0x11c145493d8032))))) (q (q (q (q (w 0x25566478120929b 0x2e4c0eb495f8d7e 0xdf46bd89618616 0x2d408f80b90942) (w 0xeec0ac895f0012 0x1afc3528ca70a22 0x152c49484ab08c2 0x25841be495f8e5a)) (q (w 0xeec004811f0172 0x4841608a248173 0x12546bd830b0172 0x24a425586bf0d4a) (w 0x152c288872d194e 0x128407f89548173 0x1a9465386bf0172 0x1cb42a5851108c2))) (q (q (w 0x144439686bf18d2 0x228449e40b992be 0x4862a686ba823f 0x21f205cc0b910e9) (w 0x2e408f82c18532 0xc2e25b887c8173 0xb0643980190581 0x245224ac369092d)) (q (w 0x34d443a44b78a9e 0xef2160c2c110e6 0xb0248ac3f907aa 0x12ac24a49559242) (w 0x36643e644958a9e 0x12ac216836917ba 0x2e41de495f8a9e 0x4ea4b0ce2d0c22)))) (q (q (q (w 0x15ec1fc84a11802 0x1a2436089610a9e 0x1cb417881590dd2 0x27b44aa86a50172) (w 0xa344ee82c1051a 0x153c60240b98582 0xa5c05c42c18956 0x125c34685bc8173)) (q (w 0x1a7469d45bd8d42 0x21ac79888788dd3 0x186c116895092ab 0x221441188b712a3) (w 0x255445c88bd116a 0x229411c88a292ab 0x255444c88ab1106 0x2e41328aa718a6))) (q (q (w 0x1264071840b055a 0x574396857d1ef2 0x220e25785210a22 0xc641fe8ba90c8d) (w 0x2c5c374830d0626 0x1cb42be88830e5a 0x992189c4af02ba 0x22da189c3130a9e)) (q (w 0x22b444288231ee2 0x1ba4507886c8dd3 0x16f45e9817b0b7e 0xff434680e301f6) (w 0xdd42be84970932 0x1a841328aa70a9e 0x57405c872d0626 0xf4457a4313895e)))))) (q (q (q (q (q (w 0x9ac0b083bd07aa 0x1bb21e8c2cb049a 0x1cb469383d1158e 0x12bc2bc854b1b3e) (w 0x22da1e8c72d02ba 0x208c21f85d309aa 0xef445c88ad110a 0x349c15680b907a2)) (q (w 0x15e42a58d9f0816 0x21b4396815d095e 0xef422083138626 0x15e42a58d271b3e) (w 0xf46396815d095e 0xef2374c43504c9 0x12bc0ae857d0a9e 0x220e28885210e5a))) (q (q (w 0x220c1e886e90625 0x153c638431387a2 0xa86150831287a3 0xa82189c54b1251) (w 0xc4c7b942a18552 0x57415082c1095e 0xc4c1de42a18e5a 0x1ba655082c10553)) (q (w 0x27a20fbc69d03ed 0x27b428e889d0196 0x27b442048838a4a 0xbac292851d1106) (w 0xe941d585870dce 0x12dc2a78c911ada 0x2f440058ce3077a 0x1cb425583130542)))) (q (q (q (w 0x10e401c8c9885d7 0x2c0a441c3710956 0x184437288998cfe 0x1cb429083711106) (w 0xbae175800b0956 0x2cf2441c0050205 0x13942ad489d85b2 0x1bfa272c499093a)) (q (w 0x3722451c53f0c42 0xdd466748a58b86 0x29e438549298c7a 0x121a4aac71d1b5e) (w 0x4424b0caa31d9e 0x1544727498f801e 0x11c32d49c78d3a 0x146c23940479b5e))) (q (q (w 0x3c2a4eec3bd1356 0x178476449df85aa 0x1ae635c8eac93cb 0xed24f4c1e10371) (w 0x108c26a49f989de 0x28962eb859089ab 0x290e2808b451d79 0x2412526c6b31d75)) (q (w 0x234252fc4550a82 0x2c62538c8a10032 0x2743c44a798aae 0x2761b18af70f86) (w 0x202413f82530f11 0x404e862d0eba 0xb40598de0813b 0x38ec6e2828104f6))))) (q (q (q (q (w 0x7da549c1851a8a 0x28d254cc5511246 0x12bc2be4aa18c0a 0x11542688486957b) (w 0xf0e1e383c2958f 0x1512566c3cd14d5 0x1af46904545928a 0x2b3e2918c96928b)) (q (w 0x93406380db01e9 0x2b5e0638e3e81eb 0x2b660c6835b0b55 0xdf2574c37d0941) (w 0x146c54f4af587f2 0x1c842a88abc953f 0x43c5628b86957b 0x2c0e5a8822e958b))) (q (q (w 0x243a582c2fd1745 0x2d02586c3310bf6 0x11ea58bc56b09d6 0x154455c4b1b8a3e) (w 0x152c28785789573 0x2cfe2fc89ea963b 0x14224c0c51f1301 0x15047a74b478fd2)) (q (w 0x2fc284874708aa 0x1fa406780d30196 0xf7c77286d696a3 0x17ec36a4b718bf2) (w 0x2c362818b0c96e7 0x2de606080d10e8d 0x19225bec4a308ed 0x2e4e2dc85b30436)))) (q (q (q (w 0x11ca39fc5c50e7d 0x13e42b34ba98946 0x1a5c2f18bd2979b 0x38941028d7497bb) (w 0x121a5fac5ab193a 0x2c6a602c4551c26 0x152c6404b1b8972 0x253e0ae894e9817)) (q (w 0x33fa606c6730915 0x174447d4c178d86 0x30ce227846c983b 0xe9a4dcc9b913a5) (w 0x7d41ea81790036 0x1b5a61bc9d30b1a 0x30fe3c98dc305b2 0x320407c89b50015))) (q (q (w 0x1a044dac4a90936 0x2fc39e4c518d1a 0x31661a887ce98a7 0x1054633c4fd0ae1) (w 0x18ce1ba863298d3 0x3192635c7311a65 0x1232636c9af0682 0x7443244c718a76)) (q (w 0x143c28d8f7898ff 0x26aa647c5790afa 0x2f7c24e84df0802 0x125a24ec6a108b6) (w 0x325e35085b3080e 0x326620184070931 0x159a5dcc0631771 0xc408845498a92))))))) (q (q (q (q (q (q (w 0x2fc3a04c9f80a2 0x329e031892c8e83 0x3c1c5e94cad8a6a 0x1a841ba8a889973) (w 0x331628d8edc9513 0x2a9c6628b1d0779 0x295e0288a56963b 0x4da663c2fb125d)) (q (w 0x138c09240b5816a 0x333e22f847689c7 0x20ca668ccd10cd9 0x19c1d34cf3859e) (w 0xfac6de4cf786e6 0xb642fe86dc99ff 0x346e2e98de69a27 0x15c42b583e70855))) (q (q (w 0x347676b827c8857 0x2ebe3e88887175d 0x1240d689a70229 0x269e1e08338835b) (w 0x15d2690c54b1979 0x2892691c4330e5e 0xdbc7314a258b0a 0x34be28b84749a57)) (q (w 0x140388a1706fd 0x34c638e8b6c942f 0x34ce27c8bab0ae1 0x14c269dc60f1dbd) (w 0x12326a3c3b70776 0x2ace0768d191566 0x130a10fc21f0125 0x128c58e4d5f895a)))) (q (q (q (w 0x199411d864a963b 0x35ce16f832c9adb 0x15fa6bdc2531065 0xbfc59a4d859cd6) (w 0x35b43374d9985fa 0x1744115865e9adb 0x36f630c8aa29b67 0x1b226afc7331abd)) (q (w 0x139e164869309ce 0x272364c43b1821 0x17ac364409d9526 0x8ec5738f148d93) (w 0x127405b86928477 0x116c23a847709c2 0x18ca05bc5850d42 0x181c0a6449d8d42))) (q (q (w 0x2de00380b68c67 0x2a4e5fb8cb106f9 0x287210fc409043d 0x125a204c05900a2) (w 0x1e12573c45b0952 0x1a94609478582e2 0x36bc023837a9823 0x32c634f8bb69827)) (q (w 0x19ec229883304fd 0x372e38f8c5c9b93 0x245a192c325026d 0x376e1fe83f91246) (w 0x1a64253845b092d 0x3846304814c9bc3 0x8ea3aec75d17e1 0x544f3423b8e56))))) (q (q (q (q (w 0x38b634e8ef697e3 0x38be38b869d1de1 0x38b25f8cbf108d9 0x86c2dc4e2d8e2e) (w 0x1a841b785850bb2 0x2d6a322c6450c92 0x9246c74b5b8d3a 0x18dc2ab8b5a9b1f)) (q (w 0x38e6009816a96b7 0x1272525c3311495 0x258c37e449d8baa 0x1be41f6838c92c7) (w 0xd9a71ec53f081a 0x38fe1c68395005a 0x391629f840d0acd 0xacc36a8e7b1545))) (q (q (w 0x3936357890b136e 0x36ae2c285db1b55 0x393e0688af708d9 0x318a730c69d176d) (w 0x117c68a4c6386f2 0x1ac1b686e09cd7 0x39d60a885308dc3 0xef273dc6a10935)) (q (w 0x5147264e7d8a36 0x1e0c1804e9f8ad6 0x1abc37e8aa3041a 0x321a750c7cf0f62) (w 0x2f1c5b74c878292 0xe4c4d3839096df 0x3aa62aa89f09d4f 0x2e1a5ecc6c317b1)))) (q (q (q (w 0x3ab60058eab8696 0x4e25c0c71f1701 0x8744e44139800e 0x87635e8709057e) (w 0x2e6215fc4090fa1 0x3a02757c343151a 0xd32740c5850bb6 0x314a1edc02107b6)) (q (w 0xf9444d4c53819e 0x115422b89cc87cb 0x210c065885c9137 0x1a8c1b9819e9d73) (w 0xdce5118a68833f 0x288e03185d30721 0x33aa4f7c46113dd 0x305c1de4a6982e6))) (q (q (w 0x22844214c178c7a 0x24844394ceb9082 0x3af6065885e9d77 0x357443b4ec5908a) (w 0x3b1e4d5858c9abb 0x30944498c1d1191 0x30960008872983b 0x21ca1f0c01f07c1)) (q (w 0x117423b4ec981a6 0x3b1c1498a249d97 0xa4e2eb85851356 0x342e22884f31a15) (w 0x39ba708c3411c21 0xf42737c6d90566 0x291c55043d182be 0x252a523c605029a)))))) (q (q (q (q (q (w 0x260443b4ecf8cf6 0x2ae634e8ab89daf 0x3b7613e8d5904fd 0x1d1c4f583331d25) (w 0x189c54b87910786 0x94c2cf84268667 0x1f642a083330902 0x2ad41ab890b0366)) (q (w 0x241422a83328367 0x6cc17e86f71bae 0x18020d9c357156a 0x33f2199c7cf07ee) (w 0x12061e189eb078a 0x201c24384550665 0xcce3c887931aea 0x242c2cfc20d1545))) (q (q (w 0x33f62ed8f688fb3 0x3682006c5970019 0x1c9463c4da183a6 0x1c963928bec98f3) (w 0x48255ec15d1579 0x12ac25b41218d86 0x2fb62308c0a896f 0x2df2605c4ab1a55)) (q (w 0x155c6ed4b7d88b6 0x376e3958e469a57 0x27920cdc69f0335 0xdd464b49e58cfe) (w 0xae62e582b8992f 0x2a6a723c5c31d65 0xd446384e938b92 0x172e2e58bb898e3)))) (q (q (q (w 0x8e24aac04712a9 0x17442ff42398b8a 0x13560d484d48bff 0x2ac05282150125) (w 0x8562228d30814b 0xa7c51b8f170001 0x228443f489f913e 0x38c125867c946f)) (q (w 0x1abc5758a5d05f6 0x38ac6df424b889e 0x150c6b886af0496 0x311a125c44f090e) (w 0x92c43f4bb98c12 0xf84761424b9142 0x57414843e18c0e 0x1d5c2bd42918e6a))) (q (q (w 0x13ac282855d0e6a 0x17e40a64bf197e2 0x396c2cb89cf1bc6 0x15045f84eb3889e) (w 0x294a5f8c44f0a6a 0x2fc44e78eb309e6 0x113c3578e2b1cb6 0x165c44f84450702)) (q (w 0x18ca759c8a110fe 0x2fc44e74edf867a 0x378c5f58bb49dcb 0x2ed61d884f31cca) (w 0x16fc1de8c5b1101 0x2fae75985850002 0x19a42da8211119d 0x227c76f8bea9ddb))))) (q (q (q (q (w 0x1c743618e8e97d7 0x227c5f588811d1f 0x33c46d44beb9d66 0x151c6ab87f30cea) (w 0x34f452e83eb1a9a 0x2284481844f0aba 0x151e42788bd01da 0x11b44c6850510fd)) (q (w 0xdfc1978045022a 0x130403b881b0ea2 0x113c450847d0aba 0x172443c4077913e) (w 0x1dc3f9c86b0ea3 0x2fac41b83bb0002 0x38ac2a18bf080ef 0x21bc51b86af1a7a))) (q (q (w 0x11141c0888100ee 0x144c3af481b913e 0x214c14f89ec8ebf 0x3343af88610b92) (w 0x2fac44f84450002 0x214e083881b0a9a 0x20e406c829f1075 0x1d7c42388350b92)) (q (w 0x214c2a684450522 0x206c44f8beb0002 0x206e50e8d288ebf 0x3b9241dc71d0241) (w 0x23e43578e2b1cb6 0x227c2228381089e 0x21aa267c4cf17d6 0x42e480d31c96)))) (q (q (q (w 0x1de03b84cf0ebe 0x21fa267c5991545 0x1d7c41d88a100ee 0x2ed42a34077913e) (w 0x227c32683810e3a 0x32dc1de4547946e 0x1b2403b82a70b33 0xa9e44f80010b7e)) (q (w 0xa9c2ccc599109d 0x227c00085bf0d92 0x227c123854700ee 0x9fc5b48d4a854f) (w 0x29742cd80d10182 0x3b42278001176a 0x18dc18d870a8b37 0x166c447431b996e))) (q (q (w 0xa9c44288390b37 0x2fac44f864d0702 0x166c44242a7946e 0x2fc46de85f48b37) (w 0x11141c08735048e 0x19345f5859b0ebf 0x1abc7158381113e 0x166e2278a371cb6)) (q (w 0x396c2cd875f1071 0x113c15386af1c56 0x2fc2153ca37113e 0x11141c086af1c56) (w 0x34f41f58a37113e 0xef22cdc0ed14ba 0x3cf40ac8d630636 0x334430859b0a8e))))))))) (q (q (q (q (q (q (q (q (w 0x227c2df8d3d0a6a 0x211c45a81a900ee 0x2fac00082a70b92 0xc6e5f58878854f) (w 0x18dc0f58ec30779 0x111430489fb188e 0x22aa2a3c5bf0eda 0xef2147c0d3051e)) (q (w 0xa3c427459b8d92 0x1724153828f912e 0x1b223afc0010636 0x151c40a8ec3038a) (w 0x1dc44f875f10d6 0x418d85c9054e 0x1dc38e828e80ef 0x227c000831b0b92))) (q (q (w 0x133c4e74077854e 0x2ed47158e5b17e2 0x113c00080770d5e 0x227c222864d0702) (w 0xd3c74e4077946e 0x14d4275848708da 0x1cd40ae829112ea 0x1de44f8077089e)) (q (w 0x1a1c4fe82110b69 0x3ba44fd41c58d36 0x1c742df86311d1e 0x24e41438708851f) (w 0x1b0c2a681c7034e 0xd3400283bd003a 0x5b43378433087e 0x307c11f86090ec2)))) (q (q (q (w 0x1c742df81d1051e 0x71e3188954834f 0xc540e3814710f1 0x403b81a708fa) (w 0x51c00041c788ce 0x154c609887900ee 0x27f20a3c07708fa 0x18c462e870b1e6a)) (q (w 0xc3438542878e3a 0x119c0d381470e3a 0x2182147c00100ee 0x364153c8590b8e) (w 0xc32267c0010637 0x403b8467034e 0x1dc08e84ce8a8f 0x32ac289831a823b))) (q (q (w 0x307c0b78191023a 0x18dc1de863903ae 0x2bb43418287051e 0x51c23381a70a8e) (w 0x47638e800100ee 0x74330800517dd 0x474610858f069a 0x16fc2a38aed0d02)) (q (w 0xa1c60f81c70e3a 0x423381a7028e 0x76147863900ee 0xa940a984cf0321) (w 0x1a9c2bd85750992 0x7438e843f08fa 0x69c0a38287183e 0x47603b800108ce))))) (q (q (q (q (w 0x16540b780d90321 0x47429183d7054e 0xa1c60f801d0c0e 0x16fc23381a7028e) (w 0x23f200ec0770002 0x21c208ec8cb0b9a 0x7443d414780ee 0x7600081470b9a)) (q (w 0x28e20a3cdbf0cf9 0x54e2c2894902de 0xed20c8c1130001 0x38ac72d854119c2) (w 0x42df844f12c2 0x6640138a370cea 0xa6c069884e834f 0x186412541c7917a))) (q (q (w 0x336c6c486a3069e 0x15043e7424b8b2e 0x1f8c6d38961050f 0x22ec3578e2b0cfa) (w 0x71c0d3824b115a 0x42df844f1142 0xa1a0d3c1990b2e 0x19f43f189611cb6)) (q (w 0x16fc22786af1c56 0x66451b85970002 0x1dc00e81a7049a 0x54c436801d1102) (w 0x1dc00085bf08ce 0x22c0004153800a 0x54e0a9886b00ee 0x6664098e7112c5)))) (q (q (q (w 0x201c4f58ce90c01 0x36c0638ce1110e 0x203443741a78d5e 0x1dc00085bf08fa) (w 0x174c435858502a6 0x21c4227894b0002 0x38ac75841c780ee 0x23345da86af1cb6)) (q (w 0x740c8864d089e 0x662125c077038e 0x113c72d85971b52 0x64432686af1c56) (w 0x206a143c077038e 0xd441c280d10182 0x225c40688bd145e 0x11f412585d3050e))) (q (q (w 0x1dc00085bf089e 0x71c2c28153003a 0x7600e888082a7 0x193414f81a710d9) (w 0x1abc715844f1cb6 0x1dc0c881c702a6 0x42e9886b003a 0x66200ec07710e2)) (q (w 0x7443f41539d2a 0x42e388791142 0x275a00ec07710e2 0x66616a8deb03ca) (w 0x370c61f850913d5 0x1e2c3f283b50d5e 0x71e27c86d8834f 0x302c24e8d6f1e49)))))) (q (q (q (q (q (w 0x1ac426886d88497 0x2407f8ae8850f 0x2d8c0dc428f8d4a 0x193c1f48a648537) (w 0x2a8c2b38a97041a 0x3ec005429f9216 0xad4159827c854b 0x16142ec8956856b)) (q (w 0x1544640431b8d42 0xe5c776434d8d3a 0x1a842d9817702de 0x17540a68a350b0a) (w 0xe162f48c8282df 0x3b45178cff0911 0x228400c88d2872f 0x125c21c837c87af))) (q (q (w 0x19fc1db85751922 0xfac72c44398d12 0x4bc09889b68993 0xfa41f38aa2899f) (w 0x216c00688668a8f 0x81410685aa801b 0x1d7e695857c8cc3 0x1e2e2bc83d30af9)) (q (w 0x27f23f2c3dd1855 0x1c408a480d8c7e 0x206e1a58b7c902b 0x172441dc1851231) (w 0x117428789ac90a7 0x221e2d1895a910b 0x68a1bdc37b17a5 0x1d220d1c5b11e5e)))) (q (q (q (w 0x10411045b182ce 0x1062ea819d0b6e 0x275a110c5df06fd 0x1c7c5b642cd859a) (w 0x3d941a08c368b6f 0x32942c6488f8b0a 0x36b415d4897867a 0xaee0708a1d0e92)) (q (w 0x24ca44fc5d5119d 0x22ae25780f908c6 0x1b5245ec99d0779 0x14ac5c3491989fa) (w 0x24e66d48be49267 0x14dc1da8b0118cd 0x39324a4ce150a76 0x3cfc2b589b70256))) (q (q (w 0x1f62095c53d09de 0x16b41c9494b8a7a 0x2024405878f0812 0xd445c645ad8c5a) (w 0x319400d899a8c5b 0x19e459049558d1a 0x258627c8c3292af 0x15ba4c6c2851825)) (q (w 0x39bc4f5499d881a 0x174c5c449ad8d5e 0x29762ea819a9473 0xef2574c7210241) (w 0x18c4747871d101e 0x75c4fe825a901f 0x7fc10185aa84b7 0x2d8e1f38d4c93fb))))) (q (q (q (q (w 0x1b525b4c5070db9 0x2db627e8567078a 0x2e2620a83311c19 0x19dc13f8bcf0b51) (w 0x36ca5c6c67b089a 0x17644474be58bfa 0x2fae5f28cd4911f 0xe525f7c5391b85)) (q (w 0xeec5ec4bf180b2 0x19740ef8b0297b3 0x371c68c41df8cae 0x10146fa4b0381da) (w 0x254c48a83a8880b 0x5f414d49158be2 0x154e2a98aa48537 0x1a6c3188585113d))) (q (q (w 0x143c2a6894e913f 0x2a9664d88de92a7 0x21fa1e3c3c71441 0x381c5b74a218032) (w 0x302e5cb80e096df 0x307e2c285d51845 0x308e34d86c30e11 0x1adc12982fd0579)) (q (w 0x30de7678a0a9867 0x2dbc0648afd165d 0x23625b7c063028a 0x1ca44c94c3f89f6) (w 0x311e7bb86b89327 0x2a0a633ceaf0751 0x3ec6314a9d953a 0x320e12a8d7a98c7)))) (q (q (q (w 0x273e29e8e5b139d 0x2f62652c5a31419 0x29d437f4cab8aaa 0x26ba37fc2fb0dde) (w 0x3b242f986830976 0x21c4151887b0e62 0x336e36183bc996f 0x31aa67fcafd178d)) (q (w 0x10740a54c6b8d32 0x1e4c3a288070ece 0xab465b8836883b 0x34a654b8a64996f) (w 0x3a45de810b0375 0x278479882fd01ca 0x2db466a4d3d830a 0x35ee35781991216))) (q (q (w 0x189c0c58d45041d 0x83a6d3c2ff040e 0x81c313818b164e 0x11944ae420785fe) (w 0x352a107c6c30aaa 0x19cc22a8b6d019e 0x3b424480e7091a 0x25761678b4288cb)) (q (w 0x1b745f4c3c917d1 0x19cc06d846d19de 0x36f612684f9038e 0x25f2278c4f10e1d) (w 0x4526dfc2071bfe 0x32f2604c8151812 0x25ca65ec69d0aaa 0xdb41d149738a36))))))) (q (q (q (q (q (q (w 0x37d6699842a9b8f 0x1db2128c2511ba5 0xdbc5eb4dd38aa2 0x15642994e158bbe) (w 0x20d225bc54f096e 0xb5c6f5453385ae 0x2aa45538d849c97 0x213a6c2c73502b2)) (q (w 0x396606582d7136e 0x21b472c89ed10b5 0xef428780b910fe 0x361439a84eb0d92) (w 0x166a4f6c4450956 0xa5c4f68c550a96 0x12da2cdc735051a 0x12de1db83bb06d2))) (q (q (w 0x27b642680d311b1 0x214272cc4c5109d 0x27b472c89b705ae 0x152c27583bd0a36) (w 0x166c193857d0afe 0x12dc146886d052e 0x1a9422284ab1b0a 0x366a2cdc0b90e6a)) (q (w 0x1b224cfc86d133e 0x4846e983bd0486 0x1a946c284b70b36 0x111439a80b90956) (w 0x166e00e8872896f 0xf82364c2431a75 0x111414a8d9d0a46 0x210a1f0c263067e)))) (q (q (q (w 0x397203bc84100ee 0x13040388cc10442 0x88619f83b7000a 0x88403b83e11761) (w 0x146c62b4077896e 0xef203bc077096a 0x1cd4188812118c2 0xef42878c568243)) (q (w 0xdac7314221896a 0x15f41938ab6867f 0x111439a8c070806 0xd0c110833f000a) (w 0x111425a86eb096a 0x15f426f857e8443 0xcfe2cd8874864f 0x21ec25b80770442))) (q (q (w 0x8862828b3e80ef 0x10041a084b51d35 0x12d422287350afa 0xe8c1b680788687) (w 0x12d422283410ff6 0xdae0af85eb020e 0x91c2fa896f1a2d 0x111439a85eb06d6)) (q (w 0xef41a183bd096a 0x15742854343867e 0xa5c299886c86d7 0x390c35786d9051a) (w 0x22041b58d2d09d6 0xd0c6a487350172 0xcfc442833f0242 0xef2090c07710f6))))) (q (q (q (q (w 0x12ac4af8a8d1a42 0x31521a1c5eb0d4a 0xd0c090436b8a96 0x3b0a090c07710f6) (w 0x1cd42f586c902f2 0x25ca146c295051a 0x744694343896a 0xa3409043e191be)) (q (w 0x1de438887b00ee 0x48609b84e3027d 0x39244c1428d85da 0x14fc3148aa2896f) (w 0x27ac5b6829e8983 0x26dc16c82d10256 0x216a095c5010d5e 0x345214fc4f90a02))) (q (q (w 0xf5c46f42d189d6 0x14ce53888dc87af 0x19222fac4fd1bd9 0x185a314c7310e36) (w 0x1614512858f068e 0x2492364c1790bae 0x1bae74089e5148e 0x37e2137ca4704dd)) (q (w 0xd2c3f2485b819e 0x175c2c2889512d6 0x257e05f84908fcb 0x22224b5c0d311a9) (w 0x3b2441b496f81a6 0x27962a68c2292e7 0x21cc4f6c0d91069 0x2cfe220857e956f)))) (q (q (q (w 0x4da660c7491291 0x198c5f14d1789c6 0x2f7410d803b0756 0x16145338273150e) (w 0x2f4c1db8f028077 0x86e2c28a950c92 0x1772331c5371ea9 0xd6424645dd8e62)) (q (w 0x13bc2b3473181e2 0x2f7663d8bfc97a7 0x9f413d803101e9 0xb0c62040f5849a) (w 0x32ca161c55513de 0xea12fc6c104be 0x9cc34b88cf152a 0x130c2eb858514ce))) (q (q (w 0x9f464182808077 0x2f8e31e8c5e952b 0x33ca152c2a517bd 0x31061358bfd85aa) (w 0xa9615280f917bd 0xa4e60b83b90525 0x86a60bc1d304c2 0x9cc34b82850c82)) (q (w 0x1b2210dc5d714ce 0x11746974c5f83a2 0xa7614e8a249967 0x21ca512cac115a9) (w 0x16ec63f4ac1855e 0x134427f45bb8386 0x1c4410e456f8ade 0x1c466718bd6843b)))))) (q (q (q (q (q (w 0x326256ac157167d 0xa7259fc3751972 0xed214ec5d70b0a 0x155c4e44bd78832) (w 0x14dc5e94c7f8c7a 0x32e61df83bc9933 0x370a679c4090221 0x2e546d44d2d8c42)) (q (w 0x34ee16183bc9a5f 0x21d2258c4b110e1 0x41c25881c18382 0x12c615182631dd6) (w 0x41c15182630381 0x29dc61541c19dd6 0xdea53bc5d70b0a 0x30ae2c2800519fa))) (q (q (w 0x124c3098a33150d 0xee44c88a771e02 0x70425384b10702 0xb1c34885d70b0a) (w 0xa8c1318261000e 0x1b921dcca6704e6 0xee41de86110d52 0xaac2dd43b98d16)) (q (w 0x27bc1de86111276 0xa8c13186970772 0x7042eb8585186a 0xee44cb899e8773) (w 0x129c15182631dd6 0x1bac13743b98382 0x129c25883810e46 0xee443b426f8382)))) (q (q (q (w 0x19221dcc1c1095a 0x70c46786111a76 0x98c53382730d2e 0x74c2eb85850546) (w 0x265c75e45bb83aa 0x19242498c3509d2 0x118416182c91726 0x12b41518eeb0d2e)) (q (w 0x1b040ea85d70b0a 0xb0e0e0826f0772 0x5c4005846304bd 0x36ac16183bd053a) (w 0x9bc0e083b90b76 0x16cc155821a84bf 0x3bac08384ad098e 0xe042eb85850d2e))) (q (q (w 0x98c0e084a70962 0x706137825f0546 0x15fa10dc9ff1eb9 0x57c1e88d7904ca) (w 0x70439384c284bf 0x9be38d84c28383 0xa741ea85af02f1 0x74425f81c3067a)) (q (w 0x98c13782ab0076 0x16142f181c10546 0x3b24775403b8bba 0xee01d84bb0546) (w 0x70e1268c4104fd 0x3354137cafd125d 0x2cfc62f8628853b 0x175c61a84c30fca))))) (q (q (q (q (w 0x299c13986970b0a 0x17740e082a304c6 0x3bec43984a70556 0xb2601d88708587) (w 0x21d41618d5f10ed 0x1a5c3998cd68587 0x100c14943b98bae 0x9840e88a8712f6)) (q (w 0x70400286c903a6 0x343c00482a304c6 0xb0c23e803b0bae 0x299c13986970b0a) (w 0xaac4448c351da6 0x3b4151824d01a6 0x3bac161864d14ce 0x22341dc896e84c3))) (q (q (w 0x1dfa149ceeb0546 0x9c1dccedd18a6 0x165c13f817b0bca 0x11f401d82a3049a) (w 0x299c77582c301da 0x98613082930b0a 0x5f4149c8a9147d 0xf5612680ed04fe)) (q (w 0x3b41648b2f04c1 0x9865338eeb0586 0x1ed432f83c90671 0x53c11684230ba2) (w 0x18bc71387d08847 0x1154211841f0c5a 0x20243f187b7084e 0x28743a3873b0ed2)))) (q (q (q (w 0x36d450582fd18a6 0x34c2e88063049a 0x7360e680cf017e 0x3a9a211c6550379) (w 0x7341ea446186b2 0x165c12680cb13be 0xa8c1618eeb14ce 0xaac43541cd84c2)) (q (w 0x15ea0e6c1cd04c3 0x2b5461444418882 0x7360e682c88963 0xdec3648009182d) (w 0x21fa142c2851856 0x1b5a0e6c1c1039a 0xf52164c2d51c3e 0xa4a1bdc24d13be))) (q (q (w 0x3b221eac24d13be 0x3bac34b872f19ae 0x3dac43b44bf8546 0x220453382c31dd6) (w 0x175c0e6887b097e 0x16141428c34897f 0x98c139869711aa 0x73423e803b0382)) (q (w 0x299c15180d30bae 0xb0c25f8eeb0556 0x12fc23e803b131a 0xec4c641c18586) (w 0xee16184bf08fa 0x23ac38c8cd712d5 0x1a5c2eb81c10076 0x12fc15181cd1dd6)))))))) (q (q (q (q (q (q (q (w 0x2a2a0e0c8790077 0x1a745ec41cd8d32 0xaae174886c850b 0xb0e2568c8f1bc1) (w 0xec34a854d17b1 0x462fd801085d3 0x155c48b84031391 0xd2c4f944bf8d3a)) (q (w 0x30c67884908987 0xb5c67786d90ce6 0x3b52248c501049a 0x2d8471b44c799de) (w 0x16be34484768a9b 0x252c3c189a50839 0x27ac0f4878d0ad6 0x4ac726441d936e))) (q (q (w 0x3354750441d883a 0x338c2bb45bb9216 0x69a2bbc885096a 0x2c14712854305fe) (w 0x1abc6b88aa315d6 0x175e6b787108ba3 0x17763118b4d0cb9 0x24d4051803d15e9)) (q (w 0x27aa051c4050106 0x13e424081c7175a 0x178e29f85390d5e 0x8522f2c6b304a1) (w 0x10fc4c942158bbe 0x18e410987068c53 0xafe6a082be8427 0x11ea317c53b1339)))) (q (q (q (w 0x2a4a31cc529068e 0xed2324c3bb0aaa 0x34fc70146979c4a 0x1972354c481091a) (w 0x257a360c6231696 0x29b416786c9849e 0x2fc50e46eb8d5e 0xe2436086eb147e)) (q (w 0x1443578a6d0d52 0xef2354c5cd07ee 0x171c0c7471198ea 0x107c5f2418f86ae) (w 0xe5238dc97d034e 0x122a3bfc3c7082e 0x198444d81470166 0x38941c4838b143a))) (q (q (w 0x188c6dc86c10bfe 0x14c1fb86af0ba6 0x1f7c128478380b6 0x186c6d98b350f26) (w 0x287471284170a0e 0x37ac4f585ff0e36 0x1abc2e987831b86 0x17fe02d805307ee)) (q (w 0x28fc3a380b31ba9 0x12241c48be50f22 0x150424383170fb2 0x14c35785ff08aa) (w 0x1c8469540b380b6 0xbcc43645ff957a 0xb9e173886c85e7 0x21b2138c27110d9))))) (q (q (q (q (w 0xb8c436425784ae 0x5ce0b9886c85c7 0xac20bbc17710d9 0x98c0bc42b184c6) (w 0x1c6e4c5886c82f3 0x21b2163c263058d 0x2dec43642f585ea 0x1e364bf886c8f07)) (q (w 0x21b23dac26318c9 0x39e443642f785ee 0x2226782886c8fcb 0x3862050c0a110d9) (w 0x98c00f489b84c6 0xdce1b9886c803f 0x21b2467ca6910d9 0x98c447416f82de))) (q (q (w 0x23561318954911f 0x21b2131c26318d9 0xec469486d983e 0x12bc32448d391ae) (w 0x242c1f8854491af 0xe4a37dc6af0df6 0x135249ac5470992 0x25562e6864d0d4e)) (q (w 0x25ae0de8aab0725 0x2ef24b7c4cf0221 0x2d2c70d497b85fa 0x369432c8e130566) (w 0x38945518aeb1bd6 0x228446f46598d5e 0x33442848d391a6 0x338c6b7828492ff)))) (q (q (q (w 0xa162a8857d189a 0x262e251845b137d 0xf41b9868d135d 0xf666783a3075a) (w 0x38d24c6c69d1765 0xa2438749918a7a 0x316c31e85e70b7a 0x125c34686890932)) (q (w 0x1d1a144c36f0d42 0x2c8a2dec8331e3e 0x26ba4c9c45b094a 0x12324cfc4ab08b6) (w 0x364a4edcccb13b6 0x1bdc4ed49ef9606 0x1742519c0ed1b9a 0xb5c48e45d19a0e))) (q (q (w 0x29de66a8aea94d3 0x1a7436185550e09 0x2afc3458270950f 0x255a545cef90e56) (w 0x6145ca827b06c6 0x28746bf87d092af 0x2e0a549c0cf0212 0x15443af4aab8c8a)) (q (w 0xa360e9828c8ebf 0x253a56ac1631d31 0x253e2a88abd07a6 0xcf430385eb0b19) (w 0x12cc07d8114867b 0x1a0c23b4af580d2 0x2cfe1e686009647 0x17c62f880950b29)))))) (q (q (q (q (q (w 0x2d362f58bc10759 0x27825b0c6c117dd 0x1974106c209041a 0x185a5bdc5cf044e) (w 0x2cfc70b46e38dc6 0x174c5b74b3f8396 0x1f1420586cc96df 0xd3c0198363074a)) (q (w 0x2c142d58a0f0a7e 0xe0430d81850e7e 0xeb41e988bc8b57 0x237c2ec8c2f0752) (w 0x343422e89130b56 0x33ec1a083811116 0x41464545ab897a 0x164c0fc80248d9b))) (q (q (w 0x36c4366402582ea 0xb3443041f995c6 0x283c14d8183030a 0x12f436648bd849a) (w 0x33a45fa46cd88b6 0x123c30d86af1bf6 0x123e45888b51176 0x376446f89d911d1)) (q (w 0x283c45e818502a2 0x123e22d844d091e 0x38c08a815d1ce9 0x164c0b08881091e) (w 0x94275845d0c2e 0x16ac473448f8d1a 0x14ce00c85331162 0x240447681851321)))) (q (q (q (w 0x14cc47188f51172 0x21ac43d848f0ff2 0x7e4366834f0b7e 0x94341868908b6) (w 0xdb40058c2f0d1a 0xedc1d284030802 0xeb42f785eb0bb2 0x33ec48983ef097a)) (q (w 0x9c20fcc2970682 0x7e40bb80a10dc6 0xdb40058c2f004a 0xe943468691076e) (w 0x244c25e83ad0bd6 0x22ca012c34119f6 0x186c54e8a9b1ab6 0xc746c0870b1102))) (q (q (w 0x45422d8c8b10d6 0x29a447b40a1897a 0x21ec14b80a110c2 0x744323816109d6) (w 0x146c1ee859302f2 0x17ac2df85290a4e 0xdfc0228a17069e 0xe941d685d908b6)) (q (w 0x39fc48984bd0682 0x33ec22e8025077a 0x1b72012c3ef0d1a 0x9461740a18a02) (w 0x7e61e98530804b 0x1c1438783210519 0x302414b81048643 0x338c0fc84bd02a2))))) (q (q (q (q (w 0x116c0128cfb08ba 0x1c1418f870e820b 0x5e218fc56714ea 0x164c440801f0642) (w 0x197c32e85f90c36 0x23a44758829045a 0x16fc082831f111a 0xfe41fd89d3111e)) (q (w 0xef421783fd0862 0xd0427583d303f2 0x116c34686890d06 0x11740128ce30816) (w 0x89c6a8410599f6 0x4160828c2e83f3 0x1a3425e83411229 0x9467d891308ba))) (q (q (w 0xea44868f78863f 0x27fc23d43218d1a 0x1c5c30d888086db 0x2384413822d0cba) (w 0x21f400c83d71116 0x8b453f43ad88b6 0x224c47d88f5105e 0x23844a8882687df)) (q (w 0xfbc00c83d71116 0x1a0c1d689c91102 0xff421883fb08b6 0x17bc2f585d906da) (w 0xd0408283210b7e 0x942058913097a 0x39fc18f8cfb08ba 0x28f440f40259a1a)))) (q (q (q (w 0x3e342b84105906a 0x3b1408280250196 0xe8c2058445088e 0x13ac2f580250682) (w 0xc7e22e89ae820b 0x351c1bf8edf0a62 0x1574082847d0032 0xc8467c8eb88643)) (q (w 0x947624321804a 0x23544d743218642 0xe8e651800a86db 0xdb61a0807306d9) (w 0x17ac19087fb0746 0xedc76f837e8643 0xc86190887c875b 0xd043978b230be5))) (q (q (w 0x1814391866487df 0xe7420183ef1a8e 0xc8401d8ecd06fe 0x17ac1a0810519f2) (w 0xcf43fd8530820b 0x32fc131868d00d6 0x4140028ecb135e 0xd0423d85eb0682)) (q (w 0x1ac64683bc820b 0x11743da800b067a 0x11cc44a8ca10d1a 0x1b82035c5eb0682) (w 0xef43da800b085e 0x98e2f5834108be 0xc861de842f1b8d 0x14a428b8263135d))))))) (q (q (q (q (q (w 0x2d321cec10500d6 0x1ac28b839d06da 0x1ae2f58341020a 0x416190843b0f91) (w 0xc86444868d126d 0xc841a081050745 0x22c2035c5eb00d6 0x1aa082ca0714c2)) (q (w 0x524410406b863e 0xc7e0128571106e 0xc7c275845d1a29 0x10ec1de840b088e) (w 0xb442b8431f885e 0xc862758d7c85a3 0x21da1b6c9eb1101 0xc7e03584b5063e))) (q (q (w 0xe7603584b510ed 0xef21d1c535176d 0xfbe34386c3067a 0x3a1a022c0451299) (w 0x6760eb800b033a 0x256c26485a31385 0x13f42778d19141a 0x14f475b89eb05fe)) (q (w 0x193443f842f81da 0x27a2218c6050bf2 0x10ee0c28a9703ba 0x6e404b81dd16a5) (w 0x20940b082790376 0x211c4e18f6513b6 0x942f5864d0876 0x273a04bc53d1d46)))) (q (q (q (w 0x341c04b85c91efa 0x13bc6f5894b1216 0x20e44f584eb09fa 0xe0429e8431109a) (w 0x9430285f9073a 0x270c1f18090812f 0x172421d40918c9a 0x2a8c48582ff0122)) (q (w 0x1bdc4ab44319d46 0x10ee5ca83631d26 0xb4434189951381 0x181c1ce88df0b0a) (w 0x10ea168c06b094a 0x15843e282d10b92 0x10c42af853f178e 0x13ac27e84ef1bd6))) (q (q (w 0x210c472888b13d6 0x12940128381012e 0x181c2fc839d00d6 0x385c6df40978c0a) (w 0x13f4357824d0332 0xa72168c9eb09de 0xa7629f8bc7019e 0x16ec55184c10121)) (q (w 0x1c6c0cc82d1053a 0x13f42778deb0596 0x210c47289eb09d6 0xe7403584a5004a) (w 0x25c30286070bf2 0x9421788368123 0xe7404885f90c9a 0x256c2d188f6812f))))) (q (q (q (w 0x3b47b58d19141a 0x24429e8097109a 0xe742f580250c0a 0x28344438d768123) (w 0x25e29e80ed1a32 0x25a14ec2ef11c9 0x6442682d1819e 0x2fca14ec1a9053a)) (q (w 0x33c04b88df1b2e 0x2db42dd42ef849a 0x211c29e84551bfe 0x19f405882ef1086) (w 0xa7435781991bf6 0x6a42f8824d04d6 0xc7c03584a5004a 0x16342c0814d073a))) (w 0xd04048859502c2 0xb18bd6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,220453289377796),(6,47152682302493003382161436),(8,6571810230749138825169523169632326),(12,139102516093015),(14,123703179010133),(15,92370050850869),(18,14295834777),(29,2040039),(30,70125667490469417988948020),(31,13825794191),(32,72846562322396472862433415),(34,9076694405056833142919),(35,140203907670151),(37,144128933447737351),(46,4169432557562009690129),(50,122106193763040056035655730),(53,132505648406729),(55,62871559003799854209179781),(58,4706034071859284243751928628248601),(59,1013410529593393224),(69,109959283810345),(70,2662693),(72,72846525347849576175837239),(74,11342749748),(75,38386973832958182785490948),(78,424668942145445204006839788728132235133438911254267870346294931537924),(80,563009333559263261),(81,569512871704852527901645709457),(82,62871743399174749788635270),(88,72845639850073250402869303),(89,21104030033901640812728881618362900489),(90,6936696433976968110220),(91,8523382169133892935827),(92,16980385975),(110,1918587497651042828292),(111,3099179118368118587396),(112,3099287206958198734852),(115,51682885181459),(121,8855337975369738035254),(122,3173222820734921252888),(123,3173083187703512612868),(126,999917329071923353),(130,117659958190103),(137,131954818097257),(142,9298239987019668201577),(143,16979533911),(144,6936813529216949829772),(148,7268526128980571004936),(149,38388006895683750425165853),(156,8117549265122436939909),(163,36876001039406278252265522),(166,132506990731460),(169,123315119578146137243762764),(183,596759038729724015453832396852),(185,11611185204),(187,11074052148),(188,774711505958502453),(199,38387859348748909282779161),(200,1080973869852581973),(201,8486403077402872586264),(204,572025875844210733),(205,1148550411701772471),(206,4990069519723467428909853051076740),(207,8560329705973458854023),(209,4848070368971887026478075889385639),(211,21104030014089462360109902238228889646),(214,534838459649020275948580544521),(215,158880638222340),(217,2576175538225112369901912153579564),(224,2039910),(225,309501634506904309066553769988),(226,77078282337941882249027756),(227,563017030140862524),(230,9187491979034535583942),(231,220455974060076),(239,279807698175818431620207411216),(241,138546988810332),(243,3099179118368454131716),(246,9408979020804318355639),(247,119860794826897),(249,1010193228048634083570570797104),(251,9408852905719624179910),(252,4169432591649823121449),(259,572013781216280623),(262,61026586763311),(263,631415919036265033522105000068),(265,633902378359595188228338614447),(266,9408924972110761762992),(268,1013428127551529110),(269,1148557008704282830),(270,9408979025203304317148),(271,16040190086),(272,1067422939064475677),(276,633902377325937933076073472041),(282,8855337961076086874140),(284,4685981958108659130390),(285,16980517041),(286,1080990367828877417),(293,1085494518890553545),(296,549493036447866899),(299,12550823988),(300,2804229396311381688324),(301,77077544414123640489361580),(302,100617327526020),(303,77380587521267341637378193),(304,2039848),(305,596752993251985636876719521845),(306,139103322218702),(310,900805697582309448),(311,14646994047942407692292),(312,103366039732276),(322,77380661308242536896733344),(323,68725852823612),(324,77077544396112542662516937),(326,779210707002605708),(327,569519521387309359252769267859),(328,1085491220154228889),(329,17531453764976303055118361),(333,3837170492802037260324),(335,954848891298914397),(336,139103322169497),(337,2039860),(338,8523395679932774555780),(339,8486403079601895841820),(340,77380587521266242058567884),(341,12684861492),(343,10469679157),(344,1116992774421545013),(346,33539064520726),(347,4058752127206894723113),(348,3800421132488487018521),(349,18777313049620447998804776632820219908),(351,255042852133814457168388366345),(352,9445746393866841956512),(353,77380439947316950917095584),(355,100067571884085),(356,563017027187785773),(358,2029380564179484909574),(360,38386973832958183658029081),(361,4169324488765286457369),(367,12685000861),(369,139100906020916),(370,9445872508950931685533),(371,12684992564),(372,9445881520549575532763),(373,9335065929424181543044),(377,103915459944500),(378,139100905914420),(379,1153060607123234868),(380,9408979020801432281245),(386,174830805049398),(388,12818825270),(389,123709622493304),(390,17114325164),(391,8117414164280642871441),(393,9445872500154771898583),(394,140200551833772),(395,4685981958111276752969),(397,127008023060646),(399,132505447047369),(400,124808865546333),(401,1153060609606779041),(402,1157513075701792908),(403,9445746396066469249184),(409,2576135916889267167259876921819180),(413,972894631259349149),(414,132506319429833),(415,123709421158521),(417,123709353992393),(422,9408852906269715611783),(437,77380144799410672321093833),(438,139646366220380),(441,8560307180824805031988),(443,8191327264457945718919),(445,37782141857665005685907481),(449,88255421988844984502124548),(450,136905372737751),(451,68726725247027),(459,2069028635076703936651532179808262),(460,508960089374457885),(462,132505446981728),(464,129757875871940),(465,1148553161084338271),(470,8892294526561693524102),(474,224306412503116),(476,252556392699817351017065005062),(481,468425493705203782),(483,68727664648261),(485,563000536124137532),(487,140203907670055),(488,9445746394417134690449),(490,37781071932996831668412441),(491,1139537163924217958),(492,3837283095438514462745),(493,116561655931021),(495,138554573168781),(496,8486515701484524347494),(498,468430991934496847),(503,1148555909863686345),(505,140204712886324),(506,38387453479846891496267846),(507,572019280922140745),(514,126457260597391),(516,1787969185918369801),(526,314474553042857120344102854680),(529,34156176262740237086933000),(531,563003834994483255),(532,4464607518428148318249),(533,831929559901807477600748306448),(540,5192918373956085552022920585994445),(542,1035913683047718937),(544,77379554490089513793355921),(556,14351972260597132320786),(560,802216580738348209820047302660),(562,309516143240291881923102810137),(576,4686036001855420047430),(584,37782510923150869070675997),(586,9076811512392852299977),(588,999917878962077846),(590,132506655056079),(591,118211795779737),(600,633902377437140877203553362065),(603,2109625635283976939289021046382610),(607,77380661434343326463181007),(609,118761685950597),(610,1144030862040801305),(611,311998672226263456314032537639),(612,69827377619015),(615,69827377242141),(618,74962255762226326813351953),(619,29017651143494064922656795),(621,7423673909982550660257605707481129),(622,1787976884513071108),(625,121508518387858),(626,628947897159993720095716720790),(627,76776087812551869449257115),(632,631423777755140872551546732710),(639,37480131907821365579317276),(645,10805313560),(646,160531650773029),(650,1153024869437792305),(652,9445872513898667016349),(662,9445872513898600054941),(674,3542202753600629358668),(675,69827377635407),(676,866596112242166784197556568142),(678,34155991687203214269472790),(681,77380661380305078804144288),(684,9076811516241478590662),(692,224853684854790),(695,2515258979331053215718157349814300),(699,8302034753247149367456),(705,26106183779),(709,819740897712709657),(716,42540184500301860198256344425569435672),(717,123709286195287),(719,572025878461538351),(726,171520924371698959144977193805692927156242),(727,138003206545604),(728,15089675365617135403014),(731,9408924972660920287408),(734,67294276837966923028887300281303449604),(741,3800358072196287201305),(744,314474553079809160783900344375),(747,574474001996506921287833665669),(750,4685981958661032509487),(753,2576175538527343797788370534998086),(754,4612127419023585878035),(762,314474553005990655443782287404),(767,9408852906269715587225),(769,9445881521099398504638),(788,9335137992517187469517),(790,3837359664329499680776),(791,436896997912944672),(793,132506654974148),(796,118761551667357),(801,15089860038491833032708),(802,9372026984761090752713),(804,77078097834465200302645448),(812,4686036006805437251688),(813,140203907670182),(816,468430990793498671),(817,53332421566486),(843,1010196855490247782702537982030),(852,1416267481397020602674946701444039024436125700),(860,28412966872730374540148740),(861,1153061709118423223),(864,4686022496006152257583),(867,9076816018191838306482),(868,18136064248735107538690054),(872,3837138962656239214599),(877,69827377356839),(884,77380587521266242058526880),(885,314474553079579449162203340806),(888,237713202851774116047855476780),(893,38388006891177951707627582),(895,963875332141465697),(901,1153061708313116862),(902,391835709717291015),(904,9445872497405925638332),(906,33249297426088228964261943),(914,1139547610023633084),(920,423386198628032519),(924,563003286043729945),(925,213856219611140),(926,216055242866692),(927,4685981958111276490793),(928,218256615088134),(929,17531379946473710038433798),(930,213858904293420),(931,222652312633348),(932,224851335888900),(933,1135039063399170237),(934,21761550277852453192908804),(935,391858251249393671),(936,126451958226985),(937,4575283472122610491436),(938,3285261),(939,10805313564),(940,140204712902839),(941,207992062516618659903748325382),(942,3837386691972967055367),(943,77380661308242536896782496),(944,132504305901737),(950,9445881516150320717996),(951,3318049),(952,3350817),(954,3219749),(955,3252517),(956,342312608973602825),(958,3350821),(959,37783433377475084505653256),(960,3252519),(961,1153060607593054260),(962,1017930627264356485),(963,222855504012178968679329153063),(964,216057927548972),(965,9445746397715736666272),(966,1153060609606778932),(967,216060075294796),(968,222105241501740),(969,224854020571180),(973,3285297),(974,2662705),(975,3350833),(978,1463717709329129476),(980,3187007),(985,3350847),(988,3219781),(989,3252549),(990,3318085),(992,3187015),(994,3252551),(995,3285319),(997,9187491980684071469213),(998,70125667467947571359662214),(999,222657145061452),(1000,217709342736460),(1001,14647120165776485146642),(1002,14757823148216879308818),(1003,26643054691),(1004,69827377741871),(1005,3318097),(1006,1253430),(1007,27381252195),(1008,26374619235),(1009,27112816739),(1010,123151745204276),(1012,3318109),(1014,1384500),(1015,3318111),(1016,7969952814326302613564),(1017,126455112474729),(1018,3285359),(1019,8892371098750474723463),(1022,1085491218744549509),(1025,7383104139014942495836986222895145),(1030,1148555909729673388),(1031,9408924972660920426702),(1032,38387859393796452441759781),(1034,7969898751338826875013),(1035,140202833862860),(1036,468414498118631429),(1037,123709488275589),(1042,572010484829118496),(1046,463922444504342535),(1048,4058752127208035393543),(1049,17531453724441157293981700),(1053,3837386676579804192790),(1065,4464575975085928947734),(1066,139100904914972),(1069,3320765255823653019654),(1074,314470623664994976676645617668),(1078,132506654711860),(1089,819738705199775877),(1090,123709756711113),(1096,1639371844329447468),(1099,8560307176430450032776),(1100,1130522268155822230),(1101,1139537709519003701),(1102,4649142491166938611741),(1103,9408924972107875860648),(1104,16979255381),(1105,572019281593229374),(1106,4169428079254102941764),(1107,118761551708253),(1108,119988027666791615414214681),(1109,1148541614467260563),(1127,1017926228882333748),(1129,9335088446873300566118),(1131,631423777459965944126303174809),(1154,463922444504809545),(1155,463924093772251215),(1156,1153060607593504956),(1157,69827377741886),(1159,563009333223923780),(1160,110621398472192531379150926),(1163,9408812373322977894598),(1164,563017030879158349),(1165,463922444504735766),(1166,563000534983155748),(1167,70126220757660545743331415),(1168,16980295765),(1169,1153061708313116883),(1170,1153060609606951132),(1171,1153060609002791125),(1172,9408884439714182652111),(1173,51682885394454),(1174,40878264097695863098152565067800059912),(1175,34088551882774),(1176,1153061709319864540),(1177,1139528917520515229),(1178,4686036001855554265096),(1180,30830781623002576042795014),(1181,1148557009912430812),(1182,139096341798996),(1183,1139529467276443854),(1184,1153060609405583580),(1185,3579060193706555678737),(1186,140204713058492),(1187,8053391384),(1188,15053106176229332672544),(1189,572025878663061551),(1191,9408852906269715570841),(1193,9408852907919050186905),(1194,544997682218082321),(1196,1040449724912705683),(1197,572017632124526614),(1198,68725651234869),(1199,18135842874295424141959174),(1200,563003285574426692),(1201,110621398517234025747955790),(1202,1013428127148482695),(1203,9335061429123893952540),(1204,10805780508),(1205,40878588655868438485289975538365308936),(1206,3172948079714691497988),(1207,4686035960620243927048),(1208,1253416),(1209,14228324405),(1210,77380144799410671112683673),(1211,1153060609002799292),(1212,1153060608666992819),(1213,314455812589526081664652034054),(1214,3320765255823988736044),(1215,10469679129),(1216,123709488275613),(1217,31131979875570177766735876),(1218,1139529467276443805),(1219,121510330744989),(1220,77380661434357069687218333),(1221,8302025744948517314766),(1222,9408839394920943370390),(1223,17593863946245),(1225,1148536116775346377),(1226,9076883578784056991945),(1227,139103053660317),(1228,1144045712428294318),(1229,1044959372659728548),(1230,436900846203641888),(1231,123709488275657),(1232,14647106647829904506884),(1233,563017029805056029),(1234,572025878662783005),(1235,1459212464192790532),(1236,130306960736462),(1237,119861063303365),(1238,38388006873148707509223452),(1240,7933005263191407771793),(1241,127558516768877),(1242,9076798001594171539609),(1243,69827377725500),(1244,9298240004618700071108),(1245,127558517137613),(1246,8892402627796425637969),(1247,8117549295912521187534),(1248,117112150016204),(1249,33854018585810625662386222),(1250,972895731307888797),(1251,1148557008301646014),(1253,900803498021822473),(1254,2292135137996457148764911801876486),(1256,3320792278522472734724),(1257,9298240004618700030148),(1258,117112082825309),(1259,32989040255012),(1260,572010484829143110),(1262,8302016736649616703694),(1263,562979093835259945),(1264,34088551882790),(1265,9335052421375286550675),(1266,9445881510652964200638),(1267,3320765255824928448516),(1269,69827377856604),(1270,702645110458195992),(1271,314468205850217692773788885014),(1272,139104127500494),(1273,118761685950660),(1274,508960090381426720),(1275,38085258954455229361668140),(1276,15053106167432971141196),(1277,9445818464106941382829),(1278,468430990793383983),(1279,139103053717710),(1280,83015275585544),(1281,4169401049959085973512),(1282,4169401049959085973529),(1284,4169292949822187552793),(1285,391843407506776071),(1286,4685909891719534927897),(1287,30240126844950),(1288,3800421122591875735577),(1289,563017031214399533),(1290,508960090515644448),(1292,14647138180724011745284),(1293,4169432588350818664516),(1294,218254266122244),(1295,10201243701),(1296,117106310848599),(1297,4464440867097980248089),(1298,609136625549358438073316745351),(1299,4132561606655657492524),(1300,4132561614353581309996),(1301,138001393885276),(1302,1148557009711145149),(1303,391858252256043033),(1304,9445818464106941358256),(1305,70126220505428727356121113),(1306,132506990731428),(1307,8322211925),(1308,4464472393944773500953),(1309,1153060607593136285),(1311,217707194990636),(1312,4058752127206357917734),(1313,309519165997576282116484087837),(1314,563003285440069692),(1315,9335137995815655211208),(1316,71333560125763489279221905),(1317,436895898602676297),(1318,4612240023311276949550),(1319,14351814601070975533060),(1320,9445872504003532390573),(1321,108308070047826),(1322,3800421132487614603289),(1323,328793011515498503),(1324,283758665985802284),(1325,1044959372659425413),(1326,140203907670199),(1327,572013783632502857),(1328,117651435364375),(1329,1144000075715485749),(1330,33854018585804027250196524),(1331,2039862),(1333,29017651170518961356374044),(1334,563017031214342189),(1335,4649007398023202455628),(1336,1139533859148005463),(1337,508960090515800137),(1339,314474552969038610054706028588),(1340,140202699579596),(1341,495453140528291910),(1342,4058752127208035762198),(1344,819740904289640502),(1345,572024230469492830),(1346,74357793311820262300000297),(1347,1153061708313092311),(1348,8523409190731657134287),(1349,139104395493428),(1350,118209782145156),(1351,1148555359034204343),(1352,1837535725022232626),(1353,1967626491485306554723745220673542),(1354,2287643987311497232388),(1356,77380661366794279854874822),(1357,4058752127206894788649),(1359,77379554463064067738771616),(1360,139104396042404),(1361,69827377872990),(1362,77078356138419077612617814),(1363,77380144799408473029337248),(1364,77379554476576516559077533),(1365,9372026980363044241609),(1366,118761551593565),(1367,4169432575156343218193),(1368,77380144799411771899838671),(1369,609136625549358370994986082329),(1370,468430991934283783),(1371,954848893110493208),(1372,1148541614467752086),(1373,1035937873579024425),(1374,1148541614467711129),(1375,1153060609606951100),(1376,14228357173),(1377,572025879736934494),(1378,544758604907153001020634963993),(1379,51133398310982),(1380,8892371099301170454694),(1381,1085494518219325606),(1382,32946770778245046251143196),(1383,68010268680581851062206621),(1384,463918595878494230),(1385,4058752127208035786790),(1386,4021858611570007154696),(1387,218258762801158),(1388,4058752127207096115207),(1389,8855121781692070961176),(1390,1148553161084879025),(1391,131400163344446),(1392,8855337954475728314409),(1394,1139534415280120018),(1395,9076798001594171441305),(1396,140202833830071),(1397,69827377872958),(1398,77380661402831873436532908),(1399,309519165997544756919897989124),(1400,1080973869852729385),(1401,138004548583588),(1402,968384431541919879),(1403,3136320334185749331972),(1404,4169432588350818648072),(1405,12483698833),(1406,1787959290313760772),(1407,69825498669118),(1408,1837530776884428881),(1409,4685972942113311342617),(1410,69826370822199),(1411,4169432579004164341805),(1412,279253416822448153),(1413,4575283472122610548780),(1414,563012081533165641),(1415,34088551653395),(1416,34156139369251540314693640),(1417,572010485097168925),(1418,572010485097603104),(1419,7933059328923166031904),(1420,1148540514956067020),(1421,1013427027301343385),(1422,9445818456958974992544),(1423,4575067281746162974748),(1424,3837386691973973729321),(1426,222653050986502),(1427,69822679752751),(1428,2576145820408806596963043438116868),(1429,138544975421525),(1430,508960089911697440),(1431,328785314934104086),(1432,4685981960860727042128),(1433,10805813264),(1434,2250764014361342476316),(1435,37782916774036839080493084),(1436,175375997321260),(1437,567488191557648428),(1438,567488191758975020),(1439,13429792697192867651637),(1440,120960709206217),(1441,68725651243067),(1442,68725651234845),(1443,122407281429727605179383836),(1444,9408965508355497582782),(1445,69827176046639),(1447,140204713017532),(1448,1002769818758124531896023425049),(1449,4132331908230449299472),(1450,314470621930798349222781698064),(1451,1040453574143418569),(1452,9076798001594171465878),(1453,1148557009375387855),(1454,9408979020803647135934),(1455,3837386676580274069545),(1456,172884214058004657791356654391719614857274),(1457,4649011904371877355596),(1458,68725651152941),(1459,9408974517205159870566),(1460,563009332217085981),(1461,105007051849766),(1462,563017030140936269),(1463,314473343563527075668684939289),(1464,623994324093756107127457292410),(1465,563017031214661709),(1466,96114288681857373186736174),(1467,4169401049959085973511),(1468,222656809082886),(1469,36574175367821401210085417),(1470,123709488275652),(1471,141295700902000),(1472,1148550411634589886),(1473,130857387614409),(1474,1148550411634532553),(1475,120960709206212),(1476,31435650361178962618818585),(1477,572024229395554336),(1478,609133602643964089856338354214),(1479,3099287206958534279172),(1480,3837359656632179695633),(1482,247720521641435143),(1483,57177356419077),(1484,1040449725718405270),(1485,9408924949568290160800),(1486,972895723387936791),(1487,207990551248609640027076575236),(1488,572024229395554366),(1489,69826370846779),(1490,1764713253186938012756388855562244),(1491,76170591758970140204089500),(1492,8302025743299115630788),(1493,68725181653069),(1495,8032143711632740490765482038706180),(1496,1499188),(1498,563011532180070472),(1499,1148553161084747948),(1500,77380144830938617283477677),(1501,1148550411634450633),(1503,1085498917339742412),(1505,1153060609002537147),(1506,1824027674583752780),(1507,1783495277937418316),(1508,136903963369685),(1509,7423673909982550660257605573017646),(1510,563003286044188752),(1511,9076798001593969074199),(1512,981902929958609095),(1513,563003286044237904),(1514,72846340893919642727358599),(1515,15052948532648913477649),(1516,77380661402831324217852123),(1517,633902378470248625024578281678),(1518,8302030247448498815182),(1519,8523395679932774531204),(1520,8117490733720645378193),(1521,9445881510652964102334),(1522,4612194969170645196841),(1523,3837359659931050475552),(1524,4132561604457372418052),(1525,172884213875406017351012975597966636539945),(1526,9076811514592278274183),(1528,3837283095438514397189),(1529,2089231806845254059076751080964100),(1531,1148538315999994054),(1532,42374132388109497791028127430919815206),(1533,1076486768202145926),(1534,309503447969474753250602401796),(1535,123709890928846),(1536,119859250946199),(1537,436900845800595473),(1538,563009333156831302),(1539,1035950524204638342),(1541,257516917532217056534802350086),(1542,67625804152854),(1543,140203907670193),(1544,8191327264458147291289),(1545,9408924972110023606472),(1546,140204712976573),(1548,4990042280206309504225034221305990),(1549,508963389319012425),(1550,1117024662406365289),(1552,135805256892580),(1553,9445881510652762874046),(1554,116556353568855),(1555,3837386660635610390535),(1558,9076770979996407218326),(1560,140204712829085),(1561,571990141984759834),(1563,391853303446970375),(1564,572019281391935567),(1565,1842020078028251140),(1566,232759931426677612220204130308),(1567,9298113844446847803421),(1569,123709823819977),(1570,1080990367828746281),(1571,232759024621528839717965201412),(1572,563003285842878496),(1573,442420),(1575,1126035162276708530),(1576,1022439175633936537),(1577,216057591832582),(1578,77380144799411771899830473),(1579,990910679573143685),(1580,14942268071505056833607),(1581,9408884439714182586569),(1582,9445881521099398504670),(1584,9445881516150522241214),(1585,8523368657784918974599),(1587,4706091021635264702561671072637064),(1588,563003284903239712),(1589,136905372664023),(1591,1787953244006555652),(1592,436896997912944662),(1593,9076770979996205965462),(1595,1153060607928934588),(1596,139104932864213),(1597,118761551708365),(1598,549493036112338997),(1599,77380661434359820211380431),(1600,9076798002144061571207),(1601,2029371555881054167044),(1602,1139543212446990500),(1603,436889297707253777),(1604,633902378359608698477062373582),(1605,1157543861758902408),(1608,1130525566757953671),(1609,633902378027517761154866208951),(1610,123709353959581),(1611,70126220951342823417462991),(1612,563003285842878544),(1613,1148557009375518910),(1614,572025879736934462),(1615,328784215422476295),(1618,314470321470447071964445335577),(1619,40878264097695863098152565068404097049),(1620,972865490711134217),(1621,77380661402831324217827543),(1622,40878122108417200277344613688752209945),(1623,9445872495206566863053),(1624,1148550411030290604),(1625,120411020501149),(1626,311979932732311739251640287236),(1627,16711024712),(1628,14631419981),(1629,4990042282019735149658621567631494),(1630,1148538315999994006),(1632,309519165554809363059594805252),(1633,140204713058524),(1634,77380144799408472895103136),(1635,105007051874326),(1636,30829748465705265861550086),(1637,423386197419933718),(1638,4169459613796068098093),(1640,42540184515161372906286342093220921478),(1641,2535603286540910613948541442342918),(1642,38386715538020300621275180),(1644,1837521980522930254),(1645,140204578554060),(1646,37783433377475084505653318),(1647,34155954870293305093595161),(1648,224855832567814),(1649,123709689569481),(1650,1080990362527146057),(1651,423386197889835033),(1652,563017029805056045),(1653,1139528367697231896),(1654,1764713253186827332293595865694212),(1655,563000534513369133),(1656,391858251249369095),(1657,14647043574892045975570),(1658,121504558719036),(1659,70126220870269782511984775),(1660,14430150857),(1663,314466089934835922396606816260),(1664,1153061699789250623),(1665,9261373532570748764310),(1666,631423777755100336306609701014),(1667,572025879535558743),(1668,4685981960860659482665),(1669,563001636575420442),(1672,1153061709319610556),(1673,563012082002665501),(1674,120960574963913),(1675,66800088347237478852345996),(1676,423386197419933721),(1677,4464440855001540362265),(1678,4648854256392002174998),(1679,1384502),(1680,9076811514592278274198),(1681,75264524615086170844102863),(1682,1153060609606721693),(1683,9445746396616225054880),(1684,2576143351783574328584661903982636),(1685,9445881502405955821775),(1686,314474553079813667132507897902),(1687,15089819488502061203481),(1688,77077913376038260135559344),(1689,563003285440143392),(1690,139103322169557),(1691,9445881518899099844731),(1692,1013428677710069917),(1694,38387232159432809629687833),(1696,463918595274121235),(1697,33539064520742),(1698,468430989786751023),(1699,1135030266232430748),(1701,31133160660864922755940356),(1702,4649011904371877331020),(1703,1148538315932745878),(1705,309510702373046268248740380676),(1706,47832447107091),(1707,563017029335531597),(1708,10847144917140509089798),(1710,123155772473377),(1712,9408852905719624155286),(1713,77380144799411770892746909),(1714,53332421533776),(1715,508963937866604583),(1716,1139534415213011140),(1717,307043285955930541509908742220),(1718,633902075796053850299794325710),(1719,1040455223679312073),(1721,9445588746437192319133),(1722,38386900045993434027507756),(1723,314467601055266492132563820548),(1725,314474552489441285133971152949),(1726,124809335447748),(1729,30829305680793252013326340),(1731,1144037465621504206),(1732,130857387352233),(1733,8892402627796626940069),(1734,4169459613798484222000),(1735,9445818437715709108369),(1736,14905541203348301398060),(1738,4058752127205888040982),(1739,572013781216305199),(1740,38385719337267581029810204),(1742,116558701961241),(1743,9445746396616157954201),(1744,779206857906569349),(1745,1062977068563013765),(1747,4685941425712012869679),(1748,224855832338438),(1750,1783478785128718412),(1751,140203907670214),(1752,9408965508355497320620),(1754,391847256133115929),(1755,9076870067985174806567),(1756,572024230469156911),(1757,9076870068535266394247),(1758,309518863323345474196097916981),(1760,463904850171043881),(1761,37783101318059662709833774),(1762,4464575966839121977352),(1764,210474894029341685010047090692),(1765,1148555360108077278),(1767,7268485583388174262297),(1768,3210048751038498021398),(1769,77380661380305078736838828),(1770,1787996129121157170),(1771,51682885427219),(1772,77379554490085665703985309),(1773,139104395796668),(1774,38386973868998523199995908),(1775,179771359150084),(1777,68726725238869),(1778,463904850170945558),(1779,3837251556495415607321),(1780,3837341644433029365768),(1781,69827377856572),(1783,4058752127208505663561),(1784,4685981954812607651913),(1785,4169450606597887303728),(1786,6815199145690284639452817552310288),(1787,255033179546553315131432206361),(1789,68723436593188),(1790,14647174208971610841094),(1791,572024229798355023),(1792,3099395315889243996164),(1794,68725584339012),(1795,3837359658831538552840),(1796,29017540436006922503815184),(1797,4685981958660092977200),(1798,3837283095438514528281),(1799,3837206520499544596488),(1800,1085494518085132461),(1801,68726725271643),(1802,72846304000439192561197189),(1803,68726724976693),(1805,27203708975711765798461486),(1806,508967238012370989),(1808,391843405828792327),(1809,30829748429675369062522886),(1810,4612235519711716900941),(1812,1010196855158192875277879296077),(1813,563017029469773901),(1814,140204712845519),(1815,1148557009979424983),(1816,8154032899861215109193),(1817,554003234286264358),(1820,160532187676709),(1821,468430992672546863),(1822,38387896246746154290192452),(1823,807168341448901064183173947460),(1824,3837242549296160636935),(1826,572010485164662857),(1827,4685981958111545188425),(1828,468412297619251205),(1829,572025879400980509),(1830,4686035996358868369436),(1831,27808430148951558582378502),(1832,10470228053),(1833,123616465476733266517180420),(1834,508963939007668229),(1835,441403896880578610),(1837,572025877991931983),(1839,3837206520499544596516),(1840,1148550411030552748),(1842,68725584339004),(1843,307037845162435875881913204740),(1844,5963285945831363350983996258435077),(1845,120960574890131),(1846,123709890871453),(1849,1765480327390117934),(1851,75566055071188231870718099),(1853,8523395679932775022742),(1854,1013431426824708302),(1855,1253428),(1857,10268098612),(1858,33551455035462749084246022),(1859,74357830281905344559308966),(1860,426008),(1861,57177826205701),(1862,3652860698394811244615),(1863,1148550411634614491),(1864,1139543210366369956),(1867,9408695262138332397718),(1871,38388006895683750760710169),(1873,69825297080375),(1874,3837359658831538847752),(1875,97926828689894800309157892),(1876,9408979018604690989262),(1877,120960709206149),(1878,990910129816879238),(1880,3320796782122099744774),(1882,3624304664),(1883,572025878663061566),(1884,963856092365504565),(1885,16980295892),(1887,572024227046481959),(1888,2292169807571370176393482675994628),(1889,132504910110884),(1891,8707908162163903733966),(1892,14227513369),(1896,3837386691973973352455),(1898,567488191758958631),(1899,118211795460192),(1900,2555799030065094259274660068925462),(1901,508960090381033489),(1904,8560226109437797523465),(1905,572019281995980887),(1907,1085491219885859022),(1909,2039832),(1911,3837359656632179826705),(1914,4169401049959085973521),(1916,16980090932),(1919,436891499951816733),(1926,9445881522747122237628),(1927,442408),(1935,3837251556495415623687),(1936,10805813401),(1942,2069028632356399463574783756935207),(1944,463901001746030614),(1947,126447528517671),(1948,1035913686403563605),(1949,8486258962214796730392),(1952,1153060608063275196),(1957,85768416796697),(1963,139103322153161),(1966,140204712976604),(1967,69825095983126),(1969,33551454954395203388096516),(1970,127007888842916),(1971,508963937866588197),(1974,571987392802971689),(1978,77380144857966263838302384),(1979,423386197420032007),(1980,119860794851527),(1981,4464621033075992297545),(1983,10469416985),(1986,3800421130838347161625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2611480 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6429e841d1099 0x6147b1429d9086 0x283404b8f7712b6 0x25e29e80ed1a32) (w 0x222c46f85c91a79 0xa7406780bf012e 0xe041268d1509d6 0xe7403584a50c9a)) (q (w 0x2442c6868d029a 0x9405885eb0682 0x6ec77085a8812f 0x237c2e4829d830a) (w 0x6144f742ef9116 0x3a1220ec0ed0b92 0x2834331895b0306 0x23dc3578ccb16da))) (q (q (w 0x21ac076853d083a 0x3932217c0190702 0x10bc426812b0642 0x25c17780190a7a) (w 0x16542c081610162 0xd04048858d029a 0x1ac25285eb004a 0x21e2048c39d063e)) (q (w 0xc7c2f58341053a 0x23da04bc7f310d6 0x198c2d083971232 0x19e40768a2f04fe) (w 0x386a058c6770ce2 0x6e427e84ef1a86 0x241c14d86d50dae 0x211c79d884d030a)))) (q (q (q (w 0x16342fc80b11072 0x19c433b858119e2 0xd041c080970cf2 0x64012839d0bd6) (w 0x88c38f866c812f 0x18641d38049037a 0x61459085a7069e 0x20e442788471e76)) (q (w 0x28bc2b080748163 0x346413f867b070e 0x3cdc435407581da 0x2c443f85f900ea) (w 0x5844cd85950b02 0x17ac0128341012e 0x64048839d063e 0x196c10885b6812f))) (q (q (w 0x17ac04b8881113e 0x21d41398091063e 0x21d204bc06b094a 0x1c1a058c06b094a) (w 0x1a1c340812b8e3e 0x1d8418642118c6e 0x8461088341012e 0x9f214eca61106d)) (q (w 0xe1c36e8851113a 0x62c6be84eb0a2e 0x20dc43f887900ea 0x17e410883bd053a) (w 0xc7c2f58ec30b2a 0x2c42c280190122 0x9403584a5073a 0xe8c23240758682))))) (q (q (q (q (w 0x1614340887f10f2 0x131c1354211812a 0xa7604a824d02c2 0x9403a8211106d) (w 0x25c1a08761073a 0x220203ac0b10032 0x98a03ac0750122 0x314c739421188ba)) (q (w 0x13ac14e88f7031a 0xacc0bd865b1a2a 0x36d4507826b040a 0x24444081610032) (w 0x266c04a8211049a 0xcf404b87850bd6 0x98e05880ed00ea 0x1c7c68a85170b31))) (q (q (w 0x21342488835048e 0x220404a821104c6 0x1d44cd833d0f0a 0x25c0d480b10032) (w 0xe742f580250122 0x25e26f8cb080eb 0x3ae2058c0751a3d 0x4aa131c0190a56)) (q (w 0xc5404b83bd0c6e 0x13ac4f588810d0e 0x17e4304886f10fe 0x3b0c748899b0b2a) (w 0x1d42f583411842 0x19a419486648257 0xa742fc81e2853b 0x5e400d83a70806)))) (q (q (q (w 0x2c418f85eb0682 0x78e095888109d6 0x247c3518283189d 0x261c1bf84e11d72) (w 0xe7444081e3077a 0xe9c1d6802508de 0xc7c2f583410036 0x5e4002806b094a)) (q (w 0x32c20f1c0b10256 0x78c04b83bd0802 0x1400d83a7075a 0x12942f5834102f2) (w 0x2c4095806b063e 0xe405a800a812f 0x351c37f828b0656 0x22044cc864b074e))) (q (q (w 0x1864340868f0e3e 0x7c40d1858d0cde 0x18246d181eb1b16 0xd0404b81d11c22) (w 0xc7c25a84a50bd6 0x4ac00f806b073a 0x129401282630162 0x7e03a886f00d6)) (q (w 0x2ec201cc01910e9 0x7e03a886f003e 0x1e4a03ac07510dd 0xb541da85f5056e) (w 0x37ac2e484ef09fa 0x237c4458e1713d6 0x36c444089d911ca 0xe9c1a78c070806)))))) (q (q (q (q (q (w 0xf8c4ca80050036 0x5c42fc86050c12 0x1a2422689c10422 0x266c2c6833d0d06) (w 0x17ac1a08d7d1a2a 0xe7418f806b094a 0x1d45d88075003e 0x6e03584bb10fa)) (q (w 0x252400fc70d0ad1 0xd7453d848680d7 0x330203ac53b0c3a 0x14f44ad4097931e) (w 0x4ae38e8c608163 0x1ecc24480ed0601 0x54e4e1815308aa 0x2bfa0d1c02d0e91))) (q (q (w 0x28a43a28bc50b3e 0x180472287ff100a 0x2f820f1c1e90da6 0x1a5410e41eb8a52) (w 0x2db415981e283e3 0x242c0e384f913d6 0x155c75441e38d5e 0x12742ea880e8423)) (q (w 0x98e20f8bcc843b 0x3d2141c41f1ef5 0x2fb41be40f581a6 0x73634c84ad039a) (w 0x186c3608d671c65 0xcc420a838c8517 0x15d421c8f78853b 0x283a15bc689092e)))) (q (q (q (w 0x7fc71942ef8066 0x1d7c1de43159696 0xeec0e6431f8f16 0x3fc25041cd8076) (w 0x2cd207fc6a508c6 0x3a415a82810312 0x2784018892e8313 0xad633a8cee8063)) (q (w 0x114c01680db1bbd 0x292c14e8af91c7e 0x279a14ec41f0662 0xc8623683c101a2) (w 0x1ba2194c5d31e3d 0x248449e432b8956 0x9475d437f90ea 0x15cc24b4397906e))) (q (q (w 0x1b9c376867f0d12 0xe5c285832a873b 0x48a195c72d0aba 0xaa205dc0bb05c2) (w 0x220a091c72d0956 0x36743f642a9800e 0xe942c383aa85c3 0xbac00482e100f2)) (q (w 0xb041e881590552 0x48c1b4842d0432 0x41c39682730c22 0x1e6255899f0656) (w 0xe7410ccec91df1 0xcac39683690582 0xaa603c84ab133e 0x48c29082190dd9))))) (q (q (q (q (w 0x1cb44cf80790552 0x1e67ab8ebb0656 0x349c23a86890645 0xc2c091c72d0a3a) (w 0x48e09184a30072 0x86641b82a106fd 0x6141c28adb0379 0x1aac2df803b108e)) (q (w 0x12b41e889cb0d32 0x212c4a380790e5a 0x86610c812319d6 0x864154c2a11d75) (w 0x70443e42198246 0x34c09188728383 0xc4c4ee41238432 0x48c396845b0946))) (q (q (w 0x31e443e801910ea 0xb8617889ec8433 0x2104170872d18ed 0x144448442eb8432) (w 0x210417082eb077a 0x34c10c81230e5a 0xaa410cc21910e6 0x32bc4e08ae48553)) (q (w 0x99415484b90afe 0x1cb4091821902ba 0x21f210cce7f0247 0x3be443a80190e4a) (w 0x21cc69a88730246 0x212426a881c84cb 0x86472842a9907e 0x1fb2170c52504ca)))) (q (q (q (w 0xa8c43e42eb8246 0x3be4388430b8246 0x48c170878d0d7e 0x56472843238e5a) (w 0x3ce2195c2650432 0x2242d985cb027e 0x10d41fe83f90552 0x5dc2c4832b0af6)) (q (w 0x1e0c0b081f50c0a 0x1bb4151821900f2 0x1e3433f8ef91e82 0x994396812305c2) (w 0xc2c175886b0ba6 0x7d6191854f076e 0x102c21a8ae10cbd 0x21ec195854f0af6))) (q (q (w 0x181430883bd183a 0x1bb435f85f903ea 0xbac43582e10f1a 0x3be403c872d0546) (w 0x248413240798246 0x1a244c2407980f2 0xbfc75f89e08247 0x18942a183f483eb)) (q (w 0x362443542198a8e 0xaa645386d884cb 0xe541c6800f0345 0x4b46198cec8347) (w 0x6640fa89d701aa 0xb5c12686af136e 0xb860728a4e825b 0xbae17f81991b21))))))) (q (q (q (q (q (q (w 0xc2e14f8c3f10cd 0x22cc457801d1161 0xcae27589a28647 0x21aa1b4c03301ed) (w 0x2e44584095812a 0x2b7c335437f80f2 0x39846118bd8872f 0xf745a7439d8d3a)) (q (w 0x21ca1d1cef907e6 0x256400543a589f2 0xeb65fd870e874f 0x28da1e8c013036d) (w 0x9443843f392c2 0x10b62e7800087eb 0x22cc46880911185 0x2ac1ff80928123))) (q (q (w 0x56c0e882411b42 0x10fc6cf406d80da 0x2b0c43c40938a46 0x28616b80a082b7) (w 0x103c4d384831399 0x2ff45bd87b7141e 0x282c0b38ba50e76 0xb3c22a8457049a)) (q (w 0x1dfc62c83908483 0x37c3c8805b002a 0x1d6c16782410536 0x174c339845708aa) (w 0x90612689df1416 0x105c33e86b10f9d 0xe441ca87df06a2 0x16c5cb8015030a)))) (q (q (q (w 0x1f3c20b84da87ff 0x2a4435786b10d9e 0x375c2458ad107d6 0x204c1ff8a1d09ba) (w 0x37ec51f87910f26 0x282c2e9829b13ae 0x2f2a1ffc24d13be 0x6ac33e86af149a)) (q (w 0x1e4c6aa87d71026 0x59c1268ba5147e 0x17ec2688e8c8357 0x385c21386d90d72) (w 0x93450582cf0d66 0x89c1c481bc884f 0x109c0d58b7b02fa 0x9344ef85d306ae))) (q (q (w 0x19b20d5c1670482 0x18c46098c0f07f2 0xfe62ea871f1b5e 0x12742ea8a310779) (w 0x24a43438dca884f 0x2a1c213442f8aae 0x109e607871f0c62 0x16d41a7817b1ba1)) (q (w 0x2e8a218c0ed0b66 0x90c0fd44358566 0x90e25785fe83f7 0x2cc221cc3f114c9) (w 0x4c0f3443b8bf6 0x482223c03103cf 0x74c1798083016a 0x4861978e04816b))))) (q (q (q (q (w 0x1aa2179c01b10e1 0x1c64174445380b2 0xf5e1eb88d285d3 0x32aa006ca370019) (w 0x12d454f445d8d3a 0x11be34d8c7e88bf 0xa22239c69d0c91 0x12ac14242898aae)) (q (w 0x120e257894e850b 0x28da247c03b1911 0x1af471744919c56 0xa3e231828e8977) (w 0x374a020c6350081 0x1a7446b44bd8e3a 0x7e62e281f88983 0x28da036c00500d9))) (q (q (w 0xc4c12f44c7976a 0x55e0ab84b084bf 0x34b218ac2030629 0xc341ce44b18c46) (w 0x8661ae8218873b 0xada0d9c5c70365 0x1b2c5b842b78cfe 0x8fe11f886a86bb)) (q (w 0x21aa122c24510d5 0x17b44354247848e 0x137e2ed886a89b7 0x21aa270c5e110d5) (w 0xa54435450b8bce 0x14463f6886a852b 0x21aa11bc23710d5 0x65c4354195832a)))) (q (q (q (w 0x5b60b6886a832f 0x21aa0b8c17110d5 0x6a40d2407380e6 0x6860d481a0834b) (w 0x17da0bcc1a902f1 0x6a403d45218352 0x6a60d482b080f7 0x1352158c0010ba1)) (q (w 0x2b546f544d58c9a 0x17e41c3452585aa 0x14c64ea891c8a4f 0x1b72299c4210725) (w 0x5842c985f913aa 0x85c0d045318a62 0x3a8c1f68152842f 0x252c6838a0d16da))) (q (q (w 0xfb6357853d1d6e 0x151e7458b9f0379 0x59468d822b12c5 0x19cc1ab8cd51ab2) (w 0x332c2468ce71432 0x1f443c084890e62 0x3b47af878f1012 0xd5c0678d828ae7)) (q (w 0xbc428c4587806a 0x1b044be45198d7e 0x1abc27e853f0abe 0x8fc11b81d68b13) (w 0x16663898988846f 0x165630383470b29 0xd1c43a845b1751 0x1ec052451b8a36)))))) (q (q (q (q (q (w 0x2ac01b80a680f7 0x1c2c4068708806f 0x30f423f8ea6814b 0x1eec03180cf028e) (w 0x168450740a78fa2 0x2ae33b80ed145e 0x142411785fb1be5 0x1e4c3a287eb0f2a)) (q (w 0x21fc061812c88ff 0x28fc2268dd4825b 0x137a2cfc2cf08ea 0x16142c78c330166) (w 0x193c0b084d7072a 0x37ac4db89d70bf6 0x186c1ae88790b3e 0xac419783f703ea))) (q (q (w 0x12e458d851f0332 0x21cc43888510d5e 0x74089887f10f6 0x164a059c24d0aba) (w 0xb3c669435d9afa 0x20c471283330cf2 0xd5c7238a6d0cb2 0x1abc10c861b1586)) (q (w 0x21fc43d88711a82 0xcce2cb823d106e 0x29ac3f184550cf9 0x26dc06585fb16a2) (w 0x2964167824f1c2e 0x1abc53687d91216 0x121403184528b27 0x114e35784810efe)))) (q (q (q (w 0x37ec06780a702d1 0x29b41998d75049e 0xed43be81910d5e 0x20dc08f887f08a6) (w 0x21c41fb864d0226 0x282414a40a78a82 0x2d2c6dc886f040a 0x1abc41b80a703ea)) (q (w 0x29e438811f10fe 0x11fa199c0cf1879 0x392c70b806300be 0x17ec5b6877f0daa) (w 0x1abc53683f70666 0x29b43a144538fb2 0x164c3278bd288ff 0x15cc075847f1c2e))) (q (q (w 0x39c22983b11ebe 0x29c18b8aa30fb2 0x21fc43886af07ee 0x64408f8113106e) (w 0x6442040a78c9a 0x641eb4113909a 0x35ea0c8c47d1136 0x21dc29e8df109de)) (q (w 0x4b44288f210166 0x193408f887f10de 0x29c14b83f7014e 0x14346fd40a790e2) (w 0x1f32059c7750f12 0x161432283fd144a 0xdbc3508b830bb2 0xc5e1a283a8825b))))) (q (q (q (q (w 0x315a1a2c01b11a1 0x145c10743a9930e 0x83e4c983a917ee 0xd3c071883b1165) (w 0x155c48b8c731822 0x21144748473077a 0x237434e88d108b6 0x23421d4c8c30b9a)) (q (w 0x2d221ebc0d319f2 0x2c8430c867916d6 0x127a229c1851536 0x3064616447f8696) (w 0x16140b88a5a893f 0xdbc633417189be 0x2564096450d8a16 0x15ce6c384748a2f))) (q (q (w 0x32041bb89ff1281 0x101c7ba437788b6 0x181411d83770ab6 0x156e2958b4086ef) (w 0x2baa24fc45b093d 0x6ce1ab81b30e2a 0xffa036c08100d9 0xfac24440818482)) (q (w 0x16c41da43ff8916 0x164e6e185fb1bf6 0x167e5f289f70cad 0x289a2d5ccdd0de1) (w 0x350420445b1879a 0x16de29e882c8b67 0x23ac478842711d1 0x16ee34e8a2c884f)))) (q (q (q (w 0x1b9417a83d30425 0x84e35e860b1a22 0x353a17ac5bb1289 0x19b21cdccbd0736) (w 0x298a1e9c6371a56 0x6c46645bb85e2 0x13840ca8e868b8b 0x176e77c86e68ba3)) (q (w 0x27fc2aa89f11261 0x86a2f0ce2d0976 0x614520421b88de 0x17b62a78ab08bcf) (w 0x17be03c80b9115d 0x19ba011c02302f1 0x5e626d8609047e 0x1a742a8834d1975))) (q (q (w 0x1ff44b2800a847f 0x2f4431b8a988be3 0x31542918513077a 0x7164fd81c48a27) (w 0xef2291c6311a62 0xe722f9c45d0906 0xa941de844b00da 0x90c2578abd0906)) (q (w 0xd24579406d8aa2 0x11d20bac61502ea 0x27941de434997ba 0x5646b1439d97c6) (w 0x90c26083bc8897 0x4ac66d87088983 0x10f621e88468beb 0x38c2fbc9231ac1)))))))) (q (q (q (q (q (q (q (w 0x179c140834f0c32 0x17fe2a881850452 0xef2305c1591ae5 0x12e40ae8cc512a6) (w 0x185e307866a8c2b 0x2c08080451ac1 0x1a2434584bd02ea 0x1a7c2a88a8f051e)) (q (w 0x2ba4188812b077a 0x241422a8332808b 0x2aa404983bc8203 0x3342049c15d154e) (w 0x138431a81950082 0x106123860b0b0a 0x15f42bc850f19c5 0x5d622f8817096a))) (q (q (w 0xb0419389a90afd 0x17ac5dc42c18956 0x117e54088ae864f 0x22c225ec01b10f5) (w 0x68a2bcc8af0002 0x2c1a2bec0c708d6 0x2fec24b460b83ba 0x1c2438586891922)) (q (w 0x134c72b46458d3a 0x192600e88748c8f 0x1692181cb390605 0x23c1de435f86be) (w 0x23e01b80a9010a 0x21fa2d2c1551051 0x1e443f42f585ea 0x1b641868d368ccb)))) (q (q (q (w 0x2d22334c2cb05ce 0x1a2424b466d8c32 0xe4c1e382be8cf3 0xd5c20f8075114a) (w 0x1554306876c857f 0x2d6c4cb83bd0dda 0xbe62cc82f90e26 0x17e42c7868f04e1)) (q (w 0x154438e85128b33 0x1a0606688668a27 0x14b2341c5811365 0x1c5c35e8e2d08ba) (w 0x38b422e8f0c8a5b 0x18741af445d8e2e 0x17ec577867104b2 0x291473286dd0db2))) (q (q (w 0x3be422e435f89f2 0x1666165859888bb 0x20da1ccc1450731 0xde410f461d92e2) (w 0xfe01f85b50b72 0x3b9a10fca471985 0x317434385231252 0x148e747871d0aa2)) (q (w 0x1a2e72a841f1d81 0x34442aa89970a5d 0x11bc60a84bb1eba 0x34c30e446f8e2e) (w 0x1a3614a88b28a5f 0x1c7c543842f0779 0x173441f442f8c62 0x3aec43f468f9092))))) (q (q (q (q (w 0x2ec421888b28d23 0x28c421746958b0a 0x91c38f863109c2 0x21cc29785108d33) (w 0x31a46d68a148a5f 0xca60c383288d3f 0x38c1a78d030e11 0x3704798822905f6)) (q (w 0xd6c5bb46a38d3a 0x21bc14b8a1e8d4b 0x36429688508d53 0x2a2296c8a110ea) (w 0x32f41cd8d4f073e 0x21fc13188708153 0x9a414d439b8a6a 0x13e44ef8bf9167a))) (q (q (w 0x934377839b10fe 0x370417d81850d3a 0xd3c229439f8b9e 0x1a7424d84990d12) (w 0x10944d888208d57 0x25a435585350ace 0x12cc43f84f901b2 0x173c79880e3073e)) (q (w 0x1aa4297852d143e 0x39544b6439f90f2 0x1ae62e78f310d4a 0xd7c01986611679) (w 0x10b435c80db12da 0x3cc46e0824d13be 0x237c06985cf018e 0x10b4354839f10fe)))) (q (q (q (w 0x21ec296852f0dde 0x1c842f9435f90ee 0x90e50f835f0486 0x3cc41cfc0e30d55) (w 0x90c324835e8a5b 0x14c1aa83928487 0xde40054355881e 0x1b0c1de8e771a9e)) (q (w 0x11bc121435f877a 0x19263058b3c8be7 0x71a2f9c5f310fd 0x1b3e16786cd8d66) (w 0x2cec4b682270da1 0x1b3c41989e1141e 0x1bbc2f989df018e 0x93408385cf08fa))) (q (q (w 0x17ce29787dd01b6 0x1b4650e895d147d 0x17cc43b46d3818e 0x1b22f9c87b143e) (w 0x90c390815d050a 0x10b443a8a1f0be6 0x10b443a406d8a5e 0x1b6036887a8487)) (q (w 0xa046ca82fb0cd9 0x1b473f45f3830a 0x21fc036845c8cdb 0x1b860878dc488bb) (w 0x117643f846f08b9 0x378c0c3804f0845 0x3440608a6f1aa6 0x107c23e86ef106e)))))) (q (q (q (q (q (w 0x15ac2b8841b0822 0x61e43c84f90b9e 0x2bc019810b0e99 0x19546ca8a9b1b8a) (w 0x2e5c4f38de30c9e 0x173c0c28b8d08da 0x109420d841f09f2 0x36543288b368847)) (q (w 0x1b4625446f8456 0x108e20884228dc7 0x7e4370810908dd 0x51427c85cf0846) (w 0x61c371883710f2 0x1a74036852f0cda 0x194c6e2418788ba 0x312c084810f1b2a))) (q (q (w 0x13e42e78567106e 0x14d42b58e7f10f2 0x13e4297806d030e 0x17e41d0418788ba) (w 0x29bc7028de3065e 0xf9c20f841b107e 0x11f4377856b0ae2 0x11740c3866d09f2)) (q (w 0x354c5ca886e8743 0x104420d80d10182 0xe845d88571083e 0x117427c852f00da) (w 0x37601480dc8743 0x9c67b8af714a5 0x5ec31f8b970342 0x9cc18d8b830bb2)))) (q (q (q (w 0x11be33688368847 0x118c08180271271 0xd3c1f584970932 0x1a9c1c08a05099a) (w 0x225c1de410388fa 0x88c03380430152 0x18fc01f865d0342 0x2e0c2ec86190c7a)) (q (w 0x40c438836f0636 0x14bc2e7869d1042 0x5042b385850b2e 0x1b8c139845d09f2) (w 0xe840a481870cda 0x19541c3403f88de 0x354c0c1827f037a 0x42408780d10182))) (q (q (w 0xfc20f84110836 0x173c1d086e308de 0xfe22e84f90a5e 0x1b8c1cd84231041) (w 0x159c2058411084a 0xfc29a8a79077e 0x14bc2e784f9030e 0xfe43b845d0d96)) (q (w 0x18f436282c51691 0x4fc09b8e6d09c6 0xef2021c07f0aa2 0x7da054cd6f0512) (w 0x214c2f9834f0d12 0x14c0dd41038aa2 0x1aac0718102826f 0xdd42fb41038aa2))))) (q (q (q (q (w 0x2920c3c5510c7a 0x2b3c05440a5861a 0x19b472840a98956 0x1b1457d881c83ef) (w 0xbec384832d09aa 0x1a74423883f0bfe 0x1a9c29785cf0aa2 0x145450442898e42)) (q (w 0x21e443881850bfe 0x1b415582890e42 0x14bc2e786e30cda 0x40c43c4289807e) (w 0x173c37182890956 0xa260fb852f007e 0x61c736844106bd 0x95c36341878aa2))) (q (q (w 0x1e003804284af 0x208400380b5030d 0x21c4155872112aa 0x154434e8721014a) (w 0x1b401f82890a5e 0xa2401f85510152 0x25fc744400783ee 0x1c01f806d02b2)) (q (w 0xe7c2f9400790f6 0xd3c33c403f8b92 0x172434e8229007e 0x10e5ca8b78807f) (w 0x2962e484ab0205 0x2a629780070485 0x14ec1ff86430f7d 0x541df89e7066e)))) (q (q (q (w 0x131c236832f13a6 0x23cc2c28bb1116e 0x16fc2e485d309f2 0x28dc22788a111d6) (w 0x2a4470801d0002 0x21cc297806d000e 0x93414d82cc800f 0x42c3b9838280db)) (q (w 0x1e1a054cb9705c2 0x2d620f8d671932 0x1d142c185e50e75 0x89c0b383390f6e) (w 0x18c05a8a090376 0xd641ab841f17ca 0x40e588859e816b 0xd5c05a85fb1c2e))) (q (q (w 0x18c5028e0d0c5a 0x282c06f40b5883e 0x15845b940df849a 0x15c04b8d4b0cea) (w 0x3e1468c8d5504fe 0x198c0c28ab51b8a 0x51a02bc5cf01da 0x320c1e48a4d08ae)) (q (w 0x3a2c070862d02fa 0x28247068be50cbe 0x198c20f8063186e 0x94c59d409781da) (w 0x21fa070c28104fe 0xbe44284187954a 0x7de43a887f10de 0x1c51b82f510e9))))))) (q (q (q (q (q (q (w 0xa263a8852e8487 0x19c40b18e3b0605 0xcb2162c6d9123a 0xb3660786031456) (w 0xb544c182690371 0x31c06d86cf058a 0xa5c42342c589f2 0xbe652e886e85c3)) (q (w 0xb14069886f05c2 0x90c29786ef000e 0x17240cd8878858b 0x14bc43782c50b7e) (w 0xb1643b8c4b000e 0x21e41accc9b10fd 0x2d6c1098b1886bf 0x21fc34e871316ba))) (q (q (w 0x291444886dc8427 0x196c43c439b89f2 0xa4069896c873f 0x36f21d0c0c701b6) (w 0x6f40db85d304d2 0x277c4198a0f0742 0x36c12686cf018e 0x1df471c829a8743)) (q (w 0x1acc3ff88070e8a 0x13e436c839b0cea 0x34cc026842a8823 0x314097873b0b7a) (w 0x1ddc3ed87a305b6 0x6f40b587730ef6 0xacc27c8ed50372 0x2bc13f44118822)))) (q (q (q (w 0xe84208425584aa 0x52c2b844119d16 0x3141c5c38b00c2 0x1cf43b78b79066e) (w 0xc1c3d587b10f72 0x7940dc81bf0306 0x3a2c52286dd0792 0x108e0e481cb09f2)) (q (w 0xcdc1d78bab0a91 0x1dbc3f7838b084b 0x1eac3d880c10f72 0x243c0c18307196a) (w 0x7a40dc81bf1bc6 0x3a2c21181e105b2 0x10440e481cb09f2 0x545f442d98742))) (q (q (w 0xe2e27c8a450dba 0x4cc097809b1be9 0x1ddc3ed87a305b6 0x13e40da816b0ef6) (w 0x42c4b6409b8ba6 0x2fa41c340298052 0xa46e4827f08da 0x82c04d81b704aa)) (q (w 0xe8427c8ed51676 0xb642e9838b0566 0x26e06b8b348053 0x26c0be800f07a1) (w 0xe841c582b30052 0xc1a007c2d90ba6 0xf2419b87b70f52 0x13e43778a450dba))))) (q (q (q (q (w 0x1092014c52f0ba6 0x1eac3d887b90fde 0x7a46f1890f060e 0x11f427c86ef0052) (w 0x7240e5852f0ba6 0x26e00a8a448053 0x26c0f48015121d 0x11f416c800f0052)) (q (w 0x14bc003864d0dde 0x3e12184f9058a 0x159c29a8dcb10f1 0x1ab450582591756) (w 0x2fa46aa86d5070e 0x1934377838b1daa 0x174c2e484f9000e 0x14bc1f980150002))) (q (q (w 0xd9433a8a0a8053 0xcdc1ff848b0922 0x1eb43dc87c709ba 0x72418387ab0f5e) (w 0x174c00a80290396 0x422783f30b92 0x1bbc121800f10ea 0x3e43b82c50a5e)) (q (w 0x180c10a85df0389 0x26e222871d0c62 0x22ec03b83810089 0x20d2022c0070c9a) (w 0x1ea418240d78896 0x193436b86010ffe 0xf6c0fd4133877e 0x1a1c19e8af302d7)))) (q (q (q (w 0x112c55b41b58c1e 0x6de003871d1d6a 0x8140dc81610369 0x4cc16582b30606) (w 0x1b0c1de86ad0dde 0x18c4022812b0e12 0x1a742a88aed0e16 0x21d417d89c70e3a)) (q (w 0x14bc007801d000e 0x50469780d6808b 0x15d42bd8807095e 0x1b5c27585050c02) (w 0x10fc1df864d0db2 0x12bc2f8864481af 0x154438586311156 0x5cc0b541338e3a))) (q (q (w 0x5ae19e860f119e 0x35c16581330352 0x1a1c29782730d4e 0x1c2436183bd0d5a) (w 0x154434e8aed0256 0x1c38e801d10ea 0x21d44e3887f01af 0xbec007801d008a)) (q (w 0x1c241f78aba808b 0x14bc34e85510a46 0x16fc003812b0e3a 0xf8404d88c08267) (w 0x14bc2e485d30266 0x1544576409b800e 0x21d4099c71d0d3a 0x7404d804503b2)))))) (q (q (q (q (q (w 0x3e00382fb001e 0x3712022c6a91895 0x341206ece8b01ba 0xa0430c834f01c6) (w 0x1a740c285e716be 0x6d45b3870a836b 0x37041af41b996ba 0x1c10980070a5e)) (q (w 0x1b3c0638832838b 0x5ac1de420b93c2 0x1c2431b86870d86 0x1c7c73086690e16) (w 0x3a2c105869d000e 0x1bbc0da842709f2 0x71429780070c9a 0x109a0b5c00f008a))) (q (q (w 0x6d606d8dc10416 0xfa42ce83890139 0x37140c285e716be 0x1c7c166409d8002) (w 0x159c0a0809d10f2 0x1bbc27c8e8b0ad6 0x14bc00780070c9a 0x155c1de83bf0a6a)) (q (w 0x7140b588770aaa 0xc2204ec00f008a 0x71604e816b8dde 0x11e32d8047042d) (w 0xbd4003421390f2 0x355c3bc846c842b 0x9ec5c680c50cea 0x37140c28b5f01ba)))) (q (q (q (w 0x84c6e2810b09f2 0x854139869d000e 0x185a062c52f001e 0xef41868add0816) (w 0x155c2aa87030ace 0x2a5406285350e02 0x85427c81b51d16 0x3c003864d0dde)) (q (w 0x714297809d0d3a 0x276000887510ee 0x316000821510e9 0x1b5206ec24d13bd) (w 0x21d20dac6d903d2 0x1a0e2c0071cc2 0x9ec0bd8185073e 0x31427c81b50cea))) (q (q (w 0x114297809d001e 0x1c742fa404590ee 0x6da04ec5510d3a 0x154404e848301a6) (w 0x112c22f41b7800e 0x2740db8e831762 0x443a85510e3a 0x130204ec007008a)) (q (w 0x1c74241815d050a 0x7a418881a883d3 0x87429780070d4e 0x5ac04e41a9800e) (w 0x6e40ec80d6813b 0x443a85510266 0x4ce003871d0a5e 0x4cc43c8273008d))))) (q (q (q (q (w 0x3c04e852f0bfe 0x11438e800110ea 0x14bc3a88045800e 0x2e1410f88ca813b) (w 0x14bc2e980070267 0x2ec406982e08373 0x7a629785c9116a 0x36bc301840119b5)) (q (w 0x22b438f8b811776 0x11a109c5bf0336 0x174c2df82130336 0x1140f480070a5e) (w 0xe1c6ab8a268337 0x3c1e789e08427 0x856003809d0336 0x18c40b78607085d))) (q (q (w 0x9ea10bc5bf000e 0x196c0bd814d0a4e 0x28dc1f984f9065e 0x27410a821710ea) (w 0x1c0cd827310ee 0x272007c045001e 0x26c0cd8273008e 0x14bc022800f003a)) (q (w 0x7dc003400f800e 0x6ea022c0d90002 0x2b5c1708983009a 0xe6c06980db04d2) (w 0x28fc3a28b530ffe 0x2d9406380070c9a 0x13e4297895d001e 0x1b6471982e0809b)))) (q (q (q (w 0x6ea04dc4f901a6 0x355c23682690ef2 0x169c71989fd0cee 0x80c0ff84f9018e) (w 0x21840aa8b9a813b 0x26c165809d1056 0x1340ff8203044a 0x3c111800710de)) (q (w 0x312c0b5852f01b2 0x1360f488770486 0x1b3c10582011675 0x26e27c8b6501b6) (w 0x19d433d82530425 0x2cec59e86cc813b 0x6146a2809d04f6 0x1bbc43c84f916ca))) (q (q (w 0x14bc00780070c9a 0x13602680c510ee 0x545f4838704f5 0xa643a83f30052) (w 0x2ec2026c2890099 0x2e1410f88bb008a 0x21fa022c04d000e 0x1142bc809d83da)) (q (w 0x11602680070baa 0x134297804706b1 0x1160228273000e 0xef2062c047030d) (w 0x14d42aa8567137a 0x1c17c804c82d7 0x21b40b581c4830f 0x18c411185d5093a))))))))) (q (q (q (q (q (q (q (q (w 0x26c43a84f9009a 0x3c02281870dde 0x21dc00080070a5e 0x6e404e88b0808b) (w 0x31204dc5bf000e 0x26c13981330b2e 0x174c0268007146e 0x2cf204dc52f008a)) (q (w 0xa204ec9e10402 0x2d941c5809d042e 0x26c27c818704e6 0x134003864d0dde) (w 0x3c02281b10ba6 0x6da014c8770a5e 0x7443a8c4b0352 0xfc43c40458052))) (q (q (w 0x21d42a8852f0e3a 0xfe014801d000e 0x17fc0ec82fb01ad 0x1c74423804d9cc2) (w 0xfc25785510486 0x1c43a852f008a 0x35a04dc029003a 0x17fc2e582fb03b6)) (q (w 0x21d4121871d001e 0x14bc014801d000e 0x26e022809b10f2 0x7443a84af007d) (w 0x134462403f8052 0x21d42a882430e3a 0x14bc014801d000e 0x3ce2026c09b008a)))) (q (q (q (w 0xfc0268513014a 0x1c43a852f008a 0x398201fc029003a 0x87443a4045864e) (w 0x136014801d000e 0x13401f80451575 0x7438e88750aa2 0x14bc00782230052)) (q (w 0x1c2a007c873000e 0xa6318871f008e 0x1a745738c810759 0x331a01fc4a908b6) (w 0x1a74322849b01c6 0x2632022c00f08b6 0x1361a783891402 0x26e00780fd106d))) (q (q (w 0x24b45c7804d1031 0x116c34e84670222 0x206c005409d801e 0x116c1a6883d1156) (w 0x11fc00540a58946 0x35e38b8bda818b 0x22ec2548717097d 0x14ca099c45b107a)) (q (w 0x3d9c4af416b80be 0x21e4324818d13ae 0x283c102824d083e 0x42c1c94187847a) (w 0x1a7407184a1069e 0x66e20f800f08b6 0x1bbc0cd8187125d 0x21bc43b823d0c3a))))) (q (q (q (q (w 0xc220c3c87110f6 0x128c3908645008a 0x61e00786ef030e 0x61a0d4c75910fd) (w 0x3c67c8511052a 0x12a40b882a4830f 0x1a2a0d8c00f030e 0x6de58789e10062)) (q (w 0x388a0dcc7170435 0xc344f0803103b2 0x1864106870f05f6 0x2e1a0e2ce170cae) (w 0x3b1c1ee81d99356 0x1a1c36183bd09be 0xbec0bd84f083d3 0x1284071892f141e))) (q (q (w 0x116c34e863d06ea 0x6e443f41ed801e 0x7de0c381b9801e 0x1e5c0748c87045d) (w 0x80432480b312be 0x1c3c2fe86190cba 0x107c12686ef038a 0x1a740f481b705f6)) (q (w 0x61c2cb81ed001e 0x3c5ab887103ee 0x21bc41b887b030e 0xa920d8c8770362) (w 0xb1c62741c58952 0x1a740ec86c309d2 0x8d20f4c00f08b6 0x24a40f480cb130e)))) (q (q (q (w 0x71434785bf0b0a 0x61c5ab81b102e2 0x2dc00541b1801e 0x2a2428d8171077a) (w 0x11f40d884a3069a 0x2de007818708b6 0x128474b837904b9 0x65e0cb869d151a)) (q (w 0x65a0d8c4090721 0x15bc2b8419782e2 0x116c1888196838b 0x144400780b7030e) (w 0x61e5448348816f 0x1294107833b17a1 0x208459980a2832f 0x91c4b8883702d6))) (q (q (w 0x21c09e40a3869e 0xef460080878a52 0x1c2438586c30c6e 0x1284071892f05f6) (w 0xbb443788710146 0x74c38f800f08b6 0x28e05b869d176e 0x1142548f7f106d)) (q (w 0x1c7c00780a310de 0x162c41e4045816e 0x21dc00d80448147 0x2da022c00f016e) (w 0x116022816b8d32 0x14420f4cafd141d 0xb7c5244045808a 0x11240c980cb054e)))))) (q (q (q (q (q (w 0x163c2ca863718a2 0x18240b681790cce 0x1c7c123800f0b7e 0x2dc34e8bb703a2) (w 0x11405b800f0036 0x385a022c16b0a22 0x1120b5c1cb1452 0x136c1e94045852a)) (q (w 0x18dc38286c5046e 0x128c4cf845b047e 0x148a0b6c71d0d3a 0x2dc022816d09c2) (w 0x3cc447b4045801e 0x38c0838e2d0266 0x2b9c1be80450936 0x116c34e84a91902))) (q (q (w 0x54419240b7801e 0x16bc5d38c010042 0x2c01f870b0d8a 0x100c239849b01f2) (w 0x116c2548c8106fa 0x208a010c69d15ce 0x368445b88ad1dea 0x8417d830d125e)) (q (w 0x3e400580e3069e 0x116c2548c810936 0x3c5738405008a 0x8605b86cb0d3a) (w 0xedc01083a911d5 0x114233847d06fa 0x12a46408ae7020e 0x94007845b0d3a)))) (q (q (q (w 0x2f3c2294021801e 0x23a435e869d1e62 0x35a01fc8ef1166 0x2f3c50240b79c5a) (w 0x23dc47e88cb1e62 0xfc05b884d1176 0x84007845b0d3a 0x1b4201fc0451576)) (q (w 0x33c56280bf09d6 0x107c5f28ca703f2 0x22b441e88b50d4a 0x95205bc45b116e) (w 0x211c41f86b9030a 0x66c43840d79092 0x4ce0228abb1e62 0x2b140b6c4eb12b9))) (q (q (w 0x1284071892f1676 0x107c1a78ca716f6 0x1bbc09988c5140a 0x374007845b0d3a) (w 0x2572099c0451576 0x35145f98801167e 0x18c0de80e515fa 0x23cc46381851e62)) (q (w 0x37406b80cf0266 0x3c23e80b7049a 0x21dc0228abb0d3a 0x10f201fc021007e) (w 0x65c54280a30a5a 0x12946408497034a 0x116c34e8021007e 0xa92010c045001e))))) (q (q (q (q (w 0x8400784a90986 0x2de0dc8020807f 0x30c3c883550e8d 0x14040508b451486) (w 0x1dfc19c40d785ae 0x60c39d86b30f6e 0x24bc50780bf1676 0xb4c1a784a101c6)) (q (w 0x2dec41b8063140a 0x1a74377841f1caa 0x2bc406e845b08ce 0x21c4022800f16ae) (w 0x2d5c01f886f016e 0x21dc43d8021001e 0x345a01fc1a90043 0x14c412d82cb03aa))) (q (q (w 0x116c2c28eab0696 0x1e4203fc07f051a 0x2fc3a38eab02da 0x21e406786a503f2) (w 0x28141a784a1151a 0x21c422d841f17ca 0x1fc41040b78d3a 0x3fc2508a8d10a2)) (q (w 0x329c1a781410292 0x116c34e841f140a 0x26c06580b710e2 0x2bc40078021007e) (w 0x2a3201fc87b008a 0xfc2528b590986 0x21dc010800f0d3a 0x3e4261800a8043)))) (q (q (q (w 0x116c34e89b4807f 0x1a8c43c407f801e 0x174c38f804510de 0x21c40228029008a) (w 0x3c010801b0042 0x49417680868053 0x20dc06581d310a2 0x18dc1de828f001e)) (q (w 0x1aec5c0870b0d86 0x1a7438f8bb70622 0xa400780fd0042 0x8600780210036) (w 0x2cea014c4bb10fd 0x8474440878a9a 0x2cf45a18b3a816f 0x542758a950a9a))) (q (q (w 0xcbc25080e3170e 0x281457c8be5069e 0x116c34e86ef083e 0x3f60228063001e) (w 0x27451180c91c01 0x381c5ca804d01ca 0x119c34e8ca7165e 0x114031800f08b6)) (q (w 0x312c07e887a809b 0x1145788029016e 0x2082014c8710042 0x5140a488510106) (w 0x18240fd886f009a 0x2dc5db82e702e6 0x84022869d0ba6 0x3e406240298052))))))) (q (q (q (q (q (q (w 0x2ec40148870809b 0x21dc010800f19f2 0xa664f80f68043 0x20e00780a50041) (w 0x116c03f8187108d 0x14b400780210946 0x3c01084a30106 0x2df203fc0450ba6)) (q (w 0x11403f8a23065e 0x1a740108559069e 0x8a4423407f801e 0x288c05287211cfe) (w 0x143c1de832f1512 0x1fc23a8c7b13e6 0x128c22d80450ba6 0x1a740108559069e))) (q (q (w 0x148c55d407f801e 0x267c02285bf15e2 0x2312041c00f0042 0x11d45ff8a891076) (w 0x267c022807f115a 0x2ae407184a308b6 0x8434e8559069e 0x1fe04d8083001e)) (q (w 0x1fc511832f08ed 0xd3c251804508b6 0x84007869d0ab2 0x3c010899f10e2) (w 0x21fc38b85e08043 0x1fe4c381d8808b 0x842ab8555001e 0x20e30e80cb10a2)))) (q (q (q (w 0x20dc22d84a918f5 0x20e04185108137 0x2712022c045001d 0x3c25480210aae) (w 0x159c27589be813b 0x21ea052c863083e 0x29205bc50114e6 0x3c22d84a9013a)) (q (w 0x11405b85550aae 0x11641b80210a6a 0x114065807f10a1 0x842ab8555001e) (w 0x15ac27581d880ff 0x21444c38b86813b 0x1144d5887f0e72 0x14d4007807f0746))) (q (q (w 0x842ab8555077a 0xef404d800e808b 0x1fe01085570aaa 0x14a401b813900f5) (w 0x21442218249010a 0xef40a081451042 0x1fc601809d020e 0x155c29a800f008a)) (q (w 0x20c1c080210aaa 0xde010855110ee 0x14d458b404590e2 0x1160078021008a) (w 0x21c442884a50675 0x155c2aa83bd028a 0x84007807f008a 0x842a88877006e))))) (q (q (q (q (w 0xde5e28a148043 0x1872022c0211101 0xbc46c7407b9d92 0x11a40a3407f8e56) (w 0x33840d18ad90662 0x186c0db4083849a 0x26e58282fd010b 0x77a042c6f70109)) (q (w 0x26c042865d164e 0x107c5b08262810b 0x391443d809d8d5e 0x29627c86cf13d6) (w 0x18941a986710851 0x200c66c40b79bfe 0x107c50d857d100e 0x11ac43d84f709f2))) (q (q (w 0x16ec4bb40c580f6 0x396326890316fe 0x4da03fc07f1041 0x33640b187490306) (w 0x3e627b84ed19aa 0x52c0298ad70ed5 0x3e42068be7072a 0x31c07a846b1dde)) (q (w 0x31407280db01a6 0x8423e84eb09f2 0x14e09386a900f6 0x1bdc6b586b90539) (w 0x391406380d301ea 0x31620f85670a72 0x3144f5895d0139 0x20c1da409d9c8a)))) (q (q (q (w 0x159c29c86f70dea 0x27443d40839c8a 0xbba04ec47d008a 0x78c2f186d317fa) (w 0x20a062c9b70332 0x20e77784210662 0xbec041807f10fd 0x114063847d01ea)) (q (w 0x3db406380db018a 0x14c04e864d008a 0xabc43886a900f6 0x1ef419c8e3c80a7) (w 0x37ec40281671452 0x1abc0e58e17167e 0xef203fc4ef09fa 0x199c343863b1376))) (q (q (w 0x8440f840838cde 0x137c2c7409d9276 0x3214011858c818b 0x17a430289250d0e) (w 0xdac0e640238e46 0x123a072cee70e5e 0x15442ba8d2b056e 0x12b401d871905d2)) (q (w 0x17a43438a5081f3 0x1c8c011860d0dca 0x15d469180e48047 0x12b438c855101f2) (w 0xc4c2f683bc81cb 0x98207cc7290c52 0x21ca011c4eb0046 0x8c43b8b2b094e)))))) (q (q (q (q (q (w 0x1814041402398d6 0x2cac43b4083924a 0x13ac5e440fd90e6 0x3422092cec901ff) (w 0x9846e08cd50456 0xa641de883d07c6 0x146401d88470c22 0x1c9c17886ed0bf2)) (q (w 0x13b427b84fb106a 0x13ac09288411092 0x8e43b802301fe 0x3f2092c3a510fd) (w 0x2202011c02301fe 0x31aa04ec4eb013a 0xd6c42d40fd894e 0x3fc092413386a6))) (q (q (w 0x21f443b8023013a 0x20e35f80828047 0x262a04ec0cf0671 0x2fc207fc54b0a9e) (w 0x14144394125866a 0x1e4437413790a2 0x2f2409b41398172 0x21f4275813910fe)) (q (w 0x56c44041378046 0x4dc3e5853510f6 0x12b401d813910fe 0x8c275887d01ca) (w 0x8e011887d070a 0x24a072c7351639 0x21f2049c4af0e6a 0x28fa011c023055a)))) (q (q (q (w 0x6f209bc2cf05aa 0xd41c9413996a6 0x147407f80f882b7 0xdbc2eb40f98946) (w 0x1fdc70a800a82db 0x61e130887c82f3 0x3b220c9c5391615 0x6f20cbc837094e)) (q (w 0x21f20c0c181062a 0x373c23b4197832e 0xec622845b083e 0x61c41b887b1d92) (w 0x66e438819710fa 0x1ccc16180cb0ead 0x153c73e80fe8347 0x73443e81a301ff))) (q (q (w 0x68e43e819b10ee 0x20d443f82d7136d 0x21145e4851f0a3a 0x66c01181a3109e) (w 0x8e41b8ec910fa 0xc7a0cdc19b10ed 0x154438c8645063a 0x8c0cd803b08e6)) (q (w 0x21f4156887d032e 0x20dc67c8ec88047 0x2c0421d40238046 0x8a01dc539178a) (w 0x21f407e887d055a 0x8e43e82ad12e6 0x296207ec2c709cd 0x65e2a0890b0fb2))))) (q (q (q (q (w 0x66e2b08cf31b59 0x1cc42b48c710769 0x93476c41a381da 0x161406241a581da) (w 0x9445f940c58bf2 0x12e0a4804a8353 0x332c6eb8ea31065 0xc3418c830e8373)) (q (w 0x18443098088839b 0x5d639081748113 0x42011c02310e9 0x2f1c0998b310f76) (w 0x107c2e1843b0a72 0x13bc4ae40119586 0x74e29c813283a3 0x303406780eb1439))) (q (q (w 0x257451f8dc30daa 0x75629b806b0ac2 0x275a0efc1090919 0x28440e041e382d2) (w 0x21f2011c1870046 0x2082011c02314ce 0x8c775415782ae 0x39c6a5402390fa)) (q (w 0x332a0f6c4fd0ac2 0x7c629e80b1194a 0x16a2041c0831249 0x18dc64941f78412) (w 0x278c756412b8256 0xdd41bc849303b2 0x137c2c281950b72 0x14ac51d88790d42)))) (q (q (q (w 0x20dc065887f10a2 0x8c1c086a70996 0x116c4c28850832b 0x2be408789f483f3) (w 0x13ac0fc88fd023a 0x116c4f98475065e 0x48c692411d8702 0x23ba091ceb911ca)) (q (w 0x32c08e847512ce 0x24fa08ec45b0046 0x213426f8585192e 0x48c22d811d108e) (w 0x2b1450a411d832a 0x23e45c8841f010a 0xcbc0118ce511e6 0x222042c45b08f2))) (q (q (w 0xb1c09e813b02aa 0x16142c786df0d26 0x3aac04286a109be 0x9cc42882f10a56) (w 0x116c01186a70e6e 0x58441b88770196 0x37aa044c87513ae 0x21a421e80c5818a)) (q (w 0x212091c9d702c2 0x4f2042c8f919ea 0x11c41a383df0e96 0x161407e85910b1e) (w 0x3f622d86a109be 0x48c07e808511d1 0x1b2c4eb816104e6 0x32c1c086a70996)))))))) (q (q (q (q (q (q (w 0x31442740fd8046 0x161464b40c5908e 0x116c042813d89be 0x664028895e810b) (w 0x238447385cd15f2 0x5843f8832f010a 0x216011824d13ae 0x2374474845b0279)) (q (w 0x48c65989ab010a 0x31407e80cb0fe2 0x22408e89d702c2 0x240c71888ee810b) (w 0x1134154847511fa 0x360c01a874f181a 0x36d4265827f040a 0x21423e819101da))) (q (q (w 0x275c00983810d4e 0x226011824d017e 0x102450e815b04fd 0x6dc17f8a3f15fa) (w 0x3f6126809b083e 0x119c04280c50225 0x22401189d702c2 0x107c30580fc810b)) (q (w 0x21ec2e680bf019e 0xd475340898046 0x21dc0448880818b 0x28fc71181e88113) (w 0x4d4097857081fb 0xde77f80368227 0x1ec0428089106d 0x186c70e8bf2810b)))) (q (q (q (w 0x171c6d3841f0136 0x93405f89d70026 0x2bf43b140898046 0xaf429c892f0232) (w 0x4c35b8ea305fa 0x93405f80cb13ae 0x226044887a8233 0x26c30580cb163d)) (q (w 0x171c6d38011083e 0x2f12008c023049a 0x381c5e3409b8902 0x4443d411d95fa) (w 0x4603d808908ce 0x171c1068d451b19 0x4444040898046 0x2fcc0f288108023))) (q (q (w 0x9344eb8013017e 0x1d0451f41238046 0x171c56c824d1b4e 0x4be011861b160a) (w 0x48c09781dd1999 0x23c430d8da7160a 0x171c126801111d6 0x2b0a008c023010a)) (q (w 0x44c58f403b8076 0x28fc3bb8e5503c6 0xec582841f1c3a 0x387458287910f26) (w 0x213c20f861b0112 0x171c0088849108a 0x7ca008c023010a 0x381c57c8149045e))))) (q (q (q (q (w 0x228c3e780bf0812 0x1d1452c879515fe 0xee51f87910f26 0x644042c2951175) (w 0x359422c40898046 0x5a43b985830cfa 0x9ac00980bf0227 0xec35b824f01a6)) (q (w 0x14fc37c4123883e 0x13f4199412f8c42 0x14f46f8808917a6 0xec35b812f0246) (w 0x1d4c57c4123883e 0x19d4357895f00a2 0x1b0414185390a7e 0x8c09186230bba))) (q (q (w 0xf0c4fa4123883e 0x2bfc1c983b5021e 0x1eac3e1830106ce 0x4d620f873d0e92) (w 0x4f6430826510ad 0x21fc0aac52b1589 0x65614a88b082b7 0x4f40ca815b00f5)) (q (w 0xcc088813d8196 0x22409a80510726 0x9ac33a80cf14da 0x18643108f67017e) (w 0x48c0e581c91c3a 0x51401b4123883e 0x2be201bc791163e 0x296202cc059002e)))) (q (q (q (w 0x4d63578aeb0d82 0x102432f8799045d 0x71470383cd00be 0x22409e841f13ea) (w 0x32c069841f0c16 0x188c30c8123017e 0x1dfc4be413d8c42 0x4dc52c840915fe)) (q (w 0x188409e86af059e 0x107c091860b0c46 0xf2471f413d817e 0x1e9c29f8bc50f82) (w 0xdc16e85dd0f42 0x4d420f860b0112 0x32c09e8283086a 0x8c20f81230c16))) (q (q (w 0x3ca044c01110f6 0x440448381052a 0x14d449640898046 0x22444040f39806) (w 0xd6c02883928113 0xa2c364803a8247 0x107c091861b1c3a 0x327201dc0230b8e)) (q (w 0xec21a803714b2 0x107c30d828b1c3a 0x220443d80230b8e 0x20dc43b80110112) (w 0x2cbc08e8a148023 0xf5201bc0630ba6 0x32b450a403b8232 0x13fa044c41f0ba6)))))) (q (q (q (q (w 0x34c06585390a7e 0x174c50a89f51c0e 0x3d2c08ec0630046 0x47420f81548247) (w 0x21ca08ec0230ba6 0x48c08e805380a6 0x21d401185d30702 0x4443f80230322)) (q (w 0x48e06789d0823b 0x1dfc57c8a7309de 0x132435785d300c6 0x48a09ac023140a) (w 0x1dfc26481350a72 0x281408e86af014a 0x4403185d315f2 0xfac27f40a58046))) (q (q (w 0x381c06980cb09a2 0x18c2e98a1513ea 0x220208ec023140a 0x13fa052c87b014a) (w 0x2a0c53980d30d6a 0x4740a28a0506a6 0x2be430d82830792 0x64c01180630ba6)) (q (w 0x186c1418e1d0792 0x174c031841f15f2 0x22040118a0506a6 0x2b0c21d81d2823b) (w 0x8c20f85d3140a 0x44052811d1102 0x6ea008c87710f6 0x9a43de8747018a)))) (q (q (w 0x174c4ae86d90f22 0x383c6dc40a58046 0x4441b40c5844e 0x1c01080388023) (w 0xe6008887f0046 0x41405f819b10e9 0xe46348a1513ea 0x41601180110042)) (q (w 0x6dc0768cef010d 0x257420f85cd049a 0x13f40d140878046 0x21c2b08a7309de) (w 0x1bbc082887510de 0xe401180110042 0x43c87b052a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,220453289377796),(3,140203840405625),(6,5755942663878540451868),(7,17114497145),(8,9372026976510524596277),(12,139102516093015),(13,16174981321),(14,123703179010133),(15,15089828494601804316697),(16,17114521721),(17,983093),(18,14295834777),(20,1744467981481716876943775601147908),(24,34088551882759),(27,21103948884451349357563186867280748548),(28,8855446045268321574965),(29,2576175533992248471580747978055705),(30,70125667490469417988948020),(31,7969961830870668206214),(32,633898146418155664090013605928),(33,14942245535912384790553),(34,14429438073),(35,9408924972108479905833),(37,436862909226819591),(38,968391028141908102),(41,64987585124560023898038325),(43,20771641885506934663654495469762322457),(44,34155991763769904284770309),(46,4169432557562009690129),(50,122106193763040056035655730),(53,309519165554809374606010613785),(54,31434100690541789248200710),(55,62871559003799854209179781),(57,110510113595432),(58,4169432591650964299855),(59,1013410529593393224),(60,16980385847),(61,14227513384),(63,172884213855158275206949467534898590294057),(64,1393961290350863898655744590976092303456960536),(65,77380587593332632524816559),(66,138546787041320),(67,4868332947956945470146740090109977),(68,40878122108422338876237323709953867801),(69,109959283810345),(70,2662693),(71,539804727765020336780639010951),(72,596754805496638578245010882632),(73,1085491219684106393),(74,11073388584),(75,93546427804269037914846015594537758837811824472326169),(77,1002769819828085233265911865414),(78,11953868503918561370137),(80,563009333559205917),(81,819740904289386549),(82,1393962647991047219004657497632391737259393028),(83,7379269653164534194229),(84,31434100686038189755015191),(85,3800475183379724541977),(88,572017632325853206),(89,14499703821029274386472),(90,1405117107468344778395863274293116260929839129),(91,38387859348754407243718697),(92,16980385975),(93,626463554084055205543568130195),(98,38387896287282397079478280),(107,170159960915520474880638927883025646854148),(110,562980193548214313),(111,1764777626068980830005537775173636),(112,4648827229846032924694),(114,1085491219684565152),(115,51682885181459),(121,334873576312153705276469985140624419069960),(122,387356301359243317),(123,3173083187703512612868),(124,1139543211977138389),(126,16948833462204113462208488191410880516),(127,1013432526336352469),(128,255044061059634071797563301913),(129,1405117107468425925369971755242266612084318216),(137,1360484308434705698642897835295268796627042308),(140,38386973711363192876605465),(143,16979533911),(144,108310284689493),(146,3837305617285277491205),(148,7268526128980571004936),(149,633902378027490735708811419831),(150,76775645023134608787054738),(151,572024230469443663),(153,31133160611323677587709977),(155,1783494176009527342),(156,2271887384668280129627101616799752),(163,36876001039406278252265522),(166,132506990731460),(169,1416249785052182629973454309323359543273832473),(171,77380661308244735986737168),(181,37783064338996525166714933),(182,70126220946839223790018693),(183,596759038729724015453832396852),(184,127007888285736),(185,11611185204),(186,1148541614333436064),(187,11074052148),(188,4888632710788249733009307142922386),(192,4685941425711475925000),(195,983080),(196,153523003019512336662214680583),(199,38387859348748909282779161),(200,9334737114967692730421),(203,38388006868658302424105004),(204,572025875844210733),(206,4990069519723467428909853051076740),(207,8560329705973458854023),(208,819750800901324841),(210,38084373326079461861720089),(211,21104030014089462360109902238228889646),(212,1360485669730347099899032106072221965416079364),(213,93547158655420637657499603193850561043617763605839896),(214,534838459649020275948580544521),(215,158880638222340),(216,119989724848320537444950034),(217,2576175541247426918938485090345004),(218,68727664771117),(220,314465182945228724606957961220),(224,983142),(225,309501634506904309066553769988),(226,307038449293313298171917762588),(227,563017030140862524),(230,9408830374523991990417),(231,220455974060076),(232,563003285842649141),(233,2576121064631811281520401054081049),(234,11419241665796740741210629545439697639747717636114),(236,990911779219087566),(239,423386198426525721),(243,3099219652964190969862),(245,7859236316688711655569),(246,20771276762516965103651250812682969092),(247,119860794826897),(248,38387195238940656766492694),(250,572024226576769071),(251,4095645615356193062959),(259,572013781216280623),(268,572025879065714767),(272,1067422939064475677),(284,4685981958108659130390),(285,16980517041),(288,1393961290350863898658767569616929326597636120),(290,11879456808),(291,16174686248),(293,1085494518890553545),(296,549493036447866899),(298,3691298835),(299,9076816018191838306356),(303,9445872500154570563729),(310,900805697582309448),(311,14646994047942407692292),(312,103366039732276),(323,68725852823612),(325,4685981958661636489263),(328,1085491220154228889),(329,17531453764976303055118361),(330,1499176),(333,3837170492802037260324),(335,954848891298914397),(336,139103322169497),(337,2039860),(341,12684861492),(344,314474553374970580061811040311),(346,563017579560869933),(348,3800421132488487018521),(349,18777313049620447998804776632820219908),(351,20771662167916840768185807199166603289),(352,77379997225455333127299232),(356,563017027187785773),(360,38386973832958183658029081),(361,4169324488765286457369),(369,139100906020916),(370,9445872508950931685533),(373,14905541237433698803765),(377,16174981192),(379,1153060607123234868),(386,174830805049398),(389,1135023664799686749),(395,8560262138234951237765),(397,127008023060646),(400,227808171195767131973393907737),(401,7896161326732369723446),(404,4464575976734726627335),(405,995364245313331229),(415,123709421158521),(417,123709353992393),(418,1085490668988268628),(426,4169432578455213776903),(430,1062970472634286244),(436,3173159765939943784452),(438,139646366220380),(441,8560307180824805031988),(443,348491351847953542196158116166552958214279),(445,37782141857665005685907481),(447,139103322161238),(449,88255421988844984502124548),(450,136905372737751),(459,633898146602546530435076145214),(460,508960089374433305),(462,9445881510652964077758),(467,8523364146484884848772),(474,224306412503116),(476,252556392699817351017065005062),(481,468425493705203782),(483,68727664648261),(485,563000536124137532),(490,37781071932996831668412441),(491,8265109729449125257241),(492,3837283095438514462745),(495,138554573168781),(498,468430991934496847),(502,314474553042879639991171342361),(505,53332153114692),(506,14295441480),(507,572019280922140745),(508,1148550411634524360),(511,47834259382294),(526,38387859348748908074704921),(534,544997683157966889),(536,609138438975003871652071530521),(540,33854018585813373099032620),(547,207992666979528472166406488087),(560,802216580738348209820047302660),(562,309516143240291881923102810137),(576,4686036001855420047430),(586,9076811512392852299977),(588,999917878962077846),(590,132506655056079),(591,609136020532996767301737037958),(600,38388006967750691788636218),(603,2109625635283976939289021046382610),(606,14295834736),(609,118761685950597),(610,1144030862040801305),(612,69827377619015),(615,69827377242141),(618,9150094024497334394897),(619,29017651143494064922656795),(621,16175145000),(622,1787976884513071108),(626,628947897159993720095716720790),(645,128108608430120),(646,571993588077164205907767263272),(648,426024),(651,76775645023134608787054745),(656,9150666052579047833641),(658,38388006927186405009727496),(674,3542202753600629358668),(675,2109578589331022365256838113542152),(681,77380661380305078804144288),(685,1139528917520556189),(692,224853684854790),(697,76775054691295452928295118),(699,8302034753247149367456),(707,1764750396223819852622602906574866),(708,21104030014091880470053096371689832492),(713,20771479616322655425964912011175411718),(716,1044925280818798644),(717,123709286195287),(722,1008894837753905168),(725,11419342040929701176033868587937209849138725183532),(726,171520924371698959144977193805692927156242),(728,4132561616001506328620),(729,14647178713120658104329),(731,4685936918815997894663),(738,1144046810798473288),(741,3800358072196287201305),(744,9076883578784056729640),(749,1153060609606910004),(759,139103322144852),(778,77380661380305078602809497),(791,436896997912944672),(793,132506654974148),(796,118761551667357),(803,53882311630898),(812,4686036006805437251688),(816,468430990793498671),(817,53332421566486),(818,15100510263),(832,1134992876326527001),(833,127554355568739),(838,123151745204264),(840,14363033724),(842,4990062092083231707571520673316889),(843,1010196855490247782702537982030),(847,119688268336826805729697824),(871,563003285439995957),(877,69827377356839),(885,314474553079579449162203340806),(888,237713202851774116047855476780),(893,38388006891177951707627582),(902,391835709717291015),(925,213856219611140),(926,216055242866692),(927,4685981958111276490793),(930,213858904293420),(931,222652312633348),(932,224851335888900),(936,126451958226985),(938,3285261),(939,10805313564),(942,3837386691972967055367),(951,3318049),(952,3350817),(955,3252517),(959,37783433377475084505653256),(960,3252519),(964,216057927548972),(968,222105241501740),(969,224854020571180),(973,3285297),(974,2662705),(975,3350833),(978,1463717709329129476),(989,3252549),(990,3318085),(994,3252551),(999,222657145061452),(1000,217709342736460),(1001,14647120165776485146642),(1002,14757823148216879308818),(1003,26643054691),(1004,69827377741871),(1007,27381252195),(1008,26374619235),(1009,27112816739),(1010,123151745204276),(1012,3318109),(1018,3285359),(1019,8892371098750474723463),(1034,7969898751338826875013),(1042,572010484829118496),(1048,4058752127208035393543),(1049,17531453724441157293981700),(1066,139100904914972),(1069,3320765255823653019654),(1074,314470623664994976676645617668),(1078,132506654711860),(1090,123709756711113),(1100,1130522268155822230),(1102,4649142491166938611741),(1104,16979255381),(1108,119988027666791615414214681),(1157,69827377741886),(1160,110621398472192531379150926),(1165,463922444504735766),(1166,563000534983155748),(1170,1153060609606951132),(1171,1153060609002791125),(1173,51682885394454),(1175,34088551882774),(1177,1139528917520515229),(1178,4686036001855554265096),(1185,3579060193706555678737),(1188,15053106176229332672544),(1189,572025878663061551),(1196,1040449724912705683),(1198,68725651234869),(1201,110621398517234025747955790),(1204,10805780508),(1205,40878588655868438485289975538365308936),(1207,4686035960620243927048),(1208,1253416),(1210,77380144799410671112683673),(1211,1153060609002799292),(1212,1153060608666992819),(1213,314455812589526081664652034054),(1215,10469679129),(1216,123709488275613),(1217,31131979875570177766735876),(1218,1139529467276443805),(1219,121510330744989),(1230,436900846203641888),(1231,123709488275657),(1232,14647106647829904506884),(1234,572025878662783005),(1238,38388006873148707509223452),(1243,69827377725500),(1244,9298240004618700071108),(1249,33854018585810625662386222),(1253,900803498021822473),(1256,3320792278522472734724),(1257,9298240004618700030148),(1259,32989040255012),(1263,562979093835259945),(1264,34088551882790),(1269,69827377856604),(1273,118761685950660),(1274,508960090381426720),(1276,15053106167432971141196),(1279,139103053717710),(1281,4169401049959085973512),(1282,4169401049959085973529),(1284,4169292949822187552793),(1285,391843407506776071),(1286,4685909891719534927897),(1287,30240126844950),(1289,563017031214399533),(1290,508960090515644448),(1294,218254266122244),(1296,117106310848599),(1297,4464440867097980248089),(1299,4132561606655657492524),(1300,4132561614353581309996),(1303,391858252256043033),(1305,70126220505428727356121113),(1306,132506990731428),(1308,4464472393944773500953),(1311,217707194990636),(1322,3800421132487614603289),(1323,328793011515498503),(1324,283758665985802284),(1325,1044959372659425413),(1327,572013783632502857),(1333,29017651170518961356374044),(1334,563017031214342189),(1336,1139533859148005463),(1337,508960090515800137),(1339,314474552969038610054706028588),(1342,4058752127208035762198),(1345,572024230469492830),(1349,139104395493428),(1350,118209782145156),(1353,1967626491485306554723745220673542),(1357,4058752127206894788649),(1360,139104396042404),(1361,69827377872990),(1365,9372026980363044241609),(1366,118761551593565),(1367,4169432575156343218193),(1369,609136625549358370994986082329),(1370,468430991934283783),(1373,1035937873579024425),(1375,1153060609606951100),(1376,14228357173),(1379,51133398310982),(1380,8892371099301170454694),(1381,1085494518219325606),(1382,32946770778245046251143196),(1384,463918595878494230),(1385,4058752127208035786790),(1397,69827377872958),(1402,968384431541919879),(1403,3136320334185749331972),(1404,4169432588350818648072),(1407,69825498669118),(1409,4685972942113311342617),(1410,69826370822199),(1412,279253416822448153),(1414,563012081533165641),(1415,34088551653395),(1417,572010485097168925),(1418,572010485097603104),(1422,9445818456958974992544),(1426,222653050986502),(1428,2576145820408806596963043438116868),(1429,138544975421525),(1430,508960089911697440),(1431,328785314934104086),(1433,10805813264),(1434,2250764014361342476316),(1435,37782916774036839080493084),(1437,567488191557648428),(1439,13429792697192867651637),(1442,68725651234845),(1443,122407281429727605179383836),(1445,69827176046639),(1448,1002769818758124531896023425049),(1449,4132331908230449299472),(1450,314470621930798349222781698064),(1455,3837386676580274069545),(1457,4649011904371877355596),(1460,563009332217085981),(1462,563017030140936269),(1463,314473343563527075668684939289),(1466,96114288681857373186736174),(1469,36574175367821401210085417),(1473,130857387614409),(1476,31435650361178962618818585),(1477,572024229395554336),(1482,247720521641435143),(1483,57177356419077),(1484,1040449725718405270),(1486,972895723387936791),(1488,572024229395554366),(1493,68725181653069),(1495,8032143711632740490765482038706180),(1496,1499188),(1503,1085498917339742412),(1505,1153060609002537147),(1506,1824027674583752780),(1507,1783495277937418316),(1514,72846340893919642727358599),(1515,15052948532648913477649),(1519,8523395679932774531204),(1521,9445881510652964102334),(1522,4612194969170645196841),(1524,4132561604457372418052),(1525,172884213875406017351012975597966636539945),(1538,563009333156831302),(1541,257516917532217056534802350086),(1542,67625804152854),(1545,9408924972110023606472),(1549,508963389319012425),(1554,116556353568855),(1555,3837386660635610390535),(1560,140204712829085),(1561,571990141984759834),(1563,391853303446970375),(1564,572019281391935567),(1565,1842020078028251140),(1569,123709823819977),(1571,232759024621528839717965201412),(1572,563003285842878496),(1577,216057591832582),(1581,9408884439714182586569),(1585,8523368657784918974599),(1588,563003284903239712),(1591,1787953244006555652),(1593,9076770979996205965462),(1598,549493036112338997),(1602,1139543212446990500),(1605,1157543861758902408),(1610,123709353959581),(1614,572025879736934462),(1615,328784215422476295),(1619,40878264097695863098152565068404097049),(1620,972865490711134217),(1625,120411020501149),(1627,16711024712),(1628,14631419981),(1636,30829748465705265861550086),(1641,2535603286540910613948541442342918),(1642,38386715538020300621275180),(1644,1837521980522930254),(1647,34155954870293305093595161),(1649,123709689569481),(1652,563017029805056045),(1655,563000534513369133),(1656,391858251249369095),(1659,70126220870269782511984775),(1660,14430150857),(1663,314466089934835922396606816260),(1664,1153061699789250623),(1667,572025879535558743),(1669,563001636575420442),(1673,563012082002665501),(1676,423386197419933721),(1677,4464440855001540362265),(1678,4648854256392002174998),(1680,9076811514592278274198),(1684,2576143351783574328584661903982636),(1687,15089819488502061203481),(1690,139103322169557),(1692,1013428677710069917),(1694,38387232159432809629687833),(1696,463918595274121235),(1697,33539064520742),(1701,31133160660864922755940356),(1702,4649011904371877331020),(1706,47832447107091),(1707,563017029335531597),(1710,123155772473377),(1716,1139534415213011140),(1717,307043285955930541509908742220),(1718,633902075796053850299794325710),(1719,1040455223679312073),(1723,314467601055266492132563820548),(1725,314474552489441285133971152949),(1729,30829305680793252013326340),(1731,1144037465621504206),(1735,9445818437715709108369),(1738,4058752127205888040982),(1739,572013781216305199),(1740,38385719337267581029810204),(1747,4685941425712012869679),(1748,224855832338438),(1754,391847256133115929),(1755,9076870067985174806567),(1756,572024230469156911),(1757,9076870068535266394247),(1760,463904850171043881),(1761,37783101318059662709833774),(1762,4464575966839121977352),(1771,51682885427219),(1772,77379554490085665703985309),(1773,139104395796668),(1774,38386973868998523199995908),(1778,463904850170945558),(1779,3837251556495415607321),(1780,3837341644433029365768),(1781,69827377856572),(1783,4058752127208505663561),(1787,255033179546553315131432206361),(1789,68723436593188),(1790,14647174208971610841094),(1791,572024229798355023),(1795,3837359658831538552840),(1796,29017540436006922503815184),(1797,4685981958660092977200),(1798,3837283095438514528281),(1801,68726725271643),(1803,68726724976693),(1808,391843405828792327),(1810,4612235519711716900941),(1812,1010196855158192875277879296077),(1817,554003234286264358),(1824,3837242549296160636935),(1826,572010485164662857),(1828,468412297619251205),(1831,27808430148951558582378502),(1833,123616465476733266517180420),(1834,508963939007668229),(1837,572025877991931983),(1839,3837206520499544596516),(1843,307037845162435875881913204740),(1844,5963285945831363350983996258435077),(1845,120960574890131),(1853,8523395679932775022742),(1855,1253428),(1861,57177826205701),(1871,38388006895683750760710169),(1873,69825297080375),(1874,3837359658831538847752),(1875,97926828689894800309157892),(1880,3320796782122099744774),(1883,572025878663061566),(1885,16980295892),(1892,14227513369),(1896,3837386691973973352455),(1899,118211795460192),(1901,508960090381033489),(1905,572019281995980887),(1916,16980090932),(1919,436891499951816733),(1927,442408),(1942,2069028632356399463574783756935207),(1944,463901001746030614),(1952,1153060608063275196),(1967,69825095983126),(1970,127007888842916),(1971,508963937866588197),(1974,571987392802971689),(1979,423386197420032007),(1980,119860794851527),(1983,10469416985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2611480 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x416433801910b9 0xf5208ecaad12b9 0x48e20f802316f6 0x174c09180b51161) (w 0x2d443a41238046 0xe408e812304e6 0x119c3778af9065e 0x4401084cb000e)) (q (w 0x174c1c080630d4e 0xe643d8023010e 0x1d406583c30389 0x27d420f85c706ae) (w 0x1c23388750046 0x8c01c80110042 0x288461888e480eb 0x1c03a8145020a))) (q (q (w 0x1d601180110042 0x1d4470801911f9 0x8c0088021000e 0x28fc59d826e80eb) (w 0x21e126895d19de 0xafc34f810d1819 0x337c1c985370b66 0xd5c01185c7083e)) (q (w 0x8403a887510f6 0x4601180390022 0x9340768a570771 0x105c22a8d4c8073) (w 0xe4c517848d081e 0x43c50782050b0e 0x17340768db5017e 0x4443b40758046)))) (q (q (q (w 0x2fc0d7814e8023 0x2d60658c37019e 0x4161a8840f1471 0x306c22a8a6d0b55) (w 0x2ac517891b181a 0x8c2e680ed1b6a 0x4441b410d86ae 0x34740d589d68023)) (q (w 0x90407783ff0916 0x39545bd80d701be 0x8c20f8be5049a 0x2e412f882281af) (w 0x2aba08ec4a30e5a 0x4766b4811d065e 0x116c2518d3910a1 0x4476488750196))) (q (q (w 0x70c0c1897a8247 0x2fc0848a0f04fa 0x191a09ac24d019e 0xd428481bb04ce) (w 0x1f5c50e87e91d4e 0x173451f87910f76 0x29405f80630046 0x1734031877f14da)) (q (w 0x236209ec0bf0046 0xd6c75341558bde 0x23920c9c74702b7 0x34d40aa419586fe) (w 0x39a450e4195832a 0x64443f419b8f02 0x8c05388808323 0x66a0d1c1230702))))) (q (q (q (q (w 0x173400087bb08c2 0x18c05f80cf0046 0x1f444d083908337 0x3ac37541ab93a2) (w 0x1abc5368f5f032e 0x43bf81aa835f 0xe20dbc0230b9a 0x17ec081403980ea)) (q (w 0x6dc0d586b3082e 0x41403185cd0002 0x1e9475340758046 0x68c51080068207) (w 0x3c3a003c0230246 0x44377855d0072 0x1f7a01cc1230346 0xa1c244867d1876))) (q (q (w 0x99c03a86b108aa 0x33c0118d1b04d2 0x2d408841b7817e 0xc1205ac06301da) (w 0x135c0cd82bd0f5a 0x4f405282cf049e 0x403a83b10d62 0x33c08280630b9a)) (q (w 0x32c113822b017e 0x8c0db822d016a 0x1bbc008855d0072 0xe600381230346) (w 0x1c01c810d10dd 0xa54008855d0246 0x2d6085810280eb 0x19544ae84b715a5)))) (q (q (q (w 0x30145638a6d0c9e 0x105c0808d4d0d62 0x1d415c81051472 0x1c01c83571a82) (w 0x173409181a30dde 0x1e01180110aba 0x4603c80b9116d 0x2baa003c00710f5)) (q (w 0xe652c890b0872 0xf1c0a78419071d 0x25744038b3e80eb 0x2e661b837b0ad2) (w 0x9a4133817f19a5 0x2d2c2a18d1b037a 0x18c01185d30fb2 0x2012081c6af017e))) (q (q (w 0x385c59f83cd16a2 0x2e403180a50072 0x40c35780bf019e 0x18c01185d30a4a) (w 0x33c2d981aa814b 0x86452f84810fa2 0x8c6a083570b8e 0x1e00388368207)) (q (w 0x115c0778f5f028d 0x275c2fd81671652 0x3be357824d1bd6 0x8c16b82690101) (w 0x3ca040c3f701de 0x1742077c1490842 0x14ac17882e51e82 0x1cac43a88510d42)))))) (q (q (q (q (q (w 0x1c43c80cb10fe 0x11401140f380f6 0x11443a410b90ea 0x4441b48390808b) (w 0x23e401088de821b 0x8c0c880f28247 0x5ec1a78aca81e7 0x58419781bb1446)) (q (w 0x174c3028aa1029a 0x21d4011813d80c6 0x21fc079800710f2 0x51e067886481e7) (w 0x3ce011819101e5 0x258c315853914ed 0x5363578c691716 0x33c05f85650225))) (q (q (w 0x93435789d7136e 0xecc48841138332 0x2fc0bfc7d30faa 0x4dc0e787d70cfa) (w 0x20240a68113059e 0x7d40cc824d0166 0x314c40440b38d5e 0x7d40cc814d14ae)) (q (w 0x119c059414d8d5e 0x1934079887700f6 0x2f1c4b140b3800e 0x2cc43741919016) (w 0x4d40a640b3852a 0x3cc003864d10de 0x6f209ac8770166 0x5363578b4b0db6)))) (q (q (q (w 0xe44ae86cf00fd 0x174c031814d0a4a 0x17e451a419b8046 0xe46fd8e1702c2) (w 0x174c031814d0a4a 0x19340cd88e90046 0x9cc0cd88768073 0x4d4003864d01e6)) (q (w 0x1d5c58e40b38166 0x32c764855d0e6a 0x2ce43a80070166 0x1bc43b7805100e9) (w 0x1d1c64f85870a86 0x3d7c507814705d6 0x36d40fa80cf017e 0xb44065819901da))) (q (q (w 0x1c326886f0d5e 0x2572028c0b301e6 0x14203ace17159a 0x2e401c4051852a) (w 0x405240398c9a 0xe42ae80230ba6 0x193405980f300a2 0x17c0774039800e)) (q (w 0x17e01c810a80a3 0x29646e802111e1 0xe0443c83f91101 0x1c01c805f08fa) (w 0x27fc041864a8073 0x1814333866f07fa 0x1cac123807b09b6 0xe42cb800710fe))))) (q (q (q (q (w 0x46202fc10b0dde 0x9346fb407b859e 0x9342e38da70107 0x2ce011807b0332) (w 0x30cc1e6862509ad 0xb3c70b895d160a 0x32c05980d30106 0x171c1268da70332)) (q (w 0x17c01c8f0f0046 0x242c1ad809a80bf 0x171c3c88a590e8e 0x31a41e383d88137) (w 0x74c33040b3882a 0x2cc3138aeb1546 0x2e601185c70d5e 0x3be4ae84ef02d5))) (q (q (w 0x4cc3e889d10361 0x34c6ff8ce909de 0x1abc05980bf019e 0x3bc04d80230b8e) (w 0x2fc0678dff0172 0x8c2e386af0166 0x2ce14a88ae8137 0x64a02fc05f0215)) (q (w 0x29c447740b98f7a 0x55400c808481df 0x1894549408581de 0x14f42db8def1236) (w 0x8c52f8d410b8e 0x40c042802281e7 0x63c2e3800101e6 0x7dc2d640858046)))) (q (q (q (w 0x29f433b845507e2 0xd5c2e3891b15a2 0x33c05a80231a82 0xd5c3268085016b) (w 0x17c01185c70002 0x8ca02fc039000e 0x1084194809d0f3a 0x381c0e280f7021a)) (q (w 0x34f40318181165e 0x21601180b70b8e 0x19f204ec9830271 0x168437c80f38faa) (w 0x1e5c11981bd0b46 0x34c1ad8c530006 0x60404e86b7049e 0x171c03180cf017e))) (q (q (w 0x8cc19440038046 0x1edc3df873b0f3e 0x2140a480031d4e 0x32c06780d30136) (w 0x34f40318181017e 0x1e42001c0230b8e 0x18c01185c70172 0x21605f80cf01a6)) (q (w 0x34c43f819510ed 0x56a001c64d0006 0x1ffc402873b0f7a 0x214001895d167e) (w 0x2fc06780d30c9a 0x8c2e380630302 0x3a9c2d18b748007 0x9ac3df87ab0cea))))))) (q (q (q (q (q (q (w 0x6ec0ee856918a6 0x72c0b18de7184e 0x34f406780d30006 0x8c2e380630302) (w 0xe40038023008a 0x3764006400380be 0x32c0a0873502aa 0xed4081801f01de)) (q (w 0x102c0008a5f0a7a 0xae41e081010a6a 0xd5c2e38a3907ca 0xd5c00080b50046) (w 0xe42e3805f0006 0x6003864d0046 0x2c4c5e2899d0f9d 0x441b40039dfe))) (q (q (w 0x37ec223827c8003 0x6ca003c24d05fa 0xe32006c0230b8e 0x7e20a84fd0796) (w 0x8c2e9807f12b9 0x2f8c09580468073 0x1c7460985d50866 0x5c4735800a808f)) (q (w 0x1fe14a88ac80bf 0x216470802111fd 0x3b24065855b10a1 0x16140cf805e8137) (w 0x27462d8986813b 0x21c205ac50b0b0a 0x2a3204dc09b0002 0x2e64252850d00e6)))) (q (q (q (w 0x47c04d887480e7 0xf5c461409b8046 0x3be4cf88728173 0x23a04dc09b10fd) (w 0x19e037800b00ce 0x2bfc258858913d5 0x44a037caeb1216 0x193439b832d0596)) (q (w 0x1bbc2ae86cb0d4e 0x12c41382450046 0x4440a0803105f6 0x33e40748a0f0056) (w 0x21e456488748097 0x21ec0bf867d0b02 0x2024507817b0096 0x1e240e78a3f01d2))) (q (q (w 0x66412680bf01fa 0x21c435781f500f6 0x404d80d3019e 0x21ba025c0d310e6) (w 0x21c443c887500e6 0x34c02588730002 0x1f446378dfa8097 0x29b409781af14b2)) (q (w 0x242c06786af16da 0x2092039c94b0a7a 0x23e29e84c903be 0x23c4e181d102a5) (w 0x341c4858b6d00e6 0x12c168853d1296 0x2172025c09b0d5e 0x3f2039c8690042))))) (q (q (q (q (w 0x112074cb3b0062 0x21a07bc0230096 0x38847bb81110ac2 0x2fc50782051b06) (w 0x9346da80ed019e 0x28e14a80a28203 0x2d644080b510dd 0x21e408088710146)) (q (w 0x404d804b01ee 0x3de00788da8147 0x8c02580d30146 0x93410380828097) (w 0x8c022807b0332 0xcc01681108107 0x296414586610ac6 0x1dec50e81691bf6))) (q (q (w 0x29b47128bc5178e 0x170430d8c9d1506 0x2fc25e86af0046 0x12c4388083019e) (w 0x11476480010136 0x13bc4db402d8046 0x15a450e83b5026e 0x14f40738b6d019e)) (q (w 0x1abc2db8dff1296 0x14ec27e885a8107 0x33c3318465010e 0x3b4507818b031a) (w 0x13f44fc40a38106 0xb40518f0e8203 0x3b42016c09b0096 0x394c08883610cee)))) (q (q (q (w 0x17044a48c3b0ad2 0x12e05f80cf0046 0x198c2b081ed0919 0x15a47148d4a8147) (w 0x33c2e0883114fa 0x12c0848663017e 0xbcc43d404b8046 0x42e15a8ce88207)) (q (w 0x21c443b80ef10e9 0x3be069802d0002 0xc8a05cc99f0171 0x147c04e410d852a) (w 0x21e4285886f10a2 0x1d5c0ba8880813b 0x46603b88ac8227 0x370c4f584eb00bd))) (q (q (w 0x3d7c07e8543004e 0x3b40fa82fd1aee 0x230c34688d11b6a 0x29b406780d311d2) (w 0x29c011405f8d5e 0x27ac0a084eb0aee 0x150c0158dc30222 0x3d7c50780fd0a6a)) (q (w 0x7d417e88731aee 0x1abc5368db501da 0x1fc04e810c814f 0x8c23e805f014e) (w 0x3bc06580cf01a6 0x17e000809b005a 0x5a42fd8b470ef5 0x29b40d289d70dae)))))) (q (q (q (q (q (w 0x21c67884d30ce6 0x3b450782051b06 0x214204ec24d1b6a 0x27403f8879016a) (w 0x34c011805f01ee 0x3bc05f80cb019e 0x17e000809b005a 0x231442c87350081)) (q (w 0x21cc17d80910036 0x34c01182731b6a 0x12f408c40418196 0x53a048c8770166) (w 0x1dc403e8231013e 0x1f9c3f587550f36 0x1d41e683e70a12 0xb240d280e90dae))) (q (q (w 0x4442698673091a 0xbc0438cf1006a 0x283c1028d830056 0x9346da80ed0082) (w 0x2fc02f887b0122 0x406980cf0196 0x8c077802d0136 0xbf406781a88057)) (q (w 0x36d40558d970332 0x216a017c6af049a 0x3b8c30d8e251062 0x8c10c86af0b82) (w 0x6c03b83228083 0x8c23e88770232 0xbe020887b005e 0xc1c28483af00e9)))) (q (q (q (w 0x314c2b487ab0fd6 0x62c043864701a6 0x32c0678a0f031a 0x9346da80ed0156) (w 0x21dc089807e8083 0x34c065802301ee 0x3bc015802f0082 0xae016809b0002)) (q (w 0x1a5a016c15902e9 0x3ac1b2402f8ad2 0x150422a8f5f090e 0x267c43a40418766) (w 0x1d6007888080bf 0x17e000805f10e1 0x3b2203bc8a9026d 0x2964037405f80be))) (q (q (w 0x5842fc835c80df 0x25746fd8e1709d6 0x2a8c7128ddc80fb 0x1bc0a68623009e) (w 0x173c46e834100fa 0x33e4357802314da 0x1fe06780bf097a 0xee01d807b00ed)) (q (w 0x3db401d80b911b9 0xac764807f0332 0x17e02f809b0002 0xee7b681990075) (w 0x17e000805f10e1 0x9a41138e5f1b71 0xf8c4db89eb1b86 0x1f41de84eb032e))))) (q (q (q (q (w 0xd0c1a088851886 0x1abc25e85cf14da 0xbf414940778046 0x1dc6da8f6d0332) (w 0x1ee2cd802280ef 0x1fe2a18c391cb5 0x53a03bc07700f5 0x37ac386826900ba)) (q (w 0x28fc6e18767143a 0x1abc53685cf0e8a 0x32c067802300fe 0x13c017407b817e) (w 0x65c03d80c50c46 0x17c03b8870805f 0x13e000809b0056 0x1de069834511d5))) (q (q (w 0x6444e187c50081 0x14f4041808f16da 0x1dc357894b1a0e 0xd0403e802e8083) (w 0x1fc3578a6d0b9e 0xbe011842d11a2 0x3b415886f70371 0x173c067802f1b6a)) (q (w 0x1abc011804114da 0x164c3288e40805f 0x43c70b8663091a 0xec03780e70212) (w 0x1ac4a58d070a7a 0x1abc53685cf005e 0x21c4011804100fe 0x26c000805f009e)))) (q (q (q (w 0x8c022802f8056 0x277c33a8a6c8077 0x3dc64a8f7e8083 0x8c017803b003a) (w 0x131200ec00110e2 0x40a027c023001e 0x17e017804f0002 0x24aa033c1ef00cd)) (q (w 0x9ac48e81090ac2 0x28c32886dc80df 0x1bc0b381090096 0x260c0de404b80d6) (w 0x59c02085cf0096 0x21e4011806b00de 0xd0405f810f00fa 0x1ac03781611eca))) (q (q (w 0x74027805f10ee 0x26c015803b005e 0x123429d81d48097 0x89c4c18cc9006a) (w 0x42408781bf0376 0x1ac06780bf04d2 0x1040d282cf0b9e 0x17c01188770096)) (q (w 0xac01d802f003a 0x600088710136 0x342c0a584131a51 0x2f142b585671546) (w 0x763a287670f22 0x1252000c001106d 0x1a84555812d08c6 0x2e7454d402b8956)))))))) (q (q (q (q (q (q (q (w 0x392017c73f1e62 0x1a6c440403582ba 0x41c0f3826a8077 0x116c73d40418002) (w 0x3c4020404b8952 0x41c623404f849a 0x93413580130002 0x108402a83948027)) (q (w 0x17e4b8800080ab 0x443f82a110ed 0x1be03883a680d7 0x2bd2038c16d074d) (w 0xc2a03bc00102a2 0x3574645856d124a 0x14d444c80770002 0x361c2058bd5004a))) (q (q (w 0x1a42f583ab07f6 0x3ec24c80230042 0x1a600084b306e2 0x126429a873f10dd) (w 0x4259837101f6 0x11f4022887b00be 0x21dc03488790046 0x159c5d5801c80d3)) (q (w 0x321437b8cd910fe 0x160454d81171bfe 0x1d7401987650ce2 0x25ec0e7879310e6) (w 0x6ec17e816102c6 0x93479881851b82 0x6043268001020e 0x2c0568ca900be)))) (q (q (q (w 0x21bc79880e3102a 0x17c259812702a2 0x2b042f58001004a 0x17a00ec001004a) (w 0x21bc012c61b005e 0x4259801d10f6 0x21e4011847d008a 0x2e0a00ec87700d2)) (q (w 0x3ec5ef84e5080e 0xdbc35084b3000a 0xdbc2ef8316800b 0x1403789590016) (w 0x401180210966 0x8c01084b30a2e 0x214200ec01d0002 0x24c39a89750656))) (q (q (w 0xbe000801d02ba 0x21ec259802510f1 0xa8443f86af005e 0x1144378001003a) (w 0x5e2017c02308fa 0x338c00089590966 0x8425985171ade 0x7401780010046)) (q (w 0x1d4400ec001052e 0xc5a017c02300be 0xdbc002800b00de 0x12cc010802f12b2) (w 0x8c00e85bf0002 0x35b43fb8070800b 0x1cd4222854f0582 0x14259815d0522))))) (q (q (q (q (w 0x742df85cf10f6 0x8c010805f0002 0x1a1405d8abe800b 0x130c24f800b0cfe) (w 0x17c79880e306ee 0x261415080230042 0x1cac493800108b6 0x8a005c879000a)) (q (w 0x2a00ec00500a6 0xa8443b801d0952 0x289a005c00110fe 0x27ac024832f1d4a) (w 0x38c080811513e6 0x2dc01c8f310f26 0x26944b4887110f2 0x3db406e80050002))) (q (q (w 0xbe233802300be 0x4017803510ed 0x2b02005c00b0c9a 0x400e88770126) (w 0xbc254800a805f 0x8c23e80450002 0x21e4012887a8017 0x7443b400b8016)) (q (w 0x400584a9095e 0x21bc011847d008a 0x31cc2b9804a8017 0x96254845b0d42) (w 0x92017c04d0001 0x400580230042 0x2c22d8c63005e 0x962ae80010952)))) (q (q (q (w 0x12c43b8d2101fd 0x4254800b0d42 0x116c631803f004a 0x9600084a90016) (w 0xbe035801d803a 0x36443d809310a1 0x9400e887710e6 0x94439401d8002)) (q (w 0x31f42288cd4804b 0x28fc3a387d706aa 0x3d406382fd05d6 0x1423e8871161a) (w 0x7406e800b0b2e 0x17c7b6802501b6 0x11f4022802f0d5e 0x414b886f0046))) (q (q (w 0x174c00288708017 0x16011805f0016 0x8c005ca2110e9 0x41c003401d800a) (w 0xc402040078002 0x21d2012c24d125e 0x13246bd402f800a 0x2e5c13c8663091a)) (q (w 0x1c6eb8a3f143a 0x3db44d28eb70a7a 0x17c1268a0b01ba 0xd61fa80008063) (w 0x54745805516a5 0xb3c09b8d1d09ba 0xe602f80dd049a 0x14ec4ae84fd02d5)))))) (q (q (q (q (q (w 0x9400986631676 0x17c06e8039009e 0x31241da40138062 0x1840a58c690c5e) (w 0x1cec1008767037a 0x35544f081670e92 0x41c009817d0536 0x17c1268a0b0002)) (q (w 0x7c24285668027 0x201c5078601078a 0x3544ae87491066 0x140416b80a10186) (w 0x282c06e80350026 0x119c017805f049a 0x4c06b83f48027 0x4018810700be))) (q (q (w 0x2d4a009c467005e 0x3a2c49a839517ae 0x37c22a801500b6 0x1e4c3eb82510cfa) (w 0x3db41268007147e 0x17c06e800d0d5e 0x6aa003c001020e 0x6b427a8507126a)) (q (w 0x1b406180d5136e 0x282c000800705ae 0x119c01a805f049a 0x4c43b84b902ba) (w 0x202003c02f0002 0x119c08383f5001a 0x1c000805f01ba 0x154c30a4007805e)))) (q (q (q (w 0x12e40ae87351102 0x4c43b887b0002 0x55a006c01d000e 0x1a9c42884d50a3e) (w 0x425c802300be 0x41fa88810e42 0x41c50e8bae803f 0x17ec5b440258002)) (q (w 0x1efc7538351004a 0x30c06a81ad0e92 0xfd400f82d700da 0xbc505815d08ce) (w 0x17c0068007049a 0x400988770972 0x1a42003c86f003a 0x30940174005800a))) (q (q (w 0x2003c023000e 0xfd2003c007052e 0x17c01180010ba6 0x160028001800e) (w 0xdb2006c00110e5 0xfcc08580db17d2 0x174c017800d09f2 0x3c02f80070b9e)) (q (w 0x1600280230002 0x1443b859b005d 0x39fc000c0230002 0x1e0008256800b) (w 0x12d42ec89b90079 0x3600085850682 0xe72009c0010a21 0x7628f81eb039a))))) (q (q (q (q (w 0x21da00fccf910e1 0x1441b402380f2 0x8e467f873e804b 0x172c5b78860805f) (w 0xbdc4bc827102c2 0x4302872b1df2 0x10dc41140319102 0x75c31d8bb10cd6)) (q (w 0x27fc028827102e6 0x2afc4bc86ed0cfe 0x1cac11d8ef91786 0xc4000860508b6) (w 0x174c0128021027a 0x8643f801f0026 0x24cc1978af910f5 0x174c0318b6f10a2))) (q (q (w 0x24cc09488b68063 0x215a01ac0011762 0xe0a01cc0011762 0x2cbc3bd80af0052) (w 0xe40a280c90006 0x18c00c8031006a 0x399a001c0010ba6 0x28544fa803307d6)) (q (w 0x5140648eff165e 0x2be4197893300e6 0x840018085140a 0x94031887f0032) (w 0xe009801f0ba6 0x1cac77c897904e1 0x430285cb02c2 0x3e409e88e90fca)))) (q (q (q (w 0x4c00f80250006 0x21fa00cc00110fe 0x1f92010c0030046 0x47400840238002) (w 0x9400180210046 0x21fc009801f0ba6 0xa8c43e800b0032 0xb8c5e140038002)) (q (w 0x4151400b8002 0x40bb8a5a8023 0x57c155801c8033 0xfb200ec0010e42) (w 0xaea010c0ed03e2 0x32408880bd1c42 0x407681450732 0xa651982b08047))) (q (q (w 0x1a52018c98110c1 0x1754478869b0c62 0xf1451440358002 0x1fd43f080f28073) (w 0x2bac485862b1012 0x48c01ec6af126a 0x9e413b818502fa 0x174c08880af0152)) (q (w 0x2d5201fc00100c6 0x172c6e2818103b6 0x10603185d3030a 0x40c01f814910f2) (w 0xce2024c4670006 0x5c1e38383011a 0x371402080991c1a 0x18c2e981850b96))))))) (q (q (q (q (q (q (w 0x237a00bc0010d5e 0x12443b80170062 0x119c0018103007e 0x3944744031808a) (w 0x394052404991be 0x50c024804110ea 0xfc0a08031028a 0xc6081800308ce)) (q (w 0x9e413b803d0089 0x44405780a902fa 0x18c2e9800308ce 0x401885970206) (w 0x1c08d819c807b 0xaac4c381d90276 0x16142ea801910da 0x214400086a1093a))) (q (q (w 0x21da00cc8750282 0x640a2887501ca 0x66018803d0282 0x21ea00bc017007d) (w 0x7c43a40198032 0xc67358372803f 0x173c2e58059005d 0x196434185a6805f)) (q (w 0x6142e5861b02c2 0xc00c88790b9e 0x7c1c0864d0a42 0xf601280130032) (w 0x26b40c48dfd178d 0xfe00089b71d3e 0x15840808ea30f25 0x28140a28be5007e)))) (q (q (q (w 0x31449a8089083e 0x173c03186af0efe 0x329c3278e12807f 0x2bac48585350a8a) (w 0x24d408880a904f2 0x173c03186af0efe 0x3b5c42840418002 0x1a8401f8041099e)) (q (w 0x165c001801908b6 0x19459285468033 0x1bec70984d90ca2 0x9e413b8aeb1216) (w 0x295c08880af0152 0x173c03186af0efe 0x6443a403f8002 0x94009801f007a))) (q (q (w 0x3b44b74019808a 0x29ac1e38de8803f 0xf141e38e0c807b 0x1abc4f581b51452) (w 0x7c010803d0ba6 0x40c2e98063126a 0x3b47af86af08ce 0x2db479640218006)) (q (w 0x2c4506853d1606 0xa201ec6af01da 0x21c2014c8c30bb2 0x21e4014800d801a) (w 0xf42e7864d0d96 0x3b47af802100fe 0x2faa014c003083a 0x7c7048eb7083e))))) (q (q (q (q (w 0x18c26a81110efe 0x842e7807f0052 0x3b400986af1ebe 0x7e00180250032) (w 0x37946ca8d011a31 0x1c7c55d88c5030a 0x21ec00d85c507f2 0x10c200dc0ed08fa)) (q (w 0x18e46598bbf0076 0x21a2010c5d50b0a 0x21ec23e802107f2 0x15740a284cb10f2) (w 0x29541c0847d020e 0x7c00d80630222 0x9400c80ed0026 0xd402388808043))) (q (q (w 0x21e41c0887b08fa 0x4c010801b14aa 0x6e00f80250032 0x187c02b822b01c1) (w 0x173c07681851b2a 0xf7c1ee813e8043 0xd042ec858d13a6 0xa62c280030d96)) (q (w 0x21e459982ab10e2 0x6400989430042 0x6c3268003004a 0xc201ac001003e) (w 0x16344e98cf707ba 0x207c1a085d91372 0x21e42c2803510b2 0x119c01189430042)))) (q (q (q (w 0x9400c80130d96 0x6c326801f0006 0x460540218002 0x173c0c28ab51aaa) (w 0x218401688e88063 0x1692016c8c511f2 0xaac0b0802900ba 0x1934461885f1eca)) (q (w 0xc4016800d0002 0x193400186cb08ce 0x284c07040298b9e 0x9fc30f8675113a) (w 0x3b40c28d950502 0x2d8c32b402d8b9e 0xefc2fc86191c26 0x2acc4e9858d0862))) (q (q (w 0x23c41a085d90d36 0x193400186cb1186 0xb443c800d0b0a 0x6436580210052) (w 0x193400f8003004a 0x36009801b0b9e 0x274427585fb166d 0xcbc00a847b044e)) (q (w 0x2be42658be5012e 0x15743318023083e 0x3b423e810708ce 0x295403183810b9e) (w 0x3443b8001020a 0x9400980190036 0x7441040158006 0x5443c888110a2)))))) (q (q (q (q (q (w 0x173c26a8a55003e 0x4c00c801b001a 0x20cc1c14015804a 0x2c946898b450ef6) (w 0x5405e80c90262 0x340318c370222 0x64076801b0b9e 0x400980250006)) (q (w 0x2ec2001c86f10fa 0xe001800d8002 0x564db85b11bd5 0x27aa001c0110005) (w 0xc43940198b32 0x6600c81c68037 0x19d471986f304f5 0x14fc2af8d6a803b))) (q (q (w 0x1cf200fc61b0e7e 0xd8c3e18b9704aa 0x8e454d853f0066 0x173c30d81850e7e) (w 0x15c429c80388043 0x21fa011cb8b0ad6 0x6c27c80299516 0x62016c001012a)) (q (w 0xb401480010d5e 0x400d809509b6 0x215439589768033 0x6c27584fb1656) (w 0x19ec58440298002 0x2bfc5d08a291aae 0x6d44f58d990046 0x33443f86af038e)))) (q (q (q (w 0xa4012801b0c9a 0x32e41da40238002 0x102c3358da90c76 0x2c542b88b951716) (w 0x110c7bc8496805b 0xe5c75d88210a6a 0x52419682fb0dfa 0x1a2433f8ef90282)) (q (w 0x1cac2ed86bf0d5a 0x1ab435f802d0002 0x2c2ed84cd03ae 0x8ec39581731bb6) (w 0x8c3028a8b1df2 0x41c2ae80190052 0x400180250036 0x6600180748017))) (q (q (w 0x393a005c86f0016 0x62450e86511c92 0x36645e38b0f15d6 0x6d4011c5fb1d3e) (w 0x26dc4f585cf025e 0x443f887b0d5e 0x14fc57b83208053 0x15ac4fa8571165a)) (q (w 0xb60688b95162a 0x4c0938b2b0051 0xa6012800b0036 0x3342e7812f0045) (w 0x26dc4f5887b036a 0xa4340829f0d5e 0xc012801b0016 0x3c44080010026))))) (q (q (q (q (w 0x34bc66c40238006 0xdc4388aab07c6 0xa6001800f01a2 0x2aac30c83e31ad5) (w 0x11ac16940319706 0xa42b2803110e2 0xc0078ebb10f2 0x1b2c27b85cf003e)) (q (w 0x19a00fc87b09da 0x19740d082230012 0xc6c30c86410776 0x21c443c8b831556) (w 0x228420d8b890042 0x3b6c4108ebb0b9e 0x8c009801f10f6 0x2c00d8003001e))) (q (q (w 0xcbc7274009804a 0xf8c0d0802719ee 0xc6c2ec83fd0c82 0x21c443c8b831556) (w 0x208475d88a10042 0x8c009801f1db6 0x2c00d8003001e 0x36dc1c14021804a)) (q (w 0x1a846b587770c32 0x14e45e3834f0b0a 0x39140178879024a 0x18c20f8a731406) (w 0x1b2c75d80090042 0x21ec01681410b9e 0x2c0118013003e 0x401280030036)))) (q (q (q (w 0x2204012801b12fe 0x21f44378003001e 0x459a40098022 0x3e0008d988017) (w 0x26b200fc00102dd 0x443640218002 0x9e00082aa8047 0x21da000c0010151)) (q (w 0x88c0de40298012 0x9c6c7832d1396 0x52013c73502b2 0xa02007c2fd001e) (w 0x78400540158002 0x37ac0dd81fd1a86 0x16d42fc817b0342 0x1614001801f1b76))) (q (q (w 0x3ac2005c6a10baa 0x2e745af402d926a 0x61400e86fd0502 0x14143ab857e803b) (w 0x334010402f89d6 0x12ac2228735005e 0x172400e82ff10e6 0x92c43c84ab0006)) (q (w 0xa40048665008a 0x76012801308fa 0x22fa017c6650051 0x5e2cb8003002e) (w 0x6040ed800f0029 0x18c2e580cd1b8a 0x52007c1850b92 0x9b2018c1850b92))))))))) (q (q (q (q (q (w 0x3c01882fb004e 0xa40c285c9002e 0x4c083801d08fa 0x2a007c02f004a) (w 0x2e001801f0442 0xefc31981210a89 0x2a8c0eb8007077a 0x1e00586190c6a)) (q (w 0x5f43158da91025 0x24d457580150306 0x60c016400b80c6 0x84013850309e6) (w 0x18c55d810710c2 0x33417f82fb118a 0x2e55d88c50016 0x1a00ac01d10e1))) (q (q (w 0x8c2c2847d0012 0x18c49a86a1093a 0x3c00d800b002a 0xa4009801d005e) (w 0x4c00e808b004a 0xe1443e847d008a 0xc19f40078052 0xe0465b887c8017)) (q (w 0x2954464400f8016 0x295443a401591c6 0x61c0078015196e 0x9401480070016) (w 0xa4003800b0382 0x8e2003c86f10f6 0x21c2000c1850002 0x103c705400f8056)))) (q (q (q (w 0x1dbc0a78042802b 0x8ac1138790802f 0x19f413b81108037 0x1f443b586b5029e) (w 0x59420b8a1d15ee 0x60c0be87911ece 0x6c00a8d1b1412 0x562e7801700c6)) (q (w 0x20dc43c85cf0001 0x60038013000a 0x33400b87e30029 0x1bbc0078000802b) (w 0x3e003864d0052 0x384c327865112d5 0x2bac48586fb0c32 0x5e2e786af0efe))) (q (q (w 0x6c33e82750379 0x134c3b4876f0fc2 0x173c0628021029e 0x69c26782fd0d5e) (w 0x1dfc49a801705fa 0x1354031803f018a 0x2400180051082 0x173c35386af08fa)) (q (w 0x16142cb8013005e 0x3c00380010d42 0xbf406080148007 0x13540128063002e) (w 0x1614350800f0006 0x1a9c2e780010b2e 0xbc009847d0012 0x6008887d000e))))) (w 0x21f4000800b0051 0x4443e80190022 0xd10de 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h15 h28 h32 h44 h58 h59 h64 h79 h92 h114 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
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
  have u96 := (R (R (R Z3966 u15 15) u32 32) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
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
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2611480 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3813,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1131 21),(R u101 Z1995 101),(R (R Z2776 u50 50) u53 53)⟩,⟨⟨Z285,(R (R Z3980 u15 15) u79 79),Z285,Z285⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2183,(R u121 Z2936 121)⟩,⟨⟨Z558,Z4166,Z558,Z558⟩,(R (R Z1574 u15 15) u32 32),Z2345,Z3247⟩,⟨Z943,Z1818,Z2488,Z3501⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3897 u15 15) u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1180,Z2029,Z2814⟩,⟨⟨(R Z377 u136 136),Z4041,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u96 (R u92 Z1432 92) 96),Z2222,(R u121 Z3039 121)⟩,⟨(R (R Z665 u69 69) u79 79),(R u96 Z1642 96),Z2369,(R u96 Z3300 96)⟩,⟨(R Z983 u81 81),Z1858,Z2610,Z3598⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3929,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u96 Z1222 96),Z2052,Z2851⟩,⟨⟨(R u10 Z463 10),Z4104,(R u10 Z463 10),(R u10 Z463 10)⟩,(R u85 Z1481 85),Z2267,(R u121 Z3138 121)⟩,⟨Z777,(R u114 Z1752 114),Z2394,Z3321⟩,⟨(R u92 Z1017 92),(R u37 Z1906 37),Z2652,Z3642⟩⟩,⟨⟨⟨Z160,Z3954,Z160,Z160⟩,(R Z1282 u81 81),(R u121 Z2102 121),Z2889⟩,⟨⟨(R u10 Z484 10),Z4129,(R u10 Z484 10),(R u10 Z484 10)⟩,(R u96 Z1530 96),(R u101 Z2310 101),Z3198⟩,⟨Z883,Z1785,Z2439,Z3427⟩,⟨(R u21 Z1081 21),Z1957,Z2680,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3820,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1142 21),(R u101 Z2000 101),(R u114 Z2792 114)⟩,⟨⟨(R Z296 u69 69),Z4023,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1384,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2940 121)⟩,⟨(R u10 Z566 10),(R (R Z1578 u15 15) u32 32),Z2351,Z3260⟩,⟨Z953,Z1825,(R u114 Z2580 114),Z3517⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3909,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1194,Z2033,Z2826⟩,⟨⟨Z404,Z4048,Z404,Z404⟩,(R u96 (R u92 Z1437 92) 96),Z2253,(R u92 Z3097 92)⟩,⟨(R u10 Z672 10),(R u96 (R u92 Z1650 92) 96),Z2373,Z3304⟩,⟨Z989,Z1868,(R (R Z2618 u59 59) u179 179),Z3606⟩⟩,⟨⟨⟨Z141,Z3936,Z141,Z141⟩,(R u96 Z1228 96),Z2059,(R Z2856 u117 117)⟩,⟨⟨(R u10 Z470 10),Z4111,(R u10 Z470 10),(R u10 Z470 10)⟩,(R u85 Z1493 85),Z2273,(R Z3155 u117 117)⟩,⟨Z795,(R u114 Z1757 114),(R Z2408 u15 15),Z3327⟩,⟨(R u21 Z1044 21),(R u37 Z1911 37),Z2656,Z3649⟩⟩,⟨⟨⟨Z176,Z3960,Z176,Z176⟩,(R u10 Z1305 10),(R u10 Z2126 10),Z2908⟩,⟨⟨Z520,Z4134,Z520,Z520⟩,(R u96 Z1538 96),Z2325,(R Z3207 u122 122)⟩,⟨(R (R Z906 u17 17) u50 50),Z1796,(R (R Z2457 u44 44) u176 176),Z3470⟩,⟨(R u21 Z1085 21),(R u37 Z1961 37),(R u114 Z2684 114),Z3747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3824,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1156 85),Z2019,(R u114 Z2796 114)⟩,⟨⟨Z336,Z4030,Z336,Z336⟩,(R u92 Z1423 92),Z2198,(R u121 Z2944 121)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u96 Z1586 96),Z2358,Z3291⟩,⟨(R Z959 u17 17),(R (R Z1842 u44 44) u164 164),(R (R u114 Z2591 114) u122 122),Z3524⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3916,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1204 u32 32),Z2044,Z2837⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4055,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,(R u92 Z1444 92),Z2257,(R u57 Z3111 57)⟩,⟨(R u10 Z684 10),Z1723,Z2379,(R u96 Z3308 96)⟩,⟨Z996,(R u37 Z1875 37),Z2639,Z3611⟩⟩,⟨⟨⟨Z150,(R (R Z3940 u15 15) u79 79),Z150,Z150⟩,(R u57 Z1245 57),(R u57 Z2070 57),Z2863⟩,⟨⟨(R u10 Z474 10),Z4115,(R u10 Z474 10),(R u10 Z474 10)⟩,Z1510,(R u37 Z2278 37),Z3168⟩,⟨(R u96 Z815 96),Z1770,Z2414,Z3372⟩,⟨(R u85 Z1060 85),(R u101 Z1932 101),Z2666,Z3665⟩⟩,⟨⟨⟨Z182,(R (R Z3969 u15 15) u79 79),Z182,Z182⟩,(R (R Z1339 u74 74) u122 122),Z2154,(R u57 Z2923 57)⟩,⟨⟨Z532,Z4140,Z532,Z532⟩,(R u96 Z1542 96),Z2333,Z3225⟩,⟨(R u114 Z925 114),Z1800,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3475⟩,⟨(R u85 Z1107 85),(R u37 Z1972 37),(R u114 Z2689 114),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1167 85),Z2024,Z2806⟩,⟨⟨Z373,Z4034,Z373,Z373⟩,(R u96 (R u92 Z1427 92) 96),Z2218,(R u121 Z3028 121)⟩,⟨(R (R Z640 u5 5) u15 15),(R u96 (R u92 Z1633 92) 96),Z2365,Z3296⟩,⟨Z972,Z1846,Z2600,Z3547⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3922,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u96 Z1216 96),Z2048,Z2841⟩,⟨⟨(R u65 Z449 65),Z4062,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1458 21),Z2262,(R u57 Z3124 57)⟩,⟨(R Z719 u74 74),(R (R Z1737 u33 33) u50 50),Z2385,Z3317⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1891 101),Z2644,Z3633⟩⟩,⟨⟨⟨Z156,Z3949,Z156,Z156⟩,(R u121 Z1271 121),(R Z2086 u33 33),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u10 Z478 10),Z4122,(R u10 Z478 10),(R u10 Z478 10)⟩,Z1520,(R u37 Z2287 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u96 Z819 96),Z1774,(R Z2430 u79 79),Z3385⟩,⟨Z1076,(R u101 Z1937 101),(R u114 Z2676 114),Z3689⟩⟩,⟨⟨⟨Z188,(R (R Z3974 u15 15) u79 79),Z188,Z188⟩,Z1358,(R (R Z2168 u74 74) u122 122),(R u57 Z2927 57)⟩,⟨⟨Z542,Z4153,Z542,Z542⟩,Z1546,Z2341,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z930 u81 81),Z1811,Z2484,Z3493⟩,⟨(R u85 Z1112 85),(R u101 Z1985 101),Z2753,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3814,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1133 21),(R u101 Z1996 101),(R (R Z2778 u50 50) u53 53)⟩,⟨⟨Z287,Z4017,Z287,Z287⟩,(R u92 Z1369 92),Z2185,(R u121 Z2937 121)⟩,⟨⟨(R Z559 u79 79),Z4167,(R Z559 u79 79),(R Z559 u79 79)⟩,(R Z1575 u32 32),Z2346,Z3257⟩,⟨Z944,Z1819,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3503⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3902,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1182,Z2030,Z2815⟩,⟨⟨Z400,Z4043,Z400,Z400⟩,(R u96 (R u92 Z1433 92) 96),Z2250,(R u121 Z3040 121)⟩,⟨(R (R Z668 u69 69) u79 79),(R u96 (R u92 Z1644 92) 96),Z2370,Z3301⟩,⟨(R Z985 u81 81),Z1865,Z2613,Z3601⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3930,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u96 Z1223 96),Z2053,Z2852⟩,⟨⟨(R u10 Z465 10),Z4105,(R u10 Z465 10),(R u10 Z465 10)⟩,(R u85 Z1484 85),Z2268,(R u121 Z3143 121)⟩,⟨Z788,Z1753,Z2399,Z3322⟩,⟨(R u92 Z1020 92),(R u37 Z1907 37),Z2653,Z3644⟩⟩,⟨⟨⟨Z161,Z3957,Z161,Z161⟩,Z1288,(R u121 Z2106 121),Z2893⟩,⟨⟨Z512,Z4130,Z512,Z512⟩,Z1533,(R u101 Z2311 101),Z3204⟩,⟨Z894,(R Z1787 u33 33),Z2444,Z3445⟩,⟨(R u21 Z1082 21),Z1958,Z2681,Z3703⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3821,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1143 21),Z2011,Z2793⟩,⟨⟨(R Z298 u69 69),Z4024,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1393,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2941 121)⟩,⟨(R u10 Z567 10),(R u96 Z1580 96),Z2353,Z3261⟩,⟨Z954,Z1831,(R u114 Z2586 114),Z3519⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3911,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1195,Z2034,(R Z2829 u53 53)⟩,⟨⟨Z405,Z4049,Z405,Z405⟩,(R u96 (R u92 Z1438 92) 96),Z2254,(R Z3099 u122 122)⟩,⟨Z674,(R u96 (R u92 Z1651 92) 96),Z2374,(R u96 Z3305 96)⟩,⟨Z990,Z1869,(R (R Z2619 u59 59) u179 179),Z3608⟩⟩,⟨⟨⟨Z146,Z3937,Z146,Z146⟩,Z1235,Z2060,(R Z2858 u117 117)⟩,⟨⟨(R u10 Z471 10),Z4112,(R u10 Z471 10),(R u10 Z471 10)⟩,Z1500,Z2274,Z3158⟩,⟨(R (R Z798 u15 15) u32 32),(R u114 Z1758 114),Z2409,Z3328⟩,⟨(R u21 Z1046 21),(R u37 Z1912 37),Z2657,Z3651⟩⟩,⟨⟨⟨Z177,(R (R Z3963 u15 15) u79 79),Z177,Z177⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u10 Z2135 10),Z2909⟩,⟨⟨Z521,Z4137,Z521,Z521⟩,(R u96 Z1539 96),Z2329,(R Z3209 u122 122)⟩,⟨(R (R Z908 u17 17) u50 50),Z1797,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3471⟩,⟨(R u85 Z1103 85),(R u37 Z1969 37),(R u114 Z2685 114),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3825,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u85 Z1157 85),Z2020,(R u114 Z2797 114)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4031,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u92 Z1424 92),Z2201,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u92 Z610 92),(R u96 Z1588 96),Z2359,Z3292⟩,⟨(R Z962 u17 17),(R (R Z1843 u44 44) u164 164),(R (R u114 Z2592 114) u122 122),Z3525⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3917,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1206 u32 32),Z2045,Z2838⟩,⟨⟨(R u1 Z420 1),Z4056,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u21 Z1449 21),Z2258,(R u57 Z3112 57)⟩,⟨(R u10 Z688 10),Z1725,Z2380,(R u96 Z3309 96)⟩,⟨Z1001,(R u37 Z1879 37),Z2641,Z3612⟩⟩,⟨⟨⟨Z151,Z3943,Z151,Z151⟩,(R u57 Z1248 57),(R u57 Z2074 57),Z2869⟩,⟨⟨(R u10 Z475 10),Z4117,(R u10 Z475 10),(R u10 Z475 10)⟩,Z1517,(R u37 Z2281 37),Z3178⟩,⟨Z816,Z1771,Z2416,Z3375⟩,⟨(R u85 Z1062 85),(R u101 Z1933 101),Z2667,Z3666⟩⟩,⟨⟨⟨Z183,(R (R Z3970 u15 15) u79 79),Z183,Z183⟩,Z1341,(R Z2164 u122 122),(R u57 Z2924 57)⟩,⟨⟨(R Z533 u15 15),Z4150,(R Z533 u15 15),(R Z533 u15 15)⟩,Z1543,Z2335,Z3226⟩,⟨(R u114 Z927 114),Z1801,Z2465,Z3488⟩,⟨(R u85 Z1108 85),(R u37 Z1973 37),Z2690,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3872,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1168 85),Z2025,Z2811⟩,⟨⟨(R Z374 u136 136),Z4038,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u92 Z1428 92),Z2219,(R u121 Z3036 121)⟩,⟨Z651,(R u96 (R u92 Z1637 92) 96),Z2366,(R u96 Z3297 96)⟩,⟨Z980,Z1849,Z2604,Z3548⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3923,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u96 Z1217 96),Z2049,Z2842⟩,⟨⟨(R Z455 u74 74),Z4063,(R Z455 u74 74),(R Z455 u74 74)⟩,(R u21 Z1462 21),Z2263,(R Z3129 u53 53)⟩,⟨(R Z720 u74 74),Z1749,Z2387,Z3318⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1895 101),Z2645,Z3635⟩⟩,⟨⟨⟨Z157,Z3950,Z157,Z157⟩,(R u121 Z1274 121),(R u121 Z2093 121),(R Z2882 u184 184)⟩,⟨⟨(R u10 Z479 10),Z4123,(R u10 Z479 10),(R u10 Z479 10)⟩,(R Z1521 u32 32),(R u37 Z2290 37),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u96 Z820 96),Z1775,(R Z2432 u79 79),Z3412⟩,⟨(R u21 Z1077 21),(R u101 Z1938 101),(R u114 Z2677 114),Z3694⟩⟩,⟨⟨⟨Z191,(R (R Z3977 u15 15) u79 79),Z191,Z191⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2169 u74 74) u122 122),(R u57 Z2928 57)⟩,⟨⟨Z547,Z4162,Z547,Z547⟩,Z1553,Z2342,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z936,(R Z1813 u97 97),Z2485,Z3495⟩,⟨Z1128,(R u101 Z1986 101),Z2767,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3816,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1140 21),(R u101 Z1997 101),(R u114 Z2790 114)⟩,⟨⟨Z288,Z4018,Z288,Z288⟩,(R u92 Z1372 92),Z2188,(R u121 Z2938 121)⟩,⟨(R Z564 u79 79),(R (R Z1576 u15 15) u32 32),Z2348,Z3258⟩,⟨Z945,Z1821,(R u121 (R u114 Z2516 114) 121),Z3505⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3906,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1188,Z2031,Z2823⟩,⟨⟨Z401,Z4046,Z401,Z401⟩,(R u92 Z1434 92),Z2251,(R u121 Z3041 121)⟩,⟨(R (R Z670 u69 69) u79 79),(R u96 (R u92 Z1645 92) 96),Z2371,Z3302⟩,⟨(R Z986 u81 81),Z1866,(R (R Z2615 u59 59) u179 179),Z3602⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3931,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u96 Z1225 96),Z2054,(R Z2853 u117 117)⟩,⟨⟨(R u10 Z466 10),Z4107,(R u10 Z466 10),(R u10 Z466 10)⟩,(R u85 Z1487 85),Z2269,(R u121 Z3144 121)⟩,⟨Z790,(R u114 Z1754 114),(R Z2404 u15 15),Z3323⟩,⟨(R u92 Z1026 92),(R u37 Z1908 37),Z2654,Z3645⟩⟩,⟨⟨⟨Z163,Z3958,Z163,Z163⟩,(R u10 Z1294 10),(R u121 Z2109 121),Z2906⟩,⟨⟨Z515,Z4131,Z515,Z515⟩,Z1536,(R u101 Z2313 101),(R Z3205 u122 122)⟩,⟨Z895,(R Z1788 u33 33),Z2450,Z3446⟩,⟨(R u21 Z1083 21),(R u37 Z1959 37),Z2682,Z3742⟩⟩⟩,⟨⟨⟨⟨Z35,Z3822,Z35,Z35⟩,(R u21 Z1144 21),Z2016,Z2794⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4025,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u96 (R u92 Z1421 92) 96),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2942 121)⟩,⟨Z570,(R u96 Z1583 96),Z2354,Z3262⟩,⟨Z956,(R (R Z1839 u44 44) u164 164),(R (R u114 Z2588 114) u122 122),Z3521⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3914,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1201,Z2042,(R Z2830 u53 53)⟩,⟨⟨Z406,Z4053,Z406,Z406⟩,(R u96 (R u92 Z1439 92) 96),Z2255,Z3105⟩,⟨(R u10 Z678 10),(R u96 Z1656 96),Z2375,(R u96 Z3306 96)⟩,⟨Z992,Z1870,Z2630,Z3609⟩⟩,⟨⟨⟨Z147,Z3938,Z147,Z147⟩,(R u57 Z1239 57),Z2064,Z2859⟩,⟨⟨(R u10 Z472 10),Z4113,(R u10 Z472 10),(R u10 Z472 10)⟩,Z1506,Z2275,Z3166⟩,⟨(R (R Z800 u15 15) u32 32),(R Z1760 u97 97),Z2411,Z3351⟩,⟨(R u21 Z1050 21),(R u37 Z1913 37),Z2664,Z3661⟩⟩,⟨⟨⟨Z178,(R (R Z3964 u15 15) u79 79),Z178,Z178⟩,(R u92 Z1316 92),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2910⟩,⟨⟨Z522,Z4138,Z522,Z522⟩,(R u96 Z1540 96),Z2330,(R Z3210 u122 122)⟩,⟨(R u114 Z922 114),Z1798,(R (R Z2459 u64 64) u176 176),Z3472⟩,⟨(R u85 Z1104 85),(R u37 Z1970 37),(R u114 Z2686 114),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3854,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u85 Z1158 85),Z2022,(R u114 Z2798 114)⟩,⟨⟨Z353,Z4032,Z353,Z353⟩,(R u96 (R u92 Z1425 92) 96),Z2205,(R u121 Z3026 121)⟩,⟨(R Z613 u74 74),Z1592,Z2361,Z3293⟩,⟨Z969,(R (R Z1844 u44 44) u164 164),(R (R u114 Z2593 114) u122 122),Z3545⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3918,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u96 Z1213 96),Z2046,Z2839⟩,⟨⟨(R u65 Z443 65),Z4058,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1452 21),Z2260,(R u57 Z3117 57)⟩,⟨(R u10 Z690 10),Z1727,Z2382,(R u96 Z3310 96)⟩,⟨Z1005,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2642,Z3613⟩⟩,⟨⟨⟨Z154,Z3944,Z154,Z154⟩,(R u57 Z1251 57),(R u57 Z2076 57),Z2875⟩,⟨⟨(R u10 Z476 10),Z4120,(R u10 Z476 10),(R u10 Z476 10)⟩,Z1518,(R u37 Z2284 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u96 Z817 96),Z1772,Z2420,Z3376⟩,⟨(R u85 Z1066 85),(R u101 Z1934 101),(R u114 Z2674 114),Z3668⟩⟩,⟨⟨⟨Z185,(R (R Z3971 u15 15) u79 79),Z185,Z185⟩,Z1352,(R (R Z2166 u74 74) u122 122),(R u57 Z2925 57)⟩,⟨⟨(R Z534 u15 15),Z4151,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1544,Z2339,Z3227⟩,⟨(R u114 Z928 114),Z1808,Z2482,Z3489⟩,⟨(R u85 Z1109 85),(R u37 Z1974 37),Z2692,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3895,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1170 85),Z2026,Z2812⟩,⟨⟨(R Z375 u136 136),Z4039,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u92 Z1430 92),Z2220,(R u121 Z3037 121)⟩,⟨Z654,(R u96 (R u92 Z1638 92) 96),Z2367,Z3298⟩,⟨Z981,Z1851,Z2606,Z3550⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3924,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u96 Z1219 96),Z2050,Z2849⟩,⟨⟨(R u10 Z460 10),Z4064,(R u10 Z460 10),(R u10 Z460 10)⟩,(R Z1470 u157 157),Z2264,(R u121 Z3132 121)⟩,⟨(R Z722 u74 74),(R u114 Z1750 114),Z2388,Z3319⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2646,Z3639⟩⟩,⟨⟨⟨Z158,Z3951,Z158,Z158⟩,(R u121 Z1277 121),(R u121 Z2096 121),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u10 Z480 10),Z4124,(R u10 Z480 10),(R u10 Z480 10)⟩,(R Z1524 u32 32),(R Z2299 u173 173),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u96 Z822 96),Z1782,Z2435,Z3417⟩,⟨(R u21 Z1078 21),(R u101 Z1939 101),Z2678,Z3696⟩⟩,⟨⟨⟨(R Z272 u5 5),(R (R Z3978 u15 15) u79 79),(R Z272 u5 5),(R Z272 u5 5)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2170,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z548,Z4163,Z548,Z548⟩,Z1566,Z2343,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z941,(R Z1814 u97 97),Z2486,Z3496⟩,⟨Z1129,(R u101 Z1987 101),Z2768,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3817,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1141 21),(R u101 Z1998 101),(R u114 Z2791 114)⟩,⟨⟨Z293,Z4022,Z293,Z293⟩,(R u92 Z1376 92),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2939 121)⟩,⟨Z565,(R (R Z1577 u15 15) u32 32),Z2349,Z3259⟩,⟨Z946,Z1822,(R u114 Z2579 114),Z3506⟩⟩,⟨⟨⟨Z88,Z3908,Z88,Z88⟩,Z1189,Z2032,Z2824⟩,⟨⟨Z403,Z4047,Z403,Z403⟩,(R u92 Z1435 92),Z2252,Z3052⟩,⟨Z671,(R u96 (R u92 Z1649 92) 96),Z2372,(R u96 Z3303 96)⟩,⟨(R Z988 u81 81),Z1867,(R (R Z2616 u59 59) u179 179),Z3603⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3933,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1226 96),Z2056,(R Z2855 u117 117)⟩,⟨⟨(R u10 Z469 10),Z4110,(R u10 Z469 10),(R u10 Z469 10)⟩,(R u85 Z1490 85),Z2271,(R u121 Z3150 121)⟩,⟨Z792,(R u114 Z1755 114),(R Z2406 u15 15),Z3325⟩,⟨Z1038,(R u37 Z1910 37),Z2655,Z3647⟩⟩,⟨⟨⟨Z174,Z3959,Z174,Z174⟩,(R u10 Z1296 10),Z2117,Z2907⟩,⟨⟨Z516,Z4132,Z516,Z516⟩,(R u96 Z1537 96),(R u101 Z2322 101),(R Z3206 u122 122)⟩,⟨Z897,(R Z1791 u33 33),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3469⟩,⟨(R u21 Z1084 21),(R u37 Z1960 37),Z2683,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3823,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R Z1154 u151 151),Z2017,Z2795⟩,⟨⟨Z333,Z4027,Z333,Z333⟩,(R u92 Z1422 92),(R (R Z2196 u59 59) u171 171),(R u121 Z2943 121)⟩,⟨(R u10 Z576 10),(R u96 Z1584 96),Z2356,Z3263⟩,⟨(R Z957 u17 17),(R (R Z1840 u44 44) u164 164),(R (R u114 Z2589 114) u122 122),Z3522⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3915,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1203 u32 32),Z2043,(R Z2832 u53 53)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4054,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,(R u92 Z1440 92),Z2256,(R u57 Z3106 57)⟩,⟨(R u10 Z683 10),Z1712,Z2377,Z3307⟩,⟨Z995,(R u37 Z1873 37),Z2636,Z3610⟩⟩,⟨⟨⟨Z149,Z3939,Z149,Z149⟩,(R u57 Z1242 57),(R u57 Z2067 57),Z2862⟩,⟨⟨(R u10 Z473 10),Z4114,(R u10 Z473 10),(R u10 Z473 10)⟩,Z1507,Z2276,Z3167⟩,⟨(R (R Z801 u15 15) u32 32),Z1765,Z2413,Z3352⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1914 37),Z2665,Z3663⟩⟩,⟨⟨⟨Z180,(R (R Z3965 u15 15) u79 79),Z180,Z180⟩,(R u92 Z1325 92),Z2144,Z2911⟩,⟨⟨Z528,Z4139,Z528,Z528⟩,(R u96 Z1541 96),Z2332,Z3211⟩,⟨(R u114 Z924 114),Z1799,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3473⟩,⟨(R u85 Z1106 85),(R u37 Z1971 37),(R u114 Z2687 114),Z3755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1166 85),Z2023,(R Z2803 u117 117)⟩,⟨⟨Z370,Z4033,Z370,Z370⟩,(R u96 (R u92 Z1426 92) 96),Z2217,(R u121 Z3027 121)⟩,⟨(R (R Z639 u5 5) u15 15),Z1597,Z2362,(R u96 Z3294 96)⟩,⟨Z971,Z1845,Z2594,Z3546⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3919 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1215,Z2047,Z2840⟩,⟨⟨(R u65 Z446 65),Z4061,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1456 21),Z2261,(R u57 Z3118 57)⟩,⟨(R Z718 u74 74),(R (R Z1735 u33 33) u50 50),Z2383,Z3311⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1889 101),Z2643,Z3632⟩⟩,⟨⟨⟨Z155,Z3945,Z155,Z155⟩,(R u121 Z1268 121),(R u57 Z2080 57),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u10 Z477 10),Z4121,(R u10 Z477 10),(R u10 Z477 10)⟩,Z1519,(R u37 Z2285 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z818,Z1773,Z2425,Z3384⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1936 101),(R u114 Z2675 114),Z3670⟩⟩,⟨⟨⟨Z187,(R (R Z3972 u15 15) u79 79),Z187,Z187⟩,Z1355,(R (R Z2167 u74 74) u122 122),(R u57 Z2926 57)⟩,⟨⟨(R Z538 u15 15),Z4152,(R Z538 u15 15),(R Z538 u15 15)⟩,Z1545,Z2340,Z3231⟩,⟨(R u114 Z929 114),Z1809,Z2483,Z3491⟩,⟨(R u85 Z1111 85),(R Z1983 u167 167),Z2698,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3896,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1171 85),Z2028,Z2813⟩,⟨⟨(R Z376 u136 136),Z4040,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u96 (R u92 Z1431 92) 96),Z2221,(R u121 Z3038 121)⟩,⟨Z663,(R u96 (R u92 Z1639 92) 96),Z2368,(R u96 Z3299 96)⟩,⟨Z982,Z1853,Z2607,Z3551⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3928,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1221,Z2051,Z2850⟩,⟨⟨(R u10 Z462 10),Z4103,(R u10 Z462 10),(R u10 Z462 10)⟩,(R u85 Z1475 85),Z2266,(R u121 Z3137 121)⟩,⟨(R Z723 u74 74),Z1751,Z2390,Z3320⟩,⟨(R (R Z1015 u28 28) u148 148),Z1905,Z2647,Z3641⟩⟩,⟨⟨⟨Z159,Z3952,Z159,Z159⟩,(R u121 Z1280 121),(R u121 Z2100 121),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u10 Z481 10),Z4126,(R u10 Z481 10),(R u10 Z481 10)⟩,(R u96 Z1529 96),(R u101 Z2304 101),Z3186⟩,⟨(R u96 Z823 96),Z1784,Z2437,Z3424⟩,⟨(R u21 Z1080 21),(R u101 Z1941 101),Z2679,Z3697⟩⟩,⟨⟨⟨Z284,(R (R Z3979 u15 15) u79 79),Z284,Z284⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2181,(R u121 Z2935 121)⟩,⟨⟨Z554,Z4164,Z554,Z554⟩,Z1571,Z2344,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z942,(R Z1817 u97 97),Z2487,Z3500⟩,⟨(R u21 Z1130 21),(R u101 Z1988 101),Z2769,Z3810⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
