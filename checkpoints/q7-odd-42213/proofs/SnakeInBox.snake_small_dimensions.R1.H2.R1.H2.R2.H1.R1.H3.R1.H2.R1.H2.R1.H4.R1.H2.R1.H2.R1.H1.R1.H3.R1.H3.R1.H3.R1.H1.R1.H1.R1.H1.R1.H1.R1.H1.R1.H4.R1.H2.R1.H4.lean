import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2722680 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1376419) (lf 57349) (lf 57349)) (lf 1417379) (lf 7449731087) (lf 3080313)) (node (node (lf 42333143965709) (lf 139650191573046) (lf 42333143965709) (lf 42333143965709)) (lf 8855301943827497320616) (lf 123159665344712) (lf 3457297)) (node (node (lf 3691175955) (lf 15033262176) (lf 3691175955) (lf 3691175955)) (lf 35738221977645) (lf 1585320401323032608) (lf 3195205)) (node (lf 4362346525) (lf 1153027620096835744) (lf 62129856897103) (lf 3482023))) (node (node (node (lf 1089541) (lf 16107462768) (lf 1089541) (lf 1089541)) (lf 7315365933) (lf 12396644407632502292496) (lf 1711434935858593852)) (node (node (lf 44531361898505) (lf 14227767363) (lf 44531361898505) (lf 44531361898505)) (lf 1482805) (lf 6241869909) (lf 3522847)) (node (node (lf 2214780937) (lf 16107044971) (lf 2214780937) (lf 2214780937)) (lf 864795044787617948) (lf 9003074083391570215076) (lf 3178833)) (node (lf 811043) (lf 125908377215173) (lf 1974385) (lf 3375485))) (node (node (node (lf 7231862348606289805445) (lf 1925288) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819243183) (lf 14430150867) (lf 141304358969537)) (node (node (lf 82814444134824463330082835) (lf 16644595832) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1098981675319459988) (lf 1826911) (lf 3326251)) (node (lf 51129505521685) (lf 8523341879) (lf 16175112393) (lf 3391835)) (node (lf 99517413499013) (lf 13490512009) (lf 2023669) (lf 11275468816))) (node (node (node (lf 13355901063) (lf 131953475846196) (lf 13355901063) (lf 13355901063)) (lf 62126769446929) (lf 1540282755446358086) (lf 3293443)) (node (node (lf 3556941829) (lf 126458065109076) (lf 3556941829) (lf 3556941829)) (lf 4228358203) (lf 8523604047) (lf 3424567)) (node (lf 6375858203) (lf 1441187619047702576) (lf 1925347) (lf 3539301)) (node (lf 100617059360903) (lf 7315529805) (lf 16443416757) (lf 100066027552796)))) (node (node (node (node (lf 548883) (lf 1335363) (lf 548883) (lf 548883)) (lf 1532079) (lf 13893165199) (lf 1007675)) (node (node (lf 95118293082253) (lf 116561118134336) (lf 95118293082253) (lf 95118293082253)) (lf 3691421747) (lf 6376104027) (lf 3277077)) (node (node (lf 712727) (lf 139653010145376) (lf 712727) (lf 712727)) (lf 4362575901) (lf 6913040483) (lf 3211591)) (node (lf 4362346513) (lf 680003) (lf 62129856700463) (lf 3424627))) (node (node (node (lf 4630585349) (lf 12080971828) (lf 4630585349) (lf 4630585349)) (lf 11611185293) (lf 123709085556937) (lf 1720444884832075870)) (node (node (lf 82209907356971112272592904) (lf 15033172035) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 11363464594523139899412) (lf 6510321749) (lf 3309861)) (node (node (lf 153933775552520) (lf 17046683755) (lf 153933775552520) (lf 153933775552520)) (lf 69823350956091) (lf 61029808136231) (lf 3375445)) (node (lf 1859747) (lf 56630687948871) (lf 1657386792662171696) (lf 3473789))) (node (node (node (lf 2617319431) (lf 100067638165556) (lf 2617319431) (lf 2617319431)) (lf 11745419407) (lf 1744981) (lf 141303956250849)) (node (node (lf 10403111059) (lf 14362935382) (lf 10403111059) (lf 10403111059)) (lf 1396149973036711974) (lf 53332690001999) (lf 3309873)) (node (lf 85837127663781805736280084) (lf 140200686117051) (lf 16712081609) (lf 3375457)) (node (lf 8412490009117514285188) (lf 1679555) (lf 2007219) (lf 13422952464))) (node (node (node (lf 1140924423) (lf 12214362166) (lf 1140924423) (lf 1140924423)) (lf 132503030849705) (lf 14967038103) (lf 3449251)) (node (node (lf 46732801122309) (lf 136353669906516) (lf 46732801122309) (lf 46732801122309)) (lf 8254906427) (lf 140202833862863) (lf 3244349)) (node (lf 1318945) (lf 1441187618913386528) (lf 62129722662989) (lf 3457383)) (node (lf 97318121824421) (lf 7315628109) (lf 16712130743) (lf 13423050780)))) (node (node (node (node (lf 1335429) (lf 14362632278) (lf 1335429) (lf 1335429)) (lf 1053944579064430754) (lf 1712209) (lf 17114816699)) (node (node (lf 918828891648401540) (lf 126456722931776) (lf 918828891648401540) (lf 918828891648401540)) (lf 3691405331) (lf 8255168603) (lf 3424537)) (node (node (lf 47832446984211) (lf 131956697071716) (lf 47832446984211) (lf 47832446984211)) (lf 95507501207548606221221916) (lf 59930162520101) (lf 3162443)) (node (lf 106113677893777) (lf 1728707) (lf 110620845065368920025317422) (lf 3408249))) (node (node (node (lf 4630683653) (lf 1597608) (lf 4630683653) (lf 4630683653)) (lf 3288719399) (lf 132505178546321) (lf 9445881521099734106334)) (node (node (lf 7674638256168252850316) (lf 15435874371) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11363464594523139899412) (lf 6510321693) (lf 3227943)) (node (node (lf 3959660571) (lf 139654620758136) (lf 3959660571) (lf 3959660571)) (lf 4362592303) (lf 1612349146650951718) (lf 3490133)) (node (lf 10773132750418740527108) (lf 12027736546106338197510) (lf 9445818464107209818288) (lf 3383707))) (node (node (node (lf 4764917767) (lf 13423247412) (lf 4764917767) (lf 4764917767)) (lf 16040452239) (lf 1531274456545771540) (lf 1157564758855909600)) (node (node (lf 1946329107) (lf 1638507) (lf 1946329107) (lf 1946329107)) (lf 100617327796375) (lf 6510338127) (lf 3375413)) (node (lf 8117414155484147122316) (lf 140200551866551) (lf 1117024664420122824) (lf 3490145)) (node (lf 56628540203047) (lf 1794255) (lf 2056403) (lf 125353990062096))) (node (node (node (lf 110510650499207) (lf 117659958689846) (lf 110510650499207) (lf 110510650499207)) (lf 97318390276241) (lf 16711868629) (lf 3383707)) (node (node (lf 117110136283283) (lf 126458199326806) (lf 117110136283283) (lf 117110136283283)) (lf 16845889723) (lf 1843297) (lf 3375425)) (node (lf 6509830173) (lf 141300197744817) (lf 7315693645) (lf 3211631)) (node (lf 792726454291169416) (lf 15906480269) (lf 16577781975) (lf 125354795368476)))) (node (node (node (node (lf 1597575) (lf 15436374118) (lf 1597575) (lf 1597575)) (lf 7315267629) (lf 62128917192781) (lf 7315628093)) (node (node (lf 113811198713999) (lf 136352327729216) (lf 113811198713999) (lf 113811198713999)) (lf 12148170899) (lf 1810525) (lf 3277083)) (node (node (lf 118209782145171) (lf 15772467302) (lf 118209782145171) (lf 118209782145171)) (lf 106115557138605) (lf 1603340847750594596) (lf 3293515)) (node (lf 123156108116112) (lf 46734412128261) (lf 140203907735727) (lf 3506553))) (node (node (node (lf 11074117765) (lf 15033761888) (lf 11074117765) (lf 11074117765)) (lf 7449468967) (lf 5704933395) (lf 9445881518900173848766)) (node (node (lf 1543675923) (lf 1925315) (lf 1543675923) (lf 1543675923)) (lf 1098981675319574692) (lf 105180088500219139439820828) (lf 3195179)) (node (lf 119859250946194) (lf 69823216705591) (lf 16175128777) (lf 3424599)) (node (lf 125905692598437) (lf 127008023044231) (lf 811091) (lf 3506559))) (node (node (node (lf 11208302727) (lf 125356405981236) (lf 11208302727) (lf 11208302727)) (lf 62125695688721) (lf 9003002017000365523092) (lf 3195139)) (node (node (lf 46732801122323) (lf 17047289982) (lf 46732801122323) (lf 46732801122323)) (lf 1107989974220161174) (lf 8523604059) (lf 3506485)) (node (lf 4228128791) (lf 1581121) (lf 876643) (lf 3391845)) (node (lf 100617059377319) (lf 1053962173398220994) (lf 9224480056518695862450) (lf 139647641436176))) (node (node (node (lf 110512261111941) (lf 12214689846) (lf 110512261111941) (lf 110512261111941)) (lf 106114751733905) (lf 15101239497) (lf 3326217)) (node (node (lf 117110136283269) (lf 136353804124246) (lf 117110136283269) (lf 117110136283269)) (lf 35738222026781) (lf 1585320401457348688) (lf 3506497)) (node (lf 4362346513) (lf 1153027620231151792) (lf 1080994218401956012) (lf 3375473)) (node (lf 876591) (lf 6375989319) (lf 3080313) (lf 131951865233436))))) (node (node (node (node (node (lf 155653) (lf 12080930868) (lf 155653) (lf 155653)) (lf 1532077) (lf 100949364644900102929432590) (lf 2056315)) (node (node (lf 9887797121270329483268) (lf 12885450816) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8855234388183685070992) (lf 136353804878024) (lf 3358995)) (node (node (lf 5838659603) (lf 15772418144) (lf 5838659603) (lf 5838659603)) (lf 4362575925) (lf 15101321377) (lf 3227973)) (node (lf 6509830173) (lf 1597507) (lf 62129856897071) (lf 3506545))) (node (node (node (lf 872488965) (lf 16643981347) (lf 872488965) (lf 872488965)) (lf 11879686309) (lf 12396716465226540220432) (lf 208914457788476)) (node (node (lf 44533509398543) (lf 14228676692) (lf 44533509398543) (lf 44533509398543)) (lf 33538661834789) (lf 51133398294557) (lf 3178789)) (node (node (lf 1261025489326342152) (lf 16108052592) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 1564735) (lf 1892455) (lf 3211601)) (node (lf 1351843) (lf 125908377182341) (lf 62129856946257) (lf 3391869))) (node (node (node (lf 1105927) (lf 16107503728) (lf 1105927) (lf 1105927)) (lf 11879702671) (lf 14295916691) (lf 141304358904033)) (node (node (lf 10134659219) (lf 17046683715) (lf 10134659219) (lf 10134659219)) (lf 1499191) (lf 53332690034775) (lf 3440943)) (node (lf 51131384602653) (lf 8523341871) (lf 16175112361) (lf 3440987)) (node (lf 125906229502117) (lf 876621) (lf 2056437) (lf 98965710602256))) (node (node (node (lf 13356032135) (lf 136351522422836) (lf 13356032135) (lf 13356032135)) (lf 11215908654132681342992) (lf 1540282755446358038) (lf 3326211)) (node (node (lf 5704425477) (lf 14227955796) (lf 5704425477) (lf 5704425477)) (lf 4094124083) (lf 123710025195735) (lf 3506487)) (node (lf 6375858199) (lf 1441187619047702560) (lf 2056427) (lf 3359079)) (node (lf 127005875298439) (lf 5436448781) (lf 17114800375) (lf 105563585773596)))) (node (node (node (node (lf 9518817198302440767492) (lf 1638435) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925295) (lf 16040845519) (lf 8523833435)) (node (node (lf 112710479126669) (lf 117660629778496) (lf 112710479126669) (lf 112710479126669)) (lf 3959857203) (lf 6241869907) (lf 3293461)) (node (node (lf 3691175943) (lf 126459138850916) (lf 3691175943) (lf 3691175943)) (lf 4094074925) (lf 8634112179769926238370) (lf 3227975)) (node (lf 6509830161) (lf 811075) (lf 69826438291535) (lf 3506547))) (node (node (node (lf 2483134469) (lf 12215189558) (lf 2483134469) (lf 2483134469)) (lf 15906218125) (lf 114912724066449) (lf 1720444884832075838)) (node (node (lf 6493974569610265067656) (lf 15033983072) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1387141674136125476) (lf 53332555767837) (lf 3326245)) (node (node (lf 153933775536136) (lf 17047576702) (lf 153933775536136) (lf 153933775536136)) (lf 35738356211759) (lf 1612349146651181126) (lf 3391829)) (node (lf 1351717) (lf 56630151012359) (lf 1657386792661942320) (lf 3506557))) (node (node (node (lf 4764803079) (lf 105565196386356) (lf 4764803079) (lf 4764803079)) (lf 16040452263) (lf 51132995625029) (lf 141303956250817)) (node (node (lf 14161207443) (lf 15034024032) (lf 14161207443) (lf 14161207443)) (lf 1396149973036711958) (lf 69825498701911) (lf 3326257)) (node (lf 85837127663781805736230924) (lf 106115691372719) (lf 16712081577) (lf 3408225)) (node (lf 8412526040113556504708) (lf 1794253) (lf 2056439) (lf 116557896908816))) (node (node (node (lf 1140924421) (lf 13087719478) (lf 1140924421) (lf 1140924421)) (lf 106114751783057) (lf 9076798001593970114710) (lf 3482023)) (node (node (lf 83418980840616371454885892) (lf 139652204838996) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12819341499) (lf 140202699612375) (lf 3309885)) (node (lf 270365) (lf 106115691421873) (lf 62129722662957) (lf 3539303)) (node (lf 11342766245) (lf 7315496973) (lf 17114783975) (lf 116558702215196)))) (node (node (node (node (lf 1597573) (lf 15033720928) (lf 1597573) (lf 1597573)) (lf 1417261) (lf 62128917192783) (lf 8255283293)) (node (node (lf 1171471) (lf 12885778496) (lf 1171471) (lf 1171471)) (lf 92484965266054652776169490) (lf 6376087579) (lf 3473689)) (node (node (lf 3691175943) (lf 136354743648356) (lf 3691175943) (lf 3691175943)) (lf 106115557187765) (lf 55531981545509) (lf 3195211)) (node (lf 123705863938193) (lf 1859779) (lf 110621361578709332567638062) (lf 3424633))) (node (node (node (lf 4630814725) (lf 1638568) (lf 4630814725) (lf 4630814725)) (lf 4228259887) (lf 1728595) (lf 9445881521099734106302)) (node (node (lf 7674638256168252850312) (lf 15436636262) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1387141674136010772) (lf 6241820749) (lf 3309863)) (node (lf 6107144219) (lf 69823350956079) (lf 9076870067985174806694) (lf 3539285)) (node (lf 10773348923200854310916) (lf 118211393167559) (lf 1007715) (lf 3408255))) (node (node (node (lf 4765048839) (lf 116560312827956) (lf 4765048839) (lf 4765048839)) (lf 1450033) (lf 1531270608053633044) (lf 1157561459784024256)) (node (node (lf 3556941843) (lf 1925320) (lf 3556941843) (lf 3556941843)) (lf 105015642742935) (lf 8523620447) (lf 3391797)) (node (lf 8117414157133615890572) (lf 140200551833775) (lf 1925227) (lf 3514795)) (node (lf 56628540137479) (lf 1925327) (lf 2056371) (lf 15771762704))) (node (node (node (lf 110512261111943) (lf 123157516910646) (lf 110512261111943) (lf 110512261111943)) (lf 132503030833321) (lf 15101255881) (lf 3178761)) (node (node (lf 99516339626117) (lf 14362173526) (lf 99516339626117) (lf 99516339626117)) (lf 9224227824150620029082) (lf 53332690051153) (lf 3408193)) (node (lf 270353) (lf 141300197744801) (lf 7315693613) (lf 3285391)) (node (lf 385069) (lf 5436465223) (lf 16577781943) (lf 126454307012636)))) (node (node (node (node (lf 1335443) (lf 1335403) (lf 1335443) (lf 1335443)) (lf 4094009381) (lf 53331750395921) (lf 208915397443676)) (node (node (lf 113261375783055) (lf 139650862661696) (lf 113261375783055) (lf 113261375783055)) (lf 12550856883) (lf 53332555817045) (lf 3440925)) (node (node (lf 118209782145159) (lf 131956831289446) (lf 118209782145159) (lf 118209782145159)) (lf 106115557138589) (lf 1603336999258325028) (lf 3342667)) (node (lf 303139) (lf 55531042021381) (lf 140203773452495) (lf 3539321))) (node (node (node (lf 13221601413) (lf 15302197348) (lf 13221601413) (lf 13221601413)) (lf 7449600047) (lf 6107619411) (lf 9408965512754617893054)) (node (node (lf 1812111379) (lf 16107044931) (lf 1812111379) (lf 1812111379)) (lf 1098981675319574676) (lf 121510733455517) (lf 3244331)) (node (lf 1286173) (lf 8523341883) (lf 16175128745) (lf 3473751)) (node (lf 99517145063557) (lf 7896134315035445444742) (lf 811059) (lf 3539327))) (node (node (node (lf 10134610055) (lf 126455917625396) (lf 10134610055) (lf 10134610055)) (lf 35737416605713) (lf 1761367) (lf 3227907)) (node (node (lf 1946329093) (lf 117661971955796) (lf 1946329093) (lf 1946329093)) (lf 1107986125593821334) (lf 69825364418639) (lf 3522869)) (node (lf 6375612439) (lf 35738356260913) (lf 1007723) (lf 3424613)) (node (lf 100616656707719) (lf 1679437) (lf 16712114357) (lf 10940022812))) (node (node (node (lf 110512261177481) (lf 15772074038) (lf 110512261177481) (lf 110512261177481)) (lf 132504104607913) (lf 16711950549) (lf 3178765)) (node (node (lf 954848892909928580) (lf 139652339056726) (lf 954848892909928580) (lf 954848892909928580)) (lf 4362575931) (lf 1585320401457348640) (lf 3522881)) (node (lf 6509830161) (lf 1153027620231151776) (lf 1067481769849749676) (lf 3408241)) (node (lf 876603) (lf 7449731143) (lf 3080313) (lf 136349911810076))))) (node (node (node (node (node (lf 155655) (lf 12215148598) (lf 155655) (lf 155655)) (lf 1925293) (lf 14027448463) (lf 1040507)) (node (node (lf 9887797121271134789636) (lf 13087801408) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8855301943827497320592) (lf 136354475983048) (lf 3490067)) (node (node (lf 188423) (lf 131956428636256) (lf 188423) (lf 188423)) (lf 35738221912093) (lf 9445746397716005126304) (lf 3293509)) (node (lf 53328528777233) (lf 565315) (lf 69826572574799) (lf 3359091))) (node (node (node (lf 1409359877) (lf 16644333688) (lf 1409359877) (lf 1409359877)) (lf 12685025453) (lf 123709085573321) (lf 2089087)) (node (node (lf 44533509398541) (lf 14362001475) (lf 44533509398541) (lf 44533509398541)) (lf 29140480991253) (lf 6241869853) (lf 3195173)) (node (node (lf 153933775552532) (lf 16643981419) (lf 153933775552532) (lf 153933775552532)) (lf 35738356244535) (lf 61029808365639) (lf 3227987)) (node (lf 1368227) (lf 8412634141899923931268) (lf 62129856946225) (lf 3416479))) (node (node (node (lf 1006706695) (lf 16644374648) (lf 1006706695) (lf 1006706695)) (lf 16040468655) (lf 14698602707) (lf 141304358904001)) (node (node (lf 10403094675) (lf 17047249022) (lf 10403094675) (lf 10403094675)) (lf 34638307680295) (lf 69825498701915) (lf 3178801)) (node (lf 51131384569877) (lf 96114251527134608856891438) (lf 16711983273) (lf 3178845)) (node (lf 125906229436549) (lf 12175328519692063703106) (lf 2007267) (lf 105562780467216))) (node (node (node (lf 7305658333200028598407) (lf 139650057355316) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11216124826914795126800) (lf 1540278906820018198) (lf 3350935)) (node (node (lf 5704687637) (lf 15772319828) (lf 5704687637) (lf 5704687637)) (lf 8254890043) (lf 123710025162959) (lf 3522871)) (node (lf 10551960982613844508694) (lf 11806208975238779502624) (lf 1941613) (lf 3408231)) (node (lf 8486285992611741450374) (lf 6241755205) (lf 16712130791) (lf 10469531676)))) (node (node (node (node (lf 1106053) (lf 1638563) (lf 1106053) (lf 1106053)) (lf 1532067) (lf 14966972559) (lf 8523833403)) (node (node (lf 95118293049477) (lf 123158187999296) (lf 95118293049477) (lf 95118293049477)) (lf 3557187603) (lf 8255152219) (lf 3375385)) (node (node (lf 5838659591) (lf 15301697636) (lf 5838659591) (lf 5838659591)) (lf 4094074909) (lf 1876069) (lf 3293511)) (node (lf 6510092321) (lf 1614019) (lf 69826438291503) (lf 3252619))) (node (node (node (lf 4630618117) (lf 12886278208) (lf 4630618117) (lf 4630618117)) (lf 8707709976289488437388) (lf 132506252353737) (lf 1720444884831944766)) (node (node (lf 7674566190327676371080) (lf 15301640259) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1387141674136125460) (lf 6510321741) (lf 3162407)) (node (node (lf 1269787) (lf 136355548954736) (lf 1269787) (lf 1269787)) (lf 4362592311) (lf 1612349146651181094) (lf 3424597)) (node (lf 55528894341157) (lf 56630687883271) (lf 1657386792527724592) (lf 3539325))) (node (node (node (lf 4764852231) (lf 12080144436) (lf 4764852231) (lf 4764852231)) (lf 12819226767) (lf 51132995510293) (lf 141303956119745)) (node (node (lf 7748434236364146507923) (lf 15302459492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396146124410372118) (lf 6510338135) (lf 3227955)) (node (lf 6936696433977169445004) (lf 140200686117047) (lf 16174882985) (lf 3440993)) (node (lf 1368103) (lf 1925325) (lf 2023635) (lf 117657408552976))) (node (node (node (lf 1188959098322862084) (lf 13423263798) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 132504104607919) (lf 15101255893) (lf 3514795)) (node (node (lf 99516339626131) (lf 123159664394326) (lf 99516339626131) (lf 99516339626131)) (lf 16845873339) (lf 140202699579599) (lf 3211583)) (node (lf 2214830097) (lf 106115691421857) (lf 7584194637) (lf 3178861)) (node (lf 11879653543) (lf 13758931085) (lf 17114783959) (lf 117658213859356)))) (node (node (node (node (lf 1204359) (lf 15301640227) (lf 1204359) (lf 1204359)) (lf 3288703013) (lf 53331750412305) (lf 8255283261)) (node (node (lf 3154255887) (lf 15772155968) (lf 3154255887) (lf 3154255887)) (lf 12282405043) (lf 104576584825608357357961242) (lf 3490073)) (node (node (lf 5838921751) (lf 139653278580836) (lf 5838921751) (lf 5838921751)) (lf 106115557187741) (lf 59930162274341) (lf 3244363)) (node (lf 123708011454621) (lf 1613893) (lf 140203907735783) (lf 3449251))) (node (node (node (lf 10000343173) (lf 14228455508) (lf 10000343173) (lf 10000343173)) (lf 7449485359) (lf 5839167571) (lf 9445881521099733975230)) (node (node (lf 7674638256168252833928) (lf 1925187) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103915996881045) (lf 6241820701) (lf 3326247)) (node (lf 10404369013426366930962) (lf 8523358271) (lf 15504023753) (lf 3359063)) (node (lf 99517413531813) (lf 127008023060679) (lf 1007699) (lf 3441023))) (node (node (node (lf 9597689991) (lf 117659824472116) (lf 9597689991) (lf 9597689991)) (lf 35737416622097) (lf 12544200348022960848916) (lf 3162371)) (node (node (lf 5704425491) (lf 16107765872) (lf 5704425491) (lf 5704425491)) (lf 855784546461073558) (lf 69825364451415) (lf 3424565)) (node (lf 2214813719) (lf 864796144299327662) (lf 893035) (lf 3539297)) (node (lf 10846928735012479320070) (lf 1794243) (lf 1859763) (lf 131951059927056))) (node (node (node (lf 92918464454789) (lf 125356540198966) (lf 92918464454789) (lf 92918464454789)) (lf 106114751766673) (lf 16711950551) (lf 3211529)) (node (node (lf 117108525670533) (lf 15772336214) (lf 117108525670533) (lf 117108525670533)) (lf 1548349) (lf 53332690051105) (lf 3440961)) (node (lf 532513) (lf 106115557105825) (lf 110016382146554406048989228) (lf 3309935)) (node (lf 483373) (lf 6376005711) (lf 16577650871) (lf 10469859356)))) (node (node (node (node (lf 1597587) (lf 1925283) (lf 1597587) (lf 1597587)) (lf 3020201997) (lf 62128917192721) (lf 208915397443644)) (node (node (lf 113261375774854) (lf 1638467) (lf 113261375774854) (lf 113261375774854)) (lf 12282388627) (lf 6510321755) (lf 3522845)) (node (node (lf 117657878806662) (lf 136354877866086) (lf 117657878806662) (lf 117657878806662)) (lf 106115557073053) (lf 13134568224772871192612) (lf 3359055)) (node (lf 319523) (lf 11953868503918561476612) (lf 140203773452463) (lf 3187075))) (node (node (node (lf 11074183301) (lf 15436415078) (lf 11074183301) (lf 11074183301)) (lf 91277957943850287122137102) (lf 5839151123) (lf 141304358969585)) (node (node (lf 3422724115) (lf 16107724912) (lf 3422724115) (lf 3422724115)) (lf 1098977826827436180) (lf 123709890928797) (lf 3260715)) (node (lf 33537319477275) (lf 4228309039) (lf 16711999657) (lf 3490135)) (node (lf 125906229469349) (lf 8486430125394151096454) (lf 679987) (lf 85771570872336))) (node (node (node (lf 11208351879) (lf 12080472116) (lf 11208351879) (lf 11208351879)) (lf 62126769446957) (lf 52232641470535) (lf 3252619)) (node (node (lf 3557007381) (lf 123159530176596) (lf 3557007381) (lf 3557007381)) (lf 1107989974220062870) (lf 6376054863) (lf 3359031)) (node (lf 6375858209) (lf 35738356260897) (lf 1941739) (lf 3457381)) (node (lf 127005875314855) (lf 5436448837) (lf 16443547861) (lf 11275567132))) (node (node (node (lf 900799099506311300) (lf 131953610063926) (lf 900799099506311300) (lf 900799099506311300)) (lf 132503030800529) (lf 16711852233) (lf 3244301)) (node (node (lf 1237015) (lf 125359358771296) (lf 1237015) (lf 1237015)) (lf 4094124085) (lf 12986944728738600452128) (lf 3547567)) (node (lf 6510092321) (lf 9445602264933595480224) (lf 1957999) (lf 3441009)) (node (lf 10994736881380318609442) (lf 5302181903) (lf 3080313) (lf 139648446742556))))) (node (node (node (node (node (lf 548871) (lf 12886237248) (lf 548871) (lf 548871)) (lf 1433763) (lf 16040714439) (lf 1007707)) (node (node (lf 86321394720901) (lf 13423345728) (lf 86321394720901) (lf 86321394720901)) (lf 1466419) (lf 136354475966664) (lf 3522835)) (node (node (lf 450583) (lf 136354475212896) (lf 450583) (lf 450583)) (lf 4362575917) (lf 1859683) (lf 3342661)) (node (lf 53330676293661) (lf 581699) (lf 69826572574767) (lf 3391859))) (node (node (node (lf 2483101701) (lf 17046986878) (lf 2483101701) (lf 2483101701)) (lf 12684992677) (lf 114912858284177) (lf 69826438225983)) (node (node (lf 44533509398537) (lf 14362894422) (lf 44533509398537) (lf 44533509398537)) (lf 33538661720085) (lf 53332555767885) (lf 3227941)) (node (node (lf 153933104447496) (lf 16644923512) (lf 153933104447496) (lf 153933104447496)) (lf 4362592315) (lf 56631493189671) (lf 3277139)) (node (lf 1466531) (lf 1630279) (lf 1657386792662171728) (lf 3441021))) (node (node (node (lf 1543577607) (lf 17047027838) (lf 1543577607) (lf 1543577607)) (lf 12819226791) (lf 14430134419) (lf 141304358772929)) (node (node (lf 14161191059) (lf 14228717652) (lf 14161191059) (lf 14161191059)) (lf 34638307581975) (lf 6510338139) (lf 3211569)) (node (lf 85835946946058649289785356) (lf 106115691405495) (lf 15369576617) (lf 3318163)) (node (lf 6641602578041397330052) (lf 1695949) (lf 2007251) (lf 13087408144))) (node (node (node (lf 1122313) (lf 105565330604086) (lf 1122313) (lf 1122313)) (lf 106114751783081) (lf 1540282755446259734) (lf 3416479)) (node (node (lf 46732801187861) (lf 131955623329876) (lf 46732801187861) (lf 46732801187861)) (lf 4228341811) (lf 140202833862871) (lf 3178813)) (node (lf 10551960982613844475918) (lf 1441187619047604256) (lf 7584194661) (lf 3424615)) (node (lf 8486322024707295297670) (lf 7315497029) (lf 16712130775) (lf 13087506460)))) (node (node (node (node (lf 1204357) (lf 14228414548) (lf 1204357) (lf 1204357)) (lf 1925307) (lf 16040714383) (lf 17114816731)) (node (node (lf 112711552966797) (lf 125357211287616) (lf 112711552966797) (lf 112711552966797)) (lf 3959873587) (lf 6376087635) (lf 3408153)) (node (node (lf 5838921751) (lf 15772450916) (lf 5838921751) (lf 5838921751)) (lf 4094009373) (lf 59930162520133) (lf 3342663)) (node (lf 53330676293649) (lf 1630403) (lf 69826438094895) (lf 3375481))) (node (node (node (lf 2483200005) (lf 1376323) (lf 2483200005) (lf 2483200005)) (lf 1433647) (lf 123709085524113) (lf 1720444884026638398)) (node (node (lf 7674638247921714299016) (lf 15302418532) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1387137825643986964) (lf 53332555702301) (lf 3211559)) (node (node (lf 1946378259) (lf 139654083887216) (lf 1946378259) (lf 1946378259)) (lf 69823350956087) (lf 1612345298024710182) (lf 3473749)) (node (lf 55528894275589) (lf 12027664488512300269574) (lf 17248952497) (lf 3359103))) (node (node (node (lf 2617434119) (lf 13087703092) (lf 2617434119) (lf 2617434119)) (lf 16040583343) (lf 1531274456545771588) (lf 141303419248833)) (node (node (lf 1220629) (lf 15436677222) (lf 1220629) (lf 1220629)) (lf 1396149973036613654) (lf 69825498701903) (lf 3277107)) (node (lf 8117414157133615939732) (lf 140200686117039) (lf 16711753897) (lf 3473761)) (node (lf 30239724199943) (lf 1695939) (lf 2023603) (lf 123154966773776))) (node (node (node (lf 92918464454791) (lf 116560447045686) (lf 92918464454791) (lf 92918464454791)) (lf 106114751766697) (lf 14430150857) (lf 3547567)) (node (node (lf 117108525670547) (lf 125358687682646) (lf 117108525670547) (lf 117108525670547)) (lf 12819325083) (lf 1008928926708973774) (lf 3350935)) (node (lf 4362346525) (lf 141300197744829) (lf 7584194605) (lf 3309933)) (node (lf 11879653541) (lf 15906611405) (lf 17114783927) (lf 123155772080156)))) (node (node (node (node (lf 1335431) (lf 15302156388) (lf 1335431) (lf 1335431)) (lf 4094042157) (lf 62127843434513) (lf 8255152189)) (node (node (lf 5301739535) (lf 131954281152576) (lf 5301739535) (lf 5301739535)) (lf 12550840499) (lf 14832853147) (lf 3522841)) (node (node (lf 47832446984199) (lf 15435915366) (lf 47832446984199) (lf 47832446984199)) (lf 103916399665309) (lf 1603340847750594628) (lf 3260747)) (node (lf 123708011454609) (lf 55531042086981) (lf 140203907735759) (lf 3473785))) (node (node (node (lf 13221568645) (lf 14362673238) (lf 13221568645) (lf 13221568645)) (lf 4228243495) (lf 6107603027) (lf 9445881521099197104318)) (node (node (lf 1204243) (lf 1597547) (lf 1204243) (lf 1204243)) (lf 846776247694688404) (lf 6241755165) (lf 3162411)) (node (lf 102814874558611) (lf 4228341815) (lf 15504023721) (lf 3408215)) (node (lf 95119098552453) (lf 118210990497927) (lf 1007667) (lf 3473791))) (node (node (node (lf 10134560903) (lf 123157382692916) (lf 10134560903) (lf 10134560903)) (lf 62126769446959) (lf 1531274456545656852) (lf 3187075)) (node (node (lf 29139004465171) (lf 16644636792) (lf 29139004465171) (lf 29139004465171)) (lf 1107989974220161190) (lf 6376087639) (lf 3473717)) (node (lf 4228128795) (lf 1144019871287689390) (lf 909419) (lf 3375461)) (node (lf 10847144907794593103878) (lf 1925339) (lf 1728691) (lf 136349106503696))) (node (node (node (lf 110510650499205) (lf 126456051843126) (lf 110510650499205) (lf 110510650499205)) (lf 132504104607917) (lf 16711868617) (lf 3227913)) (node (node (lf 117110136348821) (lf 131955757547606) (lf 117110136348821) (lf 117110136348821)) (lf 35738222026805) (lf 53332555735073) (lf 3473729)) (node (lf 794657) (lf 869299194305052832) (lf 132507057627309) (lf 3342703)) (node (lf 483375) (lf 7449747535) (lf 2039929) (lf 15771861020)))) (node (node (node (node (lf 873787397950718084) (lf 16107044899) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315234853) (lf 12396716473473078771788) (lf 208915397312572)) (node (node (lf 1187857) (lf 1638595) (lf 1187857) (lf 1187857)) (lf 12550824083) (lf 53332555816989) (lf 3490079)) (node (node (lf 2214780949) (lf 139653412798566) (lf 2214780949) (lf 2214780949)) (lf 103915996946589) (lf 1603340847750348836) (lf 3457359)) (node (lf 417827) (lf 11953940561512599404548) (lf 8855513644349823500462) (lf 3219847))) (node (node (node (lf 13221798021) (lf 1376363) (lf 13221798021) (lf 13221798021)) (lf 11879702695) (lf 102157552558725185994768402) (lf 141304358969569)) (node (node (lf 5570224147) (lf 16643981379) (lf 5570224147) (lf 5570224147)) (lf 9002857884217955877012) (lf 121510330736797) (lf 3309867)) (node (lf 51131384569883) (lf 69823216672815) (lf 15503794345) (lf 3539287)) (node (lf 125905424130181) (lf 14027399367) (lf 1666398938913718322) (lf 10939924496))) (node (node (node (lf 11208417415) (lf 15772057652) (lf 11208417415) (lf 11208417415)) (lf 62125695672337) (lf 52232641372183) (lf 3260675)) (node (node (lf 5704491029) (lf 125358553464916) (lf 5704491029) (lf 5704491029)) (lf 9076653868811560468630) (lf 8523604055) (lf 3408183)) (node (lf 4228079639) (lf 35738356162593) (lf 1958123) (lf 3506533)) (node (lf 127004935774343) (lf 6241787981) (lf 16443547829) (lf 98966515908636))) (node (node (node (lf 24740957921293) (lf 136351656640566) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607889) (lf 16711950537) (lf 3326221)) (node (node (lf 188435) (lf 126458870415456) (lf 188435) (lf 188435)) (lf 4094124061) (lf 1585320401457250336) (lf 3178821)) (node (lf 2214830097) (lf 1153027620231053472) (lf 69826572574823) (lf 3457393)) (node (lf 1433773) (lf 7449862223) (lf 3080313) (lf 1376291))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x5be0b7832d06c5 0x24ce1d484c908c1 0xb5616a85cf05b9 0xb7634887950e99) (w 0x394254812509f6 0xadc2e482c0926b 0x3cc0e0831f056f 0xb0614a82d88383)) (q (w 0x24de07981bb056d 0xd0449cc6050c59 0x24f621a84629277 0x24fe11382290299) (w 0x250630d85b5089d 0xd261a4834f0421 0x1d624a1c5b50c59 0x251e3bd89458f4a))) (q (q (w 0x119a048c3ed0121 0x3941564949899a 0x1cd24a6c2891297 0x1ec436e494f8f62) (w 0x494165868d0dbb 0x134c49d49518512 0x25563d287a292a7 0x13ec30d89578e96)) (q (w 0x256e2b884ad12b3 0x18aa4aec10f0249 0x253c346495f8afe 0x18b42db82ca92c3) (w 0x19b43da86e312c7 0x259639c873d0cd2 0xb2a4b3c5bd08c5 0x25ae08a89698512)))) (q (q (q (w 0x1eba4b6c43508a1 0x25c63d0896f8f62 0x181426f861f0c5a 0x25d608a846492e7) (w 0x45426f896508c5 0x170415d4977886a 0x25ee4aa877a92f3 0xab24bec5a70c36)) (q (w 0x4244a4497f81ba 0x2606284852a9293 0x218c428847d10a5 0x1ebc3d8878e9307) (w 0x1ec439449858bfa 0x1e5434d49878e6a 0xaa6154814b0daa 0x1e1633887850b7d))) (q (q (w 0x1c4a4c4c7a50de5 0x1ec43a4498b8f3e 0x114a4c7c7af131b 0x264621a8461130e) (w 0x264e3b487810e75 0x1d2c4cac7a50e55 0x221c2a3888e932f 0x1e4c2fe4999905a)) (q (w 0x1d363a6899b8cd2 0x14024c6c98d0e69 0x267639586670e96 0x1d424cfc98d08c1) (w 0x181431447518ea6 0x268e3d5861e9343 0x1a6c4d2c7950e59 0x18a234dc14b08aa))))) (q (q (q (q (w 0x26a623089a78b6a 0x199c4d5c7910bf9 0x114c4d7c72b135b 0x243c10849b1886a) (w 0x26ce0d181b5037a 0x18144dac32f0c59 0x26e63d886f0936f 0xd9c4ddc99b0de9)) (q (w 0x26fe3788366937b 0x1bc24e0c7b10f41 0x6d410849c38dba 0x271e1378210938b) (w 0xabc4d6c9ad0da5 0x9ec1c049c98512 0x273614482ae9397 0x1d8c4e7c7b10ef1))) (q (q (w 0x274e3d2877a93a3 0xf1435f87470e31 0x76c16d49d583fa 0x276614c82ba93af) (w 0x10044d449db81e2 0x9ec1bc43fd87fa 0x26a60da82b68803 0x1b060fe86650d81)) (q (w 0x277636987a50f21 0xb624efc5ef05b1 0x263c49d49e1853a 0x15fc31749e389fa) (w 0x279e14a82ba93cb 0x1b4a4f4c2230421 0x230400f49eb8f4a 0x1d4c36c48c1904a)))) (q (q (q (w 0x1cba4f7c73113db 0xb524f8c75d0f02 0xd4410849f383b2 0x26e64dc87ae93eb) (w 0x18142b3857f12f9 0x26764ce845693ef 0x1e4a4fcc7530e61 0x27f637a89fb8f2a)) (q (w 0x1d8a4ffc9950f21 0x182c3164a018f62 0x17342eb82da9407 0x281e2f782da940b) (w 0x7f2504c5bd08a5 0x273c3d746bf8d7e 0x1e5a505c62b139f 0x19ae3bf85fb0cd6))) (q (q (w 0x118a506c27b06fd 0x17d416d4a0f9286 0x284e3ca87a69423 0x2aa50ac5670c45) (w 0x25c430e4a17810e 0x286e36e87a09433 0xd8c4c4c9890f45 0x287e2668460943b)) (q (w 0x1dc61e2898b0ee1 0x1e5439c498b8b22 0xd9a511c7b51443 0x1b82512c17d066a) (w 0x196a370c7b50f2a 0x2c35d8a278f1a 0x19c43d789529453 0x28ae24c84588f5f)))))) (q (q (q (q (q (w 0xf140058a270e29 0x28b64ab861e944f 0x271415e4a2f8a02 0x28c614482aa938b) (w 0x1462519c78d0e29 0xa5415e4a358b66 0x28e62658460946f 0xb2251dc32f06cd)) (q (w 0x92404e4a3d8512 0x29064c7862c947f 0x145a331c6650cc5 0x1cac3ac844f0b72) (w 0xa6c2ec46658cce 0x290e3a9873c8eb3 0x3b44ec4a458dc6 0x291e14d821093b3))) (q (q (w 0x13ec30f835d1271 0x19a43a487a10f6a 0x118439a87390ce2 0xd762548605086a) (w 0x1142338c6050c35 0x187a39cc4ab01ce 0x255c2804a498c0a 0x29361a3837a9497)) (q (w 0x13ea4cfc99f09f5 0x159c43e4a4f831a 0x287430f4a5190ea 0x294e072896c943b) (w 0x13ea516ca2d09f5 0x18441084a55931a 0x29664c4861c94af 0x20ca52dca450599)))) (q (q (q (w 0x15bc30e4a5d88fa 0x1a5e337869694bf 0x1f7a530c41d09fd 0x26943d34a6381be) (w 0x187c2da845094cb 0x19b43d3873114cf 0x1b5636a86d90cd2 0x196e32e865b0015)) (q (w 0x16f4334872d08a1 0x1b5430f82ad0f4e 0xabc2de84508cbb 0x1cb617a861e8cd3) (w 0x29a6466856711a9 0x29ae07283030cb9 0xae2536c3e70c35 0xbc42ec4a6f852a))) (q (q (w 0x1b9633786e494e3 0x2732539c5671085 0x19bc36d4a7581ca 0x29de1cd88cc8cdf) (w 0x7f253cc27906ed 0x70c5374a299452 0x29ee36a82ac8387 0xc0c0728a7d8b6e)) (q (w 0x1aec0fe4a6b94d6 0x29fe53284508d77 0x16d430d4a818c36 0x1ca43d08a8388a2) (w 0x16dc2de8a80950b 0x2a262d98516950f 0x84238ac7150789 0xc5c1084a8b8626))))) (q (q (q (q (w 0x22543f18317863e 0x26264c48622951b 0x158c2e982ed1389 0x2a3e2da861e938b) (w 0x199c39587a3089e 0x1dfe3c0877e8e57 0x14042d6874f8e9e 0x2a4e08381249523)) (q (w 0x2a5636987a50d1d 0x1fa254bca09055d 0xf415d4a9981be 0x2a7611382ba9537) (w 0x298a54fc0e5055d 0x16dc4da4a6381ca 0x2a8e20e87c89543 0x1f8a552c107059d))) (q (q (w 0x18b2553c18d0306 0x26543474aa98b6e 0x195c32a800a9557 0x195e1a08aa48cab) (w 0x1192552c4ab08a1 0x10d4087895d12c2 0x2ab617a837692c3 0x13ea557c4ab09f5)) (q (w 0x296c2324ab18306 0x2ace1a6863294b7 0x295a1aec4cb06b9 0x2aac0924a578ac6) (w 0x114255bc451156b 0x41c1664ab99556 0x2af626084fa9577 0x1bd4348c7950d21)))) (q (q (q (w 0xcb41674abf824a 0x2b0e14482cc9583 0x2b02562c4cd11f5 0x43c39e866d0dc6) (w 0x2b1e2de82cc8e7b 0x19b43d54ac988ca 0x199c3d1861a8cdb 0x2b36070812a9597)) (q (w 0x187a567c4cd09fd 0x1e8c568c2ad0b6e 0xab2333c6670da6 0x1b4e092869513da) (w 0x2636233898d09fd 0x27b641b84cb108d 0x110e221829d0bb1 0x29ea4bbc34112ed))) (q (q (w 0x186a53dc30d01ce 0xc2c30e4ad38ace 0x29142324ad58ade 0x2a2e18c8a8a948b) (w 0x16a256bc2270641 0xb3a56cc629139e 0x113a56dc3671386 0x2afc1b44add94ca)) (q (w 0xc240c08368957f 0x29ee25a8a7a95bf 0x18b2570c7b10ead 0x1462571c4df066a) (w 0x1d6c1578ae58b76 0x1e9c37e87950db6 0x282c2d446db8f5a 0x6c00b811c9417))))))) (q (q (q (q (q (q (w 0x11942dc852a95cf 0xdec1358a8a95d3 0x12d44b64aeb86fe 0xd22577c0df15db) (w 0x2bc61bd838104ea 0x1142579c57f0c51 0x273c2d54af5896a 0x1e543da4af78c52)) (q (w 0x3c006811c95f3 0x2bf62ce821095f7 0xdec12282250505 0x284c3ad4aff86fe) (w 0xa5454d8a6e9603 0x2c0e08c88c09537 0x17d41a684e70c69 0x24f44c38450960b))) (q (q (w 0xc5418e8210960f 0x2c2e1ca85209613 0x1d8a55ccab90245 0x159c296861d1382) (w 0x1e7c38047638a12 0x270653f861e8e03 0x2c363028a7f896a 0x2c32587c99308c9)) (q (w 0x6541c04b0d81be 0x2c4e0d582b69623 0x29bc061803d1181 0x275258ac2950576) (w 0xdda58bc58b0b1a 0x16e42974b198636 0x1df63ca877c9637 0x2c7629687670b52)))) (q (q (q (w 0x1d8e302857f0ec5 0x16a258fc4df1275 0x9b41bf4b21928e 0xe041a58b089647) (w 0x2c245264b2586fe 0x2c9413b826d0422 0x2c9e2d9852a949b 0x1154594ca650c41)) (q (w 0x2cb61cb85711657 0x145a3adc7950eb5 0x4cc0a449f193e2 0x2be657c8766965f) (w 0x1da257bc60515ed 0x159c30e47698f02 0x2cce1d385329663 0x2b5a3aec7810eb9))) (q (q (w 0x2b5e15e82bb05d6 0x84259ac23f06fd 0xe041a3834b04ee 0x284c3c94b3786f6) (w 0x2ce62fc861f1427 0x140c1bf4b3b8c0a 0x2c6e58d8464967b 0x118c59fc94f0f1d)) (q (w 0x2d0e21a8b418bf2 0xb5a5a2c3470421 0x24e25a3c5ef069a 0x191c5824b49930a) (w 0x17e44ff8450960b 0x239c2bf88e093ff 0x238421a88f09697 0x1cd65708734969b))))) (q (q (q (q (w 0x17e24f4c24113d1 0x137c5a14ae1967e 0x17142ea82b8967f 0x17142ea82bc969f) (w 0x2d4e122863296a3 0x17e2331c6630015 0xc8c1bd4b559426 0x9b45454b5785ea)) (q (w 0xd2c59a82d696b3 0x78e0f182da966b 0xe041bf834b1515 0x2d76175835696b7) (w 0x27d24b9c33512e5 0x12d430f49f586a6 0x177c0e282bc96bf 0x2d8e12582d696c3))) (q (q (w 0xa54160824705b5 0xd944dc862e96cb 0x14242964b678afe 0xb045b28b5c96d3) (w 0x2dae4d78af496bb 0x1e4a54eca9d0579 0xcd45b3477d8efa 0x15fc2d4479389be)) (q (w 0x2c4e17a8b1296cf 0x1e8e3d189d30b51 0x25ce18484b512e5 0xb5a37dc6fd0df5) (w 0x8fc16a49d38646 0x2dbe4fa82c096db 0x118a5b8c5090a5d 0x288e26f8ae31446)))) (q (q (q (w 0x2d7415d4b738c0a 0x17bc5b74b5d852a 0xd342f782c096df 0x2dde52b863296eb) (w 0x17625bcc4351619 0x3407d4b7b818e 0xb5a5bfc01516fb 0x1e543b34b8180be)) (q (w 0x2e0e0738af48ecf 0x2db61a58b6d06fd 0xd92583c435160d 0x188a5c2c5671312) (w 0x1a82336c7310cda 0x286449c46a18dfa 0x28663028ae28e63 0x295a571c3351379))) (q (q (w 0x2e1e31c86350b32 0x1fa25c4c3090fe5 0x28cc3814b8b8612 0x2e361cf8a33878a) (w 0x2cda5c7c5670ada 0xe025accb5b16b2 0x18e25adc31904ee 0x24e231bc6370b96)) (q (w 0x8a40e4463989be 0xec04841c98072 0x17602e8a3e8123 0x167a0e4c1a30391) (w 0xe3c1de459f8abe 0x142e1c9850a877b 0xe921ddc38f0775 0x6940f343a5871a)))))) (q (q (q (q (q (w 0x7960d281e483cf 0x15ea2bcc55d0af1 0x68c0e3457b8aba 0x72e0d181ca838f) (w 0xb0251fc5db14dd 0x176c51b4b918bd2 0x27a60d189e8946f 0x25e22bac5550ae9)) (q (w 0x6740ea49798b9e 0x6760ce81d683ab 0x10fa0cfc19f0525 0xe141cf41d78712) (w 0xe7e1c383ae8527 0x6c21d7c3870761 0x155c2c941b18336 0xe761c2839c8763))) (q (q (w 0x6ca21fc5570b21 0x201c54641b38336 0x164e08a8ac08b23 0x2cb24e2c5c31389) (w 0x136c1fe4a8d8966 0x2cb62aa8b8e87fb 0x2a58bc557162d 0x196400546618cc2)) (q (w 0x2e32f800a8cb3 0x30232fc6830181 0x1a1c06046838d0a 0x1a1635b81fc8183) (w 0x7f2343c6b903f9 0x1b0c11e41fd8d7a 0x1ade366819e847b 0xf120cfc6cf033d)))) (q (q (q (w 0x1c4c1e246b98e22 0x1b0e38b83c48d7b 0xf12366c7190789 0x1c7420143c58e36) (w 0x100e38f84028d9f 0x75a388c72503ad 0x1d0424a41d78e4e 0x12563a184948e27)) (q (w 0x16fa38bc7870b7d 0x1e2c2df47198f12 0x197e3d8865e8b7f 0x1c4a367c7b10d9d) (w 0x1e9438b47138f4a 0x1a063c086808e2f 0x1c62201c7810805 0x1d4c34a47198f2a))) (q (q (w 0x1a7e3a9869e8d2b 0x1a72341c7530d05 0x1bf4060469d8dfa 0x1ab63ce86ac8183) (w 0x1ae2342c79d0d09 0x1e7c35246b98f3a 0x19663cf86588d4b 0x1af2343c79f0d0d)) (q (w 0x1e3433b46bd8f3e 0x1a9e3c686a68cef 0x1c0a358c78d0d61 0x1e3438546fd8f1a) (w 0x1ade3c686b68e07 0x2a385c78d0e21 0x1dcc0fe400b8ee6 0x1b0e3b986c283fb))))) (q (q (q (q (w 0x1c12345c7470d15 0x1d1c38647058e8e 0x19863a386608e1b 0x1aaa366c7470d99) (w 0x1bbc35a46ab8dde 0x19e637786788d6b 0x1b2a33fc6ef0cfd 0x22e400f46cb8dde)) (q (w 0xf3e1e7801e8ddf 0x7a1c8c391003d 0x22dc00f438d871a 0xe0e1c1801e8e23) (w 0x7a1c7c38f003d 0xf2400f43938726 0xf561ea801e8793 0x7a38dc831003d))) (q (q (w 0x227c00f471d915e 0x1c96451801e8e3f 0x7a393c885003d 0x22f400f4741918a) (w 0x1d1e453801e8e87 0x7a3a9c86b003d 0x22ac00f47739166 0x1e1e427801e8f03)) (q (w 0x7a3c4c7c7003d 0x741ec401f8fce 0x4e00983d8803b 0x1bba00cc01907b1) (w 0x6a428543d9903a 0x1bbe40d87108a17 0xe4a1c1c8090705 0x176c54d43938352)))) (q (q (q (w 0x1c6e400871a8e23 0x1c7a38ec8170e39 0x203c392471f901a 0x1c9e40387268e4b) (w 0x1d0a3a0c8270e81 0x20443a347439042 0x1d4e40287528e8f 0x1e023b9c8190ee5)) (q (w 0x200c3c347819026 0x1e263df87888f0f 0x2cb200fc7db003d 0x1594290478b870a) (w 0x26ec1b4478d8c46 0xa341458a288f2b 0x1e7e08a82ca8f3b 0x1b9416547a5865a))) (q (q (w 0x2b5c16b47b18f76 0x2cc409f861a8f7f 0x1ecc350895502ca 0x137c1a08b1f0f76) (w 0xaea09fc5670c0a 0x174c3088a9d0642 0x17ec4ee82ac8f8f 0xaf2418c2890fcf)) (q (w 0x277a427c1bd0532 0x27f41b1486b93ea 0x227e19a88858bfa 0x155410c83e713a9) (w 0xd52451c5190a36 0x1b32453c635049e 0x2202455c4dd09ae 0x26f2457c335065a)))))))) (q (q (q (q (q (q (q (w 0x6ec15e48b384c2 0x1f1a45cc295116f 0x76c1c847c78b86 0x4bc32f48bd940a) (w 0x26ec0b7465f851a 0x1df42d6416f8612 0x1d7428c477d8bf2 0x9ac13a8b44918b)) (q (w 0xb2a4ddc38106f6 0xf415c49fd850e 0x2a6e37f839c940b 0x2c7e15b81c902a5) (w 0x255428c85b30c35 0x10dc5134b2d928a 0x2b941654b458872 0x2e4e5558456971f))) (q (q (w 0x27ac4ca8a090559 0x197653e865c972b 0x29f613a826b0421 0x280a5cbc1010cb5) (w 0x10641e24a03898a 0x3b43924b998826 0x2e7626384fa9737 0x2e7e1a0810712c5)) (q (w 0x16a2514c28f1451 0x13ea5d0c5550aae 0x13145018ba3931e 0xa441654ba58936) (w 0xf125d4c101174f 0x131427d4bab87fe 0xcc22b4bad8936 0x2ec624d8b9c975f)))) (q (q (q (w 0x2ece06a80ff0249 0x26544b7894308a1 0x2ed627d874b0e92 0x11445dbc5bd0595) (w 0x1a3c34689950dba 0x1e125dcc107024a 0x2c344450f8a1e 0x2eee06886608d13)) (q (w 0x14245dec57f0a55 0x2f062db82c8977f 0x2f0e04380770169 0x18b25e2c4190a01) (w 0x112c38b4bc78676 0x68428c88149793 0x42c5cb419b8336 0x2e5e08d87408343))) (q (q (w 0x145a5e5c1070595 0xe141c588ad0ace 0x2f3e2548500979b 0xc425e8c6051661) (w 0xb9434286e78dce 0xddc1a6865097a7 0x12a45964bd58702 0x1ae43734bd78ace)) (q (w 0x2f6e1a6863a97b3 0x188c30d855b17a5 0xfb401d83a497a7 0x178407b815308b2) (w 0x2f762ad861a8077 0xbfc5efc6090c3d 0x2f8e2f6863a97c3 0x18aa581c11b1605))))) (q (q (q (q (w 0x113a5f2c233046a 0x18ba5f3c389070a 0x2f925f4c233046a 0x2f0611982311782) (w 0x108c5f5c6b90e41 0x2fb649088bb0847 0xc41ce86630e0d 0x1adc35d4bef870a)) (q (w 0xc645c342e785ce 0x2fc6322834d06f2 0xb3a5f9c5bb0a5d 0x2f725fac2330462) (w 0x85c3114bdd8aaa 0x15c41cb866497ef 0x2fee17d8bde97f3 0x14ba344c68901d5))) (q (q (w 0x8c45b4405180a2 0x1d743cb4bfd846a 0x14242ff851917ff 0x115c1cb8b449803) (w 0x14aa601cbe708a2 0x301e1fc8c0587fe 0x1e6a027c04f00a1 0x17fc09480518d2e)) (q (w 0x302e1ee839c9813 0xde2606c5090a2d 0xfa428f4c0f869a 0x155c3144c1187ca) (w 0x11345f74c138ab6 0x305e1f48516982b 0x13a60cc0510c01 0x110422c4c1b8a12)))) (q (q (q (w 0x13fc1fb8628983b 0x85c30e4c1f899e 0xca41b14c218ae6 0x184c28887849847) (w 0x309e544861c984b 0xd8a614c03f0719 0x3082615c2fb064e 0x1142610c573146a)) (q (w 0x2fda05fc0d5017e 0x16543294bf78432 0x2d22616c6350c76 0x17d41604c2f89a6) (w 0x110407b84589863 0x30a60d18c289867 0x30d61ee83e10cc9 0x145a61bc33106cd))) (q (q (w 0x18aa61cc5550ab2 0x741c74c3b8c1a 0xf741f08940987b 0x1b343b785749283) (w 0x31063bb843e987f 0xd9a611c2fb1845 0x9dc5c34c438666 0x19142f7834d17e2)) (q (w 0x4c00c874697e3 0x113a622c8f5003a 0x1bd41b14c47886e 0x2a841654c498d22) (w 0x2e1a550c6dd12de 0x1882625c6450692 0x85410b85190b66 0x31364aa89450432)))))) (q (q (q (q (q (w 0x9dc136834916ed 0x3dc4f34b778c8a 0x31462f0831b189f 0x145a629c96f0c59) (w 0x15c41ee861b1602 0x315e387839e98ab 0x24e262cc6e112a5 0xfd427d4ba39746)) (q (w 0x31763028a2c98b7 0x1b943b54c5f89a6 0x12c41848a1c8ed7 0x296652c8362943b) (w 0x318626784c50e29 0x1402631c4a909f5 0x12c427d4c658836 0x9dc136821098cf))) (q (q (w 0x158c318892a84ef 0x69c0d182b898d3 0x31a62af8c6898d7 0x1992636c5d30579) (w 0x7a332c4a90ace 0xada00fc0f701f2 0xc6c6354c6f8636 0xedc61e4c718fb6)) (q (w 0x643a14c3d8766 0x1402639c923003a 0x1b741654c759732 0x3c41c74c778de2) (w 0x31e6303861a871f 0xc1c2b7898906d1 0x7e078801e9313 0x142a550c32f1541)))) (q (q (q (w 0x2a844df450b8ac2 0x265c22849bf865e 0x281415d499789f6 0x31ee2be8b68940b) (w 0x263e27d898f0c51 0x31f607b83170575 0xada63fc6ab0361 0x95461b4c8185ea)) (q (w 0x320e06f8af4986f 0x1402642c74d09f5 0x2ff41b34c878e9a 0x41c19682ca9913) (w 0x301e60384fe9917 0x1dba646c053073d 0x323e2ba82930e0a 0x32463af89f9089d))) (q (q (w 0x15c462a85170b6a 0x316c2804c9387ba 0x41c196816698b7 0xcac0e882c8992b) (w 0x32660e982cc992f 0x1afc35d86610342 0xfdc1f9852a9937 0x13fa603cc07193b)) (q (w 0x76416b4c9f89a2 0x2b060838ac09943 0x328e1cd80e308ad 0x1872652c5b51671) (w 0x1d443cc4ca78606 0x60c25889589953 0x32b60c38aae9957 0x1eca657c0fd05a9))))) (q (q (q (q (w 0x181456c4cb18e2e 0x25545984ad98afe 0x45409f4cb38f66 0x16e02d809c827f) (w 0x282e2b386051415 0x78a65ac43513fd 0x16e459541e38be6 0x27e422a4b2b8b66)) (q (w 0x188428b85b50ebe 0x25144d544559656 0x17ac2ca8b769657 0x18862b886208b2b) (w 0x2dde00e80130e35 0x13ec3a4894f08c5 0x32e62da8a2c996f 0x1d2c4ca8b83061a))) (q (q (w 0x24f265dc4a909f6 0x19fc5cc4cbd929e 0x330620e85ac997f 0x330e19a84d313c9) (w 0x2aba33ec6a70cf9 0xd241bd4cc58e9a 0x1aac5cc4cc796b6 0xe6c0d885011762)) (q (w 0x332e58086229993 0x28b4666c5b5196d 0x195437f8292999f 0x292e525862299a3) (w 0x2cea669c31d06ed 0x5f45674cd585ea 0x335e3c785f8959f 0x1c6a127c24f16c5)))) (q (q (q (w 0x11dc4194b6381da 0x17a45c08b9099b3 0x102c2cf4b81852a 0x290652084fa8817) (w 0x1b3a66dc5850c51 0x264c29543fd87fa 0x264c29746cf88ce 0x273e4e785a699bb)) (q (w 0x295a66fc57f15e6 0x27d431b8635049e 0x338e320863499c3 0x186a672c4d3108d) (w 0x284e30285f91426 0x2ba64a78a0115d1 0x2cfa65eccbd0d19 0x8fc0f24b3f8212))) (q (q (w 0x290c3dc893883cb 0x339e57c862a847f 0x70a4f8c9f108a5 0x3cc5b041c3863e) (w 0x33ae284851899d3 0x32da5b1c0f316c5 0x12742618ced8876 0xc1c5fb836899df)) (q (w 0x18144c2862a99e3 0x2ea40e88a2899e7 0x1142514c2cf0596 0x25d2247c489091e) (w 0xe241c38cf595c2 0x33e65958bcc99ef 0xe041bd82ef13d1 0x27a636e878e85df))))))) (q (q (q (q (q (q (w 0x33f61658cfb8bfa 0x49267fc2890559 0xd040b24b939726 0x254c26987bb0d42) (w 0x340e0c185009a03 0x492682c4771139 0x12a45f34d078d2e 0xaec14c8c289a13)) (q (w 0x3740924c29856e 0x34360c681249a17 0x3dc18d8c2908b1 0x343e19683669853) (w 0x344606f84ab08ad 0x344e265832f12c9 0x3424394894f12e9 0x25d268ac389070e))) (q (q (w 0xab268bc389070e 0x166431b49ef93de 0x34660bd8a608b33 0x346e45089af1a11) (w 0x34762668171196d 0x33dc4524d1f822a 0x348e4ba88a49a43 0x145a692c46f1139)) (q (w 0xe14693c5fb17fe 0x11cc44e4d298716 0x34b657084649a57 0x17f2697c1bd056d) (w 0xe1c2324d318f36 0x13a431b4d338712 0x261c5f34d358b2e 0x177c42749879a2e)))) (q (q (q (w 0x17fc5ff851a909f 0x181438b89aa9a2f 0xbbe17782b69a6f 0x11cc2378d1b1151) (w 0x346e434889d1a42 0x348608383230595 0x322a69cc1910165 0xa245e54d3b8dca)) (q (w 0x34fe4ca8d109a7b 0x346c45f847d1139 0x350e2ed8a049a83 0x341668d8d05117d) (w 0x229263bcc7706c5 0x2840944d059a0a 0x351e0bb84fa9a8b 0x34126a4c5db0575))) (q (q (w 0x22a46a088a11a2a 0x11d46914d0590d2 0x34f268ac389070e 0x35063728d238682) (w 0x34526a5c545105d 0x152c45d8bcd0e6a 0x22b239ac50d105e 0x22fc68287351a96)) (q (w 0xd9a39ac8691a36 0x1a7c371486982fa 0x322c19681650d3f 0x251c2d34165820e) (w 0x39422949478a2e 0x2bca5e6c3850712 0x1ebc3c74c8b8c0a 0x16dc67e47af8bfa))))) (q (q (q (q (w 0x345614487169a0b 0x33ca68dc3411691 0xc6c6974d4b8afe 0x353e0ba83629a9b) (w 0x6f415e4d51865a 0x18144c289b49aa7 0x1e6c0838d06936b 0xcbc1b04d078bfe)) (q (w 0xe2c1c48d369aab 0x355e1838a5e9a6f 0x1e126acc32f0595 0x133427d4d5b8c0a) (w 0x357e18183629abb 0x35861c483871a59 0xec26b1c5f505bd 0xe1c50f43b18472))) (q (q (w 0x77416d4a1f8712 0x359e2ef82bc9acb 0x139c3184d69852a 0xe2c1c38bbc9ad7) (w 0x2ef608484648717 0xe242fe878f129e 0x34946b6c8a5070e 0x35a60de8d689a4b)) (q (w 0x35b46848d2b1151 0x22842fe8791132a 0x4dc1794d259a4a 0x35b6072895c9a57) (w 0x271a6b7c9670599 0x17cc16b49c784ce 0x34b621a8d2c9ae3 0x35ce1f484890789)))) (q (q (q (w 0x27523acc5f30eb1 0x25626bac339067e 0x7526bbc4a90c0a 0x35e6295852f0472) (w 0x263a693c5671a4d 0x626bdc4a90c0a 0xb2a6bec4250852 0x1b740878d7f92ce)) (q (w 0x4c6394d81929e 0x5ac6854c739246 0xf401a81f09a17 0x1e763ce82ac9b07) (w 0x167a6c2c21f0c45 0xaaa128c251081e 0x25544f5830b1b0a 0x2cd62e98b349b0b))) (q (q (w 0x250a6c3c4a9196d 0xcd45708463130a 0x30640924ae189be 0x12c41848a2c9b13) (w 0x36360ee82d69b17 0x2dea6c7c54f1015 0x312409242f185e2 0x31266c787fe96f7)) (q (w 0x3282587cb0f0a5d 0x3e445b4d8f8696 0x46c4eb48b78bc2 0x159c595819a93af) (w 0x151c2a68815103e 0x202c62488230ffe 0x1ffe5198c0a8337 0x2b82405c34b13e5)))))) (q (q (q (q (q (w 0x32408e48158212 0x207e16b82f303b6 0x2d02411c4c108c5 0x118a519c63b0982) (w 0x1b0c0eb49a7934e 0x1b0e370862a83af 0x174631d85d108d5 0x1b8630284cb0c51)) (q (w 0x2c8a4b6c4a912d9 0x331c5ad8a8b0692 0x28361a68a0c95c3 0x2c8e2ee83a108b1) (w 0x13fa624c1771ab9 0xa6c16b4cc782ee 0x364638483ae9abb 0xde26c9c4a71789))) (q (q (w 0x26b41554d9585ea 0x366619a83629b2f 0x19726cdc4cb149d 0xfb41d24d9d8952) (w 0xfb657c8af2874b 0x70a57cc5e11865 0x178c67141c38bbe 0x275e2fa89d69867)) (q (w 0x197a671c5551ae5 0x12cc5fc40d781ae 0x2fe60ba8c948cbf 0x287261bc179186d) (w 0xf7c62a4a1d830e 0x31f62f08c7c98ab 0x592570c64515c1 0x1784614416582ea)))) (q (q (q (w 0x308610a8c209853 0x324a4c4c25d1311 0x17bc6704c938966 0x30b62f58c2c992b) (w 0x250261ac3df1869 0x1ec3eb49418966 0x129c1e24ce1908a 0x36c5dd4d738936)) (q (w 0x2e543c84bbb8336 0x6bc1574d9f8bfe 0x33460cd8cd09b43 0x35be36e894f1add) (w 0xb2c0e882e11935 0x120a6d1c19b059a 0x492216c505085a 0x299457a4cbd997a))) (q (q (w 0x29962db85bd0c3e 0x7526d2c10f024d 0x2e45f74da78092 0x2e60cd812b0252) (w 0x10ec6d4c10308c5 0x1bfc35c86550986 0x33f237fc19b073a 0x193c4844cfd820e)) (q (w 0x40c1d48a269b57 0x289e0cd893d08c2 0xe3a2b4c5690a2d 0x1114235438f81f2) (w 0xa4416644458bda 0x29b42274dad8222 0x36be4aa89950966 0x118a562c4d31589))))) (q (q (q (q (w 0x159c6004db18b72 0x36d65628c849b67 0x159c51aca351661 0x332e6658cea9b6f) (w 0x1ef60b8817b0f79 0x17ac299855f15f9 0x36e620e88d495fb 0x64009801d0f11)) (q (w 0x139c2354dbb8fa6 0x16d466d4dbd8bda 0x1094274850499b7 0x36fe0ee8b46884b) (w 0x370630584d50c51 0x370e08484df134d 0x371608484d708c5 0xeba6e3cd050c55))) (q (q (w 0x38c331870f8e1e 0x2ecc09481250096 0xe642294dc98336 0x1c2435e865901c6) (w 0xb3c5d48053075e 0x253c4ba8dc902ba 0x135c3728697132a 0x2d0c3cd87910f1e)) (q (w 0x66c08484350bfe 0x135426d89d48733 0x1bec1b04dc98336 0xa2c4a54dcb8f5a) (w 0x37360ba81289297 0xf7c27d4dcf8212 0x66c58b4dd189fe 0x228e0cd88a2962f)))) (q (q (q (w 0x2a32ac19b0ca9 0x66c32c400b8336 0x2d160cd8b448cb3 0x196a331c19b0cc5) (w 0x66c330465b8336 0x1afe0cd86be8cc3 0x1aea360c19b0d81 0x66c34246bb8336)) (q (w 0x1a1e0cd86868d0b 0x300a0fec19b03f9 0x66c5e94c038336 0x27560cd89d497a7) (w 0x3052173c19b05cd 0x66c3444c158336 0x2fbe0cd8bee8d13 0x326a0d0c19b0341))) (q (q (w 0x66c5144c9b8336 0x35d60cd8d749453 0x353a0cdc19b0f39 0x179443b479d866a) (w 0x1984359819c8bcb 0x375626989389ba7 0x198435f4dd7866a 0x376e35181b29bb3)) (q (w 0x96e211825b13a9 0x375c3dd86fb06c5 0x19ca6ebc17d066a 0x7526eec06d0caa) (w 0x2ed26efc6bb0d62 0x43c65e4de18996 0x4c00c87809bc7 0xf126f2c903003a))))))))) (q (q (q (q (q (q (q (q (w 0x61c6334de78cc6 0x2c465848b1098cf 0x163419f86c31479 0x1d1425c46c383a2) (w 0xfd42d34a3d8d72 0x1e3c4b785850c52 0x32f26f4c7970efe 0x66a6f5c1750212)) (q (w 0xacc0868027042a 0x1c526f6c1250256 0x10fa6f7c4c90986 0x7645234df1846a) (w 0x2b42523c2d510d6 0x25544f584b501ce 0x37ce4fa863a95a3 0x293a6b2c5f31ac9))) (q (q (w 0x4242314df58952 0x7742994df789be 0x19bc4ca86689bf3 0x2102334c79b0f22) (w 0x24aa6fdc92304f6 0x1b944b54dfd869a 0x234c29f88409bff 0x380e31c892a9c03)) (q (w 0x29bc143879f10f5 0x7b4420479f8572 0x176406383d883db 0x15842b18a050576) (w 0x1c5438183ae818f 0xf4c2778c689c0b 0x153c4694e0787ae 0x257a705c8411c13)))) (q (q (q (w 0x33c6c44e0d8c0a 0x36ec15b81731c1f 0x217c420827903de 0x41c1b583231a7a) (w 0xf4c1eb834d10f6 0x37ea1b5ccfb079a 0x380448c83231c1a 0xdae4c2836b1256)) (q (w 0x249a505c57f1415 0xdae1b58cfb9c16 0x18ac49c84d9162d 0x384607281269bf7) (w 0x136c1f08beb0841 0x269c2d58dc10996 0x22d42a9857f16ce 0x1e6c34b812697d7))) (q (q (w 0x2554396837a9c27 0x1b846bd87b302d2 0x23d425486050996 0x38562b789d48e5b) (w 0x385e32085e30c65 0x1dfc23385290b51 0x1e3c3cb894f1ade 0x10743be4e198bfe)) (q (w 0x36ec12986471bca 0xf341eb83d304f2 0x157c1b58e17124e 0x9ec49185670ac6) (w 0x43c70c477d9082 0x17bc26088f510f6 0x1df431986370bda 0x9ec49182530ace))))) (q (q (q (q (w 0xdac70b89271082 0x234a3bec5630abe 0x386e4878e198a8e 0x23923bec77d1082) (w 0x11f423b8de50e5a 0xf4c1e688d308fe 0x23d2396c57f07ae 0x107448184731b86)) (q (w 0x253c4b7877f0b56 0x15fc2fc878f0f2e 0x1df4495872d124e 0x9e46dd827b1246) (w 0x21041e683d707a6 0xdae469825306d6 0x11c428084a911c9 0x132c3c18c450ea2))) (q (q (w 0x10740c58af70b56 0xf4c1e6864d1bca 0x386a396c57f07ae 0x1e5c3bf8b670ace) (w 0x248c39689270bf2 0x36ec3be836b1256 0x94c420827904f6 0xdae1eb83d3079a)) (q (w 0x119a1e6c10f1add 0x198c387472d821e 0x1df629f88d28e1f 0xdae1b58e011231) (w 0x118a3c1c43d0e2d 0x14fc1404af78222 0xdac10582050a72 0x17642f088e49b77)))) (q (q (q (w 0x15842b18433086a 0x63408789be9c37 0x5d457149bf8996 0x387e1fa8de69c3b) (w 0x249a710c17d1129 0x36ec4694e23937a 0x38960be89bc9b77 0x1b944b78aa90591)) (q (w 0x25d2164c79b0f1e 0x1b940878bb7976e 0x389e3c7894f0f36 0xd9a714c30310bd) (w 0x37e2715c33502ea 0x37e62b0855f0be6 0x88464e8c9713a9 0x16dc2d9860b07c2))) (q (q (w 0x257c5b385ab1876 0x94c45a85530afe 0x280436e8dbb1232 0xdac44a832f12de) (w 0x14ac22f8bea96cf 0x15fc4af862f0b66 0x94c3e9827d1246 0x28044a78dbb1232)) (q (w 0x94c5f5445f92de 0x36ec48c896f129e 0x38b607e8d8897d7 0x17bc717c32d10f5) (w 0x158c273863a9c63 0x15ac6ef4e338abe 0x38de14a82d69c6b 0x38e61b58a191129)))))) (q (q (q (q (q (w 0x38ee28c839b0361 0x21ec1aa81151465 0x83c105855f0ac6 0x26f271ec92b06d6) (w 0x38f416b832302ea 0x94c2e48e1b1c72 0x25bc42f836b112a 0x6c270dc5f90f1e)) (q (w 0x88428c4e39805e 0x17b46b54e3d8436 0x27526b5c55f0ac6 0xc043604e3f8476) (w 0xd5c16b4e4185ee 0x17262e482d69c87 0x2752722c4a914d5 0xc8c4344e47860e))) (q (q (w 0x39261b5889504a6 0x2c6e1d681171635 0x17ec3cd86fb1c91 0x18dc2f684ee9c93) (w 0x157c2b18e490c66 0x392627883d707a6 0x21047248e09124d 0x94c2a78e229c13)) (q (w 0x38242d78281112a 0x234c105836b040a 0x392618187949c47 0x217c469854f124e) (w 0x94c2f782d7052a 0x38847118323112a 0x16bc102820b0502 0x2254717836b1c12)))) (q (q (q (w 0x38261b58e211c46 0x38860d886a70d75 0x388e30384a10c35 0x1c8c38086bd1816) (w 0xcc1ee8c9d0842 0x1dfc28c85170b5a 0x1e5c4a289551402 0x22d42a987910f1e)) (q (w 0x36ec48c850904a6 0x151c48785f90ace 0xa1414088d3013e 0x18fc2d789271246) (w 0x240c1b5820b040a 0x38c431945af9c12 0x1c062af85630646 0x386a605c1091279))) (q (q (w 0xc0c42f879f0b82 0x1c04129836105ea 0x1bec0f7836b112a 0x21042ff879b0dca) (w 0x240c2d78d6b11ea 0x282a0f7ccfb1c12 0x248c2a2890f04a6 0x7bc49588410a96)) (q (w 0x225419a8dbb1232 0x16be0f7892b06d6 0x1c062e085cf0571 0x2102164c2c90bf5) (w 0x5e449187d304fa 0x1dfc6aa836716ce 0x1e6c3c787970df6 0x7bc495832f04a6))))) (q (q (q (q (w 0x249c300836b112a 0xa5471441798b5e 0xd84721836b112a 0x82c3cd86fb066a) (w 0xdac44a8253041e 0x21ec2fa81ef1256 0x16bc49385fb02f2 0x180422f878e82f3)) (q (w 0x27c140817911ea 0x19ac102820b050a 0x24ac2d7892706d6 0x1534469427d83de) (w 0x32bc43d42819082 0x27c191832f17d6 0xa04491828504fa 0x18043c787970efe))) (q (q (w 0x16bc493820b040a 0x7bc495836b112a 0x5e60f6817911ea 0xaaa031c0630779) (w 0x160c4ea41ed8356 0x9f60be879483df 0x33aa142c6050c39 0x117e0d5836b8ace)) (q (w 0x27522d7c0330dfd 0xc0c6eb466b84ba 0x1e7e1918e0c8dff 0x15fc3028cb30c55) (w 0x16a41ad895e8fa7 0x25543bc87b71662 0x159c3b28a010ed2 0x18ba1adc6050afe)))) (q (q (q (w 0x259c3d847b7866a 0x43c4db89650f63 0x372c598495f865e 0x158c2f78ab296cf) (w 0x34c64d4ab38abe 0x30ba657c0e117d7 0xa044914c2f8646 0x1cb6265872c8503)) (q (w 0x18a2491c28b0555 0x1982659c4cf0b16 0x1aa40d84cfb9836 0x36ee2508c469aab) (w 0x49a3b6c6850ed9 0x367a6e5c10301aa 0x8e43604d9f81ca 0x38262f68e329baf))) (q (q (w 0x386e30384890c35 0x38a65a1811f1969 0x2e62717c17718c5 0x38c627d84ff093a) (w 0x390e081810d0cc5 0x392e30482fd0c39 0x1a22726c21713a9 0xc24025843d004a)) (q (w 0x118c6c48e4f8606 0x373c084836908ce 0x1a5c37d88b502ea 0x1e3c4a78c0b0f36) (w 0x394670589270bfa 0x12c21e80250cb5 0x1aec23384631b12 0x154c6e78c2b0212))))))) (q (q (q (q (q (q (w 0x1e6c34b86fb116a 0x249c2fe878f129e 0xa0412b825d1c16 0x492728ce5106be) (w 0xd8c23384631c9e 0x302c0ba8dcf0212 0x1bec34b894f1ca2 0x22d42fe879b0f1e)) (q (w 0xeea727ce0b124e 0x37e429f82d500c2 0x2aca030c3d303ba 0x322c49583bb8c8e) (w 0x1e3c4b780611232 0xa0448188410bf2 0x2254705892708b6 0x1df448c40619c9e))) (q (q (w 0x2104140877d95e6 0xcc6d14ab38b6a 0x349c28c85a9042e 0x14a448785671662) (w 0x24ac57e89191c32 0x16d42dc843d1566 0x118c4b381cd074e 0x25bc6b7877f08ce)) (q (w 0x1b944a28955129e 0x1e6c3c8878f0f2e 0x18443d810f0bfa 0x83c40e82050646) (w 0x210445a85610aa6 0x368e70589270502 0x249c0308b491bf9 0x368c72788951c16)))) (q (q (q (w 0x21ec6c08cd680c3 0x382c4938da300c2 0x1e3c4b7877c80c3 0x249c14088410bf2) (w 0x24ac3bec6051c16 0x240c2fa83231c66 0xef266bc06111ea 0x4642398dbd1aca)) (q (w 0x275c06383d90b8e 0x217c3fb8295126e 0xd8c17a83030612 0x5d4300879b0df6) (w 0x2d244958b05112a 0x240c42083d30ac6 0x23d42fa8e0b124e 0x21ea063ccd700c2))) (q (q (w 0x382c49380c71a36 0x240c1918e091256 0x14821dec06111ea 0x171e48789b30bbe) (w 0x335e183825d06c1 0x35ac704864706a9 0x1e3c4b789391256 0x240c107820b0bfa)) (q (w 0x249c063806111ea 0x370a030c3bd1c16 0x253c70089190afe 0xa04300878f12de) (w 0x16ba063ce0b124e 0x2da428b852b00a6 0x22d42a98c010a12 0x13ba1aace0b124e))))) (q (q (q (q (w 0xc8c31d83d707a6 0x157c2b1892b0bde 0x234a1dec06109e2 0x23941de83d388de) (w 0x1e643a8877d1c5e 0x382c49380610c02 0x12a47148c62877b 0x24ac2f78e0687af)) (q (w 0x1f9c08f8a328b5f 0x187442f85b70b6a 0x2f543fb82f518a2 0x157c2b181690306) (w 0xa0427885a102f2 0x382c49385ef00c2 0x12743ff477d869a 0x13ec27f8dd1180e))) (q (q (w 0xcc2d786530efa 0x159c2848ceb1a4e 0xf5c4728547121e 0x23d4700891911a6) (w 0x21042d088b50aa6 0x1e444aa894509e2 0x1e643a8878f1402 0xef45a4892b0c02)) (q (w 0x382c493828100c2 0x16be0c68d5e877b 0xf4e71783d311c9 0x18043cc8751077a) (w 0xef6705892700c2 0x159c30d84ad06a9 0x386429483a9121e 0x2acc4958afd1232)))) (q (q (q (w 0x118c0e683a70b6a 0xf5c0878d6f08ce 0x1584107881d040a 0x1e444aa89451082) (w 0x1e3c4b78a01129e 0x18430087990ea2 0x249c1de887b0502 0xbd452f42059c16)) (q (w 0x1e643a883d286ab 0x382c49380610c02 0x2ac2030c20511ea 0xf7c2d542058962) (w 0x154c0c0835f147a 0x169a1afc281116a 0x37241dec3df07d2 0xca41af836904ba))) (q (q (w 0x22d42a986270666 0x1dfc3cd86fb0502 0x382c49386010f2e 0xd7e03084d509b6) (w 0x1fda1e9c4df1255 0x95c4ea43d782d6 0x12c0248ac88b57 0x1823ffc10f0efb)) (q (w 0x133447a481d899a 0xeb46fc89189467 0x38c6968663074e 0x210445a811f01aa) (w 0x120a48cce0b124e 0xf12217c505085e 0xfe42b3865f1c36 0x24646b48d2d121e)))))) (q (q (q (q (q (w 0x22d42a980cf023e 0x1e444aa80611082 0x382c49382810c02 0x191c1918e028907) (w 0xc6c48cc38106ee 0x22542418af50fee 0x1e444ca817902ea 0x249c300878f12de)) (q (w 0x5a447a84351c16 0x297e02986628907 0x311c2b383950b8d 0x83c10584891c36) (w 0x18442085610aba 0x159c5c7455d8502 0xddc0d589b30646 0x5d444a831b056e))) (q (q (w 0x82c06780df0fee 0x1b944208179041e 0x18043c889450f36 0x5a470589270502) (w 0x5cc0364561821e 0xa42e3c3c50cf2 0x32d46d284b30ffe 0x25d41fc85611362)) (q (w 0x22d42a9848310f6 0x1a5c372890300c2 0x10d43c7894f0f36 0x1e444ca89550aba) (w 0x382c49388f50c02 0x1aac0d8851e8907 0x355c30d83c5089a 0x22d42a9860509b6)))) (q (q (q (w 0xa042b380e300c2 0xd9c66b85aa8ac3 0x18ec19184dd1856 0x158c2b0892b0bde) (w 0x130445a85530abe 0x25143cd86fb00c2 0x197c4ca89550aba 0x21040678d69121e)) (q (w 0xa04300879110be 0x24622b0ce0b124e 0x158444a831b032a 0x18043c7896f02f2) (w 0x1fdc42f8e0b124e 0x2fdc35f456181be 0x16b43048d050476 0x15b46d784b30b4e))) (q (q (w 0x198432d87151282 0x25d409483f90ffe 0x38c2b0887b021e 0x18445a855301aa) (w 0x253c3cd86970dca 0x10d43cb877f0f1e 0x26544aa885f0aba 0x249c14086010f22)) (q (w 0x424092455d9c16 0x240c241855d0ac3 0x23d4300879b0d2e 0x120e42f8e0b124e) (w 0xbd448781ab1b6d 0xa544f38d69057a 0x25544a282811082 0x16ae34386ae8abb))))) (q (q (q (q (w 0xc8c6ba835506ed 0xa040bc88b50aa6 0x14c0ce43558c0a 0x383467982cf0b0e) (w 0xf1435a83551c4e 0x249c14088b50aa6 0x25543cd86e51c16 0x136c3c7896f0f22)) (q (w 0x27f21aac06109aa 0x1ad61bb82bb0646 0x17842ae80f707ad 0x1ad407b87f6921f) (w 0x187430d82f50286 0x5e430283550ada 0x25543cd86e50502 0x43c0b485e10f22))) (q (q (w 0xe0418d83d686ab 0x22541aa892b0c8e 0x5a4487887b02ea 0x18043c8890302f2) (w 0xd8a1aace0b124e 0x76c16a83d78646 0x1fdc1ec80fd0612 0x33c07b80f1024a)) (q (w 0x210414a855d116e 0x1e6c34b86fb0f22 0x178470589270c02 0x2ea4184868887b3) (w 0x943ff832d06c6 0x21ec08781250252 0x1b9437d88b507b2 0x1e3c4a7879b0d2e)))) (q (q (q (w 0xd5470589270c02 0x15821ecc85f11ca 0x1a5c3c8855d019e 0x382c49386010f36) (w 0x2cc44d9455d8bc2 0xaec15e8d0505ea 0x31a431b85cf0646 0x33c063892b0c8e)) (q (w 0x157443d810f024a 0x17841aa83d9112a 0x157c42f848311ca 0x1304420820f0416) (w 0x1e6c34b890300c2 0x23d4300879112aa 0x31e70589270502 0x1841aac3bb07a5))) (q (q (w 0x5d444a88f51206 0x186c1ef85a68777 0x1dfc3c889550ada 0x2b546ba43d38f2e) (w 0x136c26a862707a6 0x18445a85530c0a 0x25ac3c889550502 0x18da1ecc79b0dca)) (q (w 0xc8c1ec892b0c8e 0x22541dd887b12d6 0x184260855f02ea 0x18043cd86e51206) (w 0x31c705892711ea 0x249c1af8b3a8777 0x17bc31d435f9c16 0xc8c072835f1256)))))))) (q (q (q (q (q (q (q (w 0xda41b182571bda 0x154c2af85630606 0x1bec03084c1116a 0x18043cd866f0d2e) (w 0x382c493828111ea 0x22521afc3bb018e 0x240c030835f06aa 0x7b40f8435591ea)) (q (w 0x18dc32388950606 0xc8c49581cd00ce 0x25ac1ec82cd0252 0xd5443d8289021e) (w 0x1a5c33780c70776 0x23d4300879b0dca 0x130442081790abe 0x240c705892700c2))) (q (q (w 0x240c23988d2818f 0x16ac0ce40c7818e 0x7b6269806082f3 0x20740634355818e) (w 0x26cc5eb88e486bf 0xaec15b85e10356 0x2f2c0928287019e 0x5dc1a6887b020e)) (q (w 0x18ec329836f0646 0xd7c47a85ed0c62 0x157c2b183551256 0x21042d0820f0416) (w 0x1e4427880610982 0x18043cd86970dca 0x382c4938281018e 0xccc19486be8417)))) (q (q (q (w 0x18ec2f68a32841f 0x158c19181ed1256 0x31c03084c10abe 0x158c2f78bda83db) (w 0x34f443d42818abe 0x22541aa892b0502 0x82c42f81ed0b5e 0x18043cd86fb0dca)) (q (w 0x249c03084c1018e 0x10d46d740619c16 0x7b61918638818f 0x2bcc105c5b30a59) (w 0xfdc4ea42818afe 0x4544b387a48653 0x12b46324355899a 0xd564a7835486bf))) (q (q (w 0x14b21b7c1d31635 0x27521ddc2370476 0x2cea1eccc37082a 0x3b438e44838952) (w 0x624459455381e6 0x5d40848d888abb 0x15861848b5e8abf 0x390c33183ad08c9)) (q (w 0x25042b685ac8ac7 0xe5c60b844e8b57 0x7ec0cf87848c4f 0x12343c2419f8ab6) (w 0x289c1d48c04891b 0x1fde1fd89a08d6b 0x1c5240ec4db08c2 0x2c32d819f0d6a))))) (q (q (q (q (w 0x2e500894f086a 0x2ce20cfc67900d9 0xf1233cc4a10c0e 0x11941d486b59b8a) (w 0x14242b186270212 0x1e444a28995086a 0x20bc2ff878f129e 0x15cc30e4841907e)) (q (w 0x21ee0258dce90bf 0x24f423283f90e1e 0x1a5c21a88410212 0x17fc3c7894f0f36) (w 0x157c41780d501c6 0x1f845ba87e29083 0x390c6b948958ffa 0x13d42648d891167))) (q (q (w 0x1e444ca843508a2 0x191c64a48b58bfe 0x1fbc44a87fd15ce 0xa5415b831b0632) (w 0x4245a1489580c2 0x36241fc85c691a7 0x2c0818dcb08ca 0x65458f8b630086)) (q (w 0x1a5c28682a10636 0x20b43c7894f0f36 0xf9424c848f1082 0xe6c45a883908a2) (w 0x1e444ca843508a6 0x20bc469883f0bfe 0x364423248e58a12 0x2d8c08486bd0086)))) (q (q (q (w 0x6544728b1f09ba 0x20e457687dd0636 0x12641f2839b116a 0x10d42288453091e) (w 0x265441f882f0a1a 0x17fc3c7894f0f22 0x23964698841105a 0xbbc3278a731659)) (q (w 0x65458f814d0932 0xc6c15b81c90356 0x210a0e4c0610a1a 0x20e44f68bd717e2) (w 0xc6c15b81ab0392 0x239406780df0fba 0x116c41588d30982 0x1e44420882d1002))) (q (q (w 0x1ffc2e341c98bfe 0x369424783e50736 0xfe4228845312ba 0x43c49e843512ea) (w 0x158c31386b485df 0xfe441f882f0a12 0x43c49e843512ea 0x12a456945c7929e)) (q (w 0x25d41fc83988c4f 0x38c06a85c7086a 0x1e444ca82ef128a 0x20fc3cd86e50d2e) (w 0x253c087893d105e 0x7260e485ff0f1e 0x18aa2e3c6090c39 0x2b9c5f846b5865e)))))) (q (q (q (q (q (w 0x23960148cd09083 0x49c1fc80291719 0xa409548f588ca 0x1e6c34b88b509ea) (w 0x265421a845308a2 0x23d245ac5ff0f22 0x114c1f2893d091e 0x42447ac43508a2)) (q (w 0x72441f882f1207 0x1e444ca879b0d2e 0x243e2ff878f129e 0x24661d685351079) (w 0x20ec417883319a2 0x210c13085ac924f 0xf741f3854100da 0x196447288330cea))) (q (q (w 0x20ec4178dcf0096 0x1dfc3cd86970392 0x243c06a80e30f2e 0x1e3c4a7810908ca) (w 0x24ae41684350bfe 0x20bc1e2887b0cc5 0x253c23283f9107e 0x113c2598489105a)) (q (w 0x26543cd86971256 0x243c06a80e30f22 0x1e3c4a78109127a 0x249a43dc4350bfe) (w 0x10d423280d501c6 0x17fc3c7894f0212 0xe62493c90f0392 0x113c24483c50ac6)))) (q (q (q (w 0x265441f882f124e 0xfe406a80e30f22 0x42449e843508ca 0x20ac2ff878f129e) (w 0x37c3ee831b13ce 0x20ec2ef890f019e 0xc42493c87b0392 0x188c2d68609042e)) (q (w 0x1bac2a08843018e 0xf9c41989190cc2 0x20bc150844d07ba 0x1e5c3bf879112aa) (w 0x10d423280d501c6 0x17fc3c7894f0212 0x21ec0e4883b06b2 0x726493890f01be))) (q (q (w 0x249c0e484b3089d 0x17fc3c88995086a 0x1bae30c82b28393 0xb6c2f985ef123d) (w 0x243e25083c490f7 0x246618081ad0565 0x20a4072855f1059 0x14246ad49278392)) (q (w 0x12c33183af051a 0x390c3818465024e 0x1a5c26d83c50e2a 0xf943c7894f0f36) (w 0x114c1cd848f08a2 0x1e444ca843501ca 0x35f45bb492b8bfe 0x65421285050852))))) (q (q (q (q (w 0x18d43078aed0fba 0x211c32385ef069a 0xbbc41588331256 0x253c3cd86970dca) (w 0x126441f882f0f1e 0x10d441480e508a2 0x7242ff8791132a 0x249c46984c11072)) (q (w 0x1e6c34b890300c2 0x20fc417878f129e 0x1e444ca882901ca 0x234a212c1c90bfe) (w 0x20a40728425116a 0x7260e4882f107e 0x10b2212c30710bd 0xbec2e344298c86))) (q (q (w 0xd2c0d28210885b 0x18416c82db068e 0x156c2ac87848a0b 0x22d661c890c90bf) (w 0x240e1f983fb0b4d 0x18ba493c60d178d 0xb84316492b8b0e 0x17bc16f49b38c1a)) (q (w 0xd3440389f485bf 0x128438a49fd80c2 0xbf44914a278966 0xc9c19886ba9247) (w 0x114c1f28cd09467 0x16dc30d4a7388a2 0x69c0d282d69563 0x17bc1a686349567)))) (q (q (q (w 0x4460888ba69593 0x5060a2814106c5 0x8421a4c0610691 0x18418b421180c2) (w 0x2a2e0308a8a862f 0x2c92576c0611611 0x1845ac4b0980c2 0x27d603089f49637)) (q (w 0x2dba592c061166d 0x1845754b3780c2 0x21ae030886a95d7 0x26ea009c0610025) (w 0x18457849bb80c2 0x29f60308a7c95e3 0x7200cc0610031 0x184625401d80c2))) (q (q (w 0x2d660308c7c9687 0x2b8213bc06104ed 0x1842ca4ae180c2 0x29360308a4c8b2b) (w 0x32525afc0611879 0x1844e34b6f80c2 0x2c460308b10938f 0x291a5bbc0611be5)) (q (w 0xa3c3c2406180c2 0x2e3e1ee8500948f 0x291a5d3c2c50f09 0x2fc44824a478c12) (w 0xc6c4f34bc790e6 0x2c6a5edc8730fde 0x94c1bb4c058c9e 0x30f60098786982f))))))) (q (q (q (q (q (q (w 0x188a623c32b0d7d 0x312e5968b139626 0x215c4468bc71211 0x184c2874bc79026) (w 0x184e34286e68a1f 0xf12127c24f16ed 0x2f9c06a83970ac6 0x10d46518451089e)) (q (w 0x319614a8dbe8dcf 0x2412634c1ab18dd 0x29ba63ec6470c8a 0x2b240da83190b86) (w 0x312a64ac29516de 0x208464a4c4b92aa 0x21045ba4cd790fa 0xc6c0ca89ca9083))) (q (q (w 0x21042a6886c9397 0x210622d8c7d19ae 0x1e3c4ca894f0dcd 0x31942fc88ff0f22) (w 0x2b9c64a4cd790e6 0x31a43f04c9596ea 0x1e4406780df165a 0x325452885f9196a)) (q (w 0x21042d08cd70c8e 0x21060e4850d08b6 0x26544a786e70731 0x261c2ff87910f1e) (w 0x225c2a688868733 0x22ac10d8d548dcf 0x255432f8b2d0c46 0x17e465a879101c6)))) (q (q (q (w 0x210444186e70ace 0xa840e484c10732 0x1b9e26b84dd099a 0x24bc420c54d11b1) (w 0x2cb40d58894930f 0x32d43c880cf01be 0x22044c385670bf2 0x135c373889b0732)) (q (w 0x130422d84cd09ba 0xa9c31146e78392 0x31a60d28b46930f 0x212c4ffc0e513fd) (w 0x27fe4ff886499af 0x99c2e98c6915d9 0x191c1bf837b0c6a 0x215c0ca85ef069a))) (q (q (w 0x31a60728a631092 0x137426b8399196a 0x1b9c66b89ff099a 0xe6626084350392) (w 0x159c2fc8c4b0f21 0x312e18c83488dcf 0xdea66bc37f0702 0x99c1378a8b0692)) (q (w 0x261c5964cd799ae 0xc6c3fc498792aa 0x33c4888d2f01be 0x23f46a687ee9a0b) (w 0x353606780df1a5b 0x2fdc11a86090c25 0x16ac06386230b4e 0x37c5c6878b07ba))))) (q (q (q (q (w 0x1dfc2278be70062 0x1e443cb899512aa 0x16ae15084350bf2 0x31c418c85cf1685) (w 0x6f42ef8d2f057a 0x34144e580df0fe2 0x137426b86470b56 0x7246a680cf0982)) (q (w 0x34bc18d87fc8b57 0x2fde067891501be 0x13340e483990b56 0x34160338ab88b57) (w 0x32d26a6c1d91515 0xf9c70a45ab8b56 0x187c311822f0c12 0x30f26aac2f515da))) (q (q (w 0x355261ec01d0032 0xd2233cc2f50cf2 0x35561bd838104de 0xfe42a188610cf2) (w 0x25544a7844f12ea 0x6543c8878f132a 0x216440185ff0c8e 0x31a4072884d10ae)) (q (w 0xe6426084cd14c6 0x10d42d589ff0392 0x359c40b45ab996a 0x1e3233cc1a70346) (w 0xbd43c649ff872a 0x6f42ef8d2f16a2 0xe642d589988f1b 0xd244e3837e8733)))) (q (q (q (w 0xdec1a389c68b57 0xa6c40f4b518702 0x207e2f780610422 0x102634c04f1af1) (w 0xc0c3114041810e 0x11926adc8491a5f 0x21d26afc6630096 0x16dc155478d8f1a)) (q (w 0x4246af8dce9acf 0xf146afc43501aa 0xc426e87351ad7 0x1a5c3c88995089e) (w 0x1e3c4a783990f36 0x135c65a84350bf2 0x44452f84649adf 0xf1419681150b26))) (q (q (w 0x1e9252fc4dd09ae 0x1e343d2c0c70b6e 0xe5c1ca8955019e 0x1e3621a8995089e) (w 0x35bc3c687a51055 0x1e443cd86e50732 0x356a3c6ccb50bf2 0x1b946b783e70f4a)) (q (w 0x265422789550f36 0xe643c685f90f22 0xc0435f478d886a 0x13746b547a585ee) (w 0x1e6c34b83991ab7 0xc45f3878f129e 0x17e43c88995089e 0x24426b7ccb5086a)))))) (q (q (q (q (q (w 0x2ddc321857d0b4e 0xbd415b81b516de 0x23f431186030bde 0xf9c0638679122a) (w 0x35a46b7839707ba 0x33c26684c10392 0x1e5c3bf8955196a 0x17e43c88995089e)) (q (w 0x135c3c68295086a 0x19e60728856818f 0x1e6c34b83971ab5 0xc45f3878f129e) (w 0x17e43c88995089e 0x1e3621a8399196a 0x1aec3398c3700d9 0xeb432d86551b9e))) (q (q (w 0x2ef406a853710b6 0x34bc3118859060e 0x1bec3c68d6f07ce 0x1e3c4a7879b0d2e) (w 0xc44aa8bfb17ce 0x17e43c88995089e 0x31c1cc8cb5086a 0x187a063c4d70392)) (q (w 0x14d441943999ace 0x1aa438282928f1b 0x68c15e42938366 0x142428d4705834e) (w 0x2f9e0728860977b 0x33d265ac57d0c6d 0x253c6b54cf5886a 0x1e6c3c780e30d2e)))) (q (q (q (w 0x31c24485ff0abe 0x335a6adc4dd0e6a 0x219c6b5c647032a 0x72443988051ab6) (w 0x38c3ff86629ab7 0x4544ae81291766 0x38c17788f49adf 0x44416780530cb6)) (q (w 0x26544a78d6f02ba 0x1e443c786e50d2e 0x45467a85ff0f36 0xf1438a8d5b05df) (w 0x1224259873509ba 0xbbc3f04d5b818e 0x137438a83c51ab6 0x1cd406384890966))) (q (q (w 0x35be0b58d889ab7 0x133406384b51ab5 0x35ce2b3851e9ab7 0x191c66b4d758356) (w 0x225422f8d2c99af 0x4743c880c3128a 0x2d1c47f81db0bf2 0x22345e38b7518ca)) (q (w 0x357a22fc2950586 0x1e6c3c78697129e 0x22562af85ff01c6 0x12cc26e83c508be) (w 0x1224260845b096a 0x20e44548d5b018e 0x93c40f445f899a 0xadc2e181b513ea))))) (q (q (q (q (w 0x93e2f7829513ce 0x164440fc9f51941 0x201c2f78295063e 0x1ac0d88cea8b23) (w 0x251429f81231122 0x1e6c3c888870d2e 0x9cc44b85670bf2 0x6d40e181f1111e)) (q (w 0xb5c02b89fd0426 0x3b439381db05b6 0x164449b824f019e 0x116c40381090f8a) (w 0x1f160b485ef052a 0x93c18f881f062d 0xb6a127c5ef052a 0x289a40fc1a515ce))) (q (q (w 0x220c3e28bc78d4e 0x130406384b50392 0x6540c98d5b09ba 0x93c067855f08be) (w 0x17bc40f84c10392 0x93e22d8d5b052a 0x1f8a3e2c6471929 0x1f963f283c5112a)) (q (w 0x32416b81db0e4d 0xadc1148b3713ea 0x17bc14a8153029e 0x149428c4895926e) (w 0xe6c2d481b11c0a 0x7c444782530ace 0x27f410981b50386 0x76c16d82d700ae)))) (q (q (q (w 0x3b422987270086 0x1dfc2328895019e 0x1e5c4ca8945129e 0x1aa42fc87910f1e) (w 0x164444b88ab126e 0x207c21a88830212 0x93c21482950bde 0x13740e487c50fca)) (q (w 0x122425a84b31ab6 0x1304063849908be 0x2256224845b0bee 0xd4c4fa83171351) (w 0xc5c064814e9353 0xb5c0ed81d9023a 0x17bc40f89a90582 0x33c2af414f852a))) (q (q (w 0x1f941278895029e 0x122422d84dd0f8a 0x117c25a81c90966 0x130406384991ab6) (w 0x289c17783c4829f 0xfe406384890966 0xc742d541c999ea 0x93e3238d55062a)) (q (w 0x4a2177c4cd10ad 0x198c34b831580d2 0xf1407180d50f36 0x1374084855f0bf2) (w 0x64c0ca87c31096 0x357a22fc84d02d2 0x12241e2855f01c6 0x212c2d5c4dd018e)))))))))) (q (q (q (q (w 0x1e3c34b894f049e 0x122422f85f90f36 0x215c4018829109a 0x12d43ef84b3099a) (w 0x1b20a7c14f018e 0x49c0b9839b0096 0x42409288f508ca 0x10d42298a270cee)) (q (w 0x26544a784dd08bf 0x1e6c3c8878f0d2e 0x9cc10847c58bfe 0x42468547e584d2) (w 0x225619889d4903f 0xd342f78ab3049d 0x93e0ca824e98cb 0x1a5c4ca894f08bd))) (q (q (w 0x1e6c3c8878f1ac2 0x31c07285ff0212 0x35ba0a7c4dd029e 0x35d415b4c958212) (w 0xc6c067844d17ee 0x7c25fbc4b50ffa 0x76c02b82d706e2 0x1c0410987410a0a)) (q (w 0x158c0d581b1016e 0x10d4287839b19d6 0x2d4449b82951186 0x1ff40ca88470636) (w 0x12a44848865096a 0x29ba05bc94f104e 0x1872287c5df037a 0x2dc0d885b70436)))) (q (q (w 0x3014497856719d6 0x209c2548909032a 0xc6c28789150736 0x211c43284b50ffa) (w 0x2dc29f891e816f 0x10d45fb845311b2 0x25544a28995125e 0x13741e2878f0f22)) (q (w 0x30142fc88ab0d52 0x12a44848195104e 0x1ff446184b30912 0x220443280c7096a) (w 0x5bc14f108e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,37726159635387299315964970111592738426963691094020),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,959366236432547868),(29,4624934147632914851794182187778205),(32,59243416400319521383055493),(39,1612345298024325127),(40,3088665),(45,113261375840399),(46,13825794191),(48,77076031587433920668647574),(49,1035941177416278183),(72,108313439240333),(91,3914817050968589488627052098011188),(92,84627906768339932412968966),(95,1531274456545288211),(96,130869245464505973024653331),(99,38085627907360450193055829),(107,15237379929192538488851),(136,1396163717401862163),(159,38387564191836529467064349),(160,11806335077677747380245),(167,77073670124933020098682965),(178,423374102792126490),(183,66524816007197),(188,32040297616812779986280454),(205,51177427936563469212387987540404125700),(206,1324114368627269638),(207,1841981044291584004),(208,1787965339640979460),(216,1315079681447600132),(217,1315106069726666756),(224,99517413433477),(225,1031424932129906845),(227,810742502202318980),(228,311997463817096805232599908407),(229,1026919682631049348),(234,1324087980348203014),(235,2150158273189152981948456065581074),(241,1040432131183132807),(242,1035925232349929606),(243,1035927981531652230),(246,210019539738711),(247,18777597050402363529304283675741339692),(254,1806001728584532012),(258,193520556818461),(261,1612356293946564646),(263,14905541226988472623148),(264,102266259734690),(286,126941269622481847775969294),(287,188574767759422),(295,9408852893622244491421),(296,131957436235919),(301,152464114477142015958780054190553332850734),(315,1085473625552068770),(318,544988885588344880),(320,115465624213973144219402278),(322,208915732987964),(329,3689691126249694732292),(340,1866130252360779871084523250941964),(347,103366241058964),(352,1107989974220185750),(356,4686017981958345646118),(362,104465886920854),(366,2892057),(367,9408695262138332397718),(371,262462330902642123870004674578),(375,1008905278953545780),(376,609140252142192199291855085715),(394,1261025489326317575),(395,851279847053607069),(404,2251609936497483573855380341899308),(420,1148524020670759074),(426,15238406774100727439415),(429,13245334264205454123073),(430,4685909891720541683777),(431,1585320400316006417),(437,1603343596663906340),(439,13209409044479287418887),(449,80273342496835),(453,1612358493171146819),(454,887298196832829572),(455,7859209291242790887558),(456,950348591616016516),(457,124804368744580),(460,14020912655286051184676),(462,1459212463857246212),(463,1468220762757849094),(466,1026930679424852100),(471,1468229558850871302),(472,13503584177088541343783),(477,1612345298024652847),(478,1657386792662048845),(482,15053020595190753755202),(484,923326993851793540),(486,1860038328989442086),(487,932334193106534532),(489,1697924137312174157),(490,986377388634980484),(491,1441256888481579040),(492,435579043897361968613270922097335309008913),(502,13245334269153927553118),(510,68629144009654251201440942259461283910),(512,9445818439365111021737),(513,128452427041132916653998094),(517,1080995317645303982),(529,277330608654923736974124138512),(530,1711434935388610605),(532,5172628540036744173257554036162720),(534,208914457567291),(535,5192910944804581875748044407046289),(543,13503521126143398363182),(545,75566940623001156706558099),(546,9408839397120100843670),(554,940867074580675284699907063828),(559,56831393532348857100100893121098301460),(577,572023679639789628),(582,15237452008780970213426),(583,1531276106215890964),(586,126941712488478997090025498),(642,9076667379610442629270),(645,15436906723),(647,1031427681043259561),(681,8412530535465772695652),(686,544997681681383441),(687,66526292484116),(688,1711434934314868765),(689,1012738319093439253098075930628),(692,13134590742771008118852),(698,13429734148748914294828),(700,131957301805228),(701,130307430383788),(712,5172489875034758844498768365617180),(713,1396163717603188774),(714,9408924972108614082722),(716,9445881516150320775343),(719,1080995317645164718),(725,465552803483579513663105124679227846180929),(727,1441205211435089973),(735,1927607717301207090),(739,208914457526331),(740,1108020211259728038),(744,631423777755100336306609701014),(754,1121532109115932726),(777,262462633392378466706752110620),(784,14020074990705310277692),(787,14020074997302984187989),(795,1153061708313116862),(796,210015244443710),(810,1751936540138848260),(811,170432825581606),(812,1769950938648330244),(813,1787965337157812228),(814,414377898989232148),(815,229254953082957),(816,1823994134176776196),(817,1842008532686258180),(818,15385093519763506372676),(819,1878051626175340564),(820,13909259409475521249300),(821,18777495598732707710884520403124232238),(822,187473981046844),(823,3547445),(824,208915732987996),(827,3252489),(828,1008905279020638229),(830,2400525),(831,3350797),(832,3481873),(833,129660319644891343849947155),(834,1751958533056086060),(835,1769972931565568044),(836,207993875794555023565875363844),(837,3318037),(840,3449113),(842,3514649),(843,3547417),(845,1866192158128120523177374324523020),(846,3547421),(847,2547999),(848,3547423),(850,3219749),(851,3252517),(853,3350821),(854,3186983),(856,3252519),(858,14093884496544365289527),(859,14646976032994075500562),(860,14352044320389790793794),(861,1783483730447679532),(862,14499618272979467206722),(863,1819512527466643500),(864,1842030525603495980),(865,4686022490505305563183),(869,3350833),(870,14942340130748496445506),(871,33249260510085932839911446),(873,2213848007115335188500),(874,1391662868097105940),(877,14056905428455328612372),(878,3383607),(880,1720444884026662999),(882,3547447),(883,6678387953955746127964),(885,11363685292895314935828),(887,80273342496875),(893,3547457),(894,3252549),(895,69825498456117),(896,135802303979684),(897,3252551),(898,134152566628500),(901,14647120165776485146642),(902,3318087),(903,30830486412040401280090116),(904,1121499673590669445),(905,126035018123768025208995866),(906,14610298737421724516418),(907,1878068121400131634),(908,1896082519909613618),(909,92368775725188),(910,1026900988382969956),(911,109960961769604),(914,954843394345042004),(915,864771401797632064),(917,1878051627853185084),(918,12618144956902162350135),(920,4686022493256701952060),(922,1491011),(924,12544222866021097578525),(926,1544782505306415142),(928,1143994578694602878),(929,1080944183911415920),(931,963850593599782998),(934,2891897),(935,3023201),(936,3514721),(937,819735405523927094),(940,75566866777478066511241399),(941,3449189),(942,3481957),(945,4685981958111746293798),(947,3449191),(948,3481959),(949,2941239),(950,1643872141999194156),(952,13540387581146570522690),(953,1035908187637710950),(958,103374594950219899986845703),(959,3481969),(960,1008886589873487968),(961,15385134050510213890067),(962,1860053722890649650),(963,810728206269186100),(964,657604719426961424),(965,4169455102501000355844),(966,15504023720),(969,314470925933311831188466696224),(970,544971293066657824),(974,175930383802428),(975,1720480069539733607),(977,1715933587817988144),(978,14905446628856040955950),(983,69827109330999),(984,115767265224433358701256726),(987,1720444884026638401),(990,85771571437601),(991,4990076935272673854947752901050516),(994,299613529546582070803338641428),(995,9408969986663605567636),(1001,4685981958111746310204),(1010,1085469776657326242),(1011,544968543817842708),(1019,1720444882952773703),(1023,12618969110134265028615),(1029,869295345141883030),(1034,69827109249089),(1038,14094852773211485651023),(1039,153937466794013),(1041,1540353673946349590),(1048,544968543952085012),(1056,139654151348350),(1063,1031423831812767891),(1071,227056332455986),(1076,1441205211435089968),(1077,9408663734191759048854),(1085,6752310062980900307046),(1090,544971293200973856),(1098,2150158270771006118245676999983148),(1103,572023677492101152),(1105,59152694578462176571797440854736879652),(1107,5192928283521803772951653019762870),(1109,14942340133497879494722),(1111,139650191073343),(1113,2150175606465433851069546549665796),(1114,195728371441732),(1115,959366238378991749),(1116,9002835366219214913669),(1118,63777589254200074196631684),(1120,1116972980930379896),(1122,1914089222039158820),(1129,66526762426453),(1138,30225949706249592599814150),(1146,56831393532348857358355310152226357268),(1153,1657386792527716423),(1159,123314344729317302069723202),(1164,11363649248705133256724),(1169,169328750534692),(1171,210015244501051),(1173,14093884491595489198127),(1177,12618036870511105556559),(1178,3579091735397427052566),(1179,846776247090651269),(1180,210015244501054),(1181,210015244501047),(1182,1540282755446382614),(1183,6383316631413488566420),(1184,1711554781082427469),(1185,1720444882952806462),(1186,3416421),(1187,34156213174253781957345348),(1188,188022998622278),(1189,1387155418501308469),(1190,1387155418501275701),(1191,3383639),(1192,2287643992258695577620),(1193,210015244525623),(1194,3416445),(1195,3121505),(1196,4501491996077509541920),(1197,4501460470880117825568),(1198,1261055728110796820),(1199,572008835561562167),(1200,3210116313280386695188),(1201,115463853326531619990200342),(1202,12655038443398636167190),(1203,1540282755446104086),(1204,1396149973036736534),(1205,1396163717401862197),(1206,1531277205459083284),(1207,3383679),(1208,3137917),(1209,572004987136647197),(1210,1540278906820018231),(1211,69824827531319),(1212,135802303979668),(1213,3121521),(1214,4501514521223411499088),(1215,1387141674136125469),(1216,1612349146651205702),(1217,98964100251700),(1218,3137657),(1219,15385071001765033713685),(1220,508957339790188576),(1221,2271904730338006202848682145497134),(1222,29319919505397767626555414),(1223,38387896273767753061204000),(1224,3468379745758919294996),(1225,2941271),(1226,3416405),(1227,29319919527918515347783700),(1228,12885721152),(1229,3448953),(1230,29319845709414273399390228),(1231,29319919527919614859722784),(1232,210015244632158),(1233,235303676379196),(1234,3449173),(1235,115465033918161135642271766),(1236,631407152995754114171500994708),(1237,3407993),(1238,2531449),(1239,2793593),(1240,544983389372448788),(1241,1720444882952626235),(1242,572023679438299191),(1243,1720444882952658999),(1244,3137857),(1245,77378373745326065200660625),(1246,544971293200875552),(1247,4685909891719199383600),(1248,4501419931885596278804),(1249,2629943),(1250,75867068865325044331724948),(1251,869296994543542434),(1252,544965795038658580),(1253,77380144799395826363605149),(1254,1387138925356941332),(1255,1724940787072729168),(1256,3023207),(1257,1107986125593821247),(1258,262470492037476332793191841836),(1259,968374537145360519),(1260,1098981675319402643),(1261,1098995419684708499),(1262,3088693),(1263,1148522370866495638),(1264,1107989974219931795),(1265,38386973864503723826798624),(1266,14093884491596093440062),(1267,1098981675453816980),(1268,3088695),(1269,3416373),(1270,1144031964371361887),(1271,1535760461839351828),(1272,32644723813297375276466196),(1273,855784546259771542),(1274,1148522920622260386),(1275,4685981958111746555984),(1276,3514709),(1277,3449209),(1278,1148522920622260288),(1279,940908182781512190743879917628),(1280,3383655),(1281,1720444883154198590),(1282,1098981675319574661),(1283,1148518522240155798),(1284,1531270607113969684),(1285,4685981958111746310192),(1286,77380661380287484403196064),(1287,115465033918152339079282710),(1288,968374537145335958),(1289,69827109421148),(1290,1711429987586506812),(1291,53198639728292136364343429),(1292,210015244443713),(1293,3121463),(1294,549492485215731741),(1295,188022998622275),(1296,3449175),(1297,4686022481711024578582),(1298,1441221706257014832),(1299,14610298739071461736514),(1300,51509735027119074808543427315323944964),(1301,9002970490152766570589),(1302,4501442454832206544928),(1303,4501442453731889610784),(1304,1387141674270367780),(1305,1783483730917580844),(1306,114861087454136391097090084),(1307,1121496924677243028),(1308,12618144956902162448454),(1309,11806488200064608370720),(1310,2150173130585465956269840052797468),(1311,1121499673590669476),(1312,38387896215219308503482400),(1313,3514711),(1314,1400667318371532822),(1315,1860040527677186103),(1316,208915732856892),(1317,3984933619668022165536),(1318,77380144655275139454468253),(1319,1585320401457348673),(1320,1080989267109191734),(1321,1531274456680013877),(1322,1544788004811014176),(1323,1148555905367113890),(1324,4501491978483175751712),(1325,26297162157928486757777430),(1326,16711852200),(1327,465557787682851136399674957637017089269764),(1328,12987016787982039646225),(1329,98966516178965),(1330,3394583748519655612436),(1331,14021056770475804819476),(1332,131956697792621),(1333,50583239663669),(1334,1711434934784729157),(1335,1098981675453816996),(1336,74357940935336641831592114),(1337,6896266878942124250284575321800708),(1338,1387155418165714980),(1339,1026930671908069381),(1340,7121298999746523037841),(1341,46732801359901),(1342,869296994543485073),(1343,4501388405037460594708),(1344,4501491993328126410772),(1345,14021056779272367808532),(1346,1855542426279256084),(1347,486439342995562516),(1348,1603349094557589572),(1349,869298644079460514),(1350,36875964123400132629069844),(1351,208913383972924),(1352,34156139337732942207516704),(1353,153935319138324),(1354,2531609),(1355,102770058244436240212721684),(1356,109961632456725),(1357,1747442840008957956),(1358,1098977826827509908),(1359,1387155418031472676),(1360,15237582613718174720022),(1361,900799097895395409),(1362,12544222866021097381908),(1363,105563586043937),(1364,1720444882952634419),(1365,2793753),(1366,869299193499615293),(1367,12986944728738130296861),(1368,208914457788467),(1369,135252682399907),(1370,187468880199700),(1371,3394583760613008392212),(1372,27808430166941764749000712),(1373,170427993702438),(1374,1585389670891225120),(1375,2398346971950310670356),(1376,170428664832038),(1377,1396146124611698710),(1378,139652338819167),(1379,1396161517908705302),(1380,9445881521098123124919),(1381,229256362557532),(1382,1261037034869424133),(1383,1585320400987488321),(1384,1878047777884643357),(1385,1711434936194211932),(1386,1711434936193818669),(1387,73751559406503730701631636),(1388,4685981960860659859504),(1389,19647332212727234408218646),(1390,1715922041267961924),(1391,175926222913565),(1392,9408924951217087725728),(1393,572023677492002848),(1394,1603340847750209572),(1395,14362632343),(1396,15237506057473788264470),(1397,77378373754332164943773841),(1398,869298643609600157),(1399,186922815889437),(1400,77380661164111952100982929),(1401,14093884496544566927454),(1402,1531270608053313556),(1403,12617996332616565317651),(1404,8117535783463230546077),(1405,14362534021),(1406,631419243840446821342454792354),(1407,633897844481704544924962390160),(1408,3121509),(1409,9150553435095270719608),(1410,9408965501208202059959),(1411,3468402264857574031380),(1412,77378373722804218773110941),(1413,9003074083391569952837),(1414,572003887423651869),(1415,31133455808773400576704534),(1416,77379554359460933263442077),(1417,14020340728922922254373),(1418,614092010897345138692159750264),(1419,314470321470415540720478142508),(1420,7121298995898702102685),(1421,77380144655275140729553056),(1422,34156213174254881468710950),(1423,564567155771003225575670390932),(1424,1607847196761096240),(1425,8449599694789079015572),(1426,77380144655277889642840224),(1427,1612356293946564678),(1428,1535794550391144508),(1429,2924665),(1430,1878060425020145700),(1431,85837127803408787548905492),(1432,1711434936194211900),(1433,9076870067985174544455),(1434,77380513828852892863684768),(1435,9408663735841026490518),(1436,67078330220604),(1437,69827109290044),(1438,9445746398263948853424),(1439,69827109249109),(1440,544987237797478422),(1441,77078097884006443927306402),(1442,262468981064678267941168398340),(1443,1148524020133937318),(1444,69827109306430),(1445,8855473099851636269140),(1446,1035945576267300947),(1447,124807187701924),(1448,77378373745326065670439072),(1449,77380661420849018577494191),(1450,3121273),(1451,1153027618216861757),(1452,7859128224801036189853),(1453,9445818439364506919072),(1454,628947897897755379059177734292),(1455,65894390187793823386845316),(1456,1031423832416747653),(1457,815243902068105350),(1458,1107986125795221654),(1459,36876406917306148840767536),(1460,1612349146651205670),(1461,544982289659174932),(1462,9445602261084432236694),(1463,77380661294713593589498018),(1464,1612345298226036774),(1465,572004986935320598),(1466,1148524020133961878),(1467,631424986976139917556459077794),(1468,572004987136606237),(1469,2398355985746635178004),(1470,954848892909928583),(1471,116558702747783),(1472,1121500773102297223),(1473,1531270608053510173),(1474,279804977649934889141087371296),(1475,633902378211998707192077582498),(1476,1035913683047817277),(1477,109961632292925),(1478,262473514794756239832709087236),(1479,12986944727638082101280),(1480,1121500773102297238),(1481,3394583752916426997780),(1482,15384967400829514850324),(1483,76774722469722402436710526),(1484,123314603042287727034376258),(1485,64079746868077093224218708),(1486,1585320401323122720),(1487,1720545490481430583),(1488,202317723689008),(1489,4685909895569302077472),(1490,4685909893919564873760),(1491,124826092322162295106363431),(1492,170428463505427),(1493,123314529255310332684501058),(1494,12987079838376621940768),(1495,12544200348019940556805),(1496,1585320401255964704),(1497,153937332404243),(1498,314466089898014508338383159316),(1499,103374594950228149008785430),(1500,3394583749619435700244),(1501,1823994134915096582),(1502,1603338098971279396),(1503,13208440776058035019846),(1504,14094708658021262041135),(1505,62871559003799854209179781),(1506,12987016787981905797152),(1507,10810269459887294103618),(1508,126035018141782973071532082),(1509,170428463505458),(1510,186922681524277),(1511,1585320400853270560),(1512,1711437684973281340),(1513,940867074248507772440150376476),(1514,614090803299736137216784990368),(1515,15385093519763506372644),(1516,144294678971646624732480153884450944811036),(1517,604182446138422438739300499484),(1518,25502244956),(1519,208913383784507),(1520,208913383776285),(1521,9408965508355497582782),(1522,1720444884831576111),(1523,1080962874132307989),(1524,1720444882952527919),(1525,3456759802610970293228846919682433648594952196),(1526,72539681652918763341316112),(1527,3099395315889445421062),(1528,77077913330981370322133154),(1529,1612345296145506342),(1530,1396146124343336982),(1532,1288081174836994062),(1533,208913383825467),(1534,1612345298225864751),(1535,3088741),(1536,544994935452770340),(1537,6896281739058667973788143892611076),(1538,72846082535909922618753184),(1539,108211847827261846859669536),(1540,66522601144328),(1541,188022797295701),(1542,1603340847884836932),(1543,9445881489759759950000),(1544,1603336998922854436),(1545,210015244607582),(1546,3431436709216217350150),(1547,869299194304921649),(1548,2302073),(1549,1612345298225651719),(1550,9003002018100078477460),(1551,115465402853049207104331808),(1552,1711563578248929325),(1553,1441221704109482016),(1554,124825612720333226129113125),(1555,14021128836867009577020),(1556,66498779337642041645703302),(1557,175926223003680),(1558,631424987049895369756034728126),(1559,105011884269665),(1560,968378385771700374),(1561,9408965514402811355326),(1562,1878056575655616589),(1563,175926222905361),(1564,195720251220036),(1565,1720444884026376251),(1566,981897982156111924),(1567,2271899778577775274351287710793772),(1568,15053047628335000698926),(1569,11806488200064138600480),(1570,981902380337037398),(1571,122105418783589787358388268),(1572,193520556802135),(1573,9408708777335999340706),(1574,1878056576125116461),(1575,9002970478057266520221),(1576,959372835784401053),(1577,1860056473280430142),(1578,549494686453735501),(1579,1837515932202229766),(1580,170982581739575),(1581,1585320401323024416),(1582,4685909895569302061088),(1583,572010485164507168),(1584,119688342092277903713206338),(1585,1585320401457291296),(1586,77077322904561123924902045),(1587,1585320401457127453),(1588,108209708004949294739537943),(1589,134153036538019),(1590,1130537659036631188),(1591,869294244891959444),(1592,1098984424098521116),(1593,1080983771162443888),(1594,8276094662233603991440655548694560),(1595,19647332235249081641074710),(1596,208914457788507),(1597,1612420065151197222),(1598,1157565304919687264),(1599,1842000837849948164),(1600,99516809379901),(1601,186922681647133),(1602,544988887534764064),(1603,544988887400448032),(1604,886461785994385625646570528800),(1605,1720444884228038750),(1606,1468220762757849127),(1607,33853944789819434383802372),(1608,1607835650211070020),(1609,454917444139098189),(1610,66526292189204),(1611,11437445232199360462895),(1612,11437445226701466550279),(1613,421967749342159459622661963987299036446724),(1614,1612345298024800335),(1615,1585320400517718048),(1616,9076653868811560542377),(1617,1531279404817883141),(1618,66526628175932),(1619,1711434935858372661),(1620,3088737),(1621,549498534677430301),(1622,12986944728738130567197),(1623,421967749342159459622661977500297076244501),(1624,1724945734069534770),(1625,14093884496543895789647),(1626,1153061707239112815),(1627,29319919527919614859411478),(1628,3579091739247731245088),(1629,3579091735397427052573),(1630,3468379745756368781332),(1631,81304430810679363213336642),(1632,13577312604388260708369),(1633,14093884491596093464641),(1634,4464548966684317450269),(1635,193520556818512),(1636,32154296157680088226234794372867031032733720944672),(1637,3984960646214394019876),(1638,37178048044889095121666070),(1639,29319919527919613383016470),(1640,30225949706249592599789572),(1641,7121298993149721706653),(1642,103912372641884),(1643,77077322904560024413290656),(1644,16711868584),(1645,14093884491595489370191),(1646,1544791303614152742),(1647,38387896287284599861264464),(1648,1117003217701371920),(1649,15053034108739421585474),(1650,139649251811423),(1651,1616862093402554430),(1652,1031423832416821381),(1653,1603340847884836900),(1654,29319919527921814218211350),(1655,436899197472735254),(1656,14020966698481915109408),(1657,69827109437502),(1659,66526292500535),(1660,125352446664771),(1661,1002839634482497711011386245124),(1662,66524614680626),(1663,1387141674270367764),(1664,4685909874124798509078),(1665,1585320401323032605),(1666,41409103905561662242078740),(1667,66524144730132),(1668,186923486978115),(1669,153935184896022),(1670,1261061226339942420),(1671,1441187618577842208),(1672,1531277205324726301),(1673,103670074941846170930438166),(1674,15385134050509878386741),(1675,544991086826258468),(1676,1585329197751713809),(1677,69827109306423),(1678,3579082729299630071830),(1679,3579082729299630284829),(1680,170437120548914),(1681,170432825581621),(1682,991299),(1683,544997684097597508),(1684,66527702065219),(1685,75564874335441879278264467),(1687,1711427238203236405),(1688,3539065),(1689,188022327369750),(1690,9445881516150522241214),(1691,69827109085234),(1692,62871263855893024783581320),(1693,238048629940274),(1694,170428463505461),(1695,1878054376632254493),(1696,238052790689845),(1697,1121499673456427141),(1698,10330541490440828493839),(1699,193520556818524),(1700,1121499673456427156),(1701,572023680713678910),(1702,58337644489923968843964578),(1703,175926223028284),(1704,175926223011895),(1705,9003042531802678108308),(1707,1711434936193916973),(1708,11437553318590417354774),(1710,1107989974488637606),(1713,7932955736241568268438),(1714,1040432131183288470),(1715,1387176309222187044),(1716,1031424932129874068),(1717,77077322904560024413290653),(1718,10330568541177865740320),(1719,66522399817748),(1720,1040435979809603750),(1721,1603343596529418276),(1723,4685959436814605000736),(1724,108209708004949294739537926),(1725,4685968444013859741728),(1727,103374594981762692249214998),(1728,1860038328989499447),(1729,792726454291046533),(1730,1878051625705553965),(1731,29319919505400517210931222),(1732,66522601144340),(1733,4501442454830394376221),(1734,9076838520244908998825),(1735,9076667379610442653865),(1737,12987016787981436035104),(1738,1153027620231053373),(1739,544968543817842724),(1740,1441221704109490208),(1741,12987079838376689066049),(1742,436895897126084628),(1743,544982288719904821),(1744,11363649242107861958661),(1746,1261055728110698504),(1747,1324087980348203017),(1748,1540282755446358035),(1749,9482770500696165826656),(1750,1396163716931960851),(1751,1878068120527716429),(1752,1540285504695230486),(1753,544997684231839780),(1754,9371909826291673301024),(1755,14021128839615788580900),(1756,1080973868241920017),(1757,186923084324932),(1760,1720444884026613847),(1761,1720563082667606103),(1762,188022595969106),(1763,115457101791187840623108118),(1764,2576128491667288936085707345477676),(1766,153935990145032),(1767,153937466892296),(1768,1585320401457225760),(1769,30830043577577798159613956),(1770,210015244525630),(1771,15089936610131060293671),(1772,262463237744553761983627837444),(1773,1747451633954234372),(1774,2435051291319650533380),(1775,32038674285319895036256262),(1776,314466089824205014045408100372),(1777,3468379745757912367124),(1778,1008926177124515936),(1779,262470492037476332790507159556),(1780,13909417055807471452239),(1781,423386199433420820),(1783,119687567288493311217205314),(1784,13503521126143398363185),(1786,1585320401457291329),(1787,188025011888210),(1789,7748194942240954458372908090081324),(1791,1950106471568433205),(1794,262474119257666047147430658054),(1798,1720444884228038718),(1799,81921736704022),(1800,1261054628464869384),(1801,207259418394632),(1802,2292182188181057955849465059819566),(1803,9408965514403885097150),(1805,208914457813083),(1806,69827109068848),(1807,2150170653798360943369593620054020),(1808,32038674276312695781498884),(1809,208914457780309),(1810,544988885588361264),(1811,1697904892972613687),(1813,175930383802416),(1814,83021248331796),(1815,193520556818517),(1816,1010265461698437987236542169120),(1818,2292182188181463694134998152306694),(1819,1107989974220185766),(1820,1315079681447600149),(1821,7221260808527661146303136950288428),(1822,1603336999258267693),(1823,2251609936497372893390938420232236),(1824,15089914069593136472110),(1825,1842020080779714564),(1826,53332018733109),(1827,2150158270771006118245676865765422),(1828,544971292596895776),(1829,208914457518133),(1830,2150158270771006118243477641109550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722680,get4 s2722680 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722680 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xadc4bc81b50a09 0x1a5c4a785aa97ef 0x226c2fc879b0f1e 0x31c25988c3016e) (w 0x3943e240b7829e 0x53c05b88c3018e 0x2de0a788c30392 0x334a063cc950ff9)) (q (w 0x1820a7c06104de 0x200c127406193ea 0x234a0e4c8571096 0x281c40240b7816e) (w 0xd922d5c1a7034a 0x181c38947c597fa 0x281e0198a72900b 0x16a2539c05703e1))) (q (q (w 0xd1c1084cd38b06 0x33d614a8d64868f 0x34b619582571379 0x4446aac2370339) (w 0x137c05b4d5b9b5a 0x390c1f983c4816f 0x38c27f8bad1ba2 0x357e1c384cb023e)) (q (w 0x234a6b0c1dd1ae1 0x193c4e540b7816e 0xd1e1a5834691a7 0x272e06a80e30cc5) (w 0xaaa6b2c5870c55 0x37c41b04d75843e 0x193c52643618c56 0x35f62c385a8949b)))) (q (q (q (w 0x6ca6c8c9030e1d 0x305c5d04da38436 0x77429689169743 0x305e2ac8557039a) (w 0x114c48680cf1aa5 0x177c4864d539872 0x157a61ccc391aa6 0x25542aa861b089a)) (q (w 0x156c38b82871872 0x1e444ca89450ab2 0x21742fc8435107e 0x35ac4804c39816e) (w 0x186c25a84a90fea 0x224c2ad881b0aaa 0x17e43c889551872 0x2cfc494885d107e))) (q (q (w 0xc8c5d04b3f816e 0x24a4526862b1242 0x224c4808b47032a 0x1fd417a83030952) (w 0x15545c1861d0c36 0x305c2ab855b1036 0xa2443c883f1402 0x15642ad8717050e)) (q (w 0x1e3c4b787970efe 0x17e43c8899512aa 0x2de05b8435167e 0x2d44584826715d9) (w 0x12d41868b288ab3 0xa543df4b299706 0x200c51b88248f7f 0x37c3fd4b3f8346))))) (q (q (q (q (w 0x84406482f29743 0x24dc2e181b51182 0x76c18b89e7056e 0x26a416082d703b2) (w 0x26a614a89310bde 0x76416b835311b1 0x176c15d847f062e 0x2dc14a89a90bd2)) (q (w 0x30e623f8850982f 0x36b605b8d5390c6 0x2dc59f8c171aa5 0x36f656289089aa7) (w 0xc5c0ec82d706a6 0x26a42f485db0576 0x116c6a982ef052a 0x27d26dfc0b7167e))) (q (q (w 0x17bc16b81f1044a 0x37b605b8ba09b97 0x176c2f481eb0f7d 0xd640678ded146e) (w 0x37c606f87fc9bdb 0x37b4177cdad05dd 0x36b606784df1b7e 0x10d46f6c10916e5)) (q (w 0x3f421a8b729be7 0x24f46af846096e7 0x357e21a8a430ea2 0x305c484818d1b0d) (w 0x2d9416b80fd06a6 0x176c15d831703b2 0x2dc21a89a90bd2 0x32c1c84c17852a)))) (q (q (q (w 0x774065c50b0bb2 0x2cdc4fa8b8105ae 0x2a740dd8df10f8e 0x2e842f485db146e) (w 0x2dc14a8d69182e 0x354a2ecc359019e 0x253c6054d53819e 0x634605cc630e92)) (q (w 0x37cc2ec8d5310ae 0x2dc0678b3f1b5a 0x36b46f985d914c6 0x176605b80cf167e) (w 0x76c1088d2b0239 0x24e419182d703b2 0x3f449e8a430f72 0x25e42e181b50a0a))) (q (q (w 0x116c18d89e7056e 0x22645d08d2b852a 0x18b26a9c4df019e 0x24f41918a430f72) (w 0x76430280fd05ae 0x189418d831716ba 0x2d726d6c2950576 0x37c614a8a9d0a0a)) (q (w 0xc8c3f18d4d05ad 0x181430f8939096a 0x25543dc82f5052a 0x3f449e87371486) (w 0x176c15d8dad1be2 0xa5426f8d530bd2 0x353631280cf167e 0x354e0ca864d0ab1)))))) (q (q (q (q (q (w 0x8ec6fcc2210c25 0x187c30d82e11bfb 0x181425489391342 0x215c6af87ab0f72) (w 0x212c09d84df1aa6 0x2cfc6a6886314c6 0x26a45d04d4d819e 0x164444d4e01819e)) (q (w 0x1f8a2c8c13b0636 0x363c5454e0381be 0xaec2c88e031b1f 0xa5470085e90bb6) (w 0x13346054e01819e 0x19040e4855902d2 0x218c531884b10ca 0x2cfc2ec8d4d1c02))) (q (q (w 0x29fa0e4c0b7019e 0x114a2ecc6050612 0x29fe4ca89451c76 0xd942d482fb03dd) (w 0x1a9c53f86f30ef6 0x14242b384b3144e 0x16a41cb81ee94ff 0xbec3ae877f0a2e)) (q (w 0x29fc2288b850e5e 0x159c21a84dd09ae 0x16042014c0b8a12 0x29fc20b83a9012e) (w 0x2c1c49e84a10e76 0x235c29f891d1816 0x1f94138892d0fae 0x5d40f8891304a6)))) (q (q (q (w 0x27d410981b50386 0x3f402b832306a2 0x23040ed82db05ae 0x10d44d480ed01e6) (w 0x209445f82950392 0x2dc6f989310bde 0x8c1d6800a812f 0x1194311812f07d6)) (q (w 0x253c3d581490296 0x1ca44fc84d70d3a 0x2bd455c8b070e66 0x1424005c435096a) (w 0x244c45f82c3123a 0x9c607e80b71ad2 0x6d46e584b51a09 0x9c40ee8d7113ea))) (q (q (w 0x209414a843501fa 0x2a1f5c2f5016e 0x33d448e85090212 0x22fc16182f507d6) (w 0xfae05b8d691226 0x2cdc4fa8d8d04e1 0xfac15b81b50612 0x6042f78825052a)) (q (w 0x3ea138c0b70ff6 0x11241f5c0c315f6 0x268a20bc45b0807 0x2bd400589f90b66) (w 0x22fc21a82f5096a 0x2a3f2c109016e 0x143c48985090612 0x33d448e81090fca))))) (q (q (q (q (w 0x1fec0c08271082e 0x22fc6f98931012e 0x2e0e482c3016e 0x25e0c684a91bc1) (w 0xb5c1208a730239 0x17a414a831703b2 0x22f41c98a7084e3 0x37c407680f306ae)) (q (w 0x2d9416d81a503b6 0xa543128b731722 0x2c2ed85e906b2 0x2cfc6df8c168727) (w 0xad41384417816e 0x153c46c427181da 0x47415acb8113ea 0x116c1388a3f036a))) (q (q (w 0x1f9622d8ae701da 0x1d0451f81b5166d 0xb6c0d281db062e 0x3b407987e516ca) (w 0x17a414a8393082e 0xd6456b43938016 0x2c1c985db052a 0x7744e280ca882f)) (q (w 0x2e0416b80cb83b2 0x28dc15d81bb082e 0x176c2f482951ad2 0x116c22483eb0016) (w 0xd5c55944178726 0xd6420b8207041a 0x105e312800b0bd2 0x25c3f7847f0fd1)))) (q (q (q (w 0x2e4419184350bb2 0xe4c00581c9082e 0x17a42ed87be812f 0xaec6b485e90196) (w 0x28dc0dd82950bb6 0x2dc59f8a9d056a 0x3ea065c5db052a 0x100c06542b58892)) (q (w 0x2c1c9809706b2 0x30c5be440388b6 0x1fbc2668d86882f 0x4240ba87e908fe) (w 0x29a431145d9886a 0x12d457a89f90f56 0x15142a784350bb2 0x1d022ecc2f50a96))) (q (q (w 0x142c030821105e2 0x1c4451f850f036a 0x6940ed8ad70bb2 0x33d45c88b6505b6) (w 0x176c1c980970806 0x7241ac800b0bd2 0x137c695400b852a 0xb5a04bc8251352)) (q (w 0x7b614a85c103da 0xa0467583431c69 0xd1c6b8891d13ca 0x7b415c81ab036a) (w 0x249c46b854d125a 0x290c4a287690f72 0x137c49e87370e76 0x10c0ed8b471262))))))) (q (q (q (q (q (q (w 0x3f404b80ed1182 0x24dc41282950586 0x2dc18d850f1226 0x7b614a8bf6812f) (w 0x1c04140c1b5068d 0x23040ed82db05aa 0x24dc04b81ed01da 0x2dc41288990636)) (q (w 0x137c6d64097852a 0xa5459f82bb0b22 0x24f2178c5db0bd2 0xc8c11fc4df047e) (w 0xe4e07e87271702 0xe4c1a38b810239 0x28fc3f281b508b6 0x3cc076845b04e2))) (q (q (w 0xe4e638880684e3 0x76c51f82810e4d 0x2e445b282db062e 0x3b4079839304e2) (w 0x25c2f485db05e2 0x2c14a80b70276 0x18145a38930812f 0xbd4545861f03b2)) (q (w 0x7b2138c825052a 0x84446082f30192 0xd1c16b81d903b6 0x25e42e181b50376) (w 0x1eac13889e7056e 0xa5425a8af513f2 0x2bec46041ed904a 0x116c22480c3082e)))) (q (q (q (w 0x2dc44c87fb03da 0xd1c4f94271886a 0xbc618c8a8b0503 0xc8c394896f0c71) (w 0x10d42e082c115ea 0x23021c9cb751262 0x8440ed82f3018a 0xd1c2e589f305aa)) (q (w 0x281453781b50a0a 0x7b413882f10726 0x10d441288990ff6 0x221a062c295016e) (w 0x12ac44681ed88fe 0x3f406584df160e 0x116c22483eb0fc6 0xd1c65040cb818a))) (q (q (w 0xa546a48a9d1516 0x363a138c5db0bd2 0x1c4415a42f1852a 0x32c13880c305e2) (w 0x1c12065c0c50bd2 0x32c00d801101f6 0x32e06285db0892 0x221c23f8c491119)) (q (w 0x12d457a89950e96 0x9c606287e3086a 0xbc428281b5147d 0x32c16d81a504e2) (w 0x2c04b80c50bd2 0x215a005c1c9052a 0x2c1c25480979872 0x42405b886305de))))) (q (q (q (q (w 0x3122005c00b0392 0x31622889950e96 0x25ec59840cb8952 0x9c64bb887e8393) (w 0x235a15ac00b016e 0x2aac4ae42ef816e 0xfae21a84530727 0x253c6c0865f14bd)) (q (w 0x1bc437980e30dba 0x43c21a8d5116f6 0x3812201c175065a 0x1a3402186dd1452) (w 0x258446084b30736 0x3b45dc83eb12ba 0x135c26e810f019e 0x74c0128dd887d7))) (q (q (w 0x4446e781250462 0x1b9434b83670b26 0x43c67587610df6 0x247220bc175065a) (w 0x159c05b84170a7e 0x33c1f58dea882f 0x24b420b81ab056e 0xbec18389370a9a)) (q (w 0xcb40ba840305ea 0x1cd46b5889905de 0x24c4005882510fe 0x25d2177c0b7056a) (w 0x5dc65b43eb99ba 0x4542c8c4cd082f 0x10d417789070952 0xbbe05b800b10fe)))) (q (q (q (w 0x172e0c08ab515e9 0x2e8457a81810725 0xe4e05b87fb086a 0x6c41cb88ab0d51) (w 0x16cc71e85190a2e 0x24b42b38ad30c46 0x1d743d588d70a9a 0x2ae4035872f13f2)) (q (w 0x2e843eb8af5160e 0x335c0b48197022a 0x1cd421a83931132 0x24c4005882510fe) (w 0xbbc3fd84b5056a 0x347c48342b5816e 0xbbc3fd84b5056a 0x2c05b887f086a))) (q (q (w 0xbbe0c587d6856b 0xe4e2668435082d 0x265434a8a4311e9 0x235a20bc6df0dc6) (w 0x176605b89130a8e 0x17621c9c4a90725 0x15fc59342b5856a 0x1c060c883768bb3)) (q (w 0x2b4a388c97711b1 0x2c436473b9512 0x25bc706476992ee 0x146a3f2c7a10f7f) (w 0xdb461949799922 0xaf466b85d30a06 0xdb62ed8705056e 0x25ee15b82f50805)))))) (q (q (q (q (q (w 0x229e26088a70c61 0x2c1c39b86170e2d 0x174c14b88a7127a 0x100c17a82b9050e) (w 0x10d4443897b019e 0x2bd2201c10f0e6a 0xc6c3f484b50cda 0x79c6c148a785ea)) (q (w 0x271c07d834f001a 0xa5c14c85031866 0xae466b8d6b0ba6 0xdb406788a718d6) (w 0x233c53485090806 0x10d422488d90c7e 0x14f42ed886d0a96 0xad40058769119a))) (q (q (w 0x3ee22d84490902 0x2c2f1871110d9 0x35f207dc2b501f6 0xe5c4bc436d97ca) (w 0x272c32d83c5144e 0x1142201c0d501c6 0xea470d840308be 0x1ea44ba893d06de)) (q (w 0x1a5c4a78a0113f2 0x1d843ab875f0eba 0x14f4467850919d6 0x10d4436810f14d2) (w 0x6ac15a800b0e6a 0xad42a588cd01f6 0xdbe10a85a881f7 0x3ee15a854501f5)))) (q (q (q (w 0x30ea201c75719d5 0x140e306828f1962 0x842388c5b70c55 0xaec15b8297036a) (w 0x3ea453c3170ed3 0x4a207dc2b50a9e 0xea44c642b58ffe 0x2ada4bcc4c90826)) (q (w 0x744296497b8952 0x15b470a49a38b06 0x271607d88509353 0x271405b847f10c5) (w 0xe4c42b49c581f6 0x3ec424810f138a 0x1246e9400b8016 0xe4e0ca855881f7))) (q (q (w 0x235a4e2c17f156d 0x38124f2c0b70a9a 0x24f423284db0096 0x10d43478737024e) (w 0x39422f8a6a9453 0x26943bf84651206 0x1e9c3d48697129e 0x10d459887ad0f42)) (q (w 0x2dc45f83030ace 0x240c22f4a5f8016 0x1dfc34a89f908ca 0x1b4436b86d9129e) (w 0x394535845f855a 0xc0c45f8a5f0b6e 0x2dc21a800b0ace 0x297e05b892d0212))))) (q (q (q (q (w 0x14c06c80e91b21 0xb3415684650a12 0x19bc4a787850efe 0x1eb43d087a90dca) (w 0xa242b384351662 0x1e160ba812481b3 0x117a538c7ad0d2e 0x10d45388ca70b6e)) (q (w 0x2c53580e50606 0xf142c485a888bf 0x6b40cd8e4304ae 0x1b6c337877f035e) (w 0x162608687ad0f52 0x2dc48989e514bd 0x192423f88d48db7 0x29ce072800a94bf))) (q (q (w 0x2a34250858914e1 0x26945e68a731502 0xc0c21a8b310f4e 0x31a22c4c00b0ace) (w 0x1abc48f8a719206 0x28043bf853f144e 0xe6c46c865b0cb2 0x40c08686d10dae)) (q (w 0x117c15689f1021e 0x181446180e514d6 0x159c2c485b70b66 0xc0c31f843514be) (w 0x1b3a2c4c6db0016 0x2452367c4db0752 0x25aa36bc63f1be6 0x1b5a20bc10f082e)))) (q (q (q (w 0x22522c4c6db0b12 0x37ac5bd84dd064e 0x117c2b786d782ea 0x39418180b7117e) (w 0x2c53584a10966 0x42436b46db81fa 0x1b6c0308213117e 0x39453584b30942)) (q (w 0x37cc4988643125a 0x2c05b8303104a 0x10d46f6893080c3 0x1b6e4b382ac8daf) (w 0x253c34a89f911e9 0x2534368c6d10db2 0x45418188bf01ca 0x2c05b806110fe))) (q (q (w 0x2362030c5890a1a 0x162631f847f1be6 0x18236cc0331729 0x391448340618b12) (w 0x1626030800b016e 0x1d4444ac4cd149d 0x339c5b448f58f56 0x293e6f6890893e3)) (q (w 0x159c22fc10908bd 0x10d4527863d120a 0x23f403085891152 0x6ac675406180c2) (w 0x2c72280608c7b 0x2752030c5890a8a 0x18a449383430b0a 0x25543dc8ad50c72)))))))) (q (q (q (q (q (q (q (w 0x1cdc52184b30942 0x39426f893d160e 0x36436845898c0a 0x275206cc0e5129a) (w 0x1b3c368c4b30942 0x10d42b385091502 0x1814361857f0c0a 0x293e1868b0c8d87)) (q (w 0x114a52fc1090b11 0x1c5c53a8a738a26 0x128451489eb132a 0x159c3618a810966) (w 0xbf414480e5086a 0x181408780d90616 0x24b452f893081b3 0x22fc44c864f0c8e))) (q (q (w 0x297a361c00b016e 0x192444b889b1106 0x2c361864d0c7e 0x297c482463f80c2) (w 0x2234320864b1212 0x2dc31f89071152 0x312030c0610016 0x316254843501ca)) (q (w 0x2a0231fc76d0ae9 0x10d430286e10b46 0x25bc3a584f90952 0x10d42288729132a) (w 0x1402324c4cb0952 0x32a325c18b083a 0x31400546c3886a 0xdc46ae406180c2)))) (q (q (q (w 0x196c5194371938e 0x1b5e05b86d69453 0x12c042841f0151 0x1c8448c87d7009a) (w 0x2e340c9865b0cf6 0x11942148a270d72 0x259c14684c109ba 0x1a0415982ad0066)) (q (w 0x12844f58b95129e 0x1a3434984990966 0x5d40928ab70d1e 0x116c22485cb0ff6) (w 0x39418188bf086a 0x2c08485a1120e 0x259a026c0b70dae 0x253c4ea82ad09ba))) (q (q (w 0xc9c198825d13d6 0x2dec55f868f0d1a 0x12840848175024a 0x1344968a6b0966) (w 0x22640728303117e 0x2264722800b016e 0x1f5a026c0b70016 0x5ac55b408582e6)) (q (w 0x24c2054c7fb096a 0x64e08488bf0b12 0x2adc399815d1bfd 0x39421a8451160e) (w 0x93a214c109083f 0x39421a80a9104a 0x2dc49681930212 0x1364f2800b009a))))) (q (q (q (q (w 0x39402680cb120d 0x13605b800b086a 0x11fc43640a98a96 0x2354534845e8197) (w 0x11fc2a280a9113a 0x13423f8887009a 0x25ac0ae893c8327 0x153c465445f9ada)) (q (w 0x16260058e45009a 0x3942c486c31119 0x10a20c9c1930016 0x1ac46f744298952) (w 0x385c2058c328b13 0x102e13782670692 0x1a5c372810f08bd 0x117e394894f0e66))) (q (q (w 0x2b241a6840b1679 0x293c59488d90c06 0x102e4068d530fd2 0x36646a889d01b1) (w 0x102e21a853d0815 0x117c1278b830fd1 0x102c43680d911b2 0x10d4465880d14d2)) (q (w 0x1340c980610016 0x1342a780a90a1a 0x2332030c00b018a 0x21ca054c8fd08fe) (w 0x151405440cb8196 0x2c0628061009a 0xeb41d48de6809b 0x2a60e98dd880c3)))) (q (q (q (w 0x22ca062c6a50ce9 0x10d422984510736 0x74c1d68a5a81b3 0x102e12b85a88327) (w 0x311a229c2611981 0x281c159445f864a 0x172e4f58995172a 0x13fa33dc1090f09)) (q (w 0x64a340c5a70e9e 0x5ac65e4193822e 0xb52349c10909be 0x298c55246c38496) (w 0x9142cf46d78fbe 0xe1c1c28990848b 0x4c00c871e8e43 0x368c4a6474f803a))) (q (q (w 0x2c84675478594ea 0x1e9612b87a4904b 0x7ba459cd810d19 0x13ac22241ef8b02) (w 0x22de14a88b6888b 0x31924c8c3e51829 0xe245a249e5832a 0x293e21d8dc4940f)) (q (w 0x2dda52fc38519a1 0xe1c3874a758bde 0x23961c388e48e1f 0x2832526c1951499) (w 0x1c144534a0d8c8a 0x29fe2698d18914f 0x29923b4cc6b0ed1 0xe145c64a65896a)))))) (q (q (q (q (q (w 0x2a361c38e049513 0x1824d4c5551351 0x155c0f74061870e 0x2aae0028d5a83df) (w 0x2392281c3390a05 0xc3456848e58096 0x1a4e06f8692956b 0x14ba2c8c1090b21)) (q (w 0x604092476b8ed6 0x2b9e06f87dc95a3 0x43c1f585bb14b5 0x2c3606f87da87d7) (w 0xad2511c1091445 0x1bd436e894f0d22 0x95c36042b58de2 0x2440a9469184ba))) (q (q (w 0x14602881248123 0x13fc47283f301b1 0x1d440958a391826 0x1a5c4ca894f12de) (w 0x1e3c3cc8103094e 0x32f44cb879b0f22 0x10d40c685fd1362 0x49206cc4cb0e42)) (q (w 0x64458442dd85ba 0x1c8660c812a8deb 0xd9a472c3fb1c7d 0x1c3a3d2c3630f4a) (w 0x8542d649b187f2 0x9041084b21843e 0xbe418286be8483 0x10ec305849485f3)))) (q (q (q (w 0xa428d430589aa 0x2c9e14582ac892b 0xc8c29985d51ae1 0x269c4a183a70afa) (w 0x253c4b7846308ce 0x2ccc2304b298be6 0x118631789430afa 0x1abc21e885f0d0d)) (q (w 0x86c170819d1ba6 0x33fc11b80270ffe 0x253c4b582cd1b4a 0x1e3c37286970cde) (w 0xa244e485fd0f36 0x2cce08782c30e6a 0xc04159821506d1 0xb340298466966f))) (q (q (w 0x20544474b3d822e 0x6344424b3f9226 0x2d9640a882c968b 0x28e25b9c17710ad) (w 0x13ba51cc3870712 0x118a1e5c3c70796 0x2dde26a84ef8876 0x310257bc43d15ed)) (q (w 0x15945854b7d8d82 0x49454a8cfe9617 0x27ac4a786da952b 0x1b6e092868f0d1a) (w 0x2e362e685d705ad 0x35fa5c8c1ab1801 0x1e6c3c786e5129e 0x6d415c4bf78bfe))))) (q (q (q (q (w 0xd5636e83549817 0x2ee14880bb02c9 0x1daa0b2c5e90bc9 0x16f452d82cd0b72) (w 0x42436d43eb87d6 0xfae08783ea8bcb 0x389c57483231969 0x19ea3b5c10f0f1e)) (q (w 0x119a459c32d1166 0x1e3c3b5894f0982 0x12bc280476b821e 0x25943d88a0e895f) (w 0x25961a087b1822a 0x2572507c509180d 0x97422f4a5b8306 0x12ba60ac36906c6))) (q (q (w 0xea44c044af8832 0x8ec21f4c178b02 0x16d44a1843f8c52 0x1e2413c81f09287) (w 0x13ec24f8b989833 0x15fc6e04c3389fe 0x30ee1a1862e9873 0x198a17cc2f91829)) (q (w 0x1aca620c0e101a6 0xa8c6754c478e1a 0x16e422e852a98cb 0x1cc03c874298d3) (w 0x2b340d7849498d7 0x9c014851e892b 0x259626f896498e3 0x119a648c0dd1b11)))) (q (q (q (w 0x36a2650c10d075a 0x2eec17c4cb1887a 0x22ea17cc18115a2 0xeb4574438b8716) (w 0xb1c2984bbb821a 0x4a2163ca0115d2 0x17cc71b453182d6 0xc8c6b84cb583ba)) (q (w 0x101e203859e997b 0x329a660caed06f1 0x2342668c79112aa 0x362266ec8f308ee) (w 0x329c4494ce782ee 0x347e23988d09a0b 0x12a4471846f11a1 0x17f43c8895517ba))) (q (q (w 0x347e4798d1f1202 0x24925b0c0f916c1 0x217266ecd1f19ba 0x1bec3ce4d059a0a) (w 0x347e65383030f5a 0x34ae0ae81630249 0x26826a6c1e906f1 0x3940924d53930a)) (q (w 0x76413d8cc09ab7 0x13f626884fc9983 0x27c20d0c1a10599 0x2e0a4f8c33f03a2) (w 0x30324f7c0e713de 0x4143314b839656 0x172a6aec3c501fe 0x17222e5c5bd051a))))))) (q (q (q (q (q (q (w 0x251460645c98b82 0x35b670985fe9ad7 0x1462fe817300a1 0xe326bec3431ac9) (w 0x4926bfc11b0232 0xfaa6c1c129004a 0x37221f5c1d3075a 0x164a6c3c30705f6)) (q (w 0x1140248bf90d3e 0x33c45fd86ba808b 0x26e206809a8d3f 0x49409580471805) (w 0xa45034bf99946 0x4ac22b8451008e 0x12c2974a07824a 0x306c094852f8092))) (q (q (w 0x95412b84229837 0x17f44f48bf484ab 0x1246ec49e9937a 0xb3c6c18129051e) (w 0x2ea434b89e90596 0x36362fe879b0dca 0x2d9a5e0c9851781 0x309a5b3c32f0c0a)) (q (w 0x266e4cd87a71656 0x1bc2595c0b71115 0x11fc4634c5398a6 0xdea6c8c8dd1b1f) (w 0x4726d1c19515da 0xc0c6cb411d8186 0x4400d871a9b2f 0x178415f4da9802e)))) (q (q (q (w 0x36fe1f48a3c9b5b 0x1c6a6e0c3091109 0xfe44ea4dc58a8e 0x102420785d09b93) (w 0x329422844098bda 0x4242668bf6881f 0xc8c10089fd0ea6 0x1746008801b002e)) (q (w 0xbd4401801f1b59 0x6345a285af1b82 0x17e43cd86fb0ba2 0x69c00d80b70e4a) (w 0xc8c0d180170022 0x1a1c36382628ba3 0xbf42d685a7046a 0x1b2c1314dad8ace))) (q (q (w 0x200c00f82be84c7 0x14b4646852a8d97 0xc6c586880e991b 0x69c15e82b70bc2) (w 0xe72586c0cf0346 0x12a425686c10e0e 0xc44aa86230b8e 0x266c119825d0f22)) (q (w 0x6345a287950c02 0x230440d8b0d0e4e 0x159c00b801b0022 0x33c0d188031902) (w 0x1c9e6f78b408b8f 0x1c1c37e88111c86 0x12b42dc839d08de 0x2024596851f0a32))))) (q (q (q (q (w 0x44392880d1036 0x2c364a280170036 0x204437e810d0e4d 0x12b44c8846f073a) (w 0x266c59886230b6a 0x1e444aa8b0d054e 0x38406987250c02 0x20242b385c701ca)) (q (w 0x44460880d1036 0x31e22e3c0170036 0x158c1e28727893a 0x253c59184331266) (w 0x1e3c1ed83ef12aa 0x17f42b285790f22 0xe8440887730a42 0x1c9423785350bba))) (q (q (w 0x80407280e101a6 0x68c00b80110036 0x33c40d88090352 0x17443298632961b) (w 0x1f6c41385cd0636 0x180c302859f1646 0x18741e383ef0962 0x14842b285790c46)) (q (w 0x80423783a11022 0x230427882070352 0x14d400b801b0022 0x69c2ef82bf05ea) (w 0x27fc39542018346 0x2554100880f0952 0xafc17a86010f22 0x205c58688030bbe)))) (q (q (q (w 0x69c2d080cf0b8e 0x230440681a90346 0x6a600b801b0022 0x8062db86170fcd) (w 0x2a0a103cdc51019 0x17f43c8899512aa 0x4410388168743 0x209a103c0170036)) (q (w 0x1dcc2d582d50f3e 0x4400d875319ea 0x16ba1f7c1a5002e 0xfbc6b187870646) (w 0x40c08087470ea6 0x11c63884531bba 0x1dfc092812b01fa 0x1bec34b894512de))) (q (q (w 0x1e6c3c8878f0f2e 0x6940d3818d0c02 0x6a410385671012 0x5c00d80111182) (w 0x68c60c43ef9b52 0x5c00d8011034a 0x19c1f788071b52 0xfbc0c58d8887df)) (q (w 0x4446081a901fe 0x3fc6b680170036 0x6c00888c10352 0x14fc40c4521802e) (w 0x3774024804b16e2 0x20246c481270316 0x28043cd8697101a 0x2eaa29ac6010f1e)))))) (q (q (q (q (q (w 0x192c27f85a7093a 0x198c1f7841d06be 0x206c40480470242 0x1e5c3bf87990ea2) (w 0x36a429085350c02 0x23040d482070ace 0x48600b801b0022 0x4841f7c1770255)) (q (w 0x6a4300879b0d2e 0x5c00d80111182 0x251463883ee8243 0x4843cd87910d2e) (w 0x6a410385670c02 0x5c008801b1182 0x20342a788008243 0x16cc46241218242))) (q (q (w 0x25145728da08353 0x204a103c1af13d6 0x4438f812108fe 0x16a21f7c01b002e) (w 0x159c2bf86050392 0xc0c18486ca8393 0x68c00b81a705ea 0x14d6237871e8a43)) (q (w 0x204c2bcc4730e3d 0x266a2e3c7470242 0x32945b545d18ace 0x113431146cb896a) (w 0x9840c483688f3f 0x1f6e239880c8313 0x2032462c3231a9d 0x204c05b872508f2)))) (q (q (q (w 0x441f788c10242 0x442e380170036 0x1e6a090c0170036 0x128430f43ef9a82) (w 0x266e2bc8de48b8f 0x31d24ffc4770e3d 0x3946c44a839762 0x354071866095cb)) (q (w 0xa545458d48961b 0x1c6c29f871e968b 0xb5c6a68a6e96d7 0x32325d5c29505e2) (w 0x31d638a8c198e06 0x2b4a63cc2f10a1d 0x37142434c818b6a 0x266c27889ff0a6a))) (q (q (w 0x4841e483d5079e 0xbd415b87868a6b 0x188c0d582a7019e 0x1c942548bd70742) (w 0x37942b3874f08de 0xf241ea83cf0af2 0x1c743c889550242 0x17f44ff88c10a6a)) (q (w 0x1cba29ac9ff1182 0x6a62288a810352 0x49460d81031bb9 0x5dc081c5090e42) (w 0x1a5c6f28383013e 0x81c3c78a010f36 0x14fc3b985ff0f22 0x31142b3871b0e9e))))) (q (q (q (q (w 0xf541e483cf0a6a 0x27524cdc8c10242 0x96412f89ff8992 0xd7c2d684ff093a) (w 0x97e0c5841d0c96 0x8d4256849d13fd 0x169c2d68c8709fe 0x3774069810293ff)) (q (w 0x303460d84950172 0x106429f87730a12 0x28044a2879b0d2e 0x2554725825f0f1e) (w 0x1d443cb877f0f22 0x31142b385ff0f32 0x1d3c37783830a6a 0x4841e483cf07aa))) (q (q (w 0x30844ff40b98e36 0xe0c37780b90b5a 0x1dfc3cc8751128a 0x1e444aa8e4b0f2e) (w 0x14d462285670bfe 0x4841ea83c9079e 0xc2c0d68d668173 0x36b4155410395aa)) (q (w 0x2cb428c84f70b76 0x255408189450ace 0x13d408f8b408207 0x2cc431185b50402) (w 0x17fc3c889550ace 0x27fc153899a93ff 0x1e2405c818d0206 0x1d443bf8e4b04be)))) (q (q (q (w 0x1e5c2b3866f12aa 0x17fc3cd87910f32 0x11f423c88c11bca 0x14d462283830dde) (w 0xf241e783d50e9e 0x151c38e84490242 0xf241e783d50e9e 0x13205cc71b0242)) (q (w 0xf5429a8c450dde 0x1c6c09083c9079e 0x1d3a05cc0b90e4a 0xf241e783d50a9e) (w 0x7c22c41038242 0x97e2f084990962 0x1d4c35189a30d09 0x38f417a8a6f0362))) (q (q (w 0x188c0d586090066 0x2cb45698c0d0a12 0x14fc38e87730ace 0x2554500825f0a8e) (w 0x37943c8878f128a 0x1d3c1c884790bf2 0x230400587250bc2 0x14d4622838d0206)) (q (w 0x4841ea83c9079e 0x1c6c05c87870dde 0x2e62db8b388017 0x40e18680dd0fce) (w 0xbfc187836d13a9 0x119212fc4b7094a 0xd3c19043838b6a 0x1872190c2eb03fe))))))))) (q (q (q (q (q (q (q (q (w 0xe3636089a9061e 0xa545ba805f168d 0x37a412f8b308723 0x25542b386050ce2) (w 0x1dfc3c7896f0f22 0x34c32c425f8f2e 0x14241dd87c4879f 0x1e3c500879b0df6)) (q (w 0x4444b5868887ab 0x388229ac2c30e6a 0x221417488a3042a 0xc00483d50f2a) (w 0x17fc3c889450a12 0xb940018e2085d3 0x14241dd8c8885cb 0xb9430a851887ab))) (q (q (w 0x12441748e3d07aa 0x34c05e871710be 0x1e6c37d85091b12 0x1e3c5008791128a) (w 0x31403640bd8bfe 0xe00280030362 0x2a002c7670479 0x1792062cc730026)) (q (w 0x16f44e0423d81ca 0xac636a82b10b6e 0xb964f589550731 0xba621a830d13dd) (w 0xe66555858915ed 0x1246475847d11b1 0x12b428045899262 0x2d420280aa8bcb)))) (q (q (q (w 0x9ac57644058322 0x18562db8b3084d7 0x1d7433787a90556 0x1b562b38ceb0ec2) (w 0x2452377c0d31ba5 0x2e5a392c92f1b6e 0xc2c64d474f8232 0x247c2848d168ea7)) (q (w 0x1dce23788d88ec3 0x24ba3b0c7611229 0x1dcc47547879b66 0x88410c87948ee7) (w 0x276c0ed87408433 0x1f1632784008f13 0x1e1a451cca91891 0xd1c65a891f1082))) (q (q (w 0x209c0de81b5122a 0x3445f7499b8356 0x16244cd88469383 0x228e45185fc9337) (w 0x53606180c90299 0xaca4f7c537108d 0x16a4ffc0dd061a 0x88c11480ab080a)) (q (w 0x29e40e3405b83fe 0x5cc3ec805b068e 0x49c0b4806715f6 0x1a5c07e88271b12) (w 0x1e6c33789ff0ffa 0x16e0d588650bfe 0x173425e809108b1 0x7a413d83710ca2))))) (q (q (q (q (w 0xd1c2ac837704f2 0xd7c03089488123 0x6540c889090fb2 0x27bc48f809102d2) (w 0x209c0e581c70bba 0x1e643a885f71252 0x1e6c33789ff0ffa 0x1e3c4a78a4f0356)) (q (w 0x1c52055c8650bfe 0x252432d84ff07e6 0x1f640348ac506be 0x6540c88c091212) (w 0x293c461892902d2 0x125c09c41e991f6 0x7a449f814d02a6 0x3f405582030452))) (q (q (w 0x1e643a8878f129e 0x1e6c33789ff0ffa 0x33c0d588fb0bfe 0x219402d80e101a6) (w 0xeb44c8405b95f6 0x358448f876105ca 0xa1c1598791037e 0x1e6c33782ab051a)) (q (w 0x1872055c1ab0bfe 0x4e64aa82e519c6 0x16f423280ab108d 0x1e3c337894f0556) (w 0x23ec0d585ff0f36 0xd1c17a886501fa 0x16244cd805b044e 0x2ae3b9882711d6)))) (q (q (q (w 0x11942b183f90271 0x16f4146896701c2 0x253c15582b30b6e 0x1e6c3c8878f0cde) (w 0x71c29b891f0bfa 0xbd411380ab0396 0x3f44cd886500b6 0x1dcc47d81ab1186)) (q (w 0x59a02dc58911d6 0x1f6408484ff1a8a 0x1bd40b48ac50646 0x9ec47d855906f2) (w 0x2ae4138a4d1212 0x7746c18061123d 0x293c4a48cb11ba2 0xdcc56282d50212))) (q (q (w 0x4e647d892902d2 0x59c1f980a10845 0x252409484ff1ba2 0x42452784cd02ee) (w 0x2ac09c83770646 0x168413d8a4d1212 0x23ec4618929104e 0x2b1453087d88157)) (q (w 0x19442ac81690322 0x4e6497882709e2 0x8a40e585dd0121 0x245201cc1530072) (w 0x21ec1a381b90f0e 0x1d0414381db05aa 0x33c01e80ef055e 0x242425e81950072)))))) (q (q (q (q (q (w 0x17dc41380ab0272 0x1e3c4a786a10d2e 0x27fc3fe87990ea2 0x21942fe879b0cde) (w 0xa0457640398356 0x1ff44138039044e 0x17f43cd866f13fe 0xe642381ab10ca)) (q (w 0x27cc16a8a8b0f11 0x211c0da81bb068e 0x209c02d80390bc2 0xe63b9858911d6) (w 0xddc07b82670ed1 0x362464a81690ffa 0x36f4658403d8bc2 0x230c3fe8689032a))) (q (q (w 0x121202dc77311f6 0x374c3c387c50a9a 0x5a46c1805b01a2 0x8bc13382cd06ee) (w 0x33c15d8769050e 0x1b9434b894f007a 0x230c2ff879b0f1e 0x23ec08785f70356)) (q (w 0x162401c88810ee6 0x10c0de89150542 0x23ac2f089db0e82 0x3dc063403d8376) (w 0xb2c14382bb019e 0x43c2ff879b0dca 0x162401e83230bc2 0xe4440877311f6)))) (q (q (q (w 0x3044310403d91d6 0x198c16583c50b6e 0x1b944a289550096 0x137426b80db01a2) (w 0x30243cd87911c4e 0x5ac2ff8bf7192a 0x43c46189290646 0x2fba02dc2f5122a)) (q (w 0x247c3b08c0107ce 0x302406887ff0a76 0x245408781ab1b12 0x1e3c4a7879b0dca) (w 0x16243b988fb0bfe 0x5dc6d5837e8123 0x2554392809102d2 0xbd42ff8791128a))) (q (q (w 0x99c18d87fd00b6 0x6f401e88271516 0x1dcc47d80391102 0x252201ec1ab0b12) (w 0xb3411b8dd300a6 0x1e3c372894f12d6 0x17f448480d30f36 0x43c46184791392)) (q (w 0xbf464d88d90512 0x8dc06980e10616 0x25ac16689cd1462 0x230c49486e50cde) (w 0x6ac6988289021e 0x574233405b90ca 0x23ac01e805a8123 0xe4440877311f6))))) (q (q (q (q (w 0x15bc31140398b12 0xe4423403d861e 0x16e1448d968073 0x36940c08aab01d5) (w 0x355400087ff0252 0x117c343868b0d5e 0xb2c1958325059a 0x5dc4f44001821e)) (q (w 0x1b3451e89d508be 0x386c1f283070612 0x24a4558861d0a3a 0x1e444aa89451186) (w 0x16c43281bd122a 0x16ec2db88470356 0x16f423283f9051e 0x1e3c4a7810f12ce))) (q (q (w 0x226c3b988fb0bfa 0x2fba055c5890072 0xa44055851b0ae2 0x24543c889450b76) (w 0x1a5c6868865037a 0x211c0bb8c090ffe 0x1b9408781ab00b6 0x17f43c7894f0f36)) (q (w 0xe444d877311f6 0xe646e940ab8b12 0x1b945968c011822 0x253c3c889450f36) (w 0x2752063c5fd0f1e 0x15cc2b88001141e 0xb34192832b018e 0x360c3ff80ab0596)))) (q (q (q (w 0x24a40bb8cef1812 0x1e6c34b86e51186 0x1d443c78a01129e 0x245408785fd0f32) (w 0x226c02d8865037a 0x16243b988fb0072 0x2422000c8470356 0x23ac46c800108f2)) (q (w 0x43418a82648003 0x1afc34386610d8e 0x2ae1b483630466 0x159c4978841108d) (w 0x4344558966818f 0xd8c11986bf0cc2 0xfa40ba821906d2 0xa2c15982e501c2))) (q (q (w 0x6f44328303051a 0x24a40638915108e 0x1bec3c881ab1186 0x1e3c4a7879b0cde) (w 0x226c3b988fb0bfa 0x313a063c5890072 0xc2443287fd0bc2 0x31c30e8ca705ea)) (q (w 0x17f43c889550b6e 0x162401c889b11d6 0x1ff2063c0011102 0x220417a8309189e) (w 0x365c43285e10002 0xe444d81ab018e 0x1e52075c8eb0b12 0xe444d80eb02ea))))))) (q (q (q (q (q (q (w 0xbd44f340eb8b12 0x3dc2f080011102 0x6ac0638d9710ca 0x23ac2c480391136) (w 0x6f42a687248003 0x25544a288d9108e 0x365c43285fd0f22 0xe444d81ab018e)) (q (w 0x2aa000c0010b12 0x245439285a11842 0x6ac4618929037a 0x1e444aa89450d2e) (w 0x211c2fe879b0df6 0x30ac33d8d8301a2 0x1e6c34b86fb0212 0x1ff418481810bfa))) (q (q (w 0x365c43280eb0002 0x6ac01c889b018e 0x62c4877311f6 0xaca01cc3a30081) (w 0x321a020c217042a 0x3172063c4a91282 0xecc00940eb8996 0x2d5c50540ef96be)) (q (w 0x1f9430e410d8392 0xe041bf82f50646 0x18142b3810d04a6 0x24ec4b88ad2821b) (w 0x16dc63b41398c0a 0x2bfc319414d94b2 0x71e2c286d08373 0x31220e5c35b177d)))) (q (q (q (w 0x2bca0f4cd810e92 0x1c0c35e8c610c16 0x301c63a42238e12 0x306435d42279b26) (w 0xa062b38c0c8453 0xb962548435132d 0x916319824506f1 0xc5621a84a90b21)) (q (w 0x265a1b8caed06f9 0x184a1b9c9590b6a 0x32321ccc339067e 0x28044b782238446) (w 0x215421a85908747 0x21444c184770952 0x132c3d843b390c6 0x218c1d98096880b))) (q (q (w 0x2c2413589ba812f 0x33cc0b189a084d7 0x33614f80cc82c7 0x214214fc46f10a1) (w 0x134c4f143b388e6 0xe661978398892f 0x103a28dc93313a9 0x13c64c440f935e)) (q (w 0x158e2fe8862809f 0x2a222c4c4d30f6d 0x134c31445cd8062 0x18862698cc68bbb) (w 0xb462eb82d108d5 0x89a345c0531bbd 0x249c58b46f5975a 0x1d060348c088e4b))))) (q (q (q (q (w 0x268221fc43f0c59 0x25544b7861b1bfa 0x2cec3c8878f05c2 0x1d8630285f91692) (w 0x2d0a09cc4df0271 0x46416d47698bda 0x1dea3b9c5f5053a 0x27442d3477b9ad6)) (q (w 0x1e2671e8e208f0f 0x1d8228fc21b0a3d 0x134c6a347b18306 0x13ec0c687b08f6f) (w 0x12c42fc87990ea2 0x138c2728c3c8f63 0x139610b8d8c89c7 0x21a41b483311c8d))) (q (q (w 0x309a3ecc18d1856 0x16a23f2c94512aa 0x306c6ec477b8ef6 0xf3a420c50917fa) (w 0x174c16b43cf81c2 0x902434c5ef0c76 0x2722120c2eb044a 0xbae56680e1004e)) (q (w 0x362a455c2ff13a9 0xa41ce4933830e 0x3fc0828a28873b 0x3fc082865a9277) (w 0xcc41938684927f 0x222418487ea9307 0x1d0e00587429337 0x1e324ddc1211041)))) (q (q (q (w 0x21ac5ae49d18a6e 0x1d0a4f1c295153a 0x29924f7c0ed01e6 0x1fa24f9ca7b01ce) (w 0x20d24ffc8c714f6 0x2152514c837016e 0x214c4318a65816e 0x10dc250880494f3)) (q (w 0x8cc1f089d494f7 0x2fec1b483630c46 0xb846fc4aab99e2 0x1e6c372877c9563) (w 0x35523bec78f129e 0x1dc21d7c3af188e 0x2cec30e836107d2 0x181430f84890c0a))) (q (q (w 0x1e444aa879b0df6 0xffc2fd878f12de 0x2a1b0ccf31692 0x177c0e282bb0532) (w 0x153440041c5856e 0x6c38f81211042 0x20823b8c0170022 0xd22090c1210a72)) (q (w 0x178440148018ee2 0x2bee46288069043 0x2bec29083031041 0x201c2ff879b0df6) (w 0x177c42088168a43 0x33c06a80e3057e 0x2f3c06383f5140e 0x38940c684a918c6)))))) (q (q (q (q (q (w 0x2dc3a384731026 0xbec18183071006 0x440d3801b05ea 0x206c40481a3002e) (w 0x25544ca879b0d2e 0x1d443c78a010f22 0x48440c85fd0f32 0x17f43cd86fb118a)) (q (w 0x148440788070646 0x2dc41d889808023 0x46008880c802f 0xb3c6c180530a69) (w 0x1b940878e2712ba 0xb3200dc79b0d2e 0x2682090c2cb1aaa 0xb3a0d1c9390476))) (q (q (w 0x69e21a810f148a 0x276a04dc24d0135 0xc64605424d8bc2 0x102620684088763) (w 0x27ca01cc0f50071 0x155455840f5861a 0xebe02983ae881b 0x1b3a290c55716f9)) (q (w 0x1c144f145358b16 0x1c1619589e88d9f 0x7a212ac1f904a9 0x95412d41e9899a) (w 0x96e5ee869e84ab 0x27234fcbdd1555 0x27605a80ad0486 0x113c2288bdd0b99)))) (q (q (q (w 0x17362aa8d048487 0x20260ba83071b19 0x2e1a407c02914bd 0x27d240bc5ef13ea) (w 0x19c2008c8010022 0x18144d4838d0972 0xe3635c8745078a 0x236446b84831195)) (q (w 0x181c244861e8907 0x28644dc879c8913 0x47c51084628973 0x15fc579898f0f6a) (w 0x42c4e547458996 0x32da40cc12b0252 0x146240dc18d021e 0x159c28e4821842a))) (q (q (w 0x8242cf8a748a3b 0xd1c16b42038406 0x167e59588888413 0x181456948c59132) (w 0x2c5c29d88ce93b7 0x20cc3e283230c56 0x1e3c12f896f11aa 0x17e417a82ff061e)) (q (w 0x227446886051676 0x115c1cb8af5086e 0x1f164d7813b1532 0x8ec2d183f70a41) (w 0x2d244d084f9162e 0x25fe186897e935f 0xb8e17182e10595 0x366244fc175113d))))) (q (q (q (q (w 0x27a619a89e398a6 0x26821fcc3f90fed 0x1a221fbc3f707ea 0x1df46c1812515ee) (w 0x1e6c3c78697129e 0x13340bb85fd1812 0x2f623fbc4a90962 0x186c17182210ada)) (q (w 0x45c58749f38c3e 0x2cd41414117875a 0xdfc1bd82250372 0x11c3be41b9869a) (w 0x198c6f78c32844b 0x31b2141c6890cb6 0xa54508477d8b86 0x258e1a089629423))) (q (q (w 0x332a522c3411795 0xaec15e82f50356 0x2e642f24aab8ace 0x38c426484c3078a) (w 0x214423788528bcb 0x8ac1f8857a9563 0x15cc71e82848457 0x1d821f8c955128a)) (q (w 0xc1427d8b3b027a 0x1e643a889fb093a 0x375c3bb413d8996 0x1d8623c8850860b) (w 0x2f3a35cc6b91535 0x386c5464a9b831a 0x159c3938b9895f7 0x1ae4304862695ff)))) (q (q (q (w 0x189e2b3872713aa 0x31da587c4cb12bd 0x25a595c2fb051e 0x43c15a40978bee) (w 0x1b744a78bb6856b 0x2ce658686be966b 0x25643aa85b71a75 0x2d5e0be84a918c6)) (q (w 0x29025aec4d113a9 0xb3a5afc17d09a6 0xcd45af41cf839e 0x8641424b5f8c0a) (w 0x158e04b856296fb 0x2e5e08484df1b61 0x2dc5dbc76110a5 0x20a429f885097b3))) (q (q (w 0x302e034865a97ef 0x340a60ccd830d11 0x295c3ac4c218962 0x2d746fa47598422) (w 0x5f45d88c2b018e 0x2da460d8dde96bb 0x15f42a188590a12 0xc8c19886371052)) (q (w 0x205c10982c310ba 0x1e6c34b81751006 0x216c2fe878f1402 0x309e04b886317ee) (w 0x328c1cd86191705 0x26543cd86971082 0x17f43c78a010f22 0x21642a188289867)))))))) (q (q (q (q (q (q (w 0x26f41b18c339866 0x1a5c6158bb3184e 0x5d42fe879b0df6 0x2fdc42d884d10ba) (w 0x205c109809710c6 0x30ca401c8030c86 0x1e745d982171856 0x17f43cd86fb0d2e)) (q (w 0x200c432817515c6 0x2fdc42d884d10ba 0x2c5a401c09710c6 0x249c31782170c16) (w 0x1bec4b7879d0c5a 0x2b8c2fe879b0f1e 0x25c431884d02ea 0x138c43283db066a))) (q (q (w 0x216c40184c109ce 0x1d346fa44e397ee 0x134461b84229007 0x2ec46fa8b5d1536) (w 0x25543a88cf1018e 0x1e443cc86fb132a 0x217425485fd0f36 0x25c43185a1109a)) (q (w 0x138e271885702fa 0x8c411a820b0c35 0xcc41ea89bd0aea 0x1dbc6158cf113aa) (w 0x138c53242358d9a 0x2d72271c09710c6 0x13443ec8cf104ae 0x12a45d88df51b26)))) (q (q (q (w 0x2184426885d02fa 0x25544ca879b0df6 0x17e43cc87510f22 0x138e271809710c6) (w 0x29e4271847310ad 0x138e42880970892 0xeb46588c671831 0x252426681090cf6)) (q (w 0x2ac442a476f831a 0x1e6c34b884d0ede 0x1e643a8878f129e 0x25c431885b0bfa) (w 0x1a7e34f85008edf 0x215c2718bf70edd 0x1e6c37d82348edf 0x1e3c500879112aa))) (q (q (w 0x1d843b742358c02 0x119a271c4e310a6 0x360c03047618212 0x13e41f0861a8edf) (w 0x32c43b743e1895a 0x13340bb89490212 0x3124256849d09f3 0x1e6c3c78697129e)) (q (w 0x2fdc42d885d0bfa 0x21923b7c09710c6 0x1d343b74a65941a 0x20a23b7c09710c6) (w 0x13ec43084d314ca 0x1e643a884a90c96 0xa7c429817b0bf2 0x138c425876f10aa))))) (q (q (q (q (w 0x188a532c09710c6 0x103c4aa80310f16 0x17e417a87910e56 0x9e45068bd510c2) (w 0x1f0c04b886309e2 0xa7c42984a914ca 0x131c268876f10aa 0x138c42584d310ca)) (q (w 0x38bc429472b9052 0x1cac3b78855053e 0x1cae2b187990ea2 0x5a404b8c8510c5) (w 0x1cac0c887df0956 0x1dbc42a829f10a6 0x89a432c4e31096 0x250430d84230b46))) (q (q (w 0x1b5c28085b50b72 0x26544aa8a010ea2 0x158c3c8878f0f32 0x2fdc42d884d10ba) (w 0x6443ef84ab02d2 0xa7c429872b0f86 0x138c425876f10aa 0x1f0c43284c709a2)) (q (w 0x20a42a68850844f 0x1d44254864b10c2 0x214c11385630f32 0x89e3b78855053e) (w 0x191c127826b0371 0x11242398a788373 0x21441138857012e 0x89e1138857176e)))) (q (q (q (w 0x184430f89c71b29 0x93e1a68ac90c06 0x90a195c32b0d09 0x90e711861b0b6a) (w 0x26a2271c4cb1369 0x228c42b4563898a 0x43c3fb809710c6 0x218c1138849109a)) (q (w 0x38ba36bc857012e 0x214c2fe87990ea2 0x1b5c42a8857053e 0x2162395c09710c6) (w 0x20a442885670a8e 0x2bfc71e8c7e8edf 0x188c12185b317ae 0x281c071876f0c36))) (q (q (w 0x21740638bcf07ea 0x214c254872b109a 0x25144ca879b0d2e 0x1e643a8879112aa) (w 0x1b5c42a829f0bfa 0x5dc04b886310ae 0x1a44e5424390ae 0x41c1e284230252)) (q (w 0x2f3c1fa8a07098e 0x1d441218b73018e 0x1e6434b899512aa 0x17f4254879b0f22) (w 0x213442e829f10a6 0x218c42b82271092 0x1cac36b8855012e 0x35440838808844f)))))) (q (q (q (q (q (w 0xa7e1d982268487 0x218c14f8bd910a9 0x1fe204bc227012e 0x85c194422781be) (w 0x280c4938dd109fe 0x1d446cc858917d2 0x1e3c3cc86fb12de 0xcd40be89bd0f36)) (q (w 0xca65708096853f 0x25a1d9c33717d5 0xf9453645899516 0x1e6c37d82428daf) (w 0x40464d42438bfa 0x1dbe01886b88e57 0x1f0e25884a90fd5 0x8423efc9ad1299))) (q (q (w 0x259c63b42ed85da 0x20260c68d130996 0x2bca07dc33d01f5 0x1f1c04b45d98bb2) (w 0x1ce42da8a2e8f8f 0x14043a58995061a 0x152c41947398952 0x153c42148298a92)) (q (w 0x12a46518c029093 0x213625484509097 0x1cc2424c84911a9 0x3946ce47318c0a) (w 0x1b743a9894c90a3 0xe6c347868d13d6 0x356c19e83370872 0x41c5dc8ab71726)))) (q (q (q (w 0x12a4072828902ee 0x20cc2a488488ea7 0x232a2a4c8490a96 0x91c0f3454b88f6) (w 0x91e62c8d2283cf 0x20ca172c4cb05c9 0xfbc2fe48498802 0x14542a3891087df)) (q (w 0xe843c8899508ae 0x214e25485fd1392 0x39442984731209 0x239a42ac46f11ce) (w 0x241442bc0b708f2 0x10ec1f084f890b3 0x255434b84630b6a 0x1d443c7894f0f22))) (q (q (w 0x43c2fe879b0f32 0x215447b8859099a 0x248446a891b1086 0x2cf242ac549125a) (w 0x34c0708dd3099a 0x8dc3c7894f1666 0x25ac144810f059a 0x22ec2fe879b0dca)) (q (w 0x39442948598a46 0x2354421846f11ce 0x1524496885911ee 0x215c47b485390aa) (w 0x214c482885588e6 0x214e46a8549125a 0x2a242bc3e7191d 0xa244b482cd046e))))) (q (q (w 0x215642a892c8153 0x312242cc8d50a92 0x17f43cc87510fee 0x23dc42988bb021e) (w 0x15244968859120a 0xf740858e1e8fef 0x4ac21c84370052 0x344455781250a02)) (w 0x60c25580df154a 0x1e444ca879b0d2e 0x216e2fe87990ea2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139649050722388),(1,1918659562391637983241),(2,108505150873358752861700110),(5,80273342496881),(8,1148522920622260345),(9,119860593524869),(11,906280312266837836901995102278),(12,119860593524871),(13,113944468610484082428870684),(14,119860593524883),(15,959366236432547868),(28,69218862224589580804358277),(29,4624934147632914851794182187778205),(30,1711429986982141981),(32,1387137825576951828),(34,3468379734762795900935),(38,92915846799445),(39,108210298300759652438523911),(40,66521930039313),(45,544971292731154468),(46,13825794191),(48,262474421489161483201370275844),(49,1035941177416278183),(66,136349106503713),(72,12617964798072049639446),(75,1474612),(77,122608365469839),(78,62871743399174749788635270),(84,421967749342159459622661977496996930535428),(85,29233155003409967067571156671931067075946933796868),(91,8120885333),(92,66526627987507),(93,423374102791888915),(94,20106662774528631649203755921721966611),(95,1531274456545288211),(96,130869245464505973024653331),(98,8855419053362740609158),(99,114860497194348781022847008),(101,136901412257846),(102,7748474768760792842387),(107,15237379929192538488851),(108,38387859321727312323944468),(117,4685909894469454888992),(119,8043748802220925706402),(122,5704687645),(125,252559717614778690169397649412),(129,66526627930141),(134,77378373619194486019907685),(136,1396163717401862163),(139,31133455808773399570071559),(142,117657878831238),(144,93702598165046504173256710),(156,4685981957011630907447),(158,7646782893920575426403294545182772),(159,38387564191836529467064349),(160,11806335077677747380245),(166,32643395485580735895830550),(167,5172492351217068816115931840487574),(177,1720444884764966935),(178,136905774383158),(183,66524816007197),(188,32040297616812779986280454),(196,1441214007528095761),(201,3800421137435417001991),(205,51177427936563469212387987540404125700),(206,1324114368627269638),(207,1841981044291584004),(208,119997324875345460843560964),(209,210015244501039),(211,3210116313280856645670),(212,32644723786275777511981076),(216,1315079681447600132),(217,1315106069726666756),(220,5172623587974355446208063497044125),(224,99517413433477),(225,1031424932129906845),(226,8449455562004655816817),(227,21103786620225480808157291788160581676),(228,4685981958111746293808),(229,4685981958111746375745),(231,11437260579116543033351),(234,1324087980348203014),(235,2150158273189152981948456065581074),(241,1040432131183132807),(242,1035925232349929606),(243,1035932929870848134),(244,436899747228794935),(246,136904298725440),(247,279808000370424893023302664236),(254,1806001728584532012),(256,554009280861610004),(257,5172633491494854327308035040927906),(258,193520556818461),(259,15385071001762416197637),(260,74356059173768746019111074),(261,1612356293946564646),(263,14905541226988472623148),(264,102266259734690),(268,544995482657988640),(273,34897343597548064126260042474239229065132337889346),(274,1697904891965546503),(275,1080949679992774677),(276,59485184138905808780496886024922054700),(277,15906668685),(282,164715276931865666582278432963153139081248),(286,3468379745758248083488),(287,572004987136622614),(288,105016045478050),(289,4464589483686459064375),(290,42540468498610616544949466179386720444),(291,69825498374197),(294,117110606307475),(295,7707949551764961099897385507897436),(296,131957436235919),(298,18611342099260499994968268333807779889),(301,119697677108546770211029024),(303,113945944480638560729841693),(305,15089724909611687182352),(309,77378373722796522057474193),(312,9150404785519161172053),(315,1085473625552068770),(318,544988885588344880),(320,1603343596663906372),(321,263407994123709836569747424195309331632810708187529220),(322,208915732987964),(329,3689691126249694732292),(335,933445177480538992481072070721),(340,1866130252360779871084523250941964),(344,3394583748519789887508),(346,1445703312832987143),(347,103366241058964),(352,1107989974220185750),(355,124825649622825273462874167),(356,4686017981958345646118),(360,74357129229051205103542439),(362,104465886920854),(366,194065949966356),(367,9408695262138332397718),(369,1396149423549374486),(370,4685909891720541372436),(371,262462330902642123870004674578),(372,391859900382593053),(373,10330721647072387530757),(374,1130507421997170850),(375,1116971880478941217),(376,74356059200793093166407842),(380,435607954930828453739312737378324975894534),(386,13540410107939457957927),(394,6510272597),(395,851279847053607069),(400,1148522921024938140),(404,9408924951215812640820),(405,117571946960034927953240108),(419,869299743725289634),(420,1148524020670759074),(426,1860039978256965687),(429,13245334264205454123073),(430,4685909891720541683777),(431,1585320400316006417),(432,2576165635007103324224520056193084),(437,1603343596663906340),(438,115465993148859566883962927),(439,13577312605488510509093),(440,633883637795466583818462560413),(441,32644576221334235582300180),(449,1540298698364862486),(453,1612420616517640259),(454,4237314469940709847222841121073646036557709358),(455,7859209291242790887558),(456,1148524020133961863),(457,77379554359464781218594973),(460,314468808837270880602240155676),(462,1459212463857246217),(463,1468220762757849094),(464,544994934714441748),(465,4605276765716546283459325390469800788362887234),(466,1026930679424852100),(471,459410047710519335),(472,9002880402216092803241),(473,3456759802610970305608247312536236397586194436),(477,1612345298024652847),(478,1657386792662048845),(482,15053020595190753755202),(484,923326993851793540),(485,123160269340877),(486,1860038328989442086),(487,1769950940997263366),(489,1697924137312174157),(490,108210667235642776568061984),(491,1441256888481579040),(492,435579043897361968613270922097335309008913),(496,14021110830164813267021),(501,56630687752199),(502,13245334269153927553118),(503,69827108986933),(504,1878070870380658733),(507,210015244394575),(508,210015244378183),(510,68629144009654251201440942259461283910),(512,9445818439365111021737),(513,1855542427017584676),(514,572010484828979255),(515,1080995317645107374),(516,9408807865323961368719),(517,13577312605488510672943),(518,32945590051500394952376348),(519,544986138151452692),(523,2150183032292206961375767593132052),(527,3394592769463074332694),(529,277330608654923736974124138512),(530,1711434935388610605),(532,436896998315450421),(534,208914457567291),(535,5192910944804581875748044407046289),(543,945896811412547764048678862926),(545,75566940623001156706558099),(546,1148538315932745878),(553,13577312604388260847633),(554,940867074580675284699907063828),(559,14905446628856175190060),(560,63477573991950504935607605853692813374),(577,9372063005310764884028),(580,208913585365052),(582,15237452008780970213426),(583,1531276106215890964),(584,139654687866964),(586,107604728577300715888967685),(587,4685909894468985085984),(599,12987016787980898795549),(604,69824827367484),(625,4686017983609290891319),(626,20106723535092572172644969163262263318),(631,1540282755714834454),(636,846835615589746799793628962892),(638,12986944727638283509792),(641,4685968444562810036279),(642,9076667379610442629270),(645,15436906723),(647,1031427681043259561),(653,3813571725788089097428966604677465285943738412),(654,13134590742771008045092),(655,13134568224770857869357),(656,33854018585804027250196524),(663,1612345298024210439),(664,153933574225928),(666,4685936919365754150934),(676,2039920),(677,136903493484640),(681,8412530535465772695652),(684,77378373722800370482413725),(686,544997681681383441),(687,66526292484116),(688,1711434934314868765),(689,2576145827059448320517222762496046),(692,13134590742771008118852),(698,13429734148748914294828),(700,1013428123457339524),(701,130307430383788),(708,869298643609600052),(712,53332488675410),(713,1396163717603188774),(714,9408924972108614082722),(716,9445881516150320775343),(719,963886881375723584),(725,140198672515126),(727,1441205211435089973),(735,1927607717301207090),(739,1711434934717685820),(740,134702926586022),(741,8458012418422712550114701357514758),(742,1711473423597650027),(744,544997684097351740),(748,115465624213973144219402310),(750,1720444884832075873),(754,1010265461698437987236072407072),(777,262462633392378466706752110620),(778,1711429987586244659),(784,193522570109008),(787,4237295412964986368781320530876152530910674948),(795,1153061708313116862),(796,210015244443710),(798,1603372184301789285),(799,277331515939669825596911108140),(804,4685981954812272091156),(805,1585329197751697425),(810,1751936540138848260),(811,170432825581606),(812,1769950938648330244),(813,1787965337157812228),(814,414377898989232148),(815,229254953082957),(816,1823994134176776196),(817,1842008532686258180),(818,15385093519763506372676),(819,1878051626175340564),(820,13909259409475521249300),(821,18777495598732707710884520403124232238),(822,187473981046844),(823,3547445),(824,208915732987996),(827,3252489),(828,1008905279020638229),(829,153937466892308),(830,2400525),(831,3350797),(832,34156213174251582665654304),(833,129660319644891343849947155),(834,1751958533056086060),(835,1769972931565568044),(836,207993875794555023565875363844),(837,32039153918684608174850087),(840,15089945617330784911409),(841,69824827531293),(842,3514649),(843,3547417),(845,1866192158128120523177374324523020),(846,3547421),(847,517287690242252262107507686630188776914976),(848,3547423),(850,3219749),(851,3252517),(853,3350821),(854,3186983),(856,3252519),(858,14093884496544365289527),(859,14646976032994075500562),(860,262470492258846274375257702404),(861,1783483730447679532),(862,14499618272979467206722),(863,1819512527466643500),(864,1842030525603495980),(865,1076464776828543126),(869,544982288182779924),(870,14942340130748496445506),(871,74357940782199410422628500),(872,262471398990104467996261335084),(873,2213848007115335188500),(874,4169428086949341995044),(875,208915397189701),(876,126033652911562739270451205),(877,28412966764657727915606036),(878,3383607),(880,1720444884026662999),(882,3547447),(883,6678387953955746127964),(885,11363685292895314935828),(887,252559717245803276298761584644),(890,32705024239316114157085090618009986590564390813728),(893,3547457),(894,3252549),(895,69825498456117),(896,7121298999746992775313),(897,3252551),(898,4464404830053214715926),(901,14647120165776485146642),(902,3318087),(903,3763487110841554223108),(904,1720444884026376243),(905,126035018123768025208995866),(906,14610298737421724516418),(907,1878068121400131634),(908,1896082519909613618),(909,92368775725188),(910,1026900988382969956),(911,109960961769604),(912,66522601127944),(914,7748194938916408535510666231431212),(915,208914457829467),(917,421967749342159459622661963987299036487684),(918,12618144956902162350135),(920,572016532612694076),(922,1491011),(924,3579051200252001648669),(925,114861087454136391097352260),(926,1544782505306415142),(928,544953148574408711),(929,131951194325124),(930,2576168111189302646920581881675797),(931,963850593599782998),(934,2891897),(935,9371914363979785339006),(936,3514721),(937,262474421895034893766721200181),(940,5172618633494152180603390147264674),(941,3449189),(942,3481957),(944,188022797295686),(945,4685981958111746293798),(947,3449191),(948,77077913330993465621053602),(949,113950704380119074673836087),(950,1643872141999194156),(951,262470492258846274375257702421),(952,163),(953,118209782268051),(957,34156213174254881670201392),(958,138000857333908),(959,3481969),(960,1008886589873487968),(961,15385134050510213890067),(962,93098061459272188503171076),(963,1616854396015837264),(964,59152795997940252290275740896857464836),(965,4169455102501000355844),(966,15504023720),(969,314470925933311831188466696224),(970,544971293066657824),(974,175930383802428),(975,14020011931512890425365),(977,1715933587817988144),(978,1000352269977598010409617891360),(983,69827109330999),(984,38387859362265207132291101),(987,193522570109020),(990,85771571437601),(991,1860056472676524094),(993,116558702321757),(994,4564037395172696811889757518471197),(995,9408969986661927780404),(1001,4685981958111746310204),(1004,6490633545776634927191981038247984),(1005,15101255843),(1007,544982288182992949),(1010,1878060425019949116),(1011,544968543817842708),(1019,131955757547575),(1023,12618969110134265028615),(1024,140200686117036),(1025,544988887534706753),(1026,15385007946422381330458),(1028,314466089639638481471992684566),(1029,869295345141883030),(1031,3689691126247949672454),(1034,69827109249089),(1035,77380661380303427321823394),(1036,123622995615119366364069896),(1037,29319919527919614859681847),(1038,14094852773211485651023),(1039,153937466794013),(1040,13134568224772871036973),(1041,1540353673946349590),(1042,34156213174254881670037540),(1044,2040049),(1048,544968543952085012),(1056,3992214524402293275837121340106960440022679556),(1060,9445818443213603061948),(1061,841831266974957573392197386246),(1062,1531277205324840980),(1063,1031423831812767891),(1064,53332018692149),(1065,131948911976501),(1066,1117024664084357232),(1067,4132561619850535206916),(1068,16107970672),(1069,36573917189982056488558621),(1071,227056332455986),(1076,9408911456361728368806),(1077,9408663734191759048854),(1085,6752310062980900307046),(1090,544971293200973856),(1098,1585320401323089985),(1103,69827109068860),(1105,66526963794007),(1107,9002826355171669549204),(1109,2150158270771006118243476835762205),(1111,139650191073343),(1113,423386198091161620),(1114,195728371441732),(1115,959367338091946117),(1116,9002835366219214913669),(1118,63777589254200074196631684),(1120,1116972980930379896),(1122,1117010369560707136),(1129,8892344059559182409885),(1138,2251609936497299083896645445173292),(1146,1715924790516834369),(1153,1657386792527716423),(1159,123314344729317302069723202),(1164,11363649248705133256724),(1169,169328750534692),(1171,210015244501051),(1173,14093884491595489198127),(1177,549492487161913373),(1178,3579091735397427052566),(1179,846776247090651269),(1180,210015244501054),(1181,32038969482774016138862596),(1182,1540282755446382614),(1183,218257487486980),(1184,1711554781082427469),(1185,945896811412502722554310058062),(1186,3416421),(1187,34156213174253781957345348),(1188,188022998622278),(1189,1387155418501308469),(1190,1387155418501275701),(1191,3383639),(1192,2287643992258695577620),(1193,210015244525623),(1194,3416445),(1195,3121505),(1196,4501491996077509541920),(1197,4501460470880117825568),(1198,1261055728110796820),(1199,572008835561562167),(1200,3210116313280386695188),(1201,14094708658023879335958),(1202,8523538487),(1203,1540282755446104086),(1205,1396163717401862197),(1206,1531277205459083284),(1207,3383679),(1208,3137917),(1209,572004987136647197),(1210,1540278906820018231),(1211,69824827531319),(1212,34155954870289456265691158),(1213,3579051201350103908372),(1214,4501514521223411499088),(1215,169328347856925),(1216,1612349146651205702),(1217,1751958533525987372),(1218,3137657),(1219,15385071001765033713685),(1220,508957339790188576),(1221,2271904730338006202848682145497134),(1222,29319919505397767626555414),(1223,38387896273767753061204000),(1224,418872699906048006),(1225,2941271),(1226,3416405),(1227,29319919527918515347783700),(1228,12885721152),(1229,954868684588482621),(1230,29319845709414273399390228),(1231,29319919527919614859722784),(1232,210015244632158),(1233,13208377720165357772847),(1234,3449173),(1235,115465033918161135642271766),(1236,34156176199688194714189870),(1237,3407993),(1239,34897276695313797742081707538294021065716751876140),(1240,3763563672035219521540),(1241,1720444882952626235),(1243,1720444882952658999),(1244,3137857),(1245,1966243),(1246,544971293200875552),(1247,4685909891719199383600),(1248,3099395315889982316550),(1249,2629943),(1250,27808430166940115481559057),(1251,869296994543542434),(1253,1842018981268070406),(1254,1387138925356941332),(1255,1724940787072729168),(1256,1892581),(1257,1107986125593821247),(1258,262470492037476332793191841836),(1259,968374537145360519),(1260,1098981675319402643),(1261,1711437684973281372),(1262,3088693),(1263,1148522370866495638),(1264,1107989974219931795),(1265,38387896201692564689485856),(1266,9408852893623184072861),(1267,1098981675453816980),(1268,4686022485558174384160),(1269,3416373),(1270,1144031964371361887),(1271,1080963426908545158),(1272,38387896273771052065546287),(1273,284378076513823040364102541952532992005733072805003286),(1274,1148522920622260386),(1275,4685981958111746555984),(1276,3514709),(1277,3449209),(1278,1148522920622260288),(1279,954873082634739762),(1280,3383655),(1282,1098981675319574661),(1283,6896712543703496560642099014533140),(1284,1531270607113969684),(1285,4685981958111746310192),(1286,9408924951217222000800),(1287,108211847827263496127111200),(1288,968374537346662550),(1289,69827109421148),(1290,1711429987586506812),(1291,53198639728292136364343429),(1292,210015244443713),(1293,3121463),(1294,549492485215731741),(1295,188022998622275),(1296,3449175),(1297,572024228724490305),(1298,1441221706257014832),(1299,14610298739071461736514),(1300,117661972627577),(1301,9002970490152766570589),(1302,4501442454832206544928),(1304,1387141674270367780),(1305,1783483730917580844),(1306,114861087454136391097090084),(1307,1121496924677243028),(1308,1540300898059345987),(1309,11806488200064608370720),(1310,2150173130585465956269840052797468),(1311,1121499673590669476),(1312,38387896215219308503482400),(1313,3514711),(1314,170432825581618),(1315,1860040527677186103),(1316,208915732856892),(1317,3984933619668022165536),(1318,8892344059559316570269),(1319,22951977047),(1320,1080989267109191734),(1321,1531274456680013877),(1322,1544788004811014176),(1323,1148555905367113890),(1324,4501491978483175751712),(1325,10330613578273650876436),(1326,16711852200),(1327,3689691126247949647876),(1328,12987016787982039646225),(1329,98966516178965),(1331,14021056770475804819476),(1332,131956697792621),(1333,50583239663669),(1335,1098981675453816996),(1336,61151749636687136690755257367980851223),(1337,102762421355449467036540948),(1338,77078245444448234050519202),(1339,1026930671908069381),(1341,1878052727767605274),(1342,869296994543485073),(1343,1585336895406874641),(1344,4501491993328126410772),(1345,8276094662233603991440655213150240),(1346,1855542426279256084),(1347,486439342995562516),(1348,32040223973969267557703684),(1349,869298644079460514),(1350,32040297760945562395926534),(1351,208913383972924),(1352,34156139337732942207516704),(1353,153935319138324),(1354,2213857015963857371156),(1355,102770058244436240212721684),(1356,109961632456725),(1357,1585320400853270593),(1358,1098977826827509908),(1359,1387155418031472676),(1360,15237582613718174720022),(1361,900799097895395409),(1363,105563586043937),(1364,1720444882952634419),(1365,604169449632310621235699294300),(1366,869299193499615293),(1367,12986944728738130296861),(1369,135252682399907),(1370,229253879078941),(1371,3394583760613008392212),(1372,27808430166941764749000712),(1373,170427993702438),(1374,1585389670891225120),(1375,2398346971950310670356),(1376,170428664832038),(1377,1396146124611698710),(1378,139652338819167),(1379,1396161517908705302),(1381,229256362557532),(1382,1261037034869424133),(1383,1585320400987488321),(1384,1261043631737978900),(1385,1711434936194211932),(1386,1711434936193818669),(1387,73751559406503730701631636),(1388,4685981960860659859504),(1389,19647332212727234408218646),(1390,1715922041267961924),(1391,175926222913565),(1392,9408924951217087725728),(1393,572023677492002848),(1394,544982287713042454),(1395,92369446412309),(1396,15237506057473788264470),(1397,77378373754332164943773841),(1398,869298643609600157),(1399,186922815889437),(1400,77380661164111952100982929),(1401,14093884496544566927454),(1402,1531270608053313556),(1403,1540282755446136851),(1404,8117535783463230546077),(1405,7707583076476418186702894232297478),(1406,631419243840446821342454792354),(1407,1010273924179175291839989817410),(1408,3121509),(1409,9150553435095270719608),(1410,9408965501208202059959),(1411,3468402264857574031380),(1412,77378373722804218773110941),(1413,9003042556540749717573),(1414,1824004582758588422),(1415,572010484829003831),(1416,77379554359460933263442077),(1417,14020340728922922254373),(1418,614092010897345138692159750264),(1419,314470321470415540720478142508),(1420,7121298995898702102685),(1421,77380144655275140729553056),(1422,34156213174254881468710950),(1423,564567155771003225575670390932),(1424,1657386790648389669),(1425,8449599694789079015572),(1426,77380144655277889642840224),(1427,1387141674538803220),(1428,1022608294668062850242652594198),(1429,2398355985198422949910),(1430,1878060425020145700),(1431,85837127803408787548905492),(1432,1711434936194211900),(1433,4464571480832150511636),(1434,15237402456538739040278),(1435,96725429056282854917668884),(1436,262468980437398880948345544710),(1437,69827109290044),(1439,9150611986836617986135),(1440,544987237797478422),(1441,77078097884006443927306402),(1442,75262753538481367301767316),(1443,1148524020133937318),(1444,69827109306430),(1445,8855473099851636269140),(1446,1035945576267300947),(1447,124807187701924),(1448,77378373745326065670439072),(1449,77380661420849018577494191),(1450,3121273),(1451,3984933620767869378615),(1452,7859128224801036189853),(1453,9445818439364506919072),(1455,69825498677313),(1456,1031441424804364421),(1457,815243902068105350),(1458,864783495955685463),(1459,38387564191824435174891568),(1460,1612349146651205670),(1461,127003392000132),(1462,9445602261084432236694),(1463,77380661294713593589498018),(1464,1612345298226036774),(1466,1148524020133961878),(1467,1540300897656692758),(1468,572004987136606237),(1469,2398355985746635178004),(1470,114852638881355786889830432),(1471,116558702747783),(1472,1121500773102297223),(1473,544994935452770372),(1474,279804977649934889141087371296),(1475,633902378211998707192077582498),(1476,1035913683047817277),(1477,109961632292925),(1478,116011228913830),(1479,12986944727638082101280),(1480,743160466218213477),(1482,15384967400829514850324),(1483,188025011986519),(1484,123314603042287727034376258),(1485,64079746868077093224218708),(1486,1585320401323122720),(1487,1720545490481430583),(1488,1116978477548609557),(1489,4685909895569302077472),(1490,4685909893919564873760),(1491,124826092322162295106363431),(1492,170428463505427),(1493,5192905998785752331115124904763554),(1494,12987079838376621940768),(1495,12544200348019940556805),(1496,1585320401255964704),(1497,153937332404243),(1498,314466089898014508338383159316),(1500,3394583749619435700244),(1501,1860047126156468231),(1502,1603338098971279396),(1503,13208440776058035019846),(1504,11437553349376742924335),(1505,62871559003799854209179781),(1506,12987016787981905797152),(1507,10810269459887294103618),(1508,126035018141782973071532082),(1509,170428463505458),(1510,186922681524277),(1511,1585320400853270560),(1512,1711437684973281340),(1513,940867074248507772440150376476),(1515,15385093519763506372644),(1517,604182446138422438739300499484),(1518,25502244956),(1519,208913383784507),(1520,208913383776285),(1521,9408965508355497582782),(1522,1720444884831576111),(1523,1080962874132307989),(1526,72539681652918763341316112),(1527,3099395315889445421062),(1528,77077913330981370322133154),(1529,1612345296145506342),(1530,1396146124343336982),(1532,6896712543703828633564471602970644),(1533,208913383825467),(1534,1612345298225864751),(1535,3088741),(1536,544994935452770340),(1538,72846082535909922618753184),(1539,108211847827261846859669536),(1540,66522601144328),(1541,14647012041997536010244),(1542,1603340847884836932),(1543,9445881489759759950000),(1544,1603336998922854436),(1545,210015244607582),(1546,1000352269977598010409483690016),(1547,13208377720165559361615),(1549,108209191496116882018402311),(1550,9003002018100078477460),(1551,115465402853049207104331808),(1552,193520556703773),(1553,1441221704109482016),(1554,124825612720333226129113125),(1556,66498779337642041645703302),(1557,175926223003680),(1558,631424987049895369756034728126),(1559,105011884269665),(1560,968378385771700374),(1562,1878056575655616589),(1563,175926222905361),(1564,14093884491596093415511),(1565,1720444884026638383),(1567,2271899778577775274351287710793772),(1568,1842008535035191302),(1569,11806488200064138600480),(1572,193520556802135),(1573,9408708777335999340706),(1574,1878056576125116461),(1576,959372835784401053),(1578,549494686453735501),(1579,1837515932202229766),(1581,1585320401323024416),(1583,572010485164507168),(1585,1585320401457291296),(1586,107598382906348208862437427),(1587,1585320401457127453),(1588,13208364209366274596947),(1589,8855342471824217809008),(1591,869294244891959444),(1592,1603340847749865477),(1596,74357387384380798763606178),(1597,1612420065151197222),(1598,1157565304919687264),(1600,1711429987586506835),(1601,186922681647133),(1602,544988887534764064),(1603,544988887400448032),(1605,1720444884228038750),(1606,108210888628097960200814670),(1608,544964694117687318),(1609,454917444139098189),(1610,66526292189204),(1611,11437445232199360462895),(1613,421967749342159459622661963987299036446724),(1614,1612345298024800335),(1615,1585320400517718048),(1616,1540287703718486023),(1617,1531279404817883141),(1619,1711434935858372661),(1621,549498534677430301),(1622,12986944728738130567197),(1623,421967749342159459622661977500297076244501),(1624,188022797295635),(1625,14093884496543895789647),(1628,3579091739247731245088),(1629,3579091735397427052573),(1630,1040432131183263807),(1631,81304430810679363213336642),(1632,5192893603971444565228516766138525),(1633,14093884491596093464641),(1634,4464548966684317450269),(1636,32154296157680088226234794372867031032733720944672),(1638,37178048044889095121666070),(1639,29319919527919613383016470),(1640,1697924136976261173),(1641,13577312604388663361583),(1642,103912372641884),(1643,77077322904560024413290656),(1644,16711868584),(1645,14093884491595489370191),(1646,876630),(1647,38387896287284599861264464),(1648,1117003217701371920),(1650,139649251811423),(1651,66526963220500),(1652,1031423832416821381),(1653,1603340847884836900),(1654,29319919527921814218211350),(1655,436899197472735254),(1656,14020966698481915109408),(1657,69827109437502),(1658,1040432131384615062),(1659,66526292500535),(1660,125352446664771),(1661,1002839634482497711011386245124),(1662,66524614680626),(1663,1387141674270367764),(1664,4685909874124798509078),(1667,66524144730132),(1668,186923486978115),(1669,153935184896022),(1670,1261061226339942420),(1671,1441187618577842208),(1672,1531277205324726301),(1674,15385134050509878386741),(1676,1585329197751713809),(1677,69827109306423),(1678,3579082729299630071830),(1679,572024230133637173),(1680,170437120548914),(1682,991299),(1683,544997684097597508),(1684,66527702065219),(1685,153938003746836),(1686,4464621008333423632416),(1687,1711427238203236405),(1689,188022327369750),(1690,9445881516150522241214),(1691,69827109085234),(1692,62871263855893024783581320),(1694,170428463505461),(1695,1878054376632254493),(1697,1121499673456427141),(1701,572023680713678910),(1704,175926223011895),(1705,69827109437534),(1707,1711434936193916973),(1708,11437553318590417354774),(1709,1261054628464951318),(1710,32039854985043497655132164),(1711,1062190941012775684812911058965),(1712,1040435979809603753),(1714,14093884496544566591535),(1715,1387176309222187044),(1716,1031424932129874068),(1719,66522399817748),(1720,1040435979809603750),(1721,1603343596529418276),(1722,11363685274753373192237),(1723,4685959436814605000736),(1724,108209708004949294739537926),(1725,4685968444013859741728),(1726,1720444884832100399),(1727,7932987261437885997188),(1728,1860038328989499447),(1729,153933775552517),(1730,1878051625705553965),(1731,2576128491667288936085707815362606),(1732,66522601144340),(1735,136904298889300),(1736,136903425523796),(1737,12987016787981436035104),(1739,544971292596912164),(1741,12987079838376689066049),(1743,544982288719904821),(1744,11363649242107861958661),(1745,77379554359468629844836509),(1746,1261055728110698504),(1747,1324087980348203017),(1751,1878068120527716429),(1754,9371909826291673301024),(1756,1080973868241920017),(1757,186923084324932),(1759,2211045119104011747347490360803356),(1761,1720563082667606103),(1763,115457101791187840623108118),(1764,2150170653798176453410861072367660),(1766,153935990145032),(1767,153937466892296),(1768,1585320401457225760),(1769,30830043577577798159613956),(1770,210015244525630),(1773,1747451633954234372),(1774,2435051291319650533380),(1775,32038674285319895036256262),(1777,3468379745757912367124),(1779,262470492037476332790507159556),(1780,13909417055807471452239),(1782,69824827506753),(1784,76775866442592144233513108),(1785,69824827531329),(1786,1585320401457291329),(1787,188025011888210),(1789,7748194942240954458372908090081324),(1798,1720444884228038718),(1799,81921736704022),(1800,1261054628464869384),(1805,208914457813083),(1806,69827109068848),(1808,32038674276312695781498884),(1809,208914457780309),(1813,175930383802416),(1814,83021248331796),(1820,1315079681447600149),(1822,1603336999258267693),(1824,15089914069593136472110),(1826,53332018733109),(1828,544971292596895776),(1829,208914457518133),(1830,2150158270771006118243477641109550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722680 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fe242ec3f50a01 0x2ecc331486198b6 0x218e0358697078a 0x218a432c46f11cd) (w 0x2ec41af84d100d2 0x1d346428c090f36 0x22ec49085fd0952 0x5ee473817b020e)) (q (w 0x216c432486388de 0x24b4431890490cb 0x25a62a3884290c7 0x2c643fc49ad91aa) (w 0x37745d480d10646 0x14fc48d85091836 0x1a5c50081251b06 0x1e6c3c782790dca))) (q (q (w 0x24442fe88431812 0x218c0bb87d5135a 0x24b445d88d5020e 0x241442980970a92) (w 0x1fe2431c7f710b2 0x248446a819110ca 0x24142a4892d1176 0x219643187f710b2)) (q (w 0x239a0bdc5e102f5 0x15cc4ea846f1762 0x6ac5e58c01066e 0xd7c603822f050e) (w 0x1d4445382bb056e 0x1e6406786e51402 0x17fc6c4879b0f1e 0x664083817b0636)))) (q (q (q (w 0x5a448288bb1242 0x142449687d5012e 0x151c29f89111236 0x214c2a488d510ca) (w 0x210c43187f710b2 0x23dc05b88e682f7 0x24ba3fbc773049a 0x1fe45ba8cc509a6)) (q (w 0x7ac15b89ef0186 0x5412687f711ce 0x131c6498bec802b 0x331404f8c8709a2) (w 0x239c3fc81990962 0x246c28488b7126e 0x25a4488892d0a7e 0x21f44828169012e))) (q (q (w 0x7ae2a488d502f6 0x239c3d88c510ff1 0x23dc562892f016e 0xa5449089d70722) (w 0x7640f847f7812e 0x6ec0f58a8b06ea 0x1fdc4dd8c6b0e86 0x21f448288d5012e)) (q (w 0x7ae2a4892d02f6 0x17d42f784b11b69 0x5418d82f10ff2 0x5a404b89bb03d6) (w 0x24b40bd887d120a 0x2e200ac8430a92 0x2e64bf830d0962 0x18ba0f5c46f11a9))))) (q (q (q (q (w 0x2ed44b784a70e4a 0x17f42698ba50f1e 0x84c191834d125e 0x14fc28282d91236) (w 0x24b445d829d0232 0x11aa1bac0e50bea 0xedc03282d50136 0x26ec3a188bd03b6)) (q (w 0x301c38a40658bea 0x14242538a010ea2 0x2ed43c78799127e 0x2e942fe8d891222) (w 0x24bc48d854709a6 0x2484191834d0a7e 0x8449681691176 0x301c5d883c48137))) (q (q (w 0x28043a883970cc6 0x2e0c07f81050a12 0x3624488878f0f32 0x8b42a385fd0aca) (w 0x84448d808d036e 0xb5414d81dd138e 0x194010809b05b2 0x24844dd880b15da)) (q (w 0x3942fa892d1176 0x6440b4837518d6 0x19407e8ae480cb 0x24b2032c169125a) (w 0x9c6ee408d8bfa 0x342c5d9812b020a 0x2343cd86690d2e 0x1fe40cc84ab013e)))) (q (q (q (w 0x7ac47380e500ca 0x5442181691176 0x152446a817b10fa 0x13e43874015920a) (w 0x13fc6e883f30096 0x360c2338cb100cb 0x1e6434b894f0ea2 0x33bc604879b0f1e)) (q (w 0x23dc26681090bfa 0x15244968169002a 0x252200ac9051242 0x253c2668cef00ca) (w 0x4a43cc87510f1e 0x5dc3cd86971b06 0x26e23788f680cb 0x49447380d300ca))) (q (q (w 0x5dc49088d51ab6 0x53a04fc79b0d2e 0x19441a6809f01fa 0x5ec43e89bb0ab2) (w 0x19bc05c87f9002a 0x152449689050f36 0x31c2688a06813f 0x5dc07284a918c6)) (q (w 0x25544ca879b0d2e 0x3fe3cc87510f22 0x24b42fe809f1085 0x2d44421409f8a92) (w 0x26ec3288b6d1516 0x1334102414f96ea 0x31443fc809b040b 0x108c034884a8137)))))) (q (q (q (q (q (w 0x48c32f8bcf09a2 0x24dc3fc8227155e 0x464421874305e2 0x2ec447b85f50236) (w 0x1d4404d88e7016e 0x1e443cc8697132a 0x25a4488808d0f36 0x152449689bb02ee)) (q (w 0x21f445d892111aa 0x25c0a780fd02f6 0x21f42a48015013e 0x2e200ac90502f6) (w 0x1e0a046c5fd13ba 0x4643a1409b851a 0x215400a409f8236 0x205a00ac54911aa))) (q (q (w 0x2d5414240b989ce 0x11cc2a68a28829f 0x394334417b88f2 0x23ec05b88ea844f) (w 0x5ee0bd801486eb 0xede3f680b70fd5 0x16602c805705a9 0x23821e4c1190791)) (q (w 0x25a253c8f1016e 0xfc44ea456597e2 0x1c3e29d88328cd3 0x1e4425b84a50cd1) (w 0x17e459d85350676 0x150c46685091692 0x17bc11788d909be 0xde45d582f51516)))) (q (q (q (w 0xa542f083b1068e 0x233c468889d101a 0x324404b43b184f6 0x42432788330762) (w 0x5a40ca87e90e1e 0xe4c41943b19192 0x193c40f87e90727 0x1e6c34b880d002a)) (q (w 0x2c6c04b88c90bfa 0x203400a864f0762 0x1f121d8c46d02f6 0x193c1c94535896a) (w 0xe4e0bd880d002a 0x2334607853511b1 0x17d44068c7905e2 0x25a29ac0b71192))) (q (q (w 0x20cc13d853501ea 0x5432783930fd2 0xe4e0bd83b1118e 0xf844d7815714f5) (w 0x134c5a489b309f6 0x1d443c7896f0c0a 0x255433882210f32 0xec625485f90f22)) (q (w 0x25a29ace4b13a9 0x30bc46c470f98a2 0x1d443db4725869a 0x21223c1c5fd0f32) (w 0x202a3e2c8cb0e4a 0x203457688331c5a 0x1f240c584b10fd2 0xfc0f847f79196))))) (q (q (q (q (w 0x11642428d7f006e 0x330440585c9171a 0x1fdc067883304da 0x12a446384990e4a) (w 0x1fa440687c515da 0x20ca01fc8cb0962 0x203401f81910ab2 0x152400a84b10fd2)) (q (w 0x1db201fc3931196 0xa1415685750516 0x27540bb8c1e88b3 0x19bc302845905fa) (w 0x25bc3c889550f36 0x17f43cc87510f1e 0x133c2c789a088b3 0x163e10f82b28aeb))) (q (q (w 0x1c523b6c30b050a 0x6bc0cd865b0aea 0x66e15682b3051a 0x307c3e4806b1ab9) (w 0x5a40c8812b024a 0x20ca146c8d1113a 0x1c9455647c584f6 0x25bc3cc8751051a)) (q (w 0x12c43f486050f1e 0x1a5c3e284ad093a 0x191446c85fd0f36 0x541c988cb007e) (w 0x11642ba8c3e851b 0x25543b6878f12de 0x17f43cd866f0f22 0x2c5c27a862888b3)))) (q (q (q (w 0x20cc6b088cf1836 0x16ec14584590336 0xa3414282ad050e 0x1c94468889d0eda) (w 0x1a5c302849d095a 0x1e444aa879b0cde 0x17f43c7896f1402 0x5401f864511b2)) (q (w 0x250a0cdc3931196 0x1c5c3858c1b0996 0xa360698511054a 0x16ec6b08c1b119d) (w 0xa3614682ab050e 0xa1414685431199 0x1e6c33786970952 0x1c54500879112aa))) (q (q (w 0xf1433186cd0eea 0x1d443928177183e 0x17f43c7896f0f32 0xfc32288d90c0a) (w 0x232c256849d11a2 0x38444e80150726 0x1d02142c19b01a6 0xddc0c887c9020a)) (q (w 0xf14331828505ea 0x227413d8177183e 0x1274256872511a2 0x25bc30284b10fd2) (w 0x17f43cc87510f1e 0x5401f864511b2 0x34c07083931196 0x2af201fc8330336))))))) (q (q (q (q (q (q (w 0x1914506824f02d2 0x66c3db88d88337 0x1e443cc89550ea2 0x203401f88330bfa) (w 0xfe1c988cb002a 0x191424183b111b1 0xc6c465889d0802 0x1c944198c51118e)) (q (w 0xbc4419419b9196 0x2b840cc827f06f2 0x1ec2127c5ef0c8a 0x1fa412788d909a6) (w 0x1c9401f80970336 0x152440688d11196 0x321201fc393002a 0x10320cdc4d30306))) (q (q (w 0x263c4ac8a410476 0x134c302817718be 0x27520cdc3590336 0x9fe19d824f8686) (w 0xa16628854d1069 0x12c4142854d0fb9 0xfc00a819b0952 0xf844d7419b812e)) (q (w 0x25544b787510ce2 0x1e443c78799027a 0x2cec2fc830f05fe 0x20e209ec4b10c0a) (w 0x2dc46e428585e2 0x66c2a68838851b 0x66e01f8393002a 0xde4200859503c9)))) (q (q (q (w 0xe445a3828503cb 0x24242f7834d18fa 0xf22142c2951026 0x15ec05783cb00ee) (w 0x10c42d885410456 0x2b845f88b750332 0x9dc18c831b0c8a 0x92c12481e10626)) (q (w 0x76442381a51516 0x32e2057c1a51516 0x23ec5628d1d02e2 0x12c416a85f501fa) (w 0x209c3fe83470412 0xc6c18c80af168e 0x2be142829505ea 0x5401f854d108d))) (q (q (w 0x2d1c55981e4834b 0x17bc1a686450722 0x540cd80af034a 0x25c14a803f0726) (w 0x2be077846a807f 0x30045de83e70739 0x66e23e886c81df 0x25b20d2c2f71295)) (q (w 0x16dc65341e181ca 0x8ae18184b883cb 0x119a124c6051a3d 0x130c4ac427794aa) (w 0xe5451542858c0e 0xc4e18386c0854b 0xab21bbc47f1065 0x14f41bb41e583ca))))) (q (q (q (q (w 0xec60ca81b8872b 0x20d21e4c6630bc9 0x14f466c43cb94ba 0x100629e8a5c87cf) (w 0x20dc20083151069 0x28d21f3c3e70a7a 0x10062b3894512aa 0x14f41ca83e71071)) (q (w 0xf9e23b88ca872b 0x2222218c1190e35 0xfec2904459862a 0x1fac0798b9a8907) (w 0x11fc18a890889eb 0x2362288c8fb11b2 0x23aa288c51108ee 0x144646c851108fa))) (q (q (w 0x1cea277c4c309dd 0x14f62b3894512aa 0x15d604b80f718dd 0x2caa2bdc47d11a9) (w 0x2b5429a4595864a 0xd040b88a408a6b 0x312c57545b189a6 0x2c4c5eb470b95e2)) (q (w 0x1c6e254856712aa 0x1c9625a80df1501 0x1cee44583090fd9 0x31600e80190189) (w 0x2b4a3bac1071b99 0x1ec6259839715ba 0x1f523e2c47d1195 0x127c67647d59b72)))) (q (q (q (w 0x336441b449f8986 0x1fde2c289a88987 0x202e23e84711191 0x202c463847711b5) (w 0x23bc28e88f69017 0x204e4d884628a3b 0x2a4a16ec2dd179d 0x35d430e481782d2)) (q (w 0x13446348278616 0x234423a847b1192 0x25c45e8404d8a9e 0x1e7c15648499916) (w 0x1e7e4f589550fca 0x7ba425c9031301 0x16b62d485ad07be 0x159c4aa86150f3d))) (q (q (w 0x1e744dc8e0c8c2b 0x10641d1479f866a 0x159c569897d0f42 0xe8e30285090afe) (w 0x12b427987870445 0x14246458cb30746 0x1922111c5670c0a 0x181425484350e8a)) (q (w 0x88e2bf82228747 0x25a195c3250655 0x1c2c04b47458636 0x10d406f89c48e17) (w 0xddc18a88388f0f 0x1e121e5c4c30796 0x263a261c6610d52 0x1aa62bf860509a6)))))) (q (q (q (q (q (w 0x88e111897113b5 0x3212429c5b5131d 0x20dc2588171099a 0x21662fe884490ab) (w 0x215442248638796 0x2b9c54948558796 0x5c409d879b0d2e 0x21961e588450bfa)) (q (w 0x2154453c46f1065 0x1c5242ac865106a 0x2ecc26884231816 0x5dc6318bcf1762) (w 0x22de453883490cb 0x4a40638d8310c9 0x1e6c34b8177020e 0x1d443c88955132a))) (q (q (w 0x22dc432c5fd0f32 0xf2c422883f105e 0xc6c3ef8096916f 0x16dc55d48bd85ea) (w 0x192c6ee89f30092 0x12a407f8bb31762 0x1d443c889550dca 0x5dc6c181290f32)) (q (w 0x41c2fe879b0d2e 0x20d46318bcf07ea 0x20bc0bb883308de 0x1d4445b8359107e) (w 0xf2c42285fd0f32 0x2bdc032485590aa 0x253c41f84cd022a 0xf2c42285fd0f1e)))) (q (q (q (w 0x19208ac855106e 0x19665885fd0212 0x21562fe878f129e 0x13341e58845107e) (w 0x24be2378836916f 0x20cc2548835116e 0x20fc07f8862916f 0x25c4a1c3cb108a)) (q (w 0x252e237883516ea 0x10c64a5811b0861 0x6ac41d8bd71355 0xc6c5b182b7038a) (w 0xf2c4228097007e 0x20d4218800d1286 0x716419882b08de 0x229c41a8ae71b11))) (q (q (w 0x23404b8c3101fa 0x5c41a683cb108a 0x5c641581c50fba 0x20da0e2ca05012d) (w 0x45445b81711146 0x45642383cb108a 0x20ca0b8c5ef0371 0x2dc41b81b988e6)) (q (w 0x10c623c88328637 0x20e2451c1151072 0xf2c42281150636 0x20e208ac8a3106a) (w 0x74c59c41b98372 0x11cc41b431b83a2 0x20cc23c8835016e 0x5ea451c3cb108a))))) (q (q (q (q (w 0x5ee1e588450b42 0x6443ee84d3155d 0x318a453c169022a 0x17f43cc875109a6) (w 0x22de08a83cb108a 0x34442558b8f140d 0x250e41f87dd15ce 0x20d40bd88b71071)) (q (w 0x11bc0bd883902ee 0x20dc4f68854916f 0x189441f88b71297 0xf2c422817b1072) (w 0x11bc4a5417b822a 0x211408a8625107e 0x11e441c48b78796 0x11cc41c48b7916e))) (q (q (w 0x16e45398a9e9297 0x26543cd866f0b76 0x14624b4c0e50f22 0x20ca1b7c56b06de) (w 0x134c2ec456b82f6 0xe9c41e856b1086 0x18043c7896f1402 0xe9e1e58845022a)) (q (w 0x211445b83b51451 0xe9e1d388330796 0x83a14fc4d3053d 0x133442a420f96fa) (w 0x2e6420e819e876b 0x176645b8832833f 0x90a42ac3cb1089 0xddc4224243865a)))) (q (q (q (w 0x3de07b809686ef 0x25a410c5731041 0x8cc28d48b79556 0x16bc1b485bd0516) (w 0x1be41568b37093a 0x1a544f58667129e 0x634181868f0d1a 0x25b6181865c8a37)) (q (w 0x1a3c28d84ad0ccd 0x10642b68a4a8a37 0xa6614c809692fb 0x25fe303849d1459) (w 0xda465382151acd 0x299a10cc3010432 0x21124d7c7330f5a 0x57c56849b18a8e))) (q (q (w 0x52434b86fb06c6 0x57e18481810d3a 0x12d44d7869d0295 0xc7e18f8096936b) (w 0x25a0dac1b5012d 0xaf404b42b98572 0x7060e08096857b 0x25a160c2c1012d)) (q (w 0xc6404b42bb8576 0xafe15f80968633 0x25a15bc2b7012d 0x3cc04b4937926e) (w 0x3b6076809681e7 0x25a078c0f1012d 0x176c04b40f981f2 0x17862f080968bb7)))))))) (q (q (q (q (q (q (q (w 0x25a2efc5df012d 0xa5404b41bb8376 0xa5e14b8096852b 0x25a0dec1bd012d) (w 0x28fc04b49b994de 0xc5e18b8096938b 0x25a4e4ca37012d 0x2dd404b49dd96b6)) (q (w 0x280e54e809693db 0x25a502cad7012d 0x2d3c04b4a0d962a 0x213e42780969457) (w 0x25a516cc31012d 0xec04b4a2f95f2 0x279e4f380968077 0x25a51acb59012d))) (q (q (w 0x2e0404b401f803e 0x28fe58f8096946f 0x25a0e1c1c3012d 0x33a404b4a559a86) (w 0x2996614809694bb 0x25a533cd69012d 0x154c04b438f871e 0x1b9e37380968aa7)) (q (w 0x19e2536cdf1012d 0xbc404b46798542 0x298e1508a6285e3 0x2f9a537ccf5012d) (w 0x143c04b4a738542 0x29e666b80968a1f 0x25a53dcc05012d 0x2f6c04b48d391a6)))) (q (q (q (w 0x27664ec80969517 0x25a549cb45012d 0xe4404b424d849a 0xa8615085cc8723) (w 0x25a2e6c6cf012d 0x2d8404b46cf93de 0x2846508809693df 0x25a3bec77d012d)) (q (w 0x13d404b48b99172 0x25e38d809689eb 0x1c6e1cd8a091b41 0x28260148027152d) (w 0x2a5e47c8d0710e1 0x2a76474839511c1 0x9c647c82711261 0x2a5e0b580df152d))) (q (q (w 0x12d406f82f5081d 0x2a960ca83b711b6 0x143c47785670725 0x12d406f83a1106e) (w 0x236c07a85f7152e 0x2a5e5528195076e 0x276a552ccd50a1d 0x23dc55288ef16aa)) (q (w 0x14242bf8c8c954b 0x388c1b685349557 0x255430285671bd2 0x1dfc3c7896f0f22) (w 0x39c2074aad8f2e 0x2c941db82f5096a 0x2ab447b864f149a 0x23cc2fc87910cbe))))) (q (q (q (q (w 0x2a5c46d88a51022 0x136413f40e786ea 0xfbc438427f89c2 0x1460838050949b) (w 0x34841be82790f9a 0xbd452683750c8e 0x2a5c14487df01ca 0x17f43cd86e510e2)) (q (w 0x113428e47cd91b6 0x1d1c3678127109e 0x86c0ce80430092 0x27cc4ea86af0c3a) (w 0x383426c86bd1352 0x22f4469893711ee 0xa3c6418daf076e 0x8e41ff85bb0b7a))) (q (q (w 0x18ac49c82cb059e 0x21c445288f306b2 0x26543cd86970dca 0x25bc3c88955128a) (w 0x181446d85fd0f1e 0x2a5c3e68a7906ea 0xdd443883411022 0x204454b87cd14f2)) (q (w 0x67641b8871020e 0x1e4407486d90565 0x24e228ec79b0cde 0x279441b46d982b6) (w 0x236c07a83b7033a 0xdd40ac86d88e8f 0x25bc5048acd0e8e 0x1e3c34b866f132a)))) (q (q (q (w 0x236c074879b0f22 0x156441b41598bfa 0x204447b864f0ab3 0x3d41db819d152e) (w 0x24fc51346d991b6 0x114421b878a8f9b 0x3943e6867108ae 0x25bc2c281628f9b)) (q (w 0x213e36c85fd0f1e 0x236c45288f30f99 0x1e444aa899502b2 0xdd442786d90bfa) (w 0x57470641598e8e 0x14dc09288f11916 0xdd407388ef02b2 0x1a5c4b7883713ca))) (q (q (w 0x3942fe879b0f1e 0x236c07a83b7033a 0x56606f8d6e81cf 0x4ac023856d101d) (w 0x97c05f867108ae 0x12d406f816b02b2 0x25544ca879b0d2e 0x20da05fc5fd0f22)) (q (w 0x20da29bc5a1154a 0x1b3c51f46d98a1e 0x2aac4788a6f03c6 0x159c6f48a270e06) (w 0x14dc24c86d911de 0x23cc05f83b70e8a 0x2a5c14a85a1114a 0x1e3c50083750c0a)))))) (q (q (q (q (q (w 0x67407389ed0bfa 0x14fc51440bf91b6 0x289c3818aab11e2 0x23cc30289db1bd2) (w 0x1e3c50088c9114a 0x159c300879112aa 0x5c41ba41e391b6 0x20440ac83b703c6)) (q (w 0x2a5c0ce85a111b6 0x1b620b8c0bf01fa 0x23bc0ac83b70e8a 0x39c05f80fd02e2) (w 0xeda05fc19d11b6 0x193c53d80f50ab2 0x2a5c0ce80bf11ee 0x232205fc81111b6))) (q (q (w 0x39e41b88f70a9a 0x5c625d84bf0189 0x39320cec5b90a59 0x16a470d82e117ca) (w 0x1e444aa814f1bd2 0x268467987970efe 0x17ec1e9878f12de 0xe5c29e41e38c0a)) (q (w 0x255471186d113aa 0x270c56044bb8ace 0xc4e17d8312897f 0x14de18581ad0da9) (w 0x11522acc4ad12f9 0x24ca22acc0d1602 0x25540f245a98b6a 0x261464541e593d6)))) (q (q (q (w 0xa3c3028dfa8db3 0x1f3600a88968e8f 0x3882407c96511b5 0x2cb429e8be10066) (w 0x1c52427c56712aa 0x38408f865b1ba2 0x234e2398886823f 0xaf249bc61908ad)) (q (w 0x14f22e0c5c10b9e 0x1fea313c9550c4e 0x55c16543b7876e 0x2fc476415582aa) (w 0x20da4bec4490952 0x2d7a4c2c8f9009a 0xcac6ed49c38952 0x279625482228657))) (q (q (w 0x17f24f5c29715f9 0x16dc30e429f853e 0x12c433349f3855a 0x41c4384667861a) (w 0x224c1da4a278212 0x23d647a8622947f 0x23e2526c0f10579 0x11e44834a6f899a)) (q (w 0x253c4b789a694f3 0x29ee23788f8934f 0x333a516c09f1459 0x13e254bc109099a) (w 0x16d42c844f9949e 0xf222c8c56d0c36 0xf2634a87511b06 0xf222c8c4ad0b21))))) (q (q (q (q (w 0x16421e4ca431942 0x16462668dd112ae 0x255e265857f134d 0x83a09ec4cb0279) (w 0x1bec1b1879112aa 0x34d2107c5fd0f36 0x17645b24aa58c86 0x20fc26480648bb3)) (q (w 0x20e42fe878f129e 0x12c33140658862 0x4242338d830252 0x13ec6e8849d078a) (w 0x1a5c417883f1962 0x1d443c7894f0f36 0x20b40c685fd0f32 0x10c441c85d9022a))) (q (q (w 0x10c441c84cd00ca 0x13ea032c833125e 0x249a218c4c5093a 0xa7c42344c589a6) (w 0x19603288548bb3 0x322c3da89fb10c5 0x1ed44fd885890c7 0x21661e583351272)) (q (w 0x20b4431856b1085 0x200c416485990b2 0x19441a8859022a 0x6e60dc885990aa) (w 0x6e441b80b706ed 0x19441a88591072 0xdde199892a8373 0x54e04380f302a5)))) (q (q (q (w 0x20f241bc0b7106d 0x89a0dcc1b90f1a 0x1e6c33780e50dd6 0x1bae5858456844f) (w 0x20cc0dc84d31295 0x250c255885c90b3 0x12ae03288350fba 0x17f43cc87511535)) (q (w 0x4544168065106a 0x20e423b884510b2 0x9543ec485d88e6 0x30242dc852e90c7) (w 0x272c544893f089e 0xf1438a8a0701c6 0x1e444ca879b0d2e 0x14be2fe878f1402))) (q (q (w 0x131c42e84f31282 0x6e4286882f107e 0x20b42398839031a 0x25544ca8859022a) (w 0x19441a85fd0f22 0x1e3441e8477108a 0x11cc268883889e7 0x8d20dcc4f30372)) (q (w 0x13ce263823582fa 0x20d441b81b91065 0x11aa0dcc85500ca 0x1e362fa84470232) (w 0x20de26384d10469 0x11441ee80e31511 0xf74503444f889e 0x2ad43c843dd88ae))))))) (q (q (q (q (q (q (w 0x34bc66444578bf6 0x12a43328bd71312 0x1d440be89550ace 0x211430087910f32) (w 0x32745d8842290b3 0x1e6461a8a010ea2 0x180464387910f1e 0x19441a882f107e)) (q (w 0x6e441d883d0a12 0x21741af883690bb 0x1d346318539107a 0x21140c685a10952) (w 0x20d40bd882d0796 0x252c41f882f00ca 0x169c1ff86bc82f7 0x1b40cf867509fe))) (q (q (w 0x21840238c710936 0x1e6c34b8d890e42 0x1dfc3c88945132a 0x1e643a88d930f2e) (w 0xf2c42c419f8c02 0x45441684731072 0x20ec417883f0c4a 0x210c03288350372)) (q (w 0x20bc2ec849b82f6 0x1d4437a45a7907e 0x15fc3c787991402 0x169e2d388548bb3) (w 0x93a2ecc5090bb1 0x18a431784130c1a 0x25bc417883f09fe 0x1d446c98bad0f1e)))) (q (q (q (w 0x1e444a2836f0f32 0x19441a81b91076 0x211430087970efe 0x126c42384d30796) (w 0x3392127c17b1086 0x11340cf460d8936 0x13ec27f85a30a2e 0x20fc127860d14c2)) (q (w 0x210c0dc883b105e 0x1d443c8894502f6 0x19441a86010f32 0x20aa127c3cb108a) (w 0x54c0718a2d0342 0x168c19188a7033e 0x13fc31687c10932 0x1e6c3728a6109f6))) (q (q (w 0x1c544b487450b76 0x1e3c4b785b3183e 0x1e643a88d93175a 0x17c42be8533039a) (w 0x20f41278507074e 0xf2c42286010bb2 0x126c42385a7105a 0x20ec22d817b1086)) (q (w 0x20bc03288350372 0x177424d8ce5107e 0x1e3c4b7824f0b66 0x211c1e588450c02) (w 0x54e4a581770936 0x20ca074c0e90e35 0x88428f415382a6 0xf2c514884482f7))))) (q (q (q (q (w 0x20b20a9c06502a6 0x12ac656419f8ad6 0x1e6c3cc86970ea2 0x1f740c38065106a) (w 0x17f4451883902a6 0x2112032c3cb108a 0x1920d0c3cb1356 0x67c032c1a1132a)) (q (w 0x68612f85fa833f 0x210c032882d022a 0x1f741e58845033e 0x20bc0dc883b02a6) (w 0x4561338065907e 0x2efa0a9c04d1065 0xcdc4b5419f87da 0x88653380648373))) (q (q (w 0xfdc2c584db07f9 0x192127c96f129e 0xc0c30a42678a86 0x14ac12b868a874f) (w 0x143c03243cb8a5a 0xff630385c687db 0xe820eec1dd00c9 0x42c32a449b8952)) (q (w 0x12409041018202 0x1ab40808ac31c22 0x21ba080c7850d46 0x61428041218952) (w 0x19bc0804185883a 0x17f43cd86e50d2e 0x21bc05b88708203 0x40614481008957)))) (q (q (q (w 0x18aa283c853132d 0x394369450f939e 0x147e29d80648a2f 0x1a7a299c54d00c9) (w 0x1e444aa879b0df6 0x310a29dc7990ea2 0xf14107831317ca 0x63c1af84310d9a)) (q (w 0x25bc3cd86fb0c0a 0x17f43cc87510f1e 0x83e0e98de6831f 0x1920ddc1bb00c9) (w 0x151403241b5836a 0x77e0ef80648863 0xaea0dec1bd00c9 0xe022a1c5c50baa))) (q (q (w 0x1f52136c64f04da 0x12a446345459546 0x88e11188ce8ad7 0x192179c29705e5) (w 0x92e12581f183e2 0x15f62e185d30575 0xd241088b5306f1 0x162e0da88008693)) (q (w 0x16c2138c27111d1 0x181443f87fb0962 0x1fbc0b687ce8b47 0x271c032416d8f7a) (w 0x118e26e84628b4f 0x192178c2f100c9 0xe54467404d809a 0x153e2a780648b63)))))) (q (q (q (q (q (w 0x1ad42e2c3ff0a41 0x1b2a2e3c5b71552 0xe5447845d981be 0xa544eb80648bbb) (w 0x183645c80648be3 0x327a0edc1db00c9 0xc0472089d51732 0xa7c46e417d82fa)) (q (w 0x1a2e1ef8a3c8c5f 0x25fa34fc2670e85 0x153438f46ad8912 0x341a2a6c0650e86) (w 0x7c27a46cb82ee 0xb462e782d089eb 0x9aa150c55b0541 0xa54104426b8322))) (q (q (w 0x2e632180b88413 0x343a2e7c5550c7d 0xe54616463f82ea 0x16362c689f08da7) (w 0x262a08bc1d3022d 0x83410146f58aae 0x8362aa8c3e8407 0x202235cc3850d71)) (q (w 0xe143b7471b865e 0x1c7e2c387f6870b 0x357a0f2c30303c9 0x1274142476f8996) (w 0x16460bb8590850b 0x105a127c3a9049d 0x38c504441781ca 0x1ef62848c1a8f0b)))) (q (q (q (w 0xa5416185ab10d5 0x280c176857c8b57 0x192176c5d30b86 0x9cc032426f84de) (w 0x6de0db806484e7 0x19213cc27900c9 0x151c032427b84f6 0x14fe29f80648a8f)) (q (w 0x192134c26900c9 0x1d4032407b80f6 0x1be037806480eb 0x192039c07300c9) (w 0x6fc03241d983b2 0x19603c8064837f 0x1e7203cc3030a35 0x41c0ba8e2b09ca))) (q (q (w 0x13941b1451b865e 0x1bec28d47c1937a 0x2e723eac5fd0f36 0x16dc66847dd893a) (w 0x367a2dbcd970bfa 0x3941138515126e 0x1e02113c791132a 0x17fc113849b0af2)) (q (w 0x1a7e34f871d01ca 0x2e460800b0a91 0x8e42e3469f8d3e 0x171e16582cf051e) (w 0x1e444aa84890a75 0x1e643a8850107ea 0xf5432d825a8913 0x10942e3425b8f7a))))) (q (q (q (q (w 0x171e302832f0d6a 0x3840938027055d 0xafe2f082be855f 0x1c763fd8ba1165d) (w 0x8c15485bd0d35 0x245a011c0270052 0x1b2014c925072a 0x19641e286750836)) (q (w 0x12607180491396 0x9a613982690421 0x2d1a154c41309f9 0x11e446444fd83ba) (w 0x24c234dc46d0ceb 0x7c42f782530f26 0x1e060ed805905ae 0x15605a80550161))) (q (q (w 0x43c4ba85271585 0x191c46c40b18b72 0x149c4b2886c8a4f 0x175423045279192) (w 0x3f416a82db0646 0x253c2f981dd1652 0x17f43c7846192de 0x233c4b2886d09be)) (q (w 0x1e4c26f86d88f27 0xab401781b28db3 0x1a1c17e828b1246 0x46c16a402f8d4a) (w 0x1744482411b83b6 0x4dc06645d191fa 0x4de1a68a2c819b 0x1b944b787111795)))) (q (q (q (w 0x17ec1a0879b0f1e 0x25544b785c68d4b 0x1e6c3c8878f0dca 0xb540ec82108b8f) (w 0xa6e43589f50536 0xc601980311399 0xaaa388c2fd164d 0x1e3c3378a0117e6)) (q (w 0x28da155c5ff0f36 0x6ec0da800b13ea 0x12cc198866a8017 0x135c1458b7b157e) (w 0x145c072896d09ba 0x8f61818109047a 0x26044d083bb1b91 0x18142848b170c56))) (q (q (w 0x15cc0d685188777 0x241428f88fe8a2f 0x24142a088ca8bff 0x19ae23788ca8c57) (w 0xde23c9c5331195 0x11123fbc34d04f6 0x39468343bf877e 0xd3408d480982ee)) (q (w 0xde42c582b68237 0x260418280168b17 0xd403e401796e2 0xc160cb870a80fb) (w 0x8442c4826f06f1 0x18d431b86110b3a 0xdc60ca83708c6f 0x7400c80130a99))))))))) (q (q (q (q (q (q (q (q (w 0x6602c81f08027 0x2b9200ec1bb0579 0x20ae444805982ee 0xf12416c0b71191) (w 0x20be3ec86918d22 0x2752243c5f7090d 0x41c3e04833980e 0x20d61618735065a)) (q (w 0x215a395cb370e55 0x388c06a80e304b6 0x122c24648379b76 0x266c24484fa891b) (w 0x1e643a888a10f86 0x1af4507802e9073 0x1ab411982650d8e 0xc0c2d78e490432))) (q (q (w 0x1e6c33786fb031a 0x1e3c500879112aa 0x20ee30087990ea2 0x2a241ec8210f29) (w 0xc9422f832b19f6 0x16c181821906c6 0x7bc1d5852a80b7 0x87c3c585bb0b96)) (q (w 0x79415682b30966 0x3940d28a6b1b3e 0x1e6c337889d0a3a 0x23541d3878f1402) (w 0x1e444aa830307fa 0xab644388cf0bf6 0x1bec195c1751069 0xeae30083a78f36)))) (q (q (q (w 0x14ae2f886cf0441 0x2ecc3f28a771081 0x29a4466825d064e 0x5d4295888506d2) (w 0x1e4446a88d1113a 0x28043cd86970df6 0x17643f485f90f1e 0x172c6a8886c8b97)) (q (w 0xab42fc879b0df6 0x233c05b88c9110e 0x23345c882b68b97 0xfb45c586cf14d2) (w 0x2dc464886d0be2 0x1bec19588cf05ea 0x23442e585f90f36 0xab646382ad110e))) (q (q (w 0x14740f2822710ad 0x18040728d9f0f22 0x1f7c43680b90426 0x1dc424382ad0b42) (w 0x172e05b88c90606 0x4c2bb808f0459 0x2e1c31a81b50c1e 0x17b42738643154a)) (q (w 0x15e2047c323063e 0x8b615b81c101da 0x1764442808f0fd1 0x2e2a047c273101a) (w 0x6d404782f5045a 0x21b405c85f102ea 0x172c1568487101a 0x1bec468832a811f))))) (q (q (q (q (w 0x23c05cc5fd0f36 0xada047c0b71192 0x23c463422d89ea 0x20041bd408f910e) (w 0xfb42a8427384de 0x26ec2f685f705e2 0x1d141398380855b 0x169a139c647032a)) (q (w 0xc7e31a837d0c22 0xc7e18f83231a79 0x1fa21bdc2f5102e 0xc7a1bec3b101ea) (w 0x25344ff82f5032a 0x191c1be886d0512 0x21b402887c8863f 0x9cc15683051532))) (q (q (w 0x1e6c372866f063e 0x23c32385ed0bf2 0x14624387db09ce 0xab6072837b0fbd) (w 0x2dfc0f3807d03e1 0x6d418283790b16 0x191c2b282730632 0x348203ec08f04f6)) (q (w 0x1fa43cd83710dca 0x21b422b85f90512 0x1da40ff807d0726 0x1f6c02885a104f6) (w 0x23c243864709ce 0x146463882d118e 0xda203ec413193d 0xcc4193817d0d22)))) (q (q (q (w 0x364c03e86cd0f4a 0x26545e6879b0df6 0x1e643a88bb10f22 0x377461b86be811f) (w 0x2cdc08287850cc2 0x6946ad8bb30e42 0x1a5c37d808f14e6 0x26545e6879b0cde)) (q (w 0x33740ba86010f22 0x1e1449f408f88b6 0x1f46c987210e2a 0x19bc41581771762) (w 0x2f343cc87510f36 0x3943008791132a 0x116c66e808f112e 0x24ec2ae8ddc811f))) (q (q (w 0x2cdc5d98785008e 0x1bec0ba87211b12 0x2f343cd866f0d2e 0x19e43008791132a) (w 0x3374047888d120a 0x30dc35d404788b6 0x2ecc082893f1bba 0x1442998046811f)) (q (w 0x5f60e681f0808f 0x12cc10f85150525 0x79428e82b3172a 0x19bc3c8830314d6) (w 0x11a0f3c0e50f36 0x142023c05108e6 0x414036421f88e6 0x1c841598d89004e)))))) (q (q (q (q (q (w 0xa4e2fd879b0cde 0x6cc6d3804b0555 0x198449f88411812 0x1ac414980d301c2) (w 0x28cc35f86770d4e 0x28043cd8697064e 0xa4e11985fb0f1e 0xc0c44442ab8312)) (q (w 0x1aec013893e863f 0x1c8438882b31b12 0xace2fd879b0cde 0x24ec193c7410cb5) (w 0x3841bdca330526 0x86411982b301a6 0x1bec18185af1c92 0x1e444aa879b0cde))) (q (q (w 0x238c0c688a10bf6 0x1f9c069805a8567 0xacc14482eb063e 0x19bc4aa8a01031a) (w 0x1e3c37d86e50d2e 0x238c2fd879b0f22 0x79202dc8891142 0x16da0f2c7110b9e)) (q (w 0x28cc2e786a70366 0x255433782191856 0x17f43cd86fb0f22 0x9941af81e501c2) (w 0xd8c119802f0d8e 0x8643cc875104fa 0x1e444aa866f031a 0xc0c2fe879b0df6)))) (q (q (q (w 0x238402d88dc805f 0x11e0288473008e 0x11c2cf81e70bf9 0x22541ef84f880b7) (w 0x253c3cd8697159e 0x17ec3cc87510f1e 0x2214069837a8367 0x19ec10c8e491b06)) (q (w 0x1a5c37d81750212 0x1e444aa879b0cde 0x228447183030bf6 0x238c12188e111b6) (w 0x11c02d88891142 0x1ef41cf8d78808f 0x151c43a405b8a12 0xf7406a80e304b6))) (q (q (w 0x6345e78c6307ea 0x337439a88730242 0x1e6c34b86fb016e 0x28043c88955132a) (w 0x17e43cc87510f1e 0xadc0678a0683cb 0x79e5b782f5036a 0x1404260848907ea)) (q (w 0x34242548d9309f6 0x1e6c34b85a11376 0x1e643a88791132a 0x29c2159c175052a) (w 0x19846c483c50d66 0x388c1cd844d0cc6 0x14243de8d270dce 0x1b3c47e85670cbe))))) (q (q (q (q (w 0x168405b8cdd0a56 0x1e444aa879b0d2e 0x1e5c3bf878f1402 0xc7e45485f10bf2) (w 0x1fbc1bdc3090bb1 0xacc5d9831f06fb 0x17dc32981e502ea 0x2dc66e804700a2)) (q (w 0x17e43cd86970b42 0x21dc32982b283cb 0x17dc2fc81e511fe 0x168405b8cdd008e) (w 0xace159860083cb 0x13ec1fa894109e5 0x22ec2548175190e 0x265405b8cdd120a))) (q (q (w 0x1e643a8879112aa 0x20dc11a431f8bf2 0xfd44a08cf107ba 0x84c2d5423598c6) (w 0x36245fc80fd0da2 0x272c487825a873f 0x25544ca839f01c6 0x1bec1ea87910cbe)) (q (w 0x1e6c34b81750f7a 0x38e2fc878f1402 0x7940288533063d 0x30ac1fa886284b7) (w 0x2f3c63180c71762 0x96c47f88b102ea 0x1bec4ca89550ea2 0x17e43cd87910f32)))) (q (q (q (w 0x31e0f280b719ba 0x26645eb8ca30361 0x13043558b6f0426 0x194c2548c631506) (w 0x201c44185f70b42 0x22340bb8995052a 0x1acc381805a83cb 0x1344366871504b7)) (q (w 0x2f3c631888f1282 0x2ec40f2889704ce 0x2554500875102ee 0x1e3c3cc8697132a) (w 0x219c2fc879b0f22 0x31c4418891111a 0x31e05b804719ba 0x349c01989a30f11))) (q (q (w 0x28043c889450a12 0xcaa0f2c5f90f1e 0x2f741d3431f9202 0x17e43c889550952) (w 0x1e6c37d831f073f 0x15a218fc0c70bf2 0x2ec429743a7872e 0x224c0bb82a91b26)) (q (w 0x792226c4a91122 0x159c56986230c12 0x1cd4254844d17ae 0x1d443c889550586) (w 0x224444985f90f32 0x224c4468865111a 0x31c1618735063e 0x79c24440c7808e))))))) (q (q (q (q (q (q (w 0x2a6c63184130982 0x5d46c986530952 0x204402385f7052a 0x167c47688a511e6) (w 0x26543cd8697016e 0x17e43cc87510f22 0x126a0f2c5a1018e 0x25c2b381e7819e)) (q (w 0x113647983aa863f 0x167c0f284ab016e 0x8d454d41e5818e 0x1d440f2818d0952) (w 0x1a5c4ca89551402 0x1e443c787990df6 0x229447685f90f36 0x31c2cf88f111e6))) (q (q (w 0x18642d640c7816e 0x87c06341e58942 0x16041b786be818f 0x1e5c3bf80e30cc2) (w 0xf5434b87bd0a12 0x1bec3c78a0102ea 0x25542b3842d0f36 0x1e444a282810736)) (q (w 0x151c4778bb30bf6 0x1a5c45288f302ea 0x38e05b85fb0f36 0x23cc071832b0955) (w 0x2dc2fd879b0df6 0x38c29988f681c7 0x2dc063859f11e2 0x2132063c04700a2)))) (q (q (q (w 0x12a44ca8955151e 0x2224121886e81c7 0x87e06388a111c6 0x1d440198c070d71) (w 0x1e3c3cc8c011402 0x1424693849d095a 0x237c37385fb0ace 0x17c40ba852b09ea)) (q (w 0x2224023813b043e 0x237447088e711c6 0x20e4300421f818e 0x87c44487eb030e) (w 0x14423980c711ba 0xc4c62b8016843f 0x2754256853a802f 0x63413e86ad1042))) (q (q (w 0x18043c88955128a 0x8d41838016846b 0x14241ea87bd180e 0x1d442a388df1856) (w 0x1e6437d86971402 0x18040c6879b0f1e 0x228447188890c4a 0x87c2d0845b11c2)) (q (w 0x31c46e80c700a2 0x32c200bc05108e6 0x360c344843d017a 0x1ef44a781090abe) (w 0x1e6c34b878f1402 0x237c60b81750c02 0x18043c78a010a8e 0x222402380510276))))) (q (q (q (q (w 0x239c00b88db1142 0x1ae2023c0c711c2 0xcc60b8607096e 0x10045008b310c46) (w 0x349c3c8878f12aa 0x159c28488e30bf6 0x9040f840bd91be 0x151c05e421f85a6)) (q (w 0x239c02387eb1336 0x5c46d88e100a2 0x5e0288533018e 0x183c52b80990189) (w 0x151c02840479376 0x1f45d88d5c8133 0x1e6c34b81771ab6 0x3a41d387990ea2))) (q (q (w 0x21e4439887512d2 0x26543cd866f0e6a 0x3163008791128a 0x31e5eb82a70935) (w 0x159c25d85811095 0x25a471e89a305fa 0x23fc33c88fd1062 0x251400a88091202)) (q (w 0x1dfc3c78a010f22 0x26406286010f2e 0x31639a8017002a 0x2fa11ac0b711d9) (w 0xa9e05b824188e6 0x31600b8051018a 0x1fba169c2790e01 0xb4c3e8440188ae)))) (q (q (q (w 0x126c32582f5044e 0x3941a684a910a2 0x89e30087990ea2 0x185415182011791) (w 0x349c3c88c010742 0x23f428485fb0ace 0x80611388ff0cf2 0x16d455a8ad30fe1)) (q (w 0x26544aa87c308a2 0x100453186010f22 0x5c00a80990402 0x14423980c5818a) (w 0x89e05b80be8403 0x31600b8201018a 0x25c2da80cf1099 0x265452888750c36))) (q (q (w 0xb4a100c4a912aa 0xadc3e881b51002 0x80436580cf012e 0x1e443a284a90c96) (w 0xa8e2fc87990ea2 0x2f7442d831f0fe1 0x5415187c30402 0x255439a8017018a)) (q (w 0x1a0a151c5f90f22 0x112c6ee829102aa 0x49c1d0804302e6 0x41c06786cf1b12) (w 0x1b943cc8745056e 0x49e2fc879b0d2e 0x1fbc25a803d109d 0x268c28c81ab024e)))))) (q (q (q (q (q (w 0x142469385670736 0x240447f887311fa 0x255450080990546 0x17e43c8878f128a) (w 0x1cd400b80c5002a 0x280463d8be2824f 0x34fc3c841558982 0x2ec42fc8d931512)) (q (w 0xc7e3f8816b00fa 0x26544aa8c811099 0x1d3418f85f90f22 0x33c22d8cdd0f86) (w 0x213c2c18b68863f 0x2a143c88a010743 0x12d42ec830f0bf2 0x23fc47e87ef0ace))) (q (q (w 0xadc06780f3063e 0xfb401081bb039a 0xbc409b8cdd05ae 0x26ec093834d052a) (w 0x116c00b80c5002a 0x49e02884730bda 0xc7e2f782f107d9 0x26411382a30469)) (q (w 0x188a151c017024e 0x2f5c65186270436 0x160c2c0897d0ace 0xa5416b81cd16d2) (w 0xe9c15185ef069a 0x26544a289551402 0x23bc3c8878f0a12 0x17e445288f311e2)))) (q (q (q (w 0x89c11a8099016e 0x5c00a80c5024e 0x2aec03e820e818b 0x1c5449f8326824f) (w 0x368a0c5c18b00fa 0x83e0ca837f022a 0xa8e24683bd1479 0x1b9467e83b30d95)) (q (w 0xc9e14485f90f36 0x1ae42568419190d 0x33ac393803300fa 0x238c2b38d2702ee) (w 0x1e444aa89450a12 0x542fc87990ea2 0x237c00b88dd11c2 0x2bda1d9c0c50132))) (q (q (w 0x2ea423988db1a56 0x392c4d18c9b01a6 0x25544a78a010062 0x1e3c37286970cde) (w 0x14dc5c1879b0f22 0x228447182890bf6 0xecc2b388e10a12 0x54062809911be)) (q (w 0x902018c051002e 0x6bc35c8a01182e 0x1b5425b84a50f1e 0xc3408185fb1706) (w 0x21bc2f783b10fd6 0x237c1d985670062 0x238447189bb0132 0x14400b8015018a))))) (q (q (q (q (w 0x6f41b588de8063 0x31447080150356 0x1b2a04cc0170062 0x40e3a282b7019e) (w 0x151c0e683a111bd 0x1f2c13c807b03e2 0x1fac3e1864b007a 0x251447180990206)) (q (w 0x1e3c500879112aa 0x237430087990ea2 0x5406288e10062 0x1b9a03dc051002e) (w 0x151c46f80bd028a 0x11cc46d895d019e 0x17ec0bf879b0d2e 0x9cc18287eb0f96))) (q (q (w 0x26ec437807b0c8e 0xc4028801511c2 0x12ba03dc0c5002e 0x1ae427a80998306) (w 0x1c9c0d58033056e 0x16042b38d2719d6 0x2554500875116d2 0x1e443c78799128a)) (q (w 0x7341c888e30bf6 0x237c2848295168e 0x2dbc2748244817b 0x191c1bc826f14ae) (w 0x2d1c0ec80bd11ba 0xd3414a82f1063e 0x2384018807b0bde 0x5c4dd8015018a)))) (q (q (q (w 0x5c2998050802f 0x221c72288ca802f 0x1464e880168063 0x5d4390808f1b11) (w 0x69446680e91232 0x19bc4ca8bcd01ca 0x1e6c3c886fb0d2e 0x2dc66e80510c02)) (q (w 0x2dc464803111a6 0x162018c0170a7e 0xd340ee82d501fa 0x232c018801710da) (w 0x2a7c5d7810080a3 0x29a4063861480b3 0x16203dc8d5119a 0x148c03d850d01ca))) (q (q (w 0x19bc16187350512 0x17f43c889950f36 0x232c02880170952 0x20b2028c0170a7e) (w 0x14202cc0170a7e 0x2c12028c0170a3e 0x21b203dc4fd0ba6 0x144113807b08e6)) (q (w 0xab203dc0170062 0x17f43cd86970dca 0x17ac32384e700f6 0xc402882270ee2) (w 0xacc4434031802e 0x1ee1be888c80a3 0x14444b837b0ff1 0x2dac4fa81c100f6)))))))) (q (q (q (q (q (q (w 0x7743b985f11ae2 0x5c3b8886d052a 0x194c22d8cdd0062 0x147c00b853f0bee) (w 0x29c4de4051802e 0xf14366881908be 0x1a5c1618735082a 0x106c0c685fd0f36)) (q (w 0x23e39a824280f7 0x38e418886a70dd1 0x188c24d86091c7a 0x19942b38ad30a26) (w 0x223c4a2895517ae 0x216c2fe89d10f22 0x12a41cf8893112e 0xb0c39a8031002e))) (q (q (w 0x90c44640a780a2 0xb0c39a80a71202 0x1cd443240a780a2 0x25545ee85a10586) (w 0x14425485fd0f22 0x29c29c88cb014e 0x2dc4774051802e 0x159c0f386e6814f)) (q (w 0x2dc47b40bd8952 0x5c4e880a7017a 0x21ca053c0510062 0x29c11a40c58656) (w 0x14600b851f00a2 0x2352053c29509f9 0xc44e888cd017a 0x8044d540c7802e)))) (q (q (q (w 0x113c0248ac681d3 0xaa428081251812 0x5dc5d881071766 0x1b9434b89950ea2) (w 0x17f43cd87910f32 0x151c07480bd121a 0x1cd406380150952 0x5c0188051014e)) (q (w 0x14fc00b851f1196 0xdec3f44049802e 0x2dac4fa81c111a6 0x7743b985f11ae2) (w 0xc4239886d052a 0x1463b880170092 0x1bec468832b110d 0x14423985f90f36))) (q (q (w 0x21b2028c0590092 0xe0406781691a0e 0x200413783190b16 0x89c27384730c6e) (w 0x12402880a70c8e 0x5c2f587710062 0x5c29f88c68063 0x133468c40178062)) (q (w 0x302406980fa8063 0x34f40838abb1b06 0x1b9414481770d96 0x1262fe879b0d2e) (w 0x1b0c53a40518a46 0xb4202cc1ff06a6 0xb544ef8be3080e 0xf04059405980b2))))) (q (q (q (q (w 0x285a059c3bf088a 0x944059809f00ee 0x183c101863b14fa 0x2ce0c8834d0bda) (w 0x2b4128805d10d1 0xf043c6405d869a 0x1c603b80710d3e 0x4c045842b00b9)) (q (w 0x141202ec1910166 0x2bc05685d70112 0x6441a685ed0812 0x1de21383d1078e) (w 0x9d4128804714e9 0x27c0438bc3015a 0x1741e3842700ee 0x162023c19100e2))) (q (q (w 0x1bac24d40598ba6 0x12842d6405d8952 0x1de2568bc480e3 0x3432043c2fd17bd) (w 0x6341448c970e56 0x1bc03a8742815b 0x2be195886c80eb 0x18043cd86fb11a2)) (q (w 0x1a4205ec8870167 0x1f7441740c79856 0x11bc05e40e99856 0xaac3ec40bd802e) (w 0xc0c03b85af0432 0x233c44e807d0fba 0x1bec22d82c319ba 0x1e444aa879b0cde)))) (q (q (q (w 0x63430087990ea2 0x7c258815e81f7 0x17c45b78a03019e 0x5c07d82950bc2) (w 0x194c46a86010f36 0x3ee05e89bb0bee 0x3a2080cc2b105d 0x13fc6e88413113a)) (q (w 0x1732074c18d0982 0x1fe42f080f708d2 0x22ec48d8c671076 0x374427f8db901d2) (w 0x17b40c680fb0982 0x1bec22d8cdd002e 0x18043cc87510f36 0x7c2e640e9817a))) (q (q (w 0x221c07488ca803f 0x1222074c01708de 0x1d441848c670962 0xbdc05640fb8f32) (w 0x2b60c682eb19fe 0x17e031805f08d5 0x17f43cd86fb015d 0x2be306809e80c7)) (q (w 0x40e00b846d01d1 0xa5417881c5026d 0x1f7403b8126826f 0x1b2c0bb82af01a6) (w 0x19bc34b86e5020e 0x18043cc87510f36 0x233c468886d0512 0x14a4151415f9196)))))) (q (q (q (q (w 0x1cd40af88d4834b 0xb620afc01708da 0x1663b885ed00b2 0x1f2446681bf0071) (w 0x1ae40c580670502 0x1f7403e812900ee 0x339c0bb87e901a6 0x232c467889d011a)) (q (w 0x1a5c00b844911aa 0x1d443c889450f36 0x116c66e86010f32 0x16404f802101fa) (w 0x11b40af8103069a 0x20045f14039802e 0x1dc42f6813682bf 0xa1c0688126826f))) (q (q (w 0x6f42ba82bd0fd2 0x33c35c8281119a 0x1f43ee80771b06 0x11240bb81070d96) (w 0x1a5c37288d10bc2 0x1d443c889450f36 0x21b4093c6010f32 0x1cd446a88cb119e)) (q (w 0xe42f0846d026e 0x5c23780170206 0x31648080c48073 0x21b207dc18701f5) (w 0x62e00b810388de 0x1cd40c580510071 0x11b400b846f1196 0xa745b54051802e)))) (q (q (q (w 0x27c23582df0772 0x329a0c5c1dd0bda 0x1b4c30189d114d2 0xe423785af0646) (w 0x1e444aa879b0df6 0x11bc44380170c02 0x5c23788cb002e 0x94c03381f0835f)) (q (w 0x5c40b68c08837f 0x1d401a8037183a 0x9bc0db81f100ce 0x166c2ce80fd0eb2) (w 0x21a416a85c90baa 0xd3427e818b0ee6 0xe40ee8441035e 0x11b43b8801700a2))) (q (w 0x1bec0624037802e 0x77c1dc89ea80a3 0x29940da82bb0a86 0x15d43a280f702e2) (w 0x1d63b885e10882 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139649050722388),(1,1918659562391637983241),(2,108505150873358752861700110),(5,631424682420066464851131564084),(8,1148522920622260345),(9,14631420108),(10,16107708528),(11,17114497145),(12,7010587003509603074183),(13,113944468610484082428870684),(14,1098976175546474548),(15,4990076941619866458309686783803420),(17,1866192151478474986872263139205125),(20,8053940326),(23,36574138591451586067177525),(24,1585329197751656465),(27,9408920463562660323381),(28,9408920467961177366649),(29,4624934147632914851794180778467380),(30,1711429986982141981),(31,869295341517537332),(32,1387137825576951828),(34,3468379734762795900935),(35,23295358747481756939010404127711096337761554833461),(36,4464571486330446864437),(38,2040033),(39,108210298300759652438523911),(40,15975889274212681777217),(42,7674638256168252833927),(44,631421964071223009182957887638),(45,59489565604899147464664388465146118176),(46,6896623449200081049631919031623700),(47,4990042282019698233650276585496711),(48,262474421489161483201370275844),(49,900819989153267777),(50,13490004101),(55,9731907719),(56,61146779985817524549307486857830203436),(57,13490004103),(58,5172608729973432082715013884911668),(59,1585329197751574560),(60,5699619573047866805023912954863636),(61,20106723611852411243351442520497553425),(62,1585329197751590944),(66,136349106503713),(67,208913383776309),(70,66526963474461),(71,819721659748982839),(72,12617964798072049639446),(75,126035977440033199230722100),(76,1585329197751574557),(77,15385134050510213914643),(78,62871743399174749788635270),(79,1080982120351064196),(83,1148544911525994548),(84,421967749342159459622661977496996930535428),(85,29233155003409967067571156671931067075946933796868),(86,29233489781398232091543330196686513108410473816084),(87,73753330402022295575101492),(88,103374595022301687643037749),(89,109963377582145),(91,8120885333),(92,109959283482679),(93,423374102791888915),(94,1148536115365855353),(95,8301998720050741059670),(96,130869245464505973024653331),(99,53171412006152339592386521244270731296),(101,136901412257846),(102,7748474770410060284051),(107,15237379929192538488851),(108,38387859321727312323944468),(113,1878054376632188948),(115,14362214486),(116,77077876473539064499798137),(117,4685909894469454888992),(118,86321663205428),(119,881511235427155532821632942089),(120,117107988783156),(121,86321663090740),(122,5704687645),(123,117108525670452),(124,117107988668468),(125,1697910390262341661),(127,13909390025412540276789),(128,53171412006154455655301717311235825696),(129,118211795664950),(134,77378373619194486019907685),(136,1396163717401862163),(138,12953460911),(139,3800470679781909127175),(141,1148536115432972423),(142,117657878831238),(143,3925075450783760369066426662858030248748007430),(144,954863183070994486),(147,35394752347575544789776865824539598900),(155,77078024092522701171122228),(156,4685981957011630907447),(158,2576165633193382485855255044456477),(159,38387564191836529467064349),(160,11806335077677747380245),(166,32643395485580735895830550),(167,69827109421116),(169,16711950536),(170,8377266591293972110636992688807974),(172,66526157971478),(175,77078245444448236198174892),(177,1720444884764966935),(178,136905774383158),(183,66524816007197),(188,32040297616812779986280454),(189,1603336997245001773),(190,96768030212135),(194,12987016787981905403921),(196,1441214007528095761),(199,314473343895676568032575496209),(201,3800421137435417001991),(205,136903493337142),(206,1612349146651058214),(207,38387896287281850947977286),(208,38387859393795352796086301),(209,210015244501039),(210,2531958014125985126769869698890393721187862814529608278044),(211,3210116313280856645670),(212,32644723786275777511981076),(216,1315079681447600132),(217,4464589504029571866689),(218,11611185204),(220,1396163717200535605),(221,11074052148),(222,15369281588),(223,91270471360521),(225,1031424931592904756),(226,1098981675117879348),(227,21103786620225480808157291788160581676),(228,4685981958111746293808),(229,4685981958111746375745),(231,11437260579116543033351),(234,1324087980348203014),(235,2150158273189152981948456065581074),(236,12282355879),(237,12282290311),(238,15503646887),(240,1531277205459083317),(241,38387859393797552289431618),(242,61146779973435101546671171214850261036),(243,671102872180236373),(244,436899747228794935),(245,131955825483888),(246,136904298725440),(247,279808000370424893023302664236),(248,96768164659336),(254,1806001728584532012),(258,193520556761117),(259,15385071001762416197637),(260,74356059173765447081541684),(261,1612356293946564646),(262,277331515718263861816842534956),(263,9445746381771072880797),(264,102266259734690),(268,940931155286197499954991570976),(271,57733181580107307937882248),(272,125906363514932),(273,38219361675207987724124606053158142018),(274,1697904891965546503),(275,8301998720050741059669),(276,59485184138905808780496886024922054700),(277,69824827367477),(278,6936714435726596800540),(286,279806488622832040882366488608),(287,572004987136622614),(289,544993833457819703),(290,42540468498610616544949466179386720444),(291,69825498374197),(292,69826236653621),(293,1076457079710187656),(294,117110606028852),(295,1860056472005304399),(298,18611342099260499994968268333807779889),(301,67134066790200598030990054503687307296),(303,113945944480638560729841693),(305,15089724909611687182352),(307,1974501),(308,132503634845858),(309,9445602261083559796881),(310,8892344059559652221088),(311,12953460909),(312,9372062999814012846200),(315,29319919527919614054105110),(316,12953460881),(317,16174817457),(318,544988885588344880),(319,38387305910391853193617452),(320,1603343596663906372),(321,263407994123709836569747424195309331632810708187529220),(322,486442092177580064),(326,1008922872884494423),(329,11053788212017778062846363261535452137771736760336),(330,12282388532),(331,12550823988),(332,12013690932),(333,1148518521837469846),(335,4686017988557764313153),(336,208920095055925),(337,37729114504546370094174968647777115615977061892124),(338,9002970490149544894533),(339,8301989706804172365909),(341,239463482126563849627514569479940556564322562093711392),(343,11364455386441161293829),(344,3394583748519789887508),(346,1445703312832987143),(347,103365100077108),(348,1098981675118133300),(349,1098981675118002228),(350,1098976176620339252),(351,7859159749997756579892),(352,1107989974219931700),(355,124825649622825273462874167),(356,4686017981958345646118),(361,869299194304897169),(366,3579051200250592280596),(369,1396149423549374486),(370,4685909891720541372436),(371,262462330902642123870004674578),(372,391859900382593053),(373,10330721647072387530757),(374,1130499174854459444),(375,1116971880478941217),(376,9076667382909312974900),(377,9224227824150619832372),(380,435607954930828453739312737378324975894534),(386,77380661308229888955785268),(393,1842030526073380910),(394,6510272597),(395,851275997957562420),(396,106115557072948),(397,2150190459327278751542655389589525),(399,9408870908021693497396),(400,1148522921024938140),(403,20106723626709806633866956431394439172),(404,9408924951215812640820),(405,1441218408326111287),(419,869299743725289634),(420,5192928283521803565767378060279970),(426,1860039978256965687),(429,13245334264205454123073),(430,4685909891720541683777),(431,1585320400316006417),(432,2576165635007103324224520056193084),(438,115465993148859566883962927),(439,111234309995293603084910637),(440,633893309312767016789217656989),(441,32644576221334235582300180),(442,1144031967324389497),(443,14093884491595489222703),(445,66526158266397),(449,1540298698364862486),(450,32039855012066195602448405),(453,1612420616517640259),(454,4237314469940709847222841121073646036557709358),(455,7859209280796557885492),(456,1148524020133584948),(457,1013416031312355440),(458,2040039),(460,314468808837270880602240155676),(462,1459212463857246217),(465,4685981958111478079573),(466,1026930679424852100),(467,13134590742771008184397),(469,66527567552567),(471,459410047710519335),(472,631423777828900811304695251101),(474,66527567814743),(475,1117010369560412188),(477,520010942184133841243005992726611813154860),(482,15053020595190753755202),(484,583943319131961328194944951292747061575698),(485,487303127007551872439725161050508355837996),(486,1860038328989442086),(487,1769950940997263366),(489,1697924137312174157),(490,108210667235642776568061984),(491,1441256888481579040),(492,435579043897361968613270922097335309008913),(494,6896712543703496560643748416192532),(496,14021110830164813267021),(499,136904231805024),(501,56630687752199),(502,125906699345972),(503,69827108986933),(504,1878070870380658733),(507,210015244394575),(508,210015244378183),(510,208913316880444),(513,1855542427017584676),(514,572010484828979255),(517,13577312605488510672943),(518,32945590051500394952376348),(519,544986138151452692),(523,262473514684107295089815380021),(527,3394592769463074332694),(529,277330608654923736974124138512),(530,1711434935388610605),(532,436896998315450421),(534,208914457567291),(535,5192910944804581875748044407046289),(536,2040037),(543,945896811412547764048678862926),(545,75566940623001156706558099),(550,963836846482661431),(553,13577312604388260847633),(554,267426182052153896868315103252),(556,954868680629084224),(559,14905446628856175190060),(560,15238051037011849756759),(561,1540278906820091926),(577,33854018585800178959499308),(583,1531276106215890964),(584,139654687866964),(586,107604728577300715888967685),(587,4685909894468985085984),(591,3579078225696647258134),(595,1035945576267456614),(597,963886880704634934),(599,12987016787980898795549),(604,69824827367484),(605,69288301455047769355612546311119028268),(607,176475978784806),(609,6247229771624680451386450615779332),(610,210015244525627),(625,4686017983609290891319),(626,20106723535092572172644969163262263318),(631,1540284404982276118),(636,103373488231170263646658636),(641,4685968444562810036279),(642,9076667379610442629270),(643,314470019017617731374547206164),(645,15436906723),(647,38387896287285699708321854),(648,17047691390),(651,1603336999258202157),(653,96718751587158889660424247),(654,1697903792789823493),(655,1974503),(656,33854018585804027250196524),(659,9482639881464035418294),(664,153933574225928),(665,1974473),(666,517249470738941896732370571442872218198062),(670,1878063173799215172),(671,1892553),(674,1080973871396167761),(675,1876169),(676,2039920),(677,136903493484640),(678,9798992004),(679,2040009),(681,8412422444675662381108),(684,508960089374687264),(688,1711434934314868765),(689,2576145827059448320517222762496046),(690,77077913330981370321977396),(693,116561655111773),(698,959372834509135924),(701,136905305530480),(702,138001326964788),(708,869298643609600052),(709,77380661164111953040408628),(710,4686022490508392587311),(711,11363685274753373151252),(712,62128917241933),(713,1396163717603188774),(714,292766415063351318),(716,9445881516150320775343),(721,9150404801462549807201),(724,436900846472011805),(726,61146779985817524549330004855967055916),(727,1441205211435089973),(728,16711745638),(735,1927607717301207090),(736,135800693096500),(738,33854018585813373099032620),(739,933445177148479586952867667990),(742,74357940782199408342237236),(744,72543961901048205465387068),(748,66526158225437),(749,16712114228),(750,136903559790678),(751,16443547700),(752,16443416628),(754,1010265461698437987236072407072),(760,118209782014004),(767,123152819339360),(777,262462633392378466706752110620),(784,193522570109008),(789,125909114683488),(791,554661215354307927057958977601),(796,210015244443710),(798,1603372184301789285),(799,175926222970928),(804,4685981954812272091156),(805,1585329197751697425),(810,1751936540138848260),(811,170432825581606),(812,1769950938648330244),(813,1787965337157812228),(814,414377898989232148),(815,229254953082957),(816,1823994134176776196),(817,1842008532686258180),(819,1878054374484451348),(820,567612091668743954093407250701448892596270),(821,123159732461664),(822,187473981046844),(823,3547445),(824,208915732987996),(826,123709421166678),(829,153937466892308),(830,2400525),(831,3350797),(832,34156213174251582665654304),(834,1751958533056086060),(835,1769972931565568044),(836,207993875794555023565875363844),(837,2150173130585465956271489454456860),(840,2292174755704676234238833057022001),(841,69824827531293),(842,3514649),(843,3547417),(845,15101239382),(846,3547421),(848,3547423),(850,69827109437495),(851,3252517),(852,4685981958111478120480),(853,3350821),(854,1711421190822133792),(856,3252519),(858,14093884496544365289527),(859,14646976032994075500562),(860,32039855012066195602448388),(861,1783483730447679532),(862,14499618272979467206722),(863,1819512527466643500),(864,1842030525603495980),(869,66526963490836),(870,14942340130748496445506),(871,1080950232232017972),(872,262471398990104467996261335084),(875,208915397189701),(876,900789752583561303),(877,28412966764657727915606036),(878,3383607),(880,1720444884026662999),(882,3547447),(883,5460781243502124826676),(887,252559717245803276298761584644),(890,277332120254960645426268094510),(893,3547457),(894,3252549),(895,69825498456117),(898,4464404830053214715926),(901,77380661164097658315481140),(902,3318087),(903,959372835784204340),(904,169328750534676),(905,126035018123768025208995866),(906,14610298737421724516418),(907,1878068121400131634),(908,1896082519909613618),(909,38386973832963681686052886),(910,5760818392849094546946796638666784),(911,38387564236884622717763642),(912,66522601127944),(914,549498533872025629),(915,208914457829467),(918,12618144956902162350135),(920,572016532612694076),(922,1491011),(924,3579051200252001648669),(925,963875883843239997),(926,1544782505306415142),(930,106115556941876),(931,7748194936497560645985243427659820),(934,2891897),(935,9371914363979785339006),(936,3514721),(937,262474421895034893766721200181),(941,3449189),(942,3481957),(944,188022797295686),(945,4685981958111746293798),(947,3449191),(949,113950704380119074673836087),(950,14020912674527034843156),(951,129661980104098593867735061),(952,163),(953,118209782268051),(954,153935990415368),(957,34156213174254881670201392),(958,137999716352052),(959,3481969),(960,22655394198539126877038185515125629465855902842912),(961,69827109331036),(963,3394592769461329248273),(969,16175071328),(970,544971293066657824),(974,175930383802428),(975,572019281995767868),(977,1715933587817988144),(983,69827109330999),(984,4501514516274065588301),(987,193522570109020),(990,13209129821303329783815),(991,1860056472676524094),(992,6490670686697011080463113120907286),(993,116558702321757),(994,136904231788640),(995,9408969986661927780404),(998,16107044928),(1001,4685981958111746310204),(1002,4686017988555683930167),(1006,193520556793888),(1010,1878060425019949116),(1019,9445881516148374601911),(1023,12618969110134265028615),(1024,140200686117036),(1025,544988887534706753),(1026,15385007946422381330458),(1029,16710811732),(1031,963886877013344311),(1033,6936836650514047664979981656702980),(1034,69827109249089),(1037,29319919527919614859681847),(1038,14094852773211485651023),(1039,153937466794013),(1041,1540353673946349590),(1042,34156213174254881670037540),(1043,14020912671778255814701),(1044,2040049),(1049,32705024210730733557320326447897497761383044186144),(1054,881449881703917789651677847584),(1060,4685981958111746572348),(1063,8458044611211885939178449555259421),(1064,53332018692149),(1069,36573917189982056488558621),(1071,227056332455986),(1074,36574138591449935994437687),(1085,6752310062980900307046),(1090,544971293200973856),(1103,69827109068860),(1109,2150158270771006118243476835762205),(1111,139650191073343),(1113,423386198091161620),(1114,195728371441732),(1115,604168541830983634356594769972),(1118,7121294479101243596855),(1122,1117010369560707136),(1129,123709488103488),(1138,2251609936497299083896645445173292),(1146,3984933619668491968572),(1153,1657386792527716423),(1169,169328750534692),(1171,210015244501051),(1177,549492487161913373),(1178,3579091735397427052566),(1180,210015244501054),(1181,32038969482774016138862596),(1182,1540282755446382614),(1186,3416421),(1187,34156213174253781957345348),(1188,188022998622278),(1190,1387155418501275701),(1191,3383639),(1192,2287643992258695577620),(1193,210015244525623),(1194,3416445),(1195,124826276857168573766492182),(1196,4501491996077509541920),(1197,4501460470880117825568),(1198,1261055728110796820),(1199,572008835561562167),(1200,3210116313280386695188),(1201,14094708658023879335958),(1202,8523538487),(1203,1540282755446104086),(1205,1396163717401862197),(1207,3383679),(1208,3137917),(1209,572004987136647197),(1210,1540278906820018231),(1211,69824827531319),(1212,34155954870289456265691158),(1213,3579051201350103908372),(1214,7896075724802465906773),(1215,436900847008841760),(1217,1751958533525987372),(1218,123709420404822),(1219,15385071001765033713685),(1220,508957339790188576),(1222,29319919505397767626555414),(1223,38387896273767753061204000),(1224,418872699906048006),(1225,2941271),(1226,3416405),(1227,29319919527918515347783700),(1228,12885721152),(1229,954868684588482621),(1230,29319845709414273399390228),(1231,29319919527919614859722784),(1232,210015244632158),(1233,13208377720165357772847),(1234,3449173),(1235,15237582622516214161430),(1236,34156176199688194714189870),(1238,16108003440),(1239,1945605622263676948),(1240,136354811420792),(1241,1720444882952626235),(1242,3136216726102398369804),(1243,1720444882952658999),(1244,1098981675453677620),(1247,4685909891719199383600),(1248,3099395315889982316550),(1249,69825498619969),(1250,1121499673590530100),(1252,1121496923536261172),(1253,1842018981268070406),(1256,1892581),(1257,1107986125593821247),(1258,262470492037476332793191841836),(1260,1098981673708707892),(1261,1711437684973281372),(1262,9445818439363969941556),(1264,1107989974219931795),(1265,38387896201692564689485856),(1266,2576145826152975343767179863171138),(1267,1098981675453546548),(1268,4686022485558174384160),(1270,1148524020133707828),(1271,1031441424602669108),(1273,14020912664082144206868),(1274,1148522920622260386),(1275,4685981958111746555984),(1276,3514709),(1278,1148522920622260288),(1279,954873082634739762),(1280,3383655),(1282,73751559406502079957729332),(1285,4685981958111746310192),(1286,614092010897345122198344368180),(1288,968374536339898420),(1289,69827109421148),(1290,1711429987586506812),(1292,210015244443713),(1293,3121463),(1294,549492485215731741),(1295,188022998622275),(1296,3449175),(1297,572024228724490305),(1298,1441221706257014832),(1299,14362787863),(1301,124807187562548),(1303,8117535783463230349364),(1304,1387141674270367780),(1306,7859114711802325475380),(1308,1540300898059345987),(1309,11806488200064608370720),(1310,2150173130585465956269840052797468),(1311,864757655418888256),(1312,38387896215219308503482400),(1313,3514711),(1314,170432825581618),(1315,1860040527677186103),(1316,208915732856892),(1317,3984933619668022165536),(1318,9002970472558433034292),(1319,22951977047),(1320,1080989267109191734),(1321,1531274456680013877),(1322,1121499673254731828),(1324,4501491978483175751712),(1325,10330613578273650876436),(1326,1031422181739896884),(1327,3689691126247949647876),(1332,131956697792621),(1333,50583239663669),(1334,76775866442592142153121844),(1335,1117010363385913439),(1340,1117009819066105952),(1341,1117009819066105942),(1343,1585336895406874641),(1344,4501491993328126410772),(1345,8276094662233603991440655213150240),(1346,1855542426279256084),(1347,486439342995562516),(1349,604182446138273791361476362268),(1350,32040297760945562395926534),(1352,34156139337732942207516704),(1353,75262753538477518205648948),(1354,2213857015963857371156),(1355,436899747228778528),(1356,109961632456725),(1357,1585320400853270593),(1358,116556286443604),(1360,15237582613718174720022),(1363,105563586043937),(1371,3394583760613008392212),(1372,27808430166941764749000712),(1373,170427993702438),(1376,170428664832038),(1377,1396146124611698710),(1381,229256362557532),(1384,1261043631737978900),(1385,1711434936194211932),(1386,1711434936193818669),(1388,4685981960860659859504),(1389,19647332212727234408218646),(1391,175926222913565),(1393,572023677492002848),(1396,15237506057473788264470),(1398,869298643609600157),(1399,186922815889437),(1401,14093884496544566927454),(1402,1531270608053313556),(1405,7707583076476418186702894232297478),(1407,1010273924179175291839989817410),(1409,9150553435095270719608),(1411,3468402264857574031380),(1412,77378373722804218773110941),(1414,1824004582758588422),(1415,572010484829003831),(1416,77379554359460933263442077),(1419,314470321470415540720478142508),(1422,34156213174254881468710950),(1424,1657386790648389669),(1425,8449599694789079015572),(1430,1878060425020145700),(1433,4464571480832150511636),(1434,15237402456538739040278),(1437,69827109290044),(1439,9150611986836617986135),(1440,544987237797478422),(1441,77078097884006443927306402),(1443,1148524020133937318),(1444,69827109306430),(1445,8855473099851636269140),(1446,1035945576267300947),(1451,3984933620767869378615),(1459,38387564191824435174891568),(1460,1612349146651205670),(1461,127003392000132),(1464,1612345298226036774),(1467,1540300897656692758),(1468,572004987136606237),(1471,116558702747783),(1474,279804977649934889141087371296),(1476,1035913683047817277),(1477,109961632292925),(1483,188025011986519),(1484,123314603042287727034376258),(1487,1720545490481430583),(1488,1116978477548609557),(1489,4685909895569302077472),(1491,124826092322162295106363431),(1492,170428463505427),(1494,12987079838376621940768),(1496,1585320401255964704),(1497,153937332404243),(1500,3394583749619435700244),(1501,1860047126156468231),(1504,11437553349376742924335),(1507,10810269459887294103618),(1509,170428463505458),(1512,1711437684973281340),(1513,940867074248507772440150376476),(1518,25502244956),(1520,208913383776285),(1522,1720444884831576111),(1527,3099395315889445421062),(1530,1396146124343336982),(1533,208913383825467),(1534,1612345298225864751),(1535,3088741),(1539,108211847827261846859669536),(1540,66522601144328),(1542,1603340847884836932),(1544,1603336998922854436),(1545,210015244607582),(1546,1000352269977598010409483690016),(1547,13208377720165559361615),(1551,115465402853049207104331808),(1552,193520556703773),(1553,1441221704109482016),(1554,124825612720333226129113125),(1557,175926223003680),(1564,14093884491596093415511),(1565,1720444884026638383),(1568,1842008535035191302),(1572,193520556802135),(1574,1878056576125116461),(1578,549494686453735501),(1583,572010485164507168),(1585,1585320401457291296),(1586,107598382906348208862437427),(1588,13208364209366274596947),(1592,1603340847749865477),(1600,1711429987586506835),(1601,186922681647133),(1602,544988887534764064),(1605,1720444884228038750),(1610,66526292189204),(1611,11437445232199360462895),(1616,1540287703718486023),(1619,1711434935858372661),(1621,549498534677430301),(1623,421967749342159459622661977500297076244501),(1624,188022797295635),(1625,14093884496543895789647),(1629,3579091735397427052573),(1630,1040432131183263807),(1631,81304430810679363213336642),(1633,14093884491596093464641),(1634,4464548966684317450269),(1638,37178048044889095121666070),(1639,29319919527919613383016470),(1641,13577312604388663361583),(1645,14093884491595489370191),(1646,876630),(1647,38387896287284599861264464),(1648,1117003217701371920),(1653,1603340847884836900),(1655,436899197472735254),(1657,69827109437502),(1659,66526292500535),(1660,125352446664771),(1664,4685909874124798509078),(1667,66524144730132),(1670,1261061226339942420),(1674,15385134050509878386741),(1677,69827109306423),(1682,991299),(1683,544997684097597508),(1684,66527702065219),(1685,153938003746836),(1686,4464621008333423632416),(1689,188022327369750),(1691,69827109085234),(1692,62871263855893024783581320),(1694,170428463505461),(1701,572023680713678910),(1705,69827109437534),(1707,1711434936193916973),(1708,11437553318590417354774),(1714,14093884496544566591535),(1720,1040435979809603750),(1721,1603343596529418276),(1723,4685959436814605000736),(1725,4685968444013859741728),(1726,1720444884832100399),(1728,1860038328989499447),(1729,153933775552517),(1730,1878051625705553965),(1731,2576128491667288936085707815362606),(1732,66522601144340),(1735,136904298889300),(1736,136903425523796),(1737,12987016787981436035104),(1741,12987079838376689066049),(1746,1261055728110698504),(1759,2211045119104011747347490360803356),(1761,1720563082667606103),(1763,115457101791187840623108118),(1767,153937466892296),(1769,30830043577577798159613956),(1770,210015244525630),(1774,2435051291319650533380),(1775,32038674285319895036256262),(1777,3468379745757912367124),(1780,13909417055807471452239),(1782,69824827506753),(1785,69824827531329),(1786,1585320401457291329),(1787,188025011888210),(1798,1720444884228038718),(1799,81921736704022),(1806,69827109068848),(1813,175930383802416),(1822,1603336999258267693),(1826,53332018733109),(1828,544971292596895776),(1829,208914457518133)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722680 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6d42be859b02bd 0x15d43a280f700ea 0x31601b8039002e 0x27546ee833d039d) (w 0x192c01e8be101a2 0x4943ee8c091b06 0x41c03e84b1095e 0x11bc46887e902ee)) (q (w 0x1a5c37280c5002e 0x1d443c889550f36 0x21b446586010f32 0x2f400b873508de) (w 0x31600b846f11aa 0x28445b580f9015d 0x17840ee85f10ee6 0x2bc23680c4815f))) (q (q (w 0xde00b8039006e 0x34f4175833d064d 0xe646788d102ee 0x17ec3cd86e50d2e) (w 0x2d0c109873510da 0x11bc3b880370bda 0x5c01b80bd0f26 0x1cd4024886c818b)) (q (w 0x17fc00b846f0a46 0xdc06285230b42 0x165c02f81f08093 0x174c2a6863100de) (w 0x15d415c819901f2 0x6d44ee824d0b16 0x9ec3228b430632 0x178422085ed017a)))) (q (q (q (w 0x5c024803708de 0x12601b851f0ee2 0x116c66e850d005d 0x2dc46158dde80bf) (w 0xe1c00388b1115a 0x14241af883280df 0x233c46682931856 0x864356805f00de)) (q (w 0x19bc4aa8a010ea2 0x1e3c3cc82330df6 0x1e54442879b0f22 0x16840ba83030c02) (w 0x116c1618cdd006e 0x834725405f8092 0xc741bc406f83ea 0x9ec3228b43069a))) (q (q (w 0x17c04688870fd2 0x1dc402480370bda 0x147c00b846f1196 0x33c00e405f806e) (w 0x3f408c8d890a9a 0x11aa05ec5f1052a 0x178422085cd071e 0x3e400e40c58ee2)) (q (w 0x17c406281190a9a 0x17c2b285e1052a 0xdc2f680170092 0x7600b846d0ee2) (w 0x153201bc1070a61 0x47a024c09f13c2 0x4ac09480d3020a 0x2bc074405f82ee))))) (q (q (q (q (w 0x2be00e84e7002e 0x1b043628b9904c9 0x1e5444283311306 0xc0c615821907b2) (w 0x25543cd866f0df6 0x1e643a887dd0f22 0x1e643a884ff0c02 0x4c1ed84c10c02)) (q (w 0x227400e84ed09d6 0x5c237888711a2 0x19c02a809c818b 0x1fa402f81910116) (w 0x1f413c808d0fba 0x13ac00980150a8a 0x234444e80c509da 0x13fc208879b0d2e))) (q (q (w 0x7426087990ea2 0x1c5401c825a80ab 0x142460385170d9a 0x233c3ee8267119a) (w 0x28043a880550a3e 0x1e643728697128a 0x18043cd87910f1e 0x13ac00983db08b6)) (q (w 0x234444e801d09da 0x2ca009c01708de 0x5dc0098887015e 0x233c03a87e88073) (w 0x21b40938c850962 0x130446a8039026e 0x5dc00985e109da 0xe644e801d002e)))) (q (q (q (w 0x17c405e80fb003d 0x17b444380630c02 0x4c468889d0bc2 0x162a00fc01702ee) (w 0x12c406787e90e8a 0xfc4368c850d96 0x168400f864504f6 0x5dc00984c10072)) (q (w 0x19ac00b846f003a 0x4e00b801d09ce 0x236200ec4a911d5 0x337414f401f8026) (w 0x2c5c61d89d48073 0x18e23788d680ab 0x22e254807591d2 0x23604584710ad5))) (q (q (w 0x22e04684770115 0xf9a046c471118d 0x235a04ec4750116 0x22c48380af88e6) (w 0x12a4446408b813a 0x143a059c889013b 0x1043d140bd8afe 0x235a020c56f15aa)) (q (w 0xd3402440c58a7e 0x2752024c5ed0236 0x2a544a882fd067a 0x3a608383c51882) (w 0x3a4620830b1529 0xec2074c107078a 0x161c0e341058ee2 0x2c2413783468237)))))) (q (q (q (q (q (w 0x134c283411f8ee2 0x124c65f41278afe 0x87401581490106 0xac434e8419083a) (w 0x26bc39c89b51976 0x2494045830d00ea 0x241c0c1892d117e 0x8a2015c7fb01ba)) (q (w 0x10644ea40759346 0xb7419e843709a2 0x41c5dc8ab7126a 0x39442882fd0616) (w 0x2494045806311d2 0x241c0bb892d117e 0x2b4c36b8a5e8257 0x114403485b50872))) (q (q (w 0x1a5c4ca89550246 0x192c4ce87550e96 0x11c07e87d7083a 0x24c41a680e500b2) (w 0x24b40bb891d0d52 0x244a023c7710116 0x255456980598a8e 0x318c4cb874b0b6a)) (q (w 0x8446b80470982 0x39435489310092 0x22c48e806311d2 0x21fc0628177125a) (w 0xae483802b0256 0xac023c53311ad 0x11bc72288e88057 0xac48388d71132)))) (q (q (q (w 0x1dc4108402b815e 0x3163b883168093 0x2bb2095c7710b11 0x1dc44fa41378ee2) (w 0x5b63b88a3482bf 0x2c420b8c7710651 0x1dc41a3418b8ee2 0x6be3b8826a8333)) (q (w 0x8220dbc7711525 0x1dc438541c18ee2 0x73e3b882ec838f 0xc7a0efc7710691) (w 0x1dc410741f58ee2 0x8063b8837083ff 0x87a005c7710015 0x1dc413442038ee2))) (q (q (w 0x8363b883048413 0xa6a107c77105e1 0x5dc09342118ee2 0x11c446388cf01ca) (w 0xac04587cd072a 0x49c53588c6824f 0x232c01584710116 0x49e46c802b08ea)) (q (w 0xde42a282531521 0x1d4c436834d035e 0x22744ff865d05ea 0x2a1c722888711a2) (w 0x5dc46380e511aa 0x190421888cd14d2 0x231c4678e45110e 0xac23883950116))))) (q (q (q (q (w 0xac23a88cb024e 0x65408f81fe8117 0x22c23b802a823f 0x49e23e88dc8117) (w 0xae01588290115 0x251404d84950cc5 0xeb427b8b990d2e 0x142466f87bb0f66)) (q (w 0x22fc48e8af3033e 0x12742658605124a 0x159c01588f91262 0x24b44d889130a7e) (w 0x2eec0ea852c8117 0x1ac429a87a11402 0x8dc3df409b8e2a 0x9642d68b1d0ef2))) (q (q (w 0x181404d81f703e6 0x75625084b30afe 0x19bc388804113a9 0x37da020c5350f5a) (w 0x137c64587b51442 0x1d8c11881c883e7 0x28f406e830d0082 0x7262b3857f0c0a)) (q (w 0x7de1f283df128d 0x108416983230179 0x163409b81d50fae 0x12d402087fb045e) (w 0x1af40e4872301ca 0xac47c8925117e 0x159c28481f70c0a 0x67a020c9310afe)))) (q (q (q (w 0x67e30283a909b6 0x1ecc4a28c650e2d 0x13542458c391092 0x159c284819f0082) (w 0xac47c89b11226 0x10649886051132 0x1040e4c53f1239 0x10649688d70116)) (q (w 0x2b643da876717f9 0x181426586e10136 0x67c28485670afe 0x26e21a81f28117) (w 0x24c20eac3e903ed 0x10401588f90456 0x7ce52988e88083 0x1ae20e4c1c911ad))) (q (q (w 0x33ac62a81f78066 0x159c28489f70502 0x249422489b11226 0x322c26d81f30c0a) (w 0x1e9c4b789a50eb6 0x7ce01588f90f42 0x7cc02cc9db00b1 0x24c402081c911ae)) (q (w 0x255402c41f3925a 0x235c0f98c390f66 0x10401588f90392 0x29ba020c92d1262) (w 0x11e446b40598056 0x87e08287fa83e7 0x43c0bb897901d1 0x127425683eb0453))))))) (q (q (q (q (q (q (w 0x24b449288bf14f2 0x235c01588f90392 0x13740ae80e88457 0x19bc15784c282bb) (w 0x55c39f80c10d2e 0x105c0ae8de3127a 0x3940878925117e 0x23e414484350326)) (q (w 0x21407440c18056 0x22fc26084dd085e 0x23a42148907124a 0x2532042c02b11f2) (w 0x1cdc3378d150c2e 0x1424042893d0e7e 0x1fec32381950182 0x12cc25089070326))) (q (q (w 0x23a4214843505d2 0xa2444c84990456 0xac47c81c9021e 0x33344ac40858082) (w 0x164467782288183 0x43c49288bf02ee 0x29e401588f907d6 0x3a646b81c9125a)) (q (w 0x214074841f11d1 0x21601588f9021e 0x251410386b90501 0x25e42b381250d1e) (w 0xf243af8c0c81d3 0x159c07480d3070a 0xe7414040e992f2 0x1d2c34b89450246)))) (q (q (q (w 0x133407441578eaa 0x1274256810902ee 0x112447c8925117e 0x72449689b11226) (w 0x235c53c802b11ae 0x12d410f890681d3 0x226407488e90952 0x104042887f0bde)) (q (w 0x159c0bb80c081d3 0xac47c89b11226 0xac47c8109125a 0x16646b80e900b2) (w 0x182060c8d714f2 0xeb40118ddd0102 0x35c23281230296 0xc340848a4f02d6))) (q (q (w 0x1a5c49288bf0ff6 0x1ca44a787330d3a 0x23e421a80e508a2 0x16448381050056) (w 0x17bc07480c111d2 0x22640e4808510fe 0x1bcc08040238082 0x159c0c683850fca)) (q (w 0x26341fd86808083 0x159c0c680410826 0xa1449288bf0db6 0x39144d889130ace) (w 0xac47c8303031a 0x12b45378109125a 0x235c011802b11f2 0x26c4489856711ea))))) (q (q (q (q (w 0x23e4496830311ae 0x492020c0230056 0x12b41c2405980f2 0x2160f9890680f3) (w 0x5d411e40418082 0x24b4011804111d2 0xac47c8925117e 0x162011c8d70a66)) (q (w 0x36fc30e4041831a 0x267a02cc6051492 0x3060c384b10b52 0x201206bc26f1001) (w 0x3562074c4d70266 0x2a5a080cbd11436 0xc3401588c90306 0x57646587e90962))) (q (q (w 0x8c18688511015 0x199c347881e830f 0x1faa0c3c18701ba 0x574011847d062a) (w 0x61e0c3802b0fda 0x61c3f780f5024d 0x232207ac02302ba 0xb1c706402b8056)) (q (w 0x8a093c57f12de 0xaa026c0f5009a 0x8a07ac02308fa 0x13bc030415d8b62) (w 0xa24087872d055e 0x23320c3c4cb1962 0x424277808b0862 0x25541f08187113a)))) (q (q (q (w 0x1d4426586050f66 0x19bc3da8a210f72 0x15fc37087bb0d2e 0x8c0ae88cb11a2) (w 0x22e011847d01ea 0x61e1ca847d119d 0x3d209bc34f026d 0x1bf40ab4193899a)) (q (w 0xf1438a83ad1882 0x13fc4c6897919de 0x4240bb8591119a 0x227422488d10862) (w 0x8c07a81870326 0xe0409b837e81eb 0x23640c882790c82 0x8c07a8545110e))) (q (q (w 0x1532026c08b009a 0x132032c06500e6 0x8c3e2802308fa 0x22e266802a809b) (w 0x1d2434b894f09f1 0xc0c0c685590eaa 0x1be4063836881eb 0x42402080d30792)) (q (w 0x234407a84ff0826 0x22c4bf815d113a 0x634181802b0ab2 0x232c011847d009a) (w 0x11f446a802308fa 0x106011847b0046 0x13646583a3118d 0xac4658315118d)))))) (q (q (q (q (q (w 0x153c011402b8082 0x26c47f402b8056 0x193408f4041872a 0xac0a980228117) (w 0x20a4015802308fe 0x11f446640238046 0x31e1f780228057 0x3d62c284cf0c51)) (q (w 0x41208fc1d905ad 0x137c23041058bde 0x21c40098880826f 0x247c00988f082a7) (w 0xfdc11d86f482af 0xf844d08939093a 0x181426987b70c42 0x1e3c4b7879112aa))) (q (q (w 0x8c2fe87990ea2 0x61e0eb8c2482bb 0x64e2ab86e11201 0x222a0ebca391151) (w 0x2422103c89b0026 0x23fa10fc8ed0026 0x32ba114c917076a 0x61c037422b8512)) (q (w 0x248c7258087093a 0x4c494406f8516 0x4c461418791e6 0x163c4f9422f914a) (w 0xa7428242318616 0x23ba11ac5f50232 0x8a11bc9150026 0x66416b423d9a4a)))) (q (q (q (w 0x90644f80228333 0x9462848c0700b5 0x1cd418082f70455 0x96e1448c970586) (w 0x28c410a83250455 0x2b412d879506c6 0x63433786970df6 0xa2464b82c30e6a)) (q (w 0x8c2fe879b0dca 0x1dc3ee89d4815b 0x1f46be8cdd15aa 0x8f40ae8177098a) (w 0x25bc3c889550c0a 0x17f43cc87510f1e 0x64c1da415d8046 0x25bc278815d042b))) (q (q (w 0x57601185fd0f1e 0x1fb200fc01f1191 0x7a12dc7fd0026 0x57401181570a7e) (w 0x9a600b88ea82bb 0xed4114853f11a1 0x576011815d09e2 0x8a61ac82a10769)) (q (w 0x16cc5cc804f0cc5 0x1cd414488271642 0x15043e6404f8586 0x28c40d6804f046e) (w 0x74411580d30616 0xcdc3ee82eb1b12 0x5dc0838abb1796 0x1e6c33786970dca))))) (q (q (q (q (w 0x1e3c500879112aa 0x1e5c3bf87990ea2 0xb0c39a82890bfa 0x8c123801f030e) (w 0x1db40348c40809f 0x15402f83c50846 0x13143ee84ad1916 0x5dc3c184d30c42)) (q (w 0x1e6c3378697113a 0x1e643a8879112aa 0x1e3c4b78cb319ba 0x17e30280230bfa) (w 0x134c64585330f99 0x8c2fe878f12de 0x8da02fc15d00be 0x1acc384805b0a8e))) (q (q (w 0x1f403b86cd0d7a 0x1e3c500879b0d2e 0x5dc3ee801f045e 0x17f466e87990ea2) (w 0x11bc073405b8046 0x7c07f826900b6 0x17f40278cdd00be 0x1ba027c02302ba)) (q (w 0x8dc2848567180e 0x392c06984ad0a8e 0x1e6c3378711010e 0x1e3c500879112aa) (w 0x8bc2fe87990ea2 0x1bec155405b8046 0x17e01185fd0f36 0x1abc02f8251005d)))) (q (q (q (w 0x16c35f86870e1a 0x8cc37f822f003e 0xa8413e8219015a 0xc0c0c68e450b5e) (w 0x1a5c37d804f06b2 0x1e444aa879b0cde 0x1e643a8878f1402 0xbe011815d0bfa)) (q (w 0x1e3c4b784f10429 0x22d2027c0230bfa 0x10cc0678bef1646 0x217c4ae8cb10932) (w 0x133462483c311a2 0x2b0c0e983b502ee 0x1a5c3728289021e 0x1e3c4a789450f36))) (q (q (w 0x13c13487990ea2 0x17f43c8899503c2 0x19bc118405b8046 0x17e3c889550f36) (w 0x59a034c967055d 0xf3c05086ed068a 0xeb465884ff1bba 0x7e40948d831b12)) (q (w 0x252450f84cd03f6 0x16c1da810902ee 0x253c3cd86a10d2e 0x17f43cc87510f1e) (w 0x574017804f0046 0x1e444aa802f0452 0x233a017c0230bfa 0x14fc465404f8a3e)))))))) (q (q (q (q (q (q (q (w 0xe4c436405b91fe 0x15c4606406f910e 0x4143f440878dae 0x28644388d910da) (w 0x231a056c06f1195 0xc2c17e811b08da 0x29a4509814f03c6 0x8c46488cf13a2)) (q (w 0x23c207fc5a1047a 0x242a082c4730a7e 0x41407f411b8a8e 0x222a07fc02f00b6) (w 0x11cc438410588e6 0x16c082c1050726 0x3fc3e680c7009e 0x2bca027c02f0046))) (q (q (w 0x25bc56a838b04fe 0x1e3c1e989551402 0x15fc6a585fb0f22 0x3fe30280230b42) (w 0x57607f87930f99 0x6b601183ef00dd 0x5740d680c70209 0xbc011804f01fe)) (q (w 0x31e23c8268809f 0x8c10f80ff803e 0x57422482a682bb 0x8c00f802f043e) (w 0x33740278023040e 0x23fc4e888fc809f 0x6b623c84aa82bb 0x5740d684610235)))) (q (q (q (w 0x1b5c21f8d270db2 0x1ddc33089d5075a 0x209c36086bf07f2 0xd0c609876100d2) (w 0xe242dc843d0676 0x18e426f89650b7a 0x42422d86051bee 0x25bc3c889550cde)) (q (w 0x253c527879b0d2e 0x1a601185fd0f1e 0x284063c0b7018d 0x16e2d0802300b6) (w 0x1a5c40f84790141 0x9a42d085fd0f36 0xe12050c023016e 0x159c140898707ca))) (q (q (w 0x25142a388fd182e 0x253c5278a010f22 0x8c05b85fd0f1e 0x27ca08dc8cb1202) (w 0x151c17a88fd0ace 0x36240b987cf05a6 0x1fbc439834d0236 0x284465888d1212)) (q (w 0x2554337810900b6 0x1e6c34b881f0f22 0x16e03480230bfa 0x1ffc02980910251) (w 0x1bbc59940538212 0x8a048c02319ee 0x32c46ee40a1818e 0x25746d28d2b02e6))))) (q (q (q (q (w 0x14a41d482a2818f 0x149c054876b1b0a 0x284468888711b2 0x1e5c3bf879108b6) (w 0xa241578cf70586 0x1b94058866f0d2e 0x17f43c7894f0f36 0x2860698023016e)) (q (w 0x36141c189030349 0x24040548ad50ade 0x2dc06380d30142 0xcf402980910162) (w 0x25ac0dc8abb055e 0x42402d828919ee 0x1e444aa866f0dca 0x1e5c3bf878f129e))) (q (q (w 0x17f43cd8697103e 0x2b202dc0690046 0x2863e680230a66 0x8042da88230b31) (w 0x1fa4115827b104e 0x234444388d90a4e 0x2554337845b08f2 0x33dc14482c30f22)) (q (w 0x1e6c372896b0646 0x9a42fe878f129e 0x23f2054c02301ca 0x232c11585410a2e) (w 0x31c05880a91202 0xabc19e80530122 0x33dc4b581b91576 0x16c3e680a10512)))) (q (q (q (w 0x25144a7881f00d2 0x1e3c37286970cde 0x4242fe879b0f22 0x13e0178023009e) (w 0xe0c26e89a9194d 0x1b4003804b08ce 0xd8c12b89830ce6 0x293c0128e490432)) (q (w 0x5d4615867b0212 0x253c33786971b9e 0x1e444aa82a10f1e 0x1e6c37d818906b2) (w 0x1e18180230bfa 0x42410c8d330155 0x1bec18181751856 0x253c3cd866f0d2e))) (q (q (w 0x1e444aa82a10f1e 0x38401183590bfa 0x19ec027800701a6 0x8c2fe879b0d2e) (w 0x138402c4007809e 0x15544f1895509b2 0x1e7412483350de6 0x374072830302ea)) (q (w 0x8f407f80258c0a 0x1c027802f0046 0x9410f404b81ca 0xbc011804b1152) (w 0x902012c007009e 0xd8a025c04f0606 0x17c28e86fb1276 0x8c2fe8d890f36)))))) (q (q (q (q (q (w 0x5c47581750606 0x8bc00f821f08f2 0x1c012804b030e 0x1e011802f009e) (w 0x2072011c0bf1115 0x1532012c4db19b6 0x11e4443402f8232 0x13e4bb88e08097)) (q (w 0xd5a029c5290d69 0x1dcc06682d903b2 0x1662fa829d088e 0x26fc19784e50e35) (w 0x1a9202dc18d021e 0x3c42a6405f8afe 0xa542f8822113de 0x12940744069800e))) (q (q (w 0x254c465406d8876 0x1e3c4b78541003e 0x7ac47b40918bfa 0x3d42b140918122) (w 0x181446888cb03c6 0x322c19c833f0a8e 0xb0c39a8d4b0afe 0x11bc4e888ce8143)) (q (w 0x2a42a388c88153 0x17f43c7896f0142 0x151c00f40918122 0x2932048c091003f) (w 0x1c2ba40a18532 0x2ae13389ac8153 0xf32056c8d10769 0x255c202872d075e)))) (q (q (q (w 0x25bc4a780250996 0xc4c60a40b1821e 0x217c23185e50d9a 0x1ffc3448291087a) (w 0x34b403b8c091b06 0x1cd40c680fb1a1a 0x1a5c37286fb0586 0x13bc3cc87510f36)) (q (w 0x43c2fe878f129e 0x14344cc4077800e 0x1fa203bc44900ee 0x1c0de80a90a8e) (w 0x3443ff8282817f 0x296c06d8c0917ba 0x1cd40c184b10132 0x1e6c34b86e50586))) (q (q (w 0x1e3c4a7879112aa 0x43c2fe87990ea2 0x2fc03b40c7800e 0x2ac0488449018e) (w 0x2462a388ca80ef 0x11b4464407780ee 0x5d4196801a817f 0x2aea066c16f0037)) (q (w 0x4ac143811502fa 0x19c06782b7057a 0x1c0b580371a0e 0x17f4224801a806f) (w 0x2e623c80b88037 0x92a069c9650d35 0x4ac1908633022a 0x19c15b877d0b82))))) (q (q (q (q (w 0x5fc4ae8c09019e 0x2a410687e90f92 0x43c46c88870c8e 0x191c1064067800e) (w 0x2e4069806681b7 0x1a6c2fe879b0d2e 0x1c0de807708f2 0x28600380a080ef)) (q (w 0x1dc05cc9b111ad 0x2fe05f88ca80ef 0x34e2b684b70ce1 0x21b206dc00701b5) (w 0x1de03b80dd8a8e 0x1fa2070c47910d9 0x1c82072c8c9192a 0x1bec0ba8adf037e))) (q (q (w 0x392074c5fd0f36 0x151c11080f7019e 0xe32034c00700d2 0x18e40368d7d0676) (w 0x1b64aa80d30c0a 0x1a605c806900ed 0x1a203bc4d313d1 0x7344e940698862)) (q (w 0x23ac471805a81a7 0x1e6202dc0b7002e 0x220406c85fd0ede 0x1cd402d886f10f2) (w 0x1ebc475405b802e 0x99206cc069002e 0x272c5868b990d92 0x140426783dd00f6)))) (q (q (q (w 0x85c08584a9190a 0x2eb43e083631782 0x6341978cdd1476 0x1e6c34b86e50df6) (w 0x1e643a88791132a 0x24a4195407b8bfa 0x1e6c37d801700f6 0x1ee03480d90bfa)) (q (w 0x1ec0a98879053d 0x16e034873500b6 0x1f0c25887450459 0x33c02e407b800e) (w 0x177c0de82b71456 0x2744448405d800e 0x284c2b783991a96 0x27444b885b1676))) (q (q (w 0x5c27888931136 0x1ff204ec00700d2 0x24a442d805d117a 0x17f43c889950f5e) (w 0x16c13380d9013a 0x37439a8069002e 0x272c0e98ada80b7 0x16545dc83c504aa)) (q (w 0xfd4083832d1762 0x1760c684fb1536 0x10dc20989a91595 0xcf419b868f0b6a) (w 0x2ee4092897b05ba 0x2760bb81070952 0x16fa02dc05b0171 0xc1c292833305ce))))))) (q (q (q (q (q (q (w 0x2e8c6bd80d50ede 0x132c17280eb06ba 0x1c21a818d0c0a 0x1c0c881c681ab) (w 0x16e218805a81b3 0x3960348547118d 0xaf2075c0070571 0x1c16040f5800e)) (q (w 0x3fe00382ba81f7 0x3da085c007056d 0x1c07840f7800e 0x3e600380f881e3) (w 0x176a08dc0070361 0x1c2f04125800e 0x5be003829482bb 0x26e20b9c007052d))) (q (q (w 0x1c4e2417d800e 0x31600380c48313 0x4aa0d2c0071391 0x1c4f6412b800e) (w 0x6c60038a04835b 0x1f1a0dcc0071419 0x1c35b41bf800e 0x7860038a2e838f)) (q (w 0x279a01dc0070075 0x1c34441eb800e 0x5b6003816c83f3 0x7120b8c00702e1) (w 0x1c0e141c5800e 0x7ee0038a548387 0x154a100c00714b9 0x1c3734207800e)))) (q (q (q (w 0x8560038a6c841b 0x184a10cc0071515 0x1c4ec4229800e 0x8b60038bd28457) (w 0x6da117c0070731 0x1c12641b7800e 0x8ce00383908463 0x1732001c0070005)) (q (w 0x1c206423d800e 0x70600381c08483 0x22da123c0071421 0x1c01f4249800e) (w 0x4f6003813c807f 0x25a125c0070e1d 0x1c0764097800e 0x936003874481db))) (q (q (w 0x3ca128c0070d9d 0x1c42740f3800e 0x6f600381bc84ab 0xbca0e7c007039d) (w 0x1c0dd426b800e 0x6d600381b48377 0xfb20fac00703e9 0x1c1104273800e)) (q (w 0x2e003800a8443 0x17c213ac007057d 0x1c107427d800e 0x1e00380a6841f) (w 0x33cc17d83070b89 0x18aa053c3611692 0x1524483427f80b6 0x1bec2ab851a8507))))) (q (q (q (q (w 0x1cd42fe879b19e6 0x11d40578289865e 0x61c121428b84fe 0x11d4057429188b6) (w 0x9fc39a828b0522 0x3ce079854c84ff 0x74418d86d1156d 0x22441ca88c48517)) (q (w 0x99c13f87cc8523 0x2dc218892c84ff 0x99c473827f11ee 0x99c43e427f80d2) (w 0x93407f426784fe 0x17f4028879a84ff 0x24602d809080a3 0x2654500819d1905))) (q (q (w 0x2420cec7910f1e 0x17c133429388e6 0xa4c46b8293119e 0x17e4e8809108ea) (w 0x128c21b81330e25 0x203a099c60b09b2 0x1f54011426780d2 0x1a413380b711e6)) (q (w 0x24602f80910e6a 0x1a402f862504e1 0x23e202fc4310122 0x9a447440918bba) (w 0x9c610f890684cf 0x9c4057805f003d 0x23ea00fc05f00b6 0x7c02dc8f9002e)))) (q (q (q (w 0x2e200fc05f00d2 0x1a402f8267016e 0xea44b0401f803e 0x43c21a831b0516) (w 0x7fc06b838080bf 0x35e323824d032a 0xdd200fc431003d 0x7c06e41ff802e)) (q (w 0x1bec1eb82d8803f 0x17f46c4879b01fa 0x33c13982f502de 0x37600f81750442) (w 0x9a446e87c31675 0x804076854c84d3 0x80600f822102de 0x80413982f504d1))) (q (q (w 0x9a6034801f04fa 0x1a4134880b11d1 0x37405c426988b6 0xd9205cc01f0bea) (w 0x1f7409881610d22 0x104c44e87e90292 0x1d2c34e8a9b18c6 0x38c2ac89af0de6)) (q (w 0x16d42b041618952 0xa2e4ca895515ea 0x2e423b81611195 0x33c13982f504d2) (w 0x33740ba80ab0442 0x7c13e820108b6 0x11d406e80ae8173 0x2be00f85f50172)))))) (q (q (q (q (q (w 0x1a4253879f03fd 0x2ac13982f513a2 0x2aa05cc0af003e 0x274448e80e50136) (w 0x37605c80af11f2 0x70c128815f0f01 0xbd411081bd02de 0x5d405585a104e6)) (q (w 0x23e400f89d1123a 0x2e406e8931015e 0xb6c0e6820a82c3 0xf42b681ef023a) (w 0xff45fd861f0c46 0xa2c4fc87650f56 0xedc5bf8aef096a 0x37449885ef02c2))) (q (q (w 0x2e445f891d11f2 0xbd44e8816f00d2 0x7c11080cf04e6 0x10c407280ab015e) (w 0x2e62ec8898815f 0x1f8c05c8477110d 0x9f410782011112 0x9cc17a80690bea)) (q (w 0x2cea05cc0af003e 0x222c47c88fb12fa 0x241c1d1893081bb 0x192448f4161816e) (w 0x37606e816111fe 0x1a400b81f51131 0x3720b0c0af003e 0x33c13982f513a2)))) (q (q (q (w 0x2bc055801f0442 0x2ae0b080e50172 0x23e44988b790ff5 0x2ac4628227049a) (w 0x9cc17a806902c2 0x39405c80af003e 0x71c69b401f8862 0x6ac0c440098012)) (q (w 0x12a406a406985ea 0x18944578dd48157 0x222431788e8815f 0x1e3c4b780ae8173) (w 0x127424b40af8bfa 0x1a6413281350146 0x59c34281fd0d8a 0x1a8451d8ba917ea))) (q (q (w 0x1eec18386f10dca 0x287468085951542 0x41c269895300ee 0x2bc43f8925065e) (w 0x226203bc18d0c0a 0x23e2051c8670f5e 0x1dc05140d58f5e 0x241c028888c80ef)) (q (w 0x7142a6407780ee 0xe206ec15d0462 0x3e42a640399a4a 0x6ec07a40e581e2) (w 0x8f209ac15d01f2 0x4d4581854d01e2 0xe4474815d04fa 0xe603b816f0bea))))) (q (q (q (q (w 0xe4452829f11f1 0x46411e403999ba 0x9f409a854d01e2 0x3c62fa815d02de) (w 0x1dc01c88dd11da 0x2224078888a8073 0x18a01cc0770072 0x44c0bc4063815e)) (q (w 0x330c164837704ba 0x134c5128963098a 0x1e6c37286fb065e 0x1de2fd878f12de) (w 0x18c47488e310de 0x23cc03b40638072 0xe4031887111f2 0xe402889068073))) (q (q (w 0xe4051888c8073 0x228405c403981e2 0x23b201cccdd0072 0x222c45288f9053e) (w 0x38f201cccdd0072 0x134c4014051928a 0x2f944ea40638072 0x136430282fb0cbe)) (q (w 0x1e7410b893909c2 0x22a447e83351c56 0x25bc3cd86fb0f22 0x337400f85fd0f1e) (w 0x902031c03900c6 0x35ec6bb8ba30476 0x2cc0bb84d318be 0x1de44684490276)))) (q (q (q (w 0x2a9c3f184d31989 0xe4031888d00ee 0x22644e1890680c7 0x7c201cc03900c6) (w 0x42a031c26f036a 0x28e2a680778376 0x17d413e820f01b9 0x3e403b40af82de)) (q (w 0x94405140778a9a 0x2bc3d781028147 0x6ec11a854c8167 0x1e0a05cc27d036a) (w 0x21bc13e80b900f6 0x1ee01c80b30f5e 0x2ce0ae80f704fd 0x1fbc12f87931209))) (q (q (w 0x22a452282870166 0x17f43cd86e51202 0x1da07cc01f11fa 0x3e443940778462) (w 0xe403d88dd015e 0x25641a1824080f7 0x5dc2698a4118be 0x94207cc1210c0a)) (q (w 0x2e401f810b0b42 0x4ec12680f904fa 0x1f0c3c140f986b2 0x3ca07cc44901f2) (w 0x1ebc07c40ed81da 0x19a2079c03900f6 0xa3c2dd87910cbe 0x2e7c26c84e11796))))))))) (q (q (q (q (q (q (q (q (w 0x25bc0838dc70472 0x1b9432b83410f1e 0x23f407cc5fd0f36 0x1ec00f89011152) (w 0x68401f407b81e6 0x42c07687ef0207 0x17d413e820f0172 0x22a4480807b10e6)) (q (w 0x7c01c80f311fa 0x1ec06a88ec80f7 0x23bc452810281ab 0x92c3f6801f11e6) (w 0x236c4be878281e7 0x23b406a887101e6 0xe9203dc07b0072 0x11bc0f081510376))) (q (q (w 0x12a447480f70152 0x34045d1812d0932 0x5dc26981070682 0x356483801f049a) (w 0x3ce18782ff0d81 0xb0c48380d50b45 0xeec28f891c81ab 0x28044b782ff125a)) (q (w 0x15cc2b387fb0266 0x3b43a5874918be 0x256c63184a91aee 0x134c10788e90216) (w 0x9f405780b902ee 0x22fc06a887f0bea 0x241c4898605124a 0xe403d88f9003e)))) (q (q (q (w 0x1f5c13c8d388073 0x188453f80930822 0x1ee4350875102ce 0x41c1a0862d0f76) (w 0x24e2a4803880f7 0x69410a81bb005d 0x179c092827d01da 0x236c23e88c8805f)) (q (w 0x22942fb809113ca 0x35600f88ef11e6 0x234446789e50119 0x1cd400f8395119a) (w 0x152423b8625005e 0x11c401c402f8072 0x23344688222811b 0x2343e1801f113a))) (q (q (w 0x152423b8395005e 0xe423b88cb0072 0x23b406a8092805f 0x108a017c039005e) (w 0x366c27f818f093a 0xf840eb8193183e 0x25544a7896f0ea2 0x17f43c8878f0f32)) (q (w 0x181401784cb031a 0x225c29988868073 0x14cc24240398072 0xe4496802f08b6) (w 0x2364b2802e8073 0x24e01c88290af5 0x246c44b80ab11cd 0x23404988291242))))) (q (q (q (q (w 0xe60178039072a 0x9dc170830f11c9 0x333c4ad8ba3131e 0x132c0c184b1093e) (w 0x14cc00a40938c0a 0xbc01c845b090a 0x14411740158a92 0x2d040a787910b72)) (q (w 0x24c2b386011692 0x43c44788931132 0x132c1618735161e 0xe600f8015005e) (w 0xfc2028c01f167d 0x26cc1f089d5172e 0x8ec2ab8bd10e4e 0x25544a7896f0ea2))) (q (q (w 0x1e646f48b491aa6 0x33e430087910f1e 0x7c2b386050996 0x1cc465e891c8157) (w 0x76407f82f51092 0x5bc3fd816d01ee 0x2ac44c887f1266 0x132c01c80510ace)) (q (w 0x5743028015005e 0x222427188e88073 0x2dc46f405192ee 0x2d2a06ac01f1226) (w 0x2dc2558d5308c2 0x132c22d86010f1e 0x5d46bb41038b42 0x159c081889911d2)))) (q (q (q (w 0xe402884cb01aa 0xaa01cc015005e 0xbec348402b803e 0x21240cf8ad911a2) (w 0x233c2b384cb113a 0x221c0c6895b050a 0x132c015856708fa 0x540178605072a)) (q (w 0x153c24040518072 0x14401c802f08b6 0x17f4058878e8073 0x1940bb807a80a3) (w 0x24c3fd824d0456 0x132c02889251226 0x54087860502ba 0xe41618735005e))) (q (q (w 0xbc22d8485003e 0x92c09e87f080a3 0x22b4486891310ea 0x1fea032c01f06b2) (w 0x2ac43f824b1956 0x132c02880650ace 0x181401c8015005e 0x2bfc10b826280a3)) (q (w 0x337c56c87a1083a 0x196424858d12ae 0x181426587f50fe6 0x1ee2b382c30e6a) (w 0x11f446789570805 0x32ac03d80a90356 0x1814265802b0ace 0x1ee1ac810f072a)))))) (q (q (q (q (q (w 0x1fa2049c24b0335 0x159c655809308fa 0x1ec30284cb0056 0xe400a802f00a2) (w 0x116c4bb880e8057 0x35dc0d782ee80a3 0x32ac474887f0ff6 0x14406a85670156)) (q (w 0x168426586250ca2 0x5401c802b0c0a 0xe8c4854051805e 0x238203dc01f11be) (w 0x1cd44bb88e300ca 0x181426582c3021e 0x132032c07b0ace 0x5401580510a9e))) (q (q (w 0x33c0f5404d805e 0x59443b8649041e 0x4942fb804d153a 0xac028839500ca) (w 0xbc00a803906b2 0x5440a888c802b 0x14c167402b805e 0x43c36e896f166a)) (q (w 0x1f1201cc32f005e 0x540158907002a 0x23401f8872809b 0x15240268015120e) (w 0x16ec6ac8228809b 0xe3436b8d2702f6 0x11240878b7705c6 0x37a448088a904be)))) (q (q (q (w 0x253c4a2879b0dca 0xdb43c8895517a2 0x1dfc2b3878f12de 0x13401785f90f2e) (w 0x7c302801511fa 0x14410c802a80a3 0x17e412f87ef01ee 0x1340ae89011152)) (q (w 0xae00f801511fa 0x2f417c868b13b5 0x1bc43d0868d09aa 0xe44af832f07d6) (w 0x159c22489011152 0x1634017810f033e 0xe5447f88fd0c0a 0x13400a802b120e))) (q (q (w 0x11745d34039803e 0x49c4d38b691c1a 0x14243028a0112de 0x241c1ca88ff0afe) (w 0x43c02688fd0056 0x14600f802f002a 0x2a43f784a51155 0x33ac1b781d50356)) (q (w 0x1d5c3bc89db17a2 0xe444680510f42 0x181448088a90b1a 0x1424017819f0ace) (w 0x241c1ca88ff0afe 0x13400a88fd0056 0x34c7064039803e 0x15fc500896f16d2))))) (q (q (q (q (w 0x13447e839511fe 0xe443985e902de 0x7c00a802b120e 0x2f440348cea80a3) (w 0x21cc02887a10eae 0x241c1ca88ff0072 0x23f402685670056 0xa34015c01f002a)) (q (w 0x541418015005e 0x2dc02089068073 0x5401588dd0072 0xae2398015805e) (w 0x7c466801f11de 0xba01cc815005f 0xe4c43a402f92ca 0x5401c888f005e))) (q (q (w 0x20a4489402f803e 0xbe00f8911005e 0x29c01cc08713a9 0x2d245f283ff09b2) (w 0x251419a8ae319e6 0x1bec611878f12de 0x1e444aa84250f36 0x10601786050bf6)) (q (w 0x171c16580870e8d 0x1e6c372804102b6 0x1e444aa8425128a 0x25bc4db832f0c0a) (w 0x155c01785fb0f1e 0xcbc161873519e6 0x2f9400486ba809b 0x5d470e8c2b0082)))) (q (q (q (w 0x1e3c4b7879b0df6 0x17ec3c88955084a 0x13466e802f0c0a 0x1a942ab80f88013) (w 0x1482020c2c30e6a 0x16ec14783f10072 0x155c27084d90472 0x1a9468d8657148a)) (q (w 0x1e6c37282c30e6a 0x17ec3c88955128a 0x1ba01cc605005e 0xe40048015020a) (w 0x934136818a8013 0xe613d864f032a 0x24026c02b11ad 0x1532028c01508ea))) (q (q (w 0x3b4581805380b2 0x1444c2405984fa 0x3ba004c0150012 0x259400440518356) (w 0x293c493805480cb 0x1e3c4b7894f09be 0x37da02ac0090bfa 0x155c6e140698712)) (q (w 0x93c1f8805480df 0x25544a28509010e 0x1bc03486050f22 0x17f43c7894f12de) (w 0x120a02ac009005e 0x370c3b089270346 0xfc2034c00909be 0x1546fb80690b72))))))) (q (q (q (q (q (q (w 0x1e3c4b7894f0f22 0xbe01780090bfa 0xc2407f80f70ff5 0x5bc25c815d05ea) (w 0x24017806510fe 0x23a421a8a2280ab 0x24017860500aa 0x235c23c801480ab)) (q (w 0x1fec34988e900cb 0xbc02a88990072 0xea017c009002a 0x20a401740398bae) (w 0x12f401c80b2805f 0x1f3201cc01f049a 0x15ea01dc02f00aa 0x3fa01dc03b005e))) (q (q (w 0x37cc473405581ee 0x1f3401780090076 0x25c42b04009805e 0x242c46f832f1c1a) (w 0x181400488750fe2 0x12ec437402f803e 0x161c17d830708da 0x78c0a78de90f22)) (q (w 0x337443a8a510bf6 0x1cd400485a1002a 0x134144801f0c0a 0x284c36888c68077) (w 0x2d2467984e10b4a 0x33e419a8ae31afa 0x1bec611878f12de 0x1e444aa8d570f36)))) (q (q (q (w 0x7c00486050bf6 0x5d41ac80f10056 0x231a034c03b19ba 0x3c051407b817e) (w 0xbd418487fb00b2 0x189413e833514b2 0x18140ba83590b42 0x7c00489130ace)) (q (w 0x1d2007c03b00d2 0x11d400a403b87e6 0x113447c400f801e 0xbec01d4059801e) (w 0x282c3e980bd04ba 0x15fc28481cb06b6 0x159c02c839511e2 0x23cc47780090c0a))) (q (q (w 0x21c400f832f001e 0x57402a403b801e 0xc1c39d84bb11b6 0x37a42c382f505f6) (w 0x17ec0f1814f0f22 0x5bc47988a506b2 0x242b386050076 0x15600f800f11de)) (q (w 0x282c17d83070795 0x73416b832314b2 0x15fc284835b16d2 0x15447c80910bd2) (w 0x23bc00486050ace 0x5bc161800f11e6 0x3e00f803b02ea 0xee34286a30235))))) (q (q (q (q (w 0x15600f802b1199 0xac00a84f100f5 0xac43680550082 0x13623a804c8083) (w 0x1040264055802a 0x1c7c0b14041802a 0x4cc5f081591426 0x42c10387f1096a)) (q (w 0x83c05780b911be 0x2445685f504fa 0x1e3c4b7879112aa 0x3c447801f0bfa) (w 0x52026c01f0082 0xac3f4405991a6 0x16405c810b01da 0x159c0a782f504fa))) (q (q (w 0x34a42fd825f0012 0x24007804d0ace 0xae02a804119ba 0xe60ca853f0071) (w 0x15fc12f88f10fda 0x5401181e30bf6 0x3c44588f3114a 0x2401588ef0ace)) (q (w 0x540158985003e 0x18c01a809e801f 0x8e2fa81c1048e 0x1e3c4b78a19001d) (w 0x259443a402b8bf6 0x5ea01ac01f001e 0x97c1c682290dae 0x37a400a80b709e2)))) (q (q (q (w 0xdb43c88955128a 0x159c30287970efe 0x1e3c4b78009001e 0x136037800e8083) (w 0x43c5bb82e30081 0x1b942b3814f0056 0x17ec3c7894f0f36 0x21da020c00f0012)) (q (w 0x219c25587e10072 0x78c12f857f0082 0x1e3c4a7896f009a 0x5401a85670bf6) (w 0xac007845b0012 0x9403640358e6a 0x1e443c7894f12de 0x237c12585fb0fe2))) (q (q (w 0x13c4456890d111e 0x3c00a80b70012 0x9600f80350056 0x1f8c3f985f30331) (w 0x3fc0ed81b501ee 0x5bc0ae80dd01d6 0xe409b84a68073 0x13412f81e30afe)) (q (w 0xbd43c7894f12de 0x159c694814f0bf6 0x3c22d8009004a 0x4e2012c0350056) (w 0x3c004813f0286 0x1c8c01986588057 0x108408882810a32 0x98462a86e5128a)))))) (q (q (q (q (q (w 0x282c05e87bb0f66 0x54278832f0d6a 0x15fc0cf85670c0a 0x240e583ad0a12) (w 0x25940074035801e 0x5201cc02510fe 0x6040a6404188f6 0x43c01a87f31712)) (q (w 0x242b3800f065e 0x1560208038809b 0x2446f809b1215 0x7c02cc00f072a) (w 0x2884546897480c7 0x28c6b280430f6a 0x168417a8d870456 0xa419786050012))) (q (q (w 0x135426d8025006a 0x1a42034c00f12be 0x1a45b38101051e 0x257c3d884db09aa) (w 0xd401488e1169a 0x3c22d810f00c6 0x4941ca8009004a 0x26c43b40358c0a)) (q (w 0x2401a806390de 0xe41ca8735001e 0x25cc3f0403580aa 0xd4017804d10de) (w 0x1cd40078039072a 0x31a438c402f80aa 0x1e843d382c51402 0x2f443e988490ec6)))) (q (q (q (w 0x137c0158848806b 0x3a015c00f0012 0x242bf8605006a 0x86c41240358a12) (w 0x140c3928229042e 0xd421a857f0b1a 0x222414885670a12 0x3c22d888f1126)) (q (w 0xd600f80090c0a 0x3c004809b11bd 0xac3f4404d803e 0x54026810d032a) (w 0x11fc326804f0012 0xe540078015006a 0xe41ca805500c6 0xae017800f0012))) (q (q (w 0x243f5809b0fe5 0x83c03b402f801e 0xe60128064806b 0x23a4004809b001d) (w 0x3a026c0250072 0x3f401c88e9047e 0x77416b832305b6 0x13448e85f302de)) (q (w 0x104012c02b004a 0x7c02c80248073 0x251431e81888083 0x38343e987b305ea) (w 0x2da40e682d70646 0x17a40b7857f06b6 0x242b3802b004a 0x1345a68dec809b))))) (q (q (q (q (w 0x3c22d80390082 0x363a026c025072a 0x3c00480150136 0xba027c039004a) (w 0x2d34448808b0e4a 0x1042b3804f11c2 0x116c00a804d0072 0x941ca802b001e)) (q (w 0x90a004c0090c0a 0x244c43a801f121a 0x502007c01f0e6a 0x7a41aa88b30de2) (w 0x7e200ac32d099a 0x22cc34680bb1b06 0x43c266801506aa 0x23c0a94015831a))) (q (q (w 0x172012c009030e 0x1b7c371865f0ea2 0xc1c0a6402b8952 0x2b0418d802f8ae6) (w 0xcb45dc85950056 0xae254818d020e 0xe617d832506c5 0x99c49287350055)) (q (w 0x3c012887f14f6 0x12ec36f40418012 0xc6c26882571582 0x159c04e8b570c7e) (w 0x63401c84a91312 0x165418d84be8073 0x2624083809d0072 0x1cd40c684a90082)))) (q (q (q (w 0x21fc53d8267124a 0x106004800f004a 0x104026c47304e1 0x106004802511f2) (w 0x106020802511ad 0x13e2fd80b70199 0x15602788790365 0x13c02a80e110e5)) (q (w 0x2402080b704ce 0x13241d480c0809f 0x74c39e8ca080ab 0x11e44838015099a) (w 0x104027887f0e6a 0x293c03040598892 0x1a545218d831766 0x69c36f86e30cbe))) (q (q (w 0x1654017805f0b26 0xbe1968175021e 0x16413389250e6a 0x13c007887f0082) (w 0x3e02788d70012 0x1062a681bf0885 0x17bc0b78353023d 0x1060728040809f)) (q (w 0x3943fe81db01d1 0x407a80cf01ee 0x240ae844902de 0x17bc0ae804080b3) (w 0x3f470781b08083 0x1040ed82db05ae 0x1642f7804f02da 0x142c1ac815d026a)))))))) (q (q (q (q (q (w 0x3c0ba816f0a46 0x1d3c0294059803e 0x14e004827d01da 0x42c35d82f51079) (w 0x14c01081bb0cb6 0x96c0768bb31856 0x9f43de83d506f6 0x1bec34b89451402)) (q (w 0x1e6c3c8878f11f6 0x24542fe8509016e 0x99c00b89291186 0x3c0ba835900b2) (w 0x5f2029c01f0012 0x15c0af81b50406 0x1040ed82db05ae 0x5bc0ae813502da))) (q (q (w 0x842020c04f0bde 0x24c40da81bb1606 0x31408540598012 0x1a44211405d81da) (w 0x13441f180a50262 0x37d45d88a9b0292 0x1bcc3a5869d06ca 0xc2407189af136a)) (q (w 0x235c004804d096a 0x5d458180fb0646 0x2e842f788bf124a 0x9f402c805d0ff6) (w 0x104133804f00b6 0x142c00780531262 0x7c00483590a46 0xec0f7840a809b)))) (q (q (q (w 0x52c28c8131043a 0x1d6c3bf871d0292 0x1e9c3d483970d3a 0x159c31184550f5a) (w 0x22fc4928175125a 0xc245d089130a12 0x16402e87fb096a 0x99c027805b04fa)) (q (w 0x3c02989310082 0x841ac85230a16 0x14cc00f8009009a 0x172026c05311ae) (w 0x84416d81b503b6 0x16602785ef02de 0xea41cd8bc70235 0x1de4574877b104a))) (q (q (w 0x159c17d81e503de 0x1c202fc4b30942 0x1bdc4aa877f085a 0x159c02f83650de6) (w 0xec3bf8cd280bf 0x6a4397802705f6 0x17c2288ab9170a 0x94c104892d0ace)) (q (w 0x6d408581f1019e 0xc8c1a8815f0426 0x5bc0ed807305ae 0x17bc45f892502ea) (w 0x244c02688d7086a 0x3c498804104ce 0x14c1ac85230a16 0x122013c01f0012))))) (q (q (q (q (w 0x3240da815f04d6 0x4742a6805d039e 0x13c0628059004e 0x3c498810908b6) (w 0x9e004804d00a6 0x1eac2998a151259 0xc2425a8aef13f2 0x244c46b80270ff6)) (q (w 0x14c498804104ce 0xd64291850b001e 0x9e00f8009009a 0x1841d680811bb9) (w 0x1c740978ab908ca 0x10d445f89250212 0x52c0a48729129e 0x12d457787330d3a))) (q (q (w 0x840ba8ba10ff6 0x6ec02e87fb0612 0x99c0278027001a 0x3c02989310082) (w 0x1341ac85230a16 0xeaa006c01f0012 0x2444080091252 0x6e00d8016801f)) (q (w 0xb342de881312e9 0x360c06882251ba6 0x60456881290e0a 0x1cd4087801b0043) (w 0x253c3cd86970dca 0x21ca013c5fd0f1e 0x21e400b8479076a 0x3c012800d004e)))) (w 0x4f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139649050722388),(1,198178725844615177),(2,108505150873358752861700110),(3,140203236270263),(4,127),(5,9408960974515474677880),(6,16643842113),(7,139650191532097),(8,1148522920622260345),(9,17114521721),(10,29319661237462239893970950),(11,17114497145),(12,7010587003509603074183),(13,9408384460979901489180),(14,1144030862041161821),(15,229),(16,4204156027714234516964333659091353327244648470),(17,8855405535415623794837),(18,100063679004737),(19,1117003220721279041),(20,8053940326),(21,2271892350030882122375858865315895),(23,262474421894989857770447577143),(24,1585329197751656465),(26,1108002619275010182),(27,767607458167189187346104246301),(28,53171412006156269449945082217330384951),(29,3910970977696532963332),(30,1711429986982141981),(31,106115153993840),(32,1148542164089176247),(34,3468379734762795900935),(35,16644972664),(37,123709353885760),(39,17114259631),(40,881511237050550077202019024905),(42,3800466176182080512029),(45,1117010369560166486),(51,46527543922055786255130940063187730487),(59,14295728262),(60,262472608211126040897264328725),(62,1585329197751590944),(66,136353737015392),(72,117655798071382),(75,15385251152347802640469),(76,1585329197751574557),(78,4169401056555887419412),(80,134154714120339),(84,117110941712541),(86,109959283744855),(89,117110941827229),(91,8120885333),(92,118210453495973),(98,12685000861),(99,36574175444400189141868573),(101,136901412257846),(107,140202833617053),(108,1153061705292685457),(109,140202833617041),(112,123709353803830),(114,14295408774),(115,14362214486),(117,134153036513444),(118,10537312390),(121,1842030525804822557),(122,134152365310100),(123,14295474325),(133,12617810068),(138,12953460911),(139,3800470679781909127175),(141,160531650748420),(146,2040053),(149,12953559214),(154,14295646341),(169,819724409534857270),(170,8377266591293972110636992688807974),(171,1035897191648772182),(174,2007253),(183,1499315),(184,140203907358880),(185,1532083),(190,134153036554404),(194,12987016787981905403921),(195,69277353599062),(196,136901815623844),(206,13909340484166566068253),(214,140200686051478),(218,1417381),(219,1121502422369681556),(220,74962403673992324487102584),(221,1351813),(228,16643981414),(237,12282290311),(238,15503646887),(239,633902378359595161836838142124),(243,671102872180236373),(246,136904298725440),(247,279808000370424893023302664236),(249,136354543083640),(251,32039855012066195602448421),(253,136901815582853),(255,117661972283513),(257,7047507517102942773384),(258,193520556761117),(262,666599272888442972),(263,135252883775671),(271,1008875593884500054),(274,1697904891965546503),(277,134153036341395),(278,114851937774476046037778460),(281,140200686051463),(283,1026889992394014806),(290,42540468498610616544949466179386720444),(292,73751042703977494428295260),(294,12953559197),(298,1032476148829575920309466660893),(301,702630819223224348),(307,136353669955668),(314,959370086669648020),(316,12953460881),(318,14429905031),(320,1603343596663906372),(322,486442092177580064),(338,9002970490149544894533),(346,1445703312832987143),(361,869299194304897169),(394,6510272597),(426,1860039978256965687),(441,32644576221334235582300180),(457,1013416031312355440),(458,2040039),(467,13134590742771008184397),(474,66527567814743),(482,15053020595190753755202),(519,544986138151452692),(553,13577312604388260847633),(554,267426182052153896868315103252),(556,954868680629084224),(559,14905446628856175190060),(561,1540278906820091926),(583,1531276106215890964),(584,139654687866964),(645,15436906723),(648,17047691390),(655,1974503),(665,1974473),(670,1878063173799215172),(671,1892553),(674,1080973871396167761),(676,2039920),(677,136903493484640),(678,9798992004),(679,2040009),(684,508960089374687264),(712,62128917241933),(714,292766415063351318),(744,72543961901048205465387068),(754,1010265461698437987236072407072),(805,1585329197751697425),(810,1751936540138848260),(815,229254953082957),(817,1842008532686258180),(822,187473981046844),(826,123709421166678),(830,2400525),(831,3350797),(840,2292174755704676234238833057022001),(843,3547417),(846,3547421),(851,3252517),(853,3350821),(869,66526963490836),(870,14942340130748496445506),(882,3547447),(906,14610298737421724516418),(915,208914457829467),(922,1491011),(925,963875883843239997),(934,2891897),(935,9371914363979785339006),(936,3514721),(941,3449189),(942,3481957),(954,153935990415368),(959,3481969),(963,3394592769461329248273),(993,116558702321757),(998,16107044928),(1019,9445881516148374601911),(1024,140200686117036),(1037,29319919527919614859681847),(1044,2040049),(1071,227056332455986),(1074,36574138591449935994437687),(1085,6752310062980900307046),(1090,544971293200973856),(1186,3416421),(1191,3383639),(1194,3416445),(1220,508957339790188576),(1224,418872699906048006),(1225,2941271),(1226,3416405),(1229,954868684588482621),(1233,13208377720165357772847),(1234,3449173),(1242,3136216726102398369804),(1248,3099395315889982316550),(1258,262470492037476332793191841836),(1278,1148522920622260288),(1280,3383655),(1299,14362787863),(1311,864757655418888256),(1315,1860040527677186103),(1317,3984933619668022165536),(1332,131956697792621),(1344,4501491993328126410772),(1345,8276094662233603991440655213150240),(1346,1855542426279256084),(1352,34156139337732942207516704),(1356,109961632456725),(1372,27808430166941764749000712),(1385,1711434936194211932),(1399,186922815889437),(1402,1531270608053313556),(1405,7707583076476418186702894232297478),(1411,3468402264857574031380),(1430,1878060425020145700),(1434,15237402456538739040278),(1443,1148524020133937318),(1446,1035945576267300947),(1460,1612349146651205670),(1477,109961632292925),(1484,123314603042287727034376258),(1488,1116978477548609557),(1496,1585320401255964704),(1518,25502244956),(1520,208913383776285),(1535,3088741),(1540,66522601144328),(1544,1603336998922854436),(1547,13208377720165559361615),(1552,193520556703773),(1574,1878056576125116461),(1592,1603340847749865477),(1600,1711429987586506835),(1610,66526292189204),(1648,1117003217701371920),(1653,1603340847884836900),(1720,1040435979809603750),(1721,1603343596529418276),(1728,1860038328989499447),(1732,66522601144340),(1736,136903425523796),(1737,12987016787981436035104)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722680 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x84012801b001d 0x1b9439a800d021e 0x1e3c4a7879b0d2e 0x9c43680250bfa) (w 0x364c32f874a801f 0x1a3402287748037 0x56266801506aa 0x3e007800d0391)) (q (w 0x255432f846315f5 0xad44a78d81166a 0x10d41b386f10de6 0x10400b4021821e) (w 0x7c004850b123e 0x33c17a810a804b 0x1d3c6c488850376 0x2407e817511f6))) (q (q (w 0x33c17a8274804f 0x362444282670002 0x3f40ba8027016e 0x77443d8d710646) (w 0xd64006802502de 0x392013c009001e 0x3ac07a820300ae 0x5c008815d036a)) (q (w 0x77443d8d71004e 0x5bc0068359004a 0x80a007c009001e 0x284075854d00ae) (w 0x722008c16f02ba 0x2352006c00d001e 0x7c46688cf0492 0x24248800c801f)))) (q (q (q (w 0x11c400a88c8804b 0x3423e886d0e6a 0x9e006847d0a96 0x11dc46e801511b5) (w 0x9c43788c708fe 0xaa00ac00d0e6a 0xe54488891b1242 0x3441480150e6a)) (q (w 0x25c3794027803e 0xae04e8039019e 0x11dc46688cf11a2 0x3400a8735072a) (w 0x23ba01cc01f004e 0x11600f8015062a 0xe402287350055 0x82015c015004e))) (q (q (w 0x165434886cd08be 0x206c08782850992 0xe540158b4d0122 0x112439a800d0bee) (w 0x6c2b384a91312 0x9c0c68039008a 0x33c1244021802a 0x1e8442f8a81050e)) (q (w 0x23cc0148bdd086a 0x11401085670ab6 0x3409285f70072 0x8601380150952) (w 0x34010854f10d9 0x305c4c984628043 0xa62a7800c804f 0x234423a802f1191))))) (q (q (q (q (w 0xa446588cd119e 0x8400a8735072a 0x34065801f001a 0x10447340158042) (w 0x142c1ac80251052 0x7c00a800d072a 0x11dc18a88f68043 0x34010882911aa)) (q (w 0x624115800a8043 0x3409285f7018a 0x1462005c015009e 0x1e9c3ad828103ee) (w 0x1f0c02a85590c46 0xa1400587eb1336 0x14242b3847711b6 0x238447188df118e))) (q (q (w 0x142c1ac80250082 0x3400a8175072a 0x32015c01f0042 0x46a017c0090a22) (w 0x146438a821d0d4e 0xe6c4d2875b091e 0x26d422a84130f4e 0x37c525862306e6)) (q (w 0x1cec2b3801b0a12 0x23bc47988f10fda 0x11dc0ba8359114a 0x1124017800b0f86) (w 0x341ca80210056 0x19b45774039803e 0xac18a8038808b 0x46c33e80828073)))) (q (q (q (w 0x52c6758453043a 0xe6c34e875b0efe 0x1eb43d387a9072e 0x2e2c067862308aa) (w 0x233c0078a690fd2 0x2c3e18039119a 0x16840158449005e 0x3409283950042)) (q (w 0x7c00a817502de 0x940208d90801f 0x341ca850b06b2 0x5600f800f002a) (w 0x11d425a80451191 0x232c53487e91716 0x2c41480150052 0x7c007800d005e))) (q (q (w 0x1ff40ae80368017 0x2c44d80010152 0x1a5c37282670012 0x24c444085fd0f36) (w 0x24a4432400d8012 0x2444080091186 0x159c0f38096801f 0x17f43c8800d001e)) (q (w 0x7c0048931122a 0x305c0fb8cea801f 0x236200ac5670502 0x3422481ff08e6) (w 0x24498800f1212 0x4541a58018801b 0x2842a6812b03b6 0x40ae813502fa)))))) (q (q (q (q (q (w 0x5bc005889b04ce 0x672000c009001a 0xbfc300815703de 0x7743fe8bb1061e) (w 0x6c3a6840f039a 0x74067802301da 0x2e4107810b02ee 0x2dc02d85f504fa)) (q (w 0x3448a88c30b42 0x226c49880010892 0xfc00f80090016 0x34005889b1262) (w 0x160c12a400f8012 0x17e40ab8b690f22 0x7340ee830f1402 0x159c011840f150a))) (q (q (w 0x2e408580cf0b42 0x2425a85f5041e 0x42c07687fd0726 0x17d413e80b9041e) (w 0x3c48480b703fe 0x245400680010892 0x2c44d89311252 0x2b2000c01f0012)) (q (w 0x400980e70a66 0x1f34023800b0f9a 0x28fc445400d8016 0x3e00080130016) (w 0x1b2c03e80791ae5 0x3dc0d5820d02ee 0x1d444a281870152 0x25542b387270f32)))) (q (q (q (w 0x2411b86010f22 0x104c0fb4019803e 0x12c4610853d165a 0x1c9c00c825b0132) (w 0x1e644aa87510ace 0x54c0c386010f22 0x3c0068267046e 0xed200cc01f0012)) (q (w 0x35ca00ec01f121a 0x175c0d5820d054a 0x57405980a901ee 0x31c3fa83b48043) (w 0x1aac019811a8047 0x179429e803d165a 0x21e43f081830962 0x25543a880210046))) (q (q (w 0x159c3c88799128a 0x3c00c801d0c02 0x24006873504ce 0x25145008014801f) (w 0x14fc3a58749123a 0xa1416987d70062 0x6d40bb85911002 0x2494000824d0152)) (q (w 0x235c2b3800b1132 0x2400f891304ce 0x9640018122802b 0x1d5454886550d2e) (w 0x17945cc8043019e 0x1a8c35580770216 0x6ac08d803b05ea 0x2f8401e86230066))))) (q (q (q (q (w 0x12c44aa853d165a 0x1d2c2b38183050a 0x543fd8003840a 0x235c23788f9021e) (w 0x3c492891310fe 0x7c39a8267001a 0x6d40ef400d8012 0x2cc12680a90ba6)) (q (w 0x2c025888c801f 0x19c3838050802b 0x34434b89450cc6 0x1ac112879b0f22) (w 0x1fa43e485fd192a 0x65c0848c09119e 0x21b428f8169032a 0x14cc0b888cb119a))) (q (q (w 0x3439a87cd002a 0x2c000801301ce 0x21400f800904ce 0x66004800d04ce) (w 0x24006801504cd 0x17e45ff8020802b 0x7c00080d711fa 0x26440a285d0803b)) (q (w 0x89406780d1041a 0x43c2d08c091b12 0x7c10f88fd0bfa 0x21cc3f7816b0012) (w 0x3400c8015003a 0x19d2010c00904ce 0x11e446640138026 0x11e43f44023803e)))) (q (q (q (w 0x304411289c0804b 0x30246c48b2d1ae6 0x1f24033817f0356 0x1a5c4a2802508f2) (w 0x43c2fe879b0f22 0x36c00980230ace 0x8407080090016 0x341338015003a)) (q (w 0x4e00480010032 0x1fc331812f028d 0x564ea83c5061e 0x3448381f304cd) (w 0x12006c0090026 0x160c12c833d012a 0x42002c9a303a2 0x35c416d89fd036a))) (q (q (w 0x4d42f7800b03ba 0x8cc01a401182de 0x17bc008850b0082 0x7c0008267001a) (w 0x33c04b400d8012 0x255456985b508a2 0x24b42548913132a 0x342248017120e)) (q (w 0x2002008c01f0002 0x64416980b50112 0x1f5c670841104f2 0x443a5864b0a02) (w 0x2c44c824d02ee 0x5c483892d0952 0x46000800d0892 0x26544aa8c8115e9))))))) (q (q (q (q (q (w 0x20c10e8cea8027 0x11543d3802d0eb6 0x268c0798623136a 0x159c5428a010a12) (w 0x14fc48e80198cfe 0x6c45f89251506 0x4c3a581850306 0x241c25489131742)) (q (w 0x3422480170ff6 0x24b4008801f0002 0x112400b887f0a66 0x5c46b800d0002) (w 0x7600680010892 0x72010c31511f1 0xe9c00a402388e6 0x1e1a00ac509000a))) (q (q (w 0x21fc01188f9021e 0x1fec25a80db0fae 0x5c00e889901ae 0x2c000800d0892) (w 0x34224801711ae 0x19143fb401d8002 0xdcc0aa8a848047 0xd3400881771742)) (q (w 0x170c0b78b47039a 0x241c46b84a90ace 0x1c48e8023125a 0x8cc2f7820f0372) (w 0x740058899035a 0x3422480171226 0x241c010801f0002 0x40068449002e)))) (q (q (q (w 0x91427486348023 0x170c01180110c8e 0xd34003820f0372 0x742f781ad0466) (w 0x3422480171132 0x1162000c00b0002 0x423b888b08fa 0x221c005888d0016)) (q (w 0x400581ed0016 0x362a78000800f 0x3a008c00911b2 0x19042f180b302e6) (w 0x2007c001000e 0x3446640178a92 0x43c001401d803e 0x232c46488d10fd2))) (q (q (w 0x11c439a800d10da 0x74008800f0002 0xe0068017118e 0x7ec0db80c30a99) (w 0x13c0d68233041e 0x42f1800702de 0x31344aa822c801f 0x143258a910e96)) (q (w 0x4ec06c87c90a8a 0x29a443686410016 0xe5446785091052 0xc25488cd0002) (w 0x5dc00b8011001e 0x7c00688cb000e 0xf143258018800b 0x4c26884c70e96))))) (q (q (q (w 0x1454c87e906e6 0x29a425481770036 0x232c46788cd11a2 0x20a4006839510da) (w 0x3c00187350002 0xe00f80170022 0x1d7463884d70029 0x2ae45238b070d3a)) (q (w 0x1ca43978117004e 0x2bbc21a84b50e66 0x231c54c87e902fe 0x159c06587c9144e) (w 0x36c23d80d70a12 0x2334468889d001e 0x152446c88c9119e 0x11fc23a84f1072a))) (w 0x7c00080070006 0x12 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h12 h15 h20 h28 h36 h44 h58 h59 h62 h64 h79 h92 h108 h116
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722680 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3982 u20 20),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1061 85),(R u37 Z1974 37),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z262,Z4064,Z262,Z262⟩,Z1230,(R u108 (R Z2271 u76 76) 108),Z3395⟩,⟨⟨(R u12 Z515 12),Z4135,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1511,(R (R Z2461 u44 44) u64 64),Z3633⟩,⟨(R u12 Z789 12),(R Z1658 u92 92),Z2812,Z3830⟩⟩,⟨⟨⟨Z35,Z4010,Z35,Z35⟩,(R u21 Z1085 21),(R Z2033 u36 36),(R u62 (R Z3183 u58 58) 62)⟩,⟨⟨Z360,Z4081,Z360,Z360⟩,Z1288,(R u62 Z2335 62),Z3467⟩,⟨⟨(R u12 Z570 12),Z4154,(R u12 Z570 12),(R u12 Z570 12)⟩,(R Z1550 u126 126),Z2592,Z3689⟩,⟨(R u21 (R u1 Z849 1) 21),Z1752,Z2859,Z3873⟩⟩,⟨⟨⟨Z87,(R Z4029 u20 20),Z87,Z87⟩,(R u85 Z1157 85),(R u121 Z2093 121),Z3297⟩,⟨⟨Z429,Z4098,Z429,Z429⟩,(R Z1340 u92 92),Z2382,Z3525⟩,⟨Z684,(R u15 Z1572 15),(R u116 Z2685 116),Z3735⟩,⟨Z926,(R u108 Z1853 108),(R u121 Z2930 121),(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4046,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1202,(R (R Z2191 u44 44) u59 59),Z3325⟩,⟨⟨(R u12 Z473 12),Z4117,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u21 Z1449 21),(R u15 Z2402 15),Z3575⟩,⟨(R u15 Z740 15),(R (R Z1628 u28 28) u64 64),(R u101 (R u85 Z2745 85) 101),Z3783⟩,⟨Z979,(R u37 Z1908 37),(R u121 Z2982 121),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3991,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1066 85),(R u101 Z1997 101),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z287,Z4068,Z287,Z287⟩,(R u57 Z1239 57),(R u37 Z2278 37),Z3417⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4140,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,(R u62 Z1516 62),(R u57 Z2490 57),Z3644⟩,⟨(R u12 Z794 12),(R u37 (R u1 Z1677 1) 37),Z2816,Z3837⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4017 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1108 85),Z2048,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z375,Z4085,Z375,Z375⟩,(R Z1309 u28 28),(R u62 Z2341 62),Z3495⟩,⟨⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z4160,(R (R (R u12 Z590 12) u28 28) u44 44),(R (R (R u12 Z590 12) u28 28) u44 44)⟩,Z1557,Z2613,Z3707⟩,⟨(R u85 (R u65 Z875 65) 85),Z1782,(R (R Z2881 u52 52) u64 64),Z3877⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4034,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1167 85),Z2117,Z3307⟩,⟨⟨(R u65 Z443 65),(R Z4104 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1363 u28 28) u59 59),Z2387,Z3550⟩,⟨Z694,Z1583,(R u116 Z2690 116),Z3758⟩,⟨Z932,(R u101 Z1890 101),(R u121 Z2934 121),(R Z3906 u36 36)⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4051,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1215,(R u108 Z2203 108),Z3333⟩,⟨⟨Z479,Z4121,Z479,Z479⟩,(R u21 Z1462 21),Z2416,Z3601⟩,⟨Z777,(R (R Z1632 u28 28) u64 64),Z2765,Z3789⟩,⟨Z1016,(R u37 Z1913 37),(R u121 Z3029 121),(R Z3949 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3998,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2011,(R u121 Z3144 121)⟩,⟨⟨(R Z296 u69 69),Z4072,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1251 57),(R u37 Z2290 37),Z3434⟩,⟨⟨Z528,Z4144,Z528,Z528⟩,Z1521,Z2548,Z3661⟩,⟨Z817,(R u101 (R u65 Z1703 65) 101),Z2829,Z3859⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4021 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1130 21),Z2056,Z3258⟩,⟨⟨Z403,Z4089,Z403,Z403⟩,(R Z1313 u58 58),(R u62 Z2345 62),Z3501⟩,⟨⟨(R u15 Z621 15),Z4166,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u15 Z1561 15),(R (R Z2619 u52 52) u59 59),Z3713⟩,⟨(R Z904 u20 20),(R Z1788 u36 36),Z2909,Z3881⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4038 u36 36),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1171 85),(R (R Z2140 u44 44) u58 58),(R Z3311 u126 126)⟩,⟨⟨(R u12 Z460 12),(R Z4108 u36 36),(R u12 Z460 12),(R u12 Z460 12)⟩,Z1381,(R u15 Z2391 15),Z3563⟩,⟨Z722,Z1592,(R u116 Z2694 116),Z3762⟩,⟨Z954,(R u101 Z1895 101),(R u121 Z2940 121),Z3910⟩⟩,⟨⟨⟨Z174,Z4055,Z174,Z174⟩,Z1220,(R u108 Z2252 108),Z3341⟩,⟨⟨Z495,Z4126,Z495,Z495⟩,(R u85 Z1488 85),Z2435,Z3614⟩,⟨(R u15 Z781 15),Z1641,(R u62 Z2770 62),Z3820⟩,⟨(R Z1036 u92 92),(R u101 Z1941 101),(R u121 Z3039 121),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4004,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1080 21),Z2025,(R u62 Z3178 62)⟩,⟨⟨Z336,Z4076,Z336,Z336⟩,(R u121 Z1271 121),Z2329,Z3446⟩,⟨⟨Z554,Z4149,Z554,Z554⟩,Z1537,(R (R Z2563 u52 52) u58 58),Z3668⟩,⟨(R (R Z825 u76 76) u79 79),Z1730,Z2841,Z3863⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4025 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1142 21),(R u57 Z2074 57),Z3262⟩,⟨⟨(R u1 Z408 1),Z4094,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1336 u92 92),Z2351,Z3519⟩,⟨(R (R Z670 u69 69) u79 79),Z1566,(R u116 Z2679 116),Z3719⟩,⟨Z922,Z1811,(R u57 Z2926 57),Z3885⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4042,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1192,Z2168,Z3319⟩,⟨⟨Z469,(R Z4113 u36 36),Z469,Z469⟩,(R Z1390 u92 92),(R u15 Z2398 15),Z3569⟩,⟨(R u15 Z730 15),Z1606,(R u37 (R u21 Z2719 21) 37),Z3776⟩,⟨Z967,(R u101 (R Z1904 u69 69) 101),(R u121 Z2945 121),Z3917⟩⟩,⟨⟨⟨Z183,Z4059,Z183,Z183⟩,Z1225,(R u108 Z2260 108),Z3359⟩,⟨⟨Z505,Z4130,Z505,Z505⟩,Z1503,(R (R Z2456 u44 44) u64 64),Z3618⟩,⟨(R u15 Z785 15),(R Z1654 u92 92),(R Z2803 u126 126),Z3826⟩,⟨(R u21 Z1052 21),(R u37 Z1969 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3984,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1062 85),Z1983,Z3105⟩,⟨⟨(R Z270 u5 5),Z4065,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1231,(R u108 (R Z2273 u76 76) 108),Z3401⟩,⟨⟨(R u12 Z516 12),Z4136,(R u12 Z516 12),(R u12 Z516 12)⟩,(R u62 Z1513 62),(R u108 Z2468 108),Z3635⟩,⟨(R u12 Z790 12),Z1659,Z2813,Z3831⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4011,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1103 85),(R Z2034 u36 36),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨Z363,Z4082,Z363,Z363⟩,Z1293,Z2336,Z3488⟩,⟨⟨(R (R u12 Z587 12) u44 44),Z4155,(R (R u12 Z587 12) u44 44),(R (R u12 Z587 12) u44 44)⟩,Z1553,Z2594,Z3690⟩,⟨(R u85 (R u65 Z862 65) 85),Z1758,Z2862,Z3874⟩⟩,⟨⟨⟨Z88,(R Z4030 u20 20),Z88,Z88⟩,(R u85 Z1158 85),(R u121 Z2100 121),Z3298⟩,⟨⟨(R u65 Z434 65),Z4101,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1341,Z2383,Z3539⟩,⟨Z687,(R u15 Z1573 15),(R u116 Z2686 116),Z3737⟩,⟨Z927,(R u37 Z1876 37),(R u121 Z2931 121),Z3901⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4047,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1203 u20 20),(R (R Z2193 u44 44) u59 59),Z3327⟩,⟨⟨(R u12 Z474 12),Z4118,(R u12 Z474 12),(R u12 Z474 12)⟩,(R u21 Z1452 21),Z2409,Z3578⟩,⟨(R u15 Z743 15),(R (R Z1629 u28 28) u64 64),(R u101 (R u85 Z2746 85) 101),Z3784⟩,⟨Z982,(R u37 Z1909 37),(R u121 Z3026 121),Z3946⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3993 u36 36),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1068 85),(R u101 Z1998 101),(R u57 Z3117 57)⟩,⟨⟨Z288,Z4069,Z288,Z288⟩,(R u57 Z1242 57),(R u37 Z2281 37),Z3418⟩,⟨⟨(R u12 Z520 12),Z4141,(R u12 Z520 12),(R u12 Z520 12)⟩,(R u62 Z1518 62),Z2537,Z3645⟩,⟨(R u12 Z795 12),(R u37 (R u1 Z1678 1) 37),Z2823,Z3840⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4018 u20 20),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1112 85),Z2050,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z400,Z4086,Z400,Z400⟩,(R (R Z1310 u28 28) u58 58),Z2342,Z3496⟩,⟨⟨(R (R (R u12 Z591 12) u28 28) u44 44),Z4161,(R (R (R u12 Z591 12) u28 28) u44 44),(R (R (R u12 Z591 12) u28 28) u44 44)⟩,Z1558,(R (R Z2615 u52 52) u59 59),Z3708⟩,⟨Z883,Z1784,(R (R Z2884 u52 52) u64 64),Z3878⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4035,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1168 85),Z2122,Z3308⟩,⟨⟨(R u65 Z447 65),(R Z4105 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1364 u28 28) u59 59),Z2388,Z3551⟩,⟨Z697,Z1584,(R u116 Z2691 116),Z3759⟩,⟨Z934,(R u101 Z1891 101),(R u121 Z2935 121),Z3907⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4052,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1216,Z2222,Z3335⟩,⟨⟨Z484,Z4123,Z484,Z484⟩,(R u85 Z1475 85),Z2420,Z3603⟩,⟨(R u15 (R u12 Z778 12) 15),Z1634,Z2766,Z3792⟩,⟨(R u116 Z1019 116),(R u37 Z1915 37),(R u121 Z3036 121),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4000,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1076,Z2019,(R u62 Z3166 62)⟩,⟨⟨Z300,Z4073,Z300,Z300⟩,Z1256,(R u37 Z2291 37),Z3436⟩,⟨⟨(R u15 Z529 15),Z4145,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1527,Z2551,Z3663⟩,⟨Z818,(R u101 (R u65 Z1704 65) 101),Z2830,Z3860⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4022 u20 20) u36 36),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1131 21),Z2064,Z3259⟩,⟨⟨Z404,Z4090,Z404,Z404⟩,(R (R Z1314 u28 28) u58 58),(R u62 Z2346 62),Z3505⟩,⟨(R u15 Z622 15),Z1562,Z2646,Z3715⟩,⟨(R Z906 u20 20),Z1796,(R u57 Z2923 57),Z3882⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4039,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1182,(R (R Z2141 u44 44) u58 58),(R Z3316 u126 126)⟩,⟨⟨(R u12 Z462 12),(R Z4109 u36 36),(R u12 Z462 12),(R u12 Z462 12)⟩,Z1384,(R u15 Z2392 15),Z3564⟩,⟨Z723,Z1597,Z2700,Z3763⟩,⟨Z956,(R u101 Z1896 101),(R u121 Z2941 121),Z3913⟩⟩,⟨⟨⟨Z177,Z4056,Z177,Z177⟩,Z1221,(R u108 Z2254 108),Z3351⟩,⟨⟨Z502,Z4127,Z502,Z502⟩,Z1496,Z2437,Z3615⟩,⟨(R u15 (R u12 Z782 12) 15),Z1642,(R u62 Z2771 62),Z3823⟩,⟨(R u21 Z1044 21),(R u37 Z1959 37),(R u121 Z3040 121),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4007,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1081 21),Z2026,(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4078,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u121 Z1274 121),Z2330,Z3454⟩,⟨⟨Z558,Z4150,Z558,Z558⟩,Z1538,(R (R Z2565 u52 52) u58 58),Z3670⟩,⟨(R u21 (R u1 Z836 1) 21),Z1732,Z2849,Z3864⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4026 u20 20),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1144 21),(R u57 Z2076 57),Z3263⟩,⟨⟨(R u1 Z411 1),Z4095,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1337 u92 92),Z2362,Z3521⟩,⟨Z671,(R u15 Z1569 15),(R u116 Z2680 116),Z3721⟩,⟨Z923,Z1813,(R u57 Z2927 57),Z3886⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4043,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1196,Z2170,Z3321⟩,⟨⟨(R u12 Z470 12),Z4114,(R u12 Z470 12),(R u12 Z470 12)⟩,(R Z1391 u92 92),Z2399,Z3570⟩,⟨(R u15 Z731 15),Z1608,(R u37 (R u21 Z2720 21) 37),Z3778⟩,⟨Z970,Z1905,(R u121 Z2976 121),Z3942⟩⟩,⟨⟨⟨Z186,Z4060,Z186,Z186⟩,Z1226,(R u108 Z2261 108),Z3372⟩,⟨⟨(R Z507 u76 76),Z4132,(R Z507 u76 76),(R Z507 u76 76)⟩,(R u62 Z1504 62),(R (R Z2458 u44 44) u64 64),Z3619⟩,⟨(R u15 Z786 15),(R Z1655 u92 92),(R Z2804 u126 126),Z3827⟩,⟨(R u21 Z1057 21),(R u37 Z1970 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3986,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1064 85),(R u101 Z1988 101),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R Z272 u5 5),Z4066,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1232,(R u108 (R Z2274 u76 76) 108),Z3408⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4137,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,Z1514,Z2485,Z3639⟩,⟨Z792,(R u37 (R u1 Z1666 1) 37),Z2814,Z3833⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4012,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1104 85),Z2042,Z3211⟩,⟨⟨Z369,Z4083,Z369,Z369⟩,Z1296,(R u62 Z2339 62),Z3489⟩,⟨⟨(R (R (R u12 Z588 12) u28 28) u44 44),Z4156,(R (R (R u12 Z588 12) u28 28) u44 44),(R (R (R u12 Z588 12) u28 28) u44 44)⟩,Z1554,Z2606,Z3701⟩,⟨(R u85 (R u65 Z868 65) 85),Z1761,Z2863,Z3875⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4031 u20 20),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1159 85),(R u121 Z2102 121),Z3299⟩,⟨⟨(R u65 Z437 65),Z4102,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1352,Z2385,Z3545⟩,⟨Z690,Z1575,(R u116 Z2688 116),Z3742⟩,⟨Z929,(R u37 (R Z1888 u5 5) 37),(R u121 Z2932 121),Z3903⟩⟩,⟨⟨⟨Z139,Z4049,Z139,Z139⟩,(R Z1205 u20 20),(R (R Z2194 u44 44) u59 59),Z3328⟩,⟨⟨(R u12 Z475 12),Z4119,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u21 Z1456 21),Z2413,Z3579⟩,⟨(R u15 Z747 15),(R Z1630 u64 64),Z2753,Z3786⟩,⟨Z985,(R u37 Z1910 37),(R u121 Z3027 121),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3994 u36 36),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1069 85),(R u101 Z1999 101),(R u57 Z3118 57)⟩,⟨⟨Z290,Z4070,Z290,Z290⟩,(R u57 Z1245 57),(R u37 Z2284 37),Z3432⟩,⟨⟨(R u12 Z521 12),Z4142,(R u12 Z521 12),(R u12 Z521 12)⟩,(R u62 Z1519 62),Z2541,Z3649⟩,⟨(R u12 Z796 12),(R u101 (R u65 Z1692 65) 101),Z2824,Z3854⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4019 u20 20),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1128,Z2054,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z401,Z4087,Z401,Z401⟩,(R (R Z1311 u28 28) u58 58),(R u62 Z2343 62),Z3498⟩,⟨⟨Z618,Z4162,Z618,Z618⟩,(R u15 Z1559 15),(R (R Z2616 u52 52) u59 59),Z3710⟩,⟨Z901,Z1785,(R (R Z2885 u52 52) u64 64),Z3879⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4036,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1169 85),Z2135,Z3309⟩,⟨⟨Z455,(R Z4106 u36 36),Z455,Z455⟩,(R (R Z1365 u28 28) u59 59),(R u15 Z2389 15),Z3557⟩,⟨Z718,Z1586,(R u116 Z2692 116),Z3760⟩,⟨Z936,(R u101 Z1892 101),(R u121 Z2937 121),Z3908⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4053 u36 36),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,Z1217,(R u108 Z2250 108),Z3337⟩,⟨⟨Z491,Z4124,Z491,Z491⟩,(R u85 Z1482 85),Z2425,Z3608⟩,⟨(R u15 Z779 15),Z1635,(R u62 Z2767 62),Z3810⟩,⟨(R u116 Z1022 116),(R u101 Z1938 101),(R u121 Z3037 121),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4001,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1077 21),Z2020,(R u62 Z3167 62)⟩,⟨⟨(R u15 Z308 15),Z4074,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u121 Z1265 121),Z2299,Z3437⟩,⟨⟨(R u15 Z531 15),Z4147,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1529,Z2560,Z3665⟩,⟨Z819,Z1712,Z2837,Z3861⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4023 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1133 21),(R u57 Z2067 57),Z3260⟩,⟨⟨Z405,Z4092,Z405,Z405⟩,Z1331,(R u62 Z2348 62),Z3506⟩,⟨(R Z643 u5 5),(R u15 Z1563 15),(R u116 Z2676 116),Z3716⟩,⟨Z920,Z1799,(R u57 Z2924 57),Z3883⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4040,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1190,(R Z2142 u58 58),Z3317⟩,⟨⟨(R u12 Z463 12),(R Z4110 u36 36),(R u12 Z463 12),(R u12 Z463 12)⟩,(R Z1388 u92 92),Z2394,Z3566⟩,⟨(R u15 Z725 15),(R Z1600 u79 79),(R u37 (R u21 Z2710 21) 37),Z3764⟩,⟨(R Z957 u20 20),(R u101 Z1898 101),(R u121 Z2943 121),Z3914⟩⟩,⟨⟨⟨Z179,Z4057,Z179,Z179⟩,Z1222,(R u108 Z2255 108),Z3352⟩,⟨⟨Z503,Z4128,Z503,Z503⟩,Z1500,Z2439,Z3616⟩,⟨(R u15 (R u12 Z783 12) 15),Z1646,Z2776,Z3824⟩,⟨(R u21 Z1046 21),(R u37 Z1960 37),(R u121 Z3041 121),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4008,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1082 21),Z2031,(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z4079 u36 36),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u121 Z1277 121),(R u62 Z2332 62),Z3458⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4151,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,Z1540,(R Z2566 u58 58),Z3680⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1734 u36 36),Z2850,Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4027 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1154,(R u57 Z2080 57),Z3295⟩,⟨⟨(R u1 Z414 1),Z4096,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1338 u92 92),Z2368,Z3522⟩,⟨Z674,(R u15 Z1570 15),(R u116 Z2682 116),Z3722⟩,⟨Z924,Z1814,(R u57 Z2928 57),Z3896⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4044,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1197,Z2181,Z3322⟩,⟨⟨(R u12 Z471 12),Z4115,(R u12 Z471 12),(R u12 Z471 12)⟩,(R Z1392 u92 92),(R u15 Z2400 15),Z3572⟩,⟨(R u15 Z734 15),Z1609,(R u101 (R u85 Z2736 85) 101),Z3780⟩,⟨Z971,(R u37 Z1906 37),(R u121 Z2980 121),(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4061,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1227,(R u108 Z2263 108),Z3375⟩,⟨⟨Z512,Z4133,Z512,Z512⟩,(R u62 Z1507 62),(R Z2459 u64 64),Z3620⟩,⟨(R u15 Z787 15),Z1656,Z2806,Z3828⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1971 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3988,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1065 85),(R u101 Z1996 101),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z284,(R Z4067 u36 36),Z284,Z284⟩,Z1235,(R u108 (R Z2275 u76 76) 108),Z3410⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4138,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,(R u62 Z1515 62),Z2488,Z3641⟩,⟨Z793,(R u37 (R u1 Z1672 1) 37),Z2815,Z3835⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4016,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1107 85),Z2044,Z3231⟩,⟨⟨Z372,Z4084,Z372,Z372⟩,Z1305,Z2340,Z3491⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z4157,(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,(R u15 Z1556 15),Z2610,Z3703⟩,⟨(R u85 (R u65 Z873 65) 85),Z1765,(R (R Z2880 u52 52) u64 64),Z3876⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4033 u20 20),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1166 85),(R u121 Z2106 121),Z3300⟩,⟨⟨(R u65 Z441 65),(R Z4103 u36 36),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1358,(R u15 Z2386 15),Z3546⟩,⟨Z692,Z1580,(R u116 Z2689 116),Z3756⟩,⟨Z930,(R u101 Z1889 101),(R u121 Z2933 121),Z3905⟩⟩,⟨⟨⟨Z141,Z4050,Z141,Z141⟩,Z1213,(R (R Z2195 u44 44) u59 59),Z3331⟩,⟨⟨Z478,Z4120,Z478,Z478⟩,(R u21 Z1458 21),Z2414,Z3598⟩,⟨(R u15 Z749 15),(R (R Z1631 u28 28) u64 64),(R u62 Z2764 62),Z3787⟩,⟨Z988,(R u37 Z1911 37),(R u121 Z3028 121),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3996,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1073 85),(R u101 Z2000 101),(R u121 Z3143 121)⟩,⟨⟨Z293,Z4071,Z293,Z293⟩,(R u57 Z1248 57),(R u37 Z2287 37),Z3433⟩,⟨⟨(R u12 Z522 12),Z4143,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u62 Z1520 62),Z2547,Z3651⟩,⟨Z797,(R u101 (R u65 Z1698 65) 101),Z2826,Z3858⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4020 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1129,Z2055,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z402,Z4088,Z402,Z402⟩,(R (R Z1312 u28 28) u58 58),Z2344,Z3500⟩,⟨⟨(R u15 Z619 15),Z4164,(R u15 Z619 15),(R u15 Z619 15)⟩,Z1560,(R (R Z2618 u52 52) u59 59),Z3712⟩,⟨Z903,(R Z1787 u36 36),(R u116 Z2903 116),Z3880⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4037,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1170 85),(R (R Z2138 u44 44) u58 58),Z3310⟩,⟨⟨Z459,(R Z4107 u36 36),Z459,Z459⟩,(R (R Z1366 u28 28) u59 59),Z2390,Z3559⟩,⟨Z720,Z1588,(R u116 Z2693 116),Z3761⟩,⟨Z953,(R u101 Z1894 101),(R u121 Z2938 121),Z3909⟩⟩,⟨⟨⟨Z173,Z4054,Z173,Z173⟩,Z1219,(R u108 Z2251 108),Z3339⟩,⟨⟨Z492,Z4125,Z492,Z492⟩,(R u85 Z1487 85),(R Z2430 u79 79),Z3613⟩,⟨(R u15 Z780 15),Z1636,(R u62 Z2768 62),Z3816⟩,⟨(R u116 Z1028 116),(R u101 Z1939 101),(R u121 Z3038 121),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4002,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1078 21),Z2021,(R u62 Z3168 62)⟩,⟨⟨(R u15 Z309 15),Z4075,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u121 Z1268 121),(R u101 Z2311 101),Z3439⟩,⟨⟨Z532,Z4148,Z532,Z532⟩,Z1532,(R (R Z2562 u52 52) u58 58),Z3666⟩,⟨Z823,Z1729,Z2840,Z3862⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4024 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1140 21),(R u57 Z2070 57),Z3261⟩,⟨⟨Z406,Z4093,Z406,Z406⟩,(R Z1335 u92 92),(R u62 Z2349 62),Z3517⟩,⟨Z650,(R u15 Z1565 15),(R u116 Z2677 116),Z3718⟩,⟨Z921,Z1800,(R u57 Z2925 57),Z3884⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4041,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1191,(R (R Z2143 u44 44) u58 58),Z3318⟩,⟨⟨Z465,(R Z4111 u36 36),Z465,Z465⟩,(R Z1389 u92 92),(R u15 Z2395 15),Z3568⟩,⟨(R u15 Z727 15),(R Z1603 u79 79),(R u37 (R u21 Z2716 21) 37),Z3775⟩,⟨(R Z959 u20 20),(R u101 Z1901 101),(R u121 Z2944 121),Z3915⟩⟩,⟨⟨⟨Z180,Z4058,Z180,Z180⟩,Z1223,(R u108 Z2257 108),Z3353⟩,⟨⟨Z504,Z4129,Z504,Z504⟩,Z1501,Z2450,Z3617⟩,⟨(R u15 (R u12 Z784 12) 15),(R Z1653 u92 92),Z2795,Z3825⟩,⟨(R u21 Z1050 21),(R u37 Z1961 37),Z3052,Z3956⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4009,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1083 21),(R Z2032 u36 36),(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩,⟨⟨Z353,(R Z4080 u36 36),Z353,Z353⟩,(R u121 Z1280 121),Z2333,Z3465⟩,⟨⟨(R u12 Z566 12),Z4153,(R u12 Z566 12),(R u12 Z566 12)⟩,Z1543,(R (R Z2567 u52 52) u58 58),Z3684⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1735 u36 36),Z2855,Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4028 u20 20),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1156 85),Z2086,Z3296⟩,⟨⟨(R u1 Z421 1),Z4097,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1339,Z2373,Z3524⟩,⟨Z681,Z1571,(R u116 Z2683 116),Z3724⟩,⟨Z925,(R u108 Z1849 108),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3899⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4045,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1198,Z2188,Z3323⟩,⟨⟨(R u12 Z472 12),Z4116,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1393,(R u15 Z2401 15),Z3574⟩,⟨(R u15 Z736 15),Z1614,(R u101 (R u85 Z2742 85) 101),Z3782⟩,⟨Z972,(R u37 Z1907 37),(R u121 Z2981 121),Z3944⟩⟩,⟨⟨⟨Z261,Z4062,Z261,Z261⟩,Z1228,(R u108 Z2266 108),Z3380⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4134,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,(R u62 Z1510 62),(R (R Z2460 u44 44) u64 64),Z3632⟩,⟨(R u12 Z788 12),(R Z1657 u92 92),Z2811,Z3829⟩,⟨(R u85 Z1060 85),(R u37 Z1972 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z3981 u20 20)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
