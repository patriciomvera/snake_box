import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s2749859 : Store4 := (node (node (node (node (node (lf 57349) (lf 12416524441) (lf 2039929) (lf 1597547)) (node (lf 44532435656713) (lf 12101532526851584983048) (lf 3309873) (lf 44532435656713)) (node (lf 1253401) (lf 120960574849172) (lf 3482023) (lf 1253401)) (node (lf 125905424130181) (lf 1843297) (lf 524318) (lf 125905424130181))) (node (node (lf 78582687194285503361908741) (lf 11658630518499585720348) (lf 3260675) (lf 136353669906516)) (node (lf 46730922074131) (lf 1695939) (lf 3227973) (lf 46730922074131)) (node (lf 10404224882845128286226) (lf 123709622509721) (lf 3506557) (lf 10404224882845128286226)) (node (lf 8560118009301034123428) (lf 1603340847951945796) (lf 14362001443) (lf 8560118009301034123428))) (node (node (lf 11208417415) (lf 55531042054213) (lf 3195157) (lf 16644014200)) (node (lf 117108525670547) (lf 5436465167) (lf 3244369) (lf 117108525670547)) (node (lf 18144022470673) (lf 9150593986187843141784) (lf 10200793112) (lf 18144022470673)) (node (lf 1941645) (lf 66527500738601) (lf 11275305000) (lf 1941645))) (node (node (lf 110510650499205) (lf 8412634141899923931268) (lf 3227941) (lf 110510650499205)) (node (lf 17044108140563) (lf 14027432137) (lf 3375457) (lf 17044108140563)) (node (lf 123705863938201) (lf 68725718556701) (lf 10469269532) (lf 123705863938201)) (node (lf 1387141674136010772) (lf 15638012073) (lf 14362001472) (lf 1387141674136010772)))) (node (node (node (lf 1106053) (lf 136901614280857) (lf 16711876792) (lf 1597564)) (node (lf 7674638247921714299016) (lf 8560262142083443769540) (lf 3506485) (lf 7674638247921714299016)) (node (lf 1261021641035644936) (lf 119311441649815) (lf 3375481) (lf 1261021641035644936)) (node (lf 11342766215) (lf 1585320401457348640) (lf 14362001438) (lf 11342766215))) (node (node (lf 13221601413) (lf 175926223011888) (lf 3350935) (lf 14362173526)) (node (lf 46731190542357) (lf 6241787981) (lf 3408201) (lf 46731190542357)) (node (lf 1286173) (lf 123709622493385) (lf 9663922192) (lf 1286173)) (node (lf 385059) (lf 129757943210180) (lf 1015843) (lf 385059))) (node (node (lf 22541666164743) (lf 55531042021381) (lf 3277079) (lf 22541666164743)) (node (lf 117108525703317) (lf 1712209) (lf 3424597) (lf 117108525703317)) (node (lf 53328528793625) (lf 1810525) (lf 10201071640) (lf 53328528793625)) (node (lf 35737416622121) (lf 16712016101) (lf 109963242962996) (lf 35737416622121))) (node (node (lf 110511187435657) (lf 12027664488512300269574) (lf 3260711) (lf 110511187435657)) (node (lf 47830433718279) (lf 15101206729) (lf 3514795) (lf 47830433718279)) (node (lf 123156108116112) (lf 123709890863261) (lf 10469531676) (lf 123156108116112)) (node (lf 103366442524820) (lf 1639370194860933196) (lf 16643981376) (lf 103366442524820)))) (node (node (node (lf 1597575) (lf 35738222026805) (lf 208915598770236) (lf 125357748158536)) (node (lf 1543675923) (lf 8560262142083443753096) (lf 3350935) (lf 1543675923)) (node (lf 88520954929289) (lf 118761685827734) (lf 3473785) (lf 88520954929289)) (node (lf 26940786663433) (lf 1013430876934635680) (lf 16643981342) (lf 26940786663433))) (node (node (lf 2617368583) (lf 1597507) (lf 3514795) (lf 15033262176)) (node (lf 46732801187861) (lf 7315497029) (lf 3539273) (lf 46732801187861)) (node (lf 8117414155484147122316) (lf 119311307448473) (lf 109960827043856) (lf 8117414155484147122316)) (node (lf 1342130966965370914) (lf 1062977070777794724) (lf 13087604776) (lf 1342130966965370914))) (node (node (lf 40133852209157) (lf 117111747322053) (lf 3424537) (lf 40133852209157)) (node (lf 99516339626117) (lf 53331750363153) (lf 3539287) (lf 99516339626117)) (node (lf 53328528777241) (lf 68725718605909) (lf 116558433779736) (lf 53328528777241)) (node (lf 1450153) (lf 1908905) (lf 125356405981236) (lf 1450153))) (node (node (lf 86321394720901) (lf 14430101703) (lf 3522857) (lf 86321394720901)) (node (lf 10268893331) (lf 51132995510293) (lf 3457381) (lf 10268893331)) (node (lf 55528894308389) (lf 121510263619740) (lf 123155772080156) (lf 55528894308389)) (node (lf 1515687) (lf 1941709) (lf 14227767363) (lf 1515687)))) (node (node (node (lf 4630585349) (lf 35738221977629) (lf 3187075) (lf 117661971955796)) (node (lf 84672462880915) (lf 876635) (lf 3522881) (lf 84672462880915)) (node (lf 7969822190145161576596) (lf 136903762043093) (lf 3219847) (lf 7969822190145161576596)) (node (lf 10920940888539839889416) (lf 1013430876934635680) (lf 524323) (lf 10920940888539839889416))) (node (node (lf 10134560903) (lf 1630403) (lf 3260685) (lf 136354743648356)) (node (lf 86321931657363) (lf 14832738501) (lf 3293515) (lf 86321931657363)) (node (lf 10551960966121102950414) (lf 136904298930329) (lf 125353990062096) (lf 10551960966121102950414)) (node (lf 1548453) (lf 15570878630) (lf 123156577386536) (lf 1548453))) (node (node (lf 40134926082057) (lf 125907571875973) (lf 3293467) (lf 40134926082057)) (node (lf 6641530511650192507012) (lf 14027448521) (lf 3162463) (lf 6641530511650192507012)) (node (lf 53328528744465) (lf 68725987057741) (lf 10201423896) (lf 53328528744465)) (node (lf 33538661720085) (lf 15638241481) (lf 548928) (lf 33538661720085))) (node (node (lf 9961593105863934074886) (lf 7896134315035445444742) (lf 3326251) (lf 9961593105863934074886)) (node (lf 14429659287) (lf 1531274456545656852) (lf 3195245) (lf 14429659287)) (node (lf 12148088997) (lf 53332690001951) (lf 10469998620) (lf 12148088997)) (node (lf 12349390998) (lf 15570960560) (lf 15033172035) (lf 12349390998))))) (node (node (node (node (lf 155653) (lf 16711622825) (lf 25233924200) (lf 16643981379)) (node (lf 44533509398537) (lf 12101532530700077023240) (lf 3391797) (lf 44533509398537)) (node (lf 10330320810210796666888) (lf 990910679573102740) (lf 3252619) (lf 10330320810210796666888)) (node (lf 15369412773) (lf 53332690051153) (lf 1597470) (lf 15369412773))) (node (node (lf 10000343173) (lf 12685058205) (lf 3293443) (lf 14228095060)) (node (lf 46732801122323) (lf 13826097346) (lf 3293509) (lf 46732801122323)) (node (lf 10404369013426366930962) (lf 136903762043081) (lf 3539325) (lf 10404369013426366930962)) (node (lf 8560081976655523119240) (lf 1603340847951945764) (lf 15033172003) (lf 8560081976655523119240))) (node (node (lf 13355901063) (lf 46734143692805) (lf 3277077) (lf 13355901063)) (node (lf 117110136283283) (lf 6375989319) (lf 3260753) (lf 117110136283283)) (node (lf 35736342749213) (lf 6376104027) (lf 10200834072) (lf 35736342749213)) (node (lf 3288719399) (lf 57731139051561) (lf 12080119860) (lf 3288719399))) (node (node (lf 92919001325701) (lf 8412670170696942895236) (lf 3309861) (lf 92919001325701)) (node (lf 47830433718291) (lf 114912724066449) (lf 3408225) (lf 47830433718291)) (node (lf 123705863938193) (lf 105181121517887267174711324) (lf 92369446043676) (lf 123705863938193)) (node (lf 1387141674136010772) (lf 893035) (lf 15033172032) (lf 1387141674136010772)))) (node (node (node (lf 1204357) (lf 136901614182553) (lf 136904768684216) (lf 116561655005256)) (node (lf 7674638256168252850316) (lf 7969930299079227113608) (lf 3522869) (lf 7674638256168252850316)) (node (lf 1261025489527685128) (lf 14497276102) (lf 3408249) (lf 1261025489527685128)) (node (lf 1384615) (lf 1585320401457250336) (lf 15033171998) (lf 1384615))) (node (node (lf 13221666949) (lf 175926223011872) (lf 3416479) (lf 136353804124246)) (node (lf 29138736029701) (lf 7315529805) (lf 3424585) (lf 29138736029701)) (node (lf 85837127537679366701088780) (lf 136904298930389) (lf 92368640737296) (lf 85837127537679366701088780)) (node (lf 483375) (lf 129757943210148) (lf 98967321215016) (lf 483375))) (node (node (lf 40133852209159) (lf 97926090784102505085681668) (lf 3293463) (lf 40133852209159)) (node (lf 99516071190661) (lf 53331750412361) (lf 3490133) (lf 99516071190661)) (node (lf 35736342749201) (lf 53332555817045) (lf 10201096216) (lf 35736342749201)) (node (lf 35737416622097) (lf 15638241481) (lf 116560312827956) (lf 35737416622097))) (node (node (lf 7379454317793297612932) (lf 118211393167559) (lf 3408169) (lf 7379454317793297612932)) (node (lf 47830836371475) (lf 14027399313) (lf 3539297) (lf 47830836371475)) (node (lf 303139) (lf 121510330736797) (lf 13087506460) (lf 303139)) (node (lf 101167217803412) (lf 1639378441399517260) (lf 1015872) (lf 101167217803412)))) (node (node (node (lf 1597587) (lf 68723839311931) (lf 208915598639164) (lf 13422649416)) (node (lf 1812111379) (lf 647245) (lf 3408193) (lf 1812111379)) (node (lf 88520954912905) (lf 14430027926) (lf 3506553) (lf 88520954912905)) (node (lf 26940786647049) (lf 123709823844512) (lf 1015838) (lf 26940786647049))) (node (node (lf 2617434119) (lf 565315) (lf 3547567) (lf 136354475212896)) (node (lf 46732801122309) (lf 7315628109) (lf 3162443) (lf 46732801122309)) (node (lf 8117414157133615890572) (lf 136903762026649) (lf 116557896908816) (lf 8117414157133615890572)) (node (lf 1450149) (lf 1900742) (lf 109962437656616) (lf 1450149))) (node (node (lf 22541666230281) (lf 125907840344261) (lf 3473689) (lf 22541666230281)) (node (lf 117108525670533) (lf 12396576851988690042896) (lf 3391835) (lf 117108525670533)) (node (lf 35736342732817) (lf 53332555767885) (lf 117657945423896) (lf 35736342732817)) (node (lf 1450129) (lf 16712016073) (lf 12080472116) (lf 1450129))) (node (node (lf 10537279629) (lf 118211393151111) (lf 3162411) (lf 10537279629)) (node (lf 118207768879251) (lf 186923151433796) (lf 3506533) (lf 118207768879251)) (node (lf 55528088969221) (lf 53332690034775) (lf 125354795368476) (lf 55528088969221)) (node (lf 1515671) (lf 15839592656) (lf 14228676692) (lf 1515671)))) (node (node (node (lf 2483200005) (lf 68723839311925) (lf 3195139) (lf 123159530176596)) (node (lf 1220629) (lf 12175328519692063703106) (lf 3547567) (lf 1220629)) (node (lf 7969822186296669536392) (lf 119311441764505) (lf 3391869) (lf 7969822186296669536392)) (node (lf 10920940892388331929608) (lf 1876069) (lf 1597475) (lf 10920940892388331929608))) (node (node (lf 13355786375) (lf 1613893) (lf 3326223) (lf 15301836900)) (node (lf 99516071190675) (lf 13758931085) (lf 3342667) (lf 99516071190675)) (node (lf 10551960965571011592206) (lf 136903761928345) (lf 136349106503696) (lf 10551960965571011592206)) (node (lf 1351821) (lf 1622182) (lf 125355600674856) (lf 1351821))) (node (node (lf 92919001325703) (lf 125908377247941) (lf 3490077) (lf 92919001325703)) (node (lf 7822122132367603810436) (lf 114912858284177) (lf 3211615) (lf 7822122132367603810436)) (node (lf 53330676293657) (lf 53332555702301) (lf 136349643374616) (lf 53330676293657)) (node (lf 169328817643556) (lf 15638241449) (lf 1597504) (lf 169328817643556))) (node (node (lf 13825597574) (lf 1646665) (lf 3178801) (lf 13825597574)) (node (lf 14429642899) (lf 120960776315076) (lf 3309933) (lf 14429642899)) (node (lf 15369314469) (lf 53332689936415) (lf 286750) (lf 15369314469)) (node (lf 12416622761) (lf 129757943038128) (lf 15033983072) (lf 12416622761))))) (node (node (node (node (lf 286725) (lf 16711622809) (lf 16712007896) (lf 16644595832)) (node (lf 82209907356971112272592904) (lf 12101532530700077006856) (lf 3424565) (lf 82209907356971112272592904)) (node (lf 10330320810210796666888) (lf 1761367) (lf 3277175) (lf 10330320810210796666888)) (node (lf 1368103) (lf 53332555735073) (lf 13422362654) (lf 1368103))) (node (node (lf 11074084997) (lf 35738221944865) (lf 3318163) (lf 123159664394326)) (node (lf 15944596496389) (lf 1679437) (lf 3342661) (lf 15944596496389)) (node (lf 1278107) (lf 119311441666201) (lf 3383707) (lf 1278107)) (node (lf 8560118005452542083208) (lf 1603338648727093284) (lf 15301640227) (lf 8560118005452542083208))) (node (node (lf 13356032135) (lf 55530236715013) (lf 3293461) (lf 13356032135)) (node (lf 86321931657349) (lf 14027448519) (lf 3293521) (lf 86321931657349)) (node (lf 18144022437905) (lf 6376087579) (lf 92369177608216) (lf 18144022437905)) (node (lf 3288719375) (lf 66527500509225) (lf 12080144436) (lf 3288719375))) (node (node (lf 110511187370117) (lf 1630279) (lf 3326245) (lf 110511187370117)) (node (lf 17044108140551) (lf 15101206733) (lf 3440993) (lf 17044108140551)) (node (lf 123705863905425) (lf 123709890928845) (lf 98966515908636) (lf 123705863905425)) (node (lf 103915996881045) (lf 1941613) (lf 15301640256) (lf 103915996881045)))) (node (node (node (lf 1597573) (lf 4094124059) (lf 68726792364093) (lf 117661166649416)) (node (lf 7674638256168252833928) (lf 8560226109437932765320) (lf 3195197) (lf 7674638256168252833928)) (node (lf 1261025489527668744) (lf 14497276054) (lf 3424633) (lf 1261025489527668744)) (node (lf 1368199) (lf 1585320401323032608) (lf 15301640222) (lf 1368199))) (node (node (lf 13221798021) (lf 175926222913568) (lf 3449251) (lf 14362312790)) (node (lf 46730922074117) (lf 5436448781) (lf 3457353) (lf 46730922074117)) (node (lf 85837127663781805736230924) (lf 123709622493337) (lf 98965710602256) (lf 85837127663781805736230924)) (node (lf 876591) (lf 127558718357668) (lf 11274813480) (lf 876591))) (node (node (lf 40134925950983) (lf 97926681079912863791333380) (lf 3375385) (lf 40134925950983)) (node (lf 117108257235077) (lf 44535523123217) (lf 3359063) (lf 117108257235077)) (node (lf 53330676293663) (lf 68725987057755) (lf 13087473688) (lf 53330676293663)) (node (lf 35737416572945) (lf 2040041) (lf 117659824472116) (lf 35737416572945))) (node (node (lf 1207006482650996740) (lf 14430052551) (lf 3424553) (lf 1207006482650996740)) (node (lf 47830836371463) (lf 15101206673) (lf 3391845) (lf 47830836371463)) (node (lf 319523) (lf 123160135106764) (lf 116558702215196) (lf 319523)) (node (lf 103366241058964) (lf 15906676941) (lf 13422362691) (lf 103366241058964)))) (node (node (node (lf 106662426886276) (lf 68723570860085) (lf 1711436585126035516) (lf 136352864600136)) (node (lf 10134659219) (lf 745551) (lf 3440961) (lf 10134659219)) (node (lf 6789122479188201341064) (lf 123709622509781) (lf 3539321) (lf 6789122479188201341064)) (node (lf 57727649128485) (lf 123709823778976) (lf 11274616867) (lf 57727649128485))) (node (node (lf 4764917767) (lf 581699) (lf 3383707) (lf 15033401440)) (node (lf 83417800140907063963435012) (lf 14027432133) (lf 3195211) (lf 83417800140907063963435012)) (node (lf 86441664234464075638292494) (lf 136904298930377) (lf 117657408552976) (lf 86441664234464075638292494)) (node (lf 1548465) (lf 1900710) (lf 116559507521576) (lf 1548465))) (node (node (lf 40133852274697) (lf 125908377215173) (lf 3490073) (lf 40133852274697)) (node (lf 117110136348821) (lf 12396644407632502292496) (lf 3244381) (lf 117110136348821)) (node (lf 53330676293661) (lf 68725987057749) (lf 123155503644696) (lf 53330676293661)) (node (lf 11879653521) (lf 16712016041) (lf 136351522422836) (lf 11879653521))) (node (node (lf 112710479126669) (lf 13893165191) (lf 3244331) (lf 112710479126669)) (node (lf 10268893319) (lf 186923151433748) (lf 3539301) (lf 10268893319)) (node (lf 10773132748219717271556) (lf 53332690034719) (lf 10469859356) (lf 10773132748219717271556)) (node (lf 12416508055) (lf 129757943038128) (lf 14362001475) (lf 12416508055)))) (node (node (node (lf 4630683653) (lf 68723839311901) (lf 3227907) (lf 125358553464916)) (node (lf 15944596496403) (lf 1695949) (lf 3178821) (lf 15944596496403)) (node (lf 7969822190145161576584) (lf 123709622509769) (lf 3416479) (lf 7969822190145161576584)) (node (lf 10920940892388331913224) (lf 59930430971941) (lf 13422362659) (lf 10920940892388331913224))) (node (node (lf 11208351879) (lf 46734412161093) (lf 3522833) (lf 16643981419)) (node (lf 117108257235091) (lf 5436465223) (lf 3178833) (lf 117108257235091)) (node (lf 1318945) (lf 8265118743802991411352) (lf 9664692240) (lf 1318945)) (node (lf 1941669) (lf 1908841) (lf 11275165736) (lf 1941669))) (node (node (lf 110511187370119) (lf 117111747289221) (lf 3522845) (lf 110511187370119)) (node (lf 7822230218758660702340) (lf 15101206735) (lf 3293535) (lf 7822230218758660702340)) (node (lf 53330676293649) (lf 68725987057693) (lf 10201563160) (lf 53330676293649)) (node (lf 169328817643540) (lf 16712016073) (lf 13422362688) (lf 169328817643540))) (node (node (lf 1187857) (lf 44535120453641) (lf 3211569) (lf 1187857)) (node (lf 14429642887) (lf 120960776315028) (lf 3342701) (lf 14429642887)) (node (lf 99517145063557) (lf 12913153249393756520526) (lf 11274616862) (lf 99517145063557)) (node (lf 12416622745) (lf 991319) (lf 15301640259) (lf 12416622745))))) (node (node (node (node (lf 9518817198302440767492) (lf 101716973658265) (lf 16712007864) (lf 1015875)) (node (lf 7674566190327676371080) (lf 128106595147973) (lf 3473717) (lf 7674566190327676371080)) (node (lf 1261025489527685140) (lf 1540282755446259734) (lf 3309943) (lf 1261025489527685140)) (node (lf 1324083581831888902) (lf 1585320401457348688) (lf 14227767326) (lf 1324083581831888902))) (node (node (lf 13221568645) (lf 1441187618913386528) (lf 3326211) (lf 125358687682646)) (node (lf 29139004497941) (lf 5436448837) (lf 3227975) (lf 29139004497941)) (node (lf 1269906) (lf 136903762043033) (lf 83572547584016) (lf 1269906)) (node (lf 8560118009301034123400) (lf 13134568226422339960868) (lf 16643981347) (lf 8560118009301034123400))) (node (node (lf 1122313) (lf 55531042086981) (lf 3162391) (lf 1122313)) (node (lf 99516339658901) (lf 13893165199) (lf 3391829) (lf 99516339658901)) (node (lf 35736342749209) (lf 1558297154291458074) (lf 98966247473176) (lf 35736342749209)) (node (lf 1450033) (lf 1908965) (lf 13087703092) (lf 1450033))) (node (node (lf 110512261111941) (lf 47833655336967) (lf 3211559) (lf 110512261111941)) (node (lf 47830836387863) (lf 14027432081) (lf 3490145) (lf 47830836387863)) (node (lf 88521156264080) (lf 123709890928797) (lf 10469507100) (lf 88521156264080)) (node (lf 103366442524836) (lf 68726792429645) (lf 876608) (lf 103366442524836)))) (node (node (node (lf 1204359) (lf 1548349) (lf 208915598770268) (lf 123158724870216)) (node (lf 1204243) (lf 8560262142083443769480) (lf 3277117) (lf 1204243)) (node (lf 84122774184073) (lf 118761685827734) (lf 3449251) (lf 84122774184073)) (node (lf 1384489) (lf 123709823844560) (lf 876574) (lf 1384489))) (node (node (lf 1543626759) (lf 1441187618913386528) (lf 3457285) (lf 125359358771296)) (node (lf 46732801155093) (lf 6241755205) (lf 3490121) (lf 46732801155093)) (node (lf 6936696433977169445004) (lf 136903762026697) (lf 9664225296) (lf 6936696433977169445004)) (node (lf 876603) (lf 129757741613220) (lf 11274838056) (lf 876603))) (node (node (lf 22541666164741) (lf 97926681115943859833552900) (lf 3408153) (lf 22541666164741)) (node (lf 117110136316053) (lf 53331750395977) (lf 3408215) (lf 117110136316053)) (node (lf 35736342732825) (lf 53332555816989) (lf 109961363914776) (lf 35736342732825)) (node (lf 1369129474381430800) (lf 1908937) (lf 123157382692916) (lf 1369129474381430800))) (node (node (lf 1207006483456303108) (lf 118210990497927) (lf 3457321) (lf 1207006483456303108)) (node (lf 10256777031044682629126) (lf 1744981) (lf 3424613) (lf 10256777031044682629126)) (node (lf 1351717) (lf 123160135041180) (lf 117658213859356) (lf 1351717)) (node (lf 846777897163456660) (lf 1941733) (lf 13423370312) (lf 846777897163456660)))) (node (node (node (lf 1409359877) (lf 68723570860061) (lf 3162371) (lf 13422788680)) (node (lf 10403111059) (lf 876623) (lf 3506497) (lf 10403111059)) (node (lf 7969714099905612644488) (lf 119311441764553) (lf 3187075) (lf 7969714099905612644488)) (node (lf 10920940892388331929636) (lf 123709555343520) (lf 12080021539) (lf 10920940892388331929636))) (node (node (lf 9597689991) (lf 1614019) (lf 3195149) (lf 15301697636)) (node (lf 83418980840616371454885892) (lf 14832771277) (lf 3244363) (lf 83418980840616371454885892)) (node (lf 10551960966121102983182) (lf 123709622395033) (lf 123154966773776) (lf 10551960966121102983182)) (node (lf 1941681) (lf 15570878630) (lf 117659019165736) (lf 1941681))) (node (node (lf 40134926016521) (lf 117111478853765) (lf 3522841) (lf 40134926016521)) (node (lf 117110136283269) (lf 123709085573321) (lf 3293533) (lf 117110136283269)) (node (lf 35736342700049) (lf 53332555767837) (lf 125354526933016) (lf 35736342700049)) (node (lf 1482805) (lf 16712016101) (lf 12080611380) (lf 1482805))) (node (node (lf 13758505101) (lf 14430036103) (lf 3309867) (lf 13758505101)) (node (lf 118207768879239) (lf 186922681532436) (lf 3178861) (lf 118207768879239)) (node (lf 10773348927598900822020) (lf 53332690001999) (lf 136349911810076) (lf 10773348927598900822020)) (node (lf 1368215) (lf 15839396016) (lf 14362894422) (lf 1368215)))) (node (node (node (lf 4630814725) (lf 68723570810909) (lf 3252619) (lf 14227955796)) (node (lf 29138736029715) (lf 1679555) (lf 3195205) (lf 29138736029715)) (node (lf 7969822190145161560200) (lf 136904298930391) (lf 3441021) (lf 7969822190145161560200)) (node (lf 6789194545579406164104) (lf 59930162274341) (lf 14227767331) (lf 6789194545579406164104))) (node (node (lf 13355835527) (lf 55530505183301) (lf 3178773) (lf 1015915)) (node (lf 99516339626131) (lf 6376005711) (lf 3211601) (lf 99516339626131)) (node (lf 18144022470681) (lf 9150562459341049888920) (lf 85772107743256) (lf 18144022470681)) (node (lf 1941693) (lf 66527500738633) (lf 136350717116456) (lf 1941693))) (node (node (lf 84122371432581) (lf 125908377182341) (lf 3522847) (lf 84122371432581)) (node (lf 1237015) (lf 14027448465) (lf 3318163) (lf 1237015)) (node (lf 88521223381137) (lf 68725718556749) (lf 10469228572) (lf 88521223381137)) (node (lf 169328347742228) (lf 16712016041) (lf 14227767360) (lf 169328347742228))) (node (node (lf 44533509398541) (lf 12101532530700077023300) (lf 3260721) (lf 44533509398541)) (node (lf 963853893275631750) (lf 118761551593620) (lf 3285391) (lf 963853893275631750)) (node (lf 125906229469349) (lf 12913148743045081579550) (lf 12080021534) (lf 125906229469349)) (node (lf 16711622837) (lf 25099698262) (lf 15302418532) (lf 16711622837))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x190e0dc81bb025d 0xc1a276c51d09d9 0x10d62268435099a 0x772322c379060d) (w 0x14942664647815e 0x192e28e851a8c93 0xe24207864d89c6 0xbfa327c3e706b2)) (q (w 0x772328c0d704ae 0x39c3224653814e 0x11a627f84688c8b 0x17542e4832f0b95) (w 0xccc19d860a8cab 0x185419886208caf 0xcbc2a846578cae 0x195e32b855b0a9e))) (q (q (w 0x12d232cc51d0925 0x1494270465b8a32 0x81c10485be89c3 0x8262878484840f) (w 0x138c242c51d098d 0x133627084cc8a4b 0x120a270c4e909cd 0x9b418744e78cb2)) (q (w 0x197e28784c88cbb 0x81c2d5820b0ba9 0x125410481e2840f 0x33c2b6420b844e) (w 0x94418146618aca 0x1096212844a8cc7 0x12e2218c43108b5 0x6c414d847709be)))) (q (q (q (w 0x116e0c481f88897 0x11e2332c17903dd 0x172a23cc1b10852 0x198633080c70192) (w 0x199e0fe82010b55 0x52334c51d0905 0x13a424446058c0a 0xbdc0ef84cb0cd7)) (q (w 0xc9419d862a8cdb 0x1854193860c8cdf 0x13a4265466f8cde 0x1436287850c8ce3) (w 0x12142854673892a 0x11de23b81b08ceb 0x4b22c1c5830029 0x82428f412d86ba))) (q (q (w 0x104c33bc1dd0413 0x19ee10484128cf3 0x198a33ec35d0825 0x8142a8467f86d6) (w 0x196632c851a8d03 0x143c24a46838456 0xb84148468588da 0x1a2633d81da8d0f)) (q (w 0xbf4209809b0ced 0x1a2e0a685408cef 0x1394255c50f0955 0x1a3e02b85268d1b) (w 0x11d4348c5030839 0x143c2364693800e 0x1c34884b688db 0x146c20946918536))))) (q (q (q (q (w 0x1934209451b8856 0x149629282f28c9b 0xbca213c429084d 0x77a214c42b098e) (w 0x1324179469582de 0x10b6209851f085a 0x13260b883c30749 0x1a5e2f282410bb9)) (q (w 0xe2234cc6830825 0x6dc1f9464d8c9a 0x7c420341b787f2 0x1a7618c84048d37) (w 0x12ba34fc6590821 0x10cc22b44af89d2 0x1a8606f810a88af 0x191a351c24105e5))) (q (q (w 0xbd2323c21b0cf6 0x104c29086718ce2 0x148605783550436 0x107620f841d000d) (w 0x122220fc21b0cf1 0x7fc20346718ce2 0x1a9e1e182808d4b 0x104a354c3e5081d)) (q (w 0x16435346ab841e 0x1ab61aa82f28d4f 0x11c2357c2b1081d 0x2bc0ef44718866) (w 0x10ce219848a8d63 0x79a349c6930361 0x1a341c646b38306 0x1ad611d83ac8d1b)))) (q (q (q (w 0x11d40d846b782de 0x12de25b829a88eb 0x1ae6241851d089d 0x7a2012c02500d5) (w 0x140425646bb8372 0x79e0ff81e6895b 0x14aa35ec4950459 0x113a35fc05900aa)) (q (w 0x105c00346c1890a 0x131c17a44178832 0x140423744198856 0xbd4360810688df) (w 0x1b0e36082f4898f 0x124a362c16b0d61 0x8ec17946c78a36 0x114628784508d93))) (q (q (w 0x16408546cb892a 0x1b3e055810c8d9b 0x1b460b883c30331 0x772369c0730115) (w 0x772215c42b0906 0xe2a241c4550cd6 0x41a335c307099a 0x16436846d5813e)) (q (w 0x1b6624481dc8daf 0x13ce27484f3074d 0x19e202fc05f010d 0x102a043c21f0162) (w 0x136a33cc327040a 0x136e1bf829b0cb6 0x8ba02fc07100bd 0xd84043465b839a)))))) (q (q (q (q (q (w 0x126c24581de810f 0x1b6e18c840a8917 0xbd236ec0590335 0x1b8605486df86c2) (w 0x1022371c31f0811 0xf3420346e58656 0x2c00480fe8dcf 0x1ba603981328017)) (q (w 0xbda375c0fb061d 0x3ec30246ed8482 0x16402985308ddf 0x41636181048a63) (w 0x12fc24fc519093d 0x10c02281f88de3 0x78610f81e08de7 0x143c27746f58162))) (q (q (w 0x143e1ee860a89df 0x1bd2265c4f30995 0x140427844f3890e 0x1aee35d81ea8deb) (w 0x13cc28084f10991 0xc32264c1710482 0x109c00344f1862a 0x13ce0c681f8884f)) (q (w 0x23224cc49b0931 0x2c436f46f785da 0x117e24d845e8dbf 0x8b2265c4cb05e5) (w 0x90431d46f98ce6 0xf403d46fb8c2e 0x9e611c8278807b 0x98a130c23704c1)))) (q (q (q (w 0xf8c1f54263846e 0xfa61f183e887d7 0x93a0c3c16d030d 0x8cc126424f8466) (w 0x9a611a8268849b 0x92a0bac16b02e9 0x5ac0bb424b8466 0x17e0af805e82ef)) (q (w 0x1a211c423000d 0x1084003441b8836 0x862178020800f 0xa6a0d8c4730361) (w 0x12d414d44218966 0x11ce25c829a885f 0xd1a14dc4bb0535 0x14141ff434789a6))) (q (q (w 0xffe28383fe8967 0x821a3c51d068d 0x13a422a40218a02 0x117624d845c88ab) (w 0x111a21ec49b0879 0x145c26c44478a2e 0x6c628b81b08937 0x10da210c5170841)) (q (w 0x146422044378a32 0x123628c848c8883 0x106a25ac51909f1 0x1464217441b8a32) (w 0x11862818460885f 0x129a250c5030941 0x13fc21c44a78a06 0x11fe27f847e8873))))) (q (q (q (q (w 0x1a25cc4ff0985 0x137c222400789fe 0x116626f8458888b 0x1312251c4df0945) (w 0x137c26b44bb89be 0x131626f84dc8987 0x11ca211c4df0845 0x124421d447389be)) (q (w 0x119624884648877 0x52150c2a10029 0x166c00a4237846e 0x134e30080148923) (w 0x52118c2310029 0xa7c00a42398472 0x135e2d88014853f 0x5226cc5ff0029))) (q (q (w 0x17cc00a44dd8bde 0x13a62ed801489bf 0x5227cc6090029 0x153400a44ff8bee) (w 0x140e2fd80148a03 0x52282c5c70029 0x4c15140158ad6 0x3600682a28027)) (q (w 0x77a008c0110545 0x3c427441df82e2 0x5c40ed42a381ea 0xf141e086108a0f) (w 0x146633485068a2f 0x3400880130c09 0x3d407882368a3b 0x3d407886048a9b)))) (q (q (q (w 0xfb417283f28ad7 0x166e339822a87e7 0x16122d8c17d03d5 0xe3a2e3c58d077e) (w 0xefc2e845db85ba 0x6cc0d245ef8b92 0x17ce0c583d1034e 0xf6c2fbc18b0769)) (q (w 0x17fe11d83008bf7 0x18060f781bb0265 0xbe608686c105f1 0x1022304c68d0509) (w 0x294086468d8632 0x1b061ba8388814b 0x1bf60b6816b032d 0x112607780070891))) (q (q (w 0xd5e1ab80a905e9 0x1bfe201846f0a21 0x1b02380c5a70dfa 0x38408347038696) (w 0x106427147058142 0x5bc0f644198712 0x4340ce87078136 0x1c2e23684510e13)) (q (w 0x92a386c0070885 0x1c3e1d083a302e6 0xc2a095c09d0255 0x4c274471184d6) (w 0xa12389c00d0022 0x23238ac0590482 0x82030c07100c2 0x5cc02780ad0492))))))) (q (q (q (q (q (q (w 0x124072810a8043 0x5ac1d185a480e3 0xf8c208863e8e2f 0x35418b82fc8e33) (w 0x1c762b385dd0e37 0x147210bc2170825 0xc5c17e871106d6 0x3f4377471f81aa)) (q (w 0x1c8611982f28ddf 0x1a42391c1ad039d 0xcc0cc472581ca 0x11c422b80490216) (w 0x1ca60a485928e4f 0x12fc21787030b25 0xafc2f581cd05a6 0x18fc394838d0712))) (q (q (w 0x138413d8429048e 0x142c24287210a26 0x1bec179472b8806 0x13dc1f546fb890a) (w 0x1cac37d472d8842 0x66237dc4030a16 0xf8c396472b809e 0x73c0d8847a8e5b)) (q (w 0x1cc600e83a68e5f 0xb4c399c4210979 0x1cde136830a8e6b 0x7412584270949) (w 0xc5c18647398466 0x1cf600e810c8e77 0x1a9a39fc0df0e75 0x17723a0c2350466)))) (q (q (q (w 0x13e23a1c1cd05a2 0x1cec32880fd01f6 0x1c9426d4745862e 0x1c941ba85928e4b) (w 0xc4c13286a7048a 0x434085809101be 0x1d1430b8059059e 0x144c257851508ae)) (q (w 0x181c2d4863f057e 0xe341c486230806 0x144c27086fb0e52 0x56c2c046fb8806) (w 0xf8c20747298292 0x5b40b581988e8b 0xf9c35182d28e8f 0x73c24084bb081e))) (q (q (w 0x12e416946a3857e 0x884179848f0482 0xafc325841306ae 0x121428984e1071a) (w 0x10a21abc4030a16 0x6ac1ab4247848e 0xe3432584850d46 0x142c123851309c2)) (q (w 0x90421443578806 0x90425d82d2891f 0x104c10982f308ee 0x104a351c2bf0e8a) (w 0x1a8c1c647498426 0x16741e783f48d47 0x1c5c3a383e500b2 0x71c1ab81c90d46))))) (q (q (q (q (w 0x13b4242851508e2 0x13841c682c90c96 0x100c28582470a26 0xe7c393844886af) (w 0x1c94207870305e6 0x42c3a380210142 0xd5c029807f021a 0x115c2888721048e)) (q (w 0x1d14242851508e2 0xe3415f850b0c96 0x86201851309c2 0xdd403fc00101dd) (w 0x42c2178091016e 0xb4c02c8741021a 0x111c25d840f07ce 0x11ec24082170882))) (q (q (w 0x115c0e7872f08fa 0x192c3a284af0a2a 0x13841c682bf0a16 0x662077c4030a26) (w 0x11c422b810d0e0e 0x4ac11042178a2a 0x10dc246841b00da 0x13c02482d3097e)) (q (w 0xd14107821700b2 0x11740eb84db0826 0x142c32587450a2a 0x1b62ec82bf0806) (w 0x38407281730839 0xb4c02c810b0332 0x4ae21084b7097a 0x8cc1d083e507ed)))) (q (q (q (w 0x4aa10bc50b09da 0x11c422b806d06ea 0x142c32587450a2a 0xe341648217057e) (w 0x1b6201851309c2 0x1b2095c3e7081d 0x75c07781ab0386 0x192c394812b038e)) (q (w 0x1202036c4030a16 0x73c02c824b0946 0x5ac0d48747074a 0x1454238806d000a) (w 0x142c276864b0256 0x1fc05b406d8806 0x2441ba8413043a 0x1d04086810b0896))) (q (q (w 0x109425d82d300b2 0x145422b8477088a 0x4ac15f8745095e 0x1d2428984e1071a) (w 0x1fe201850b0c96 0x16412586f105a5 0x140b58747074a 0x75c03681c900fe)) (q (w 0x4ac15f851508e2 0x144c2708729071a 0x100c28584ed0c96 0x1b638680b6800b) (w 0x7342ef873b0e85 0x14029810b01be 0x75c394838d0042 0x144c270851508ae)))))) (q (q (q (q (q (w 0xe22002c4030df6 0x144c27080050e52 0x2b408640058806 0x13c39e40ef809e) (w 0x42c04884268353 0x6ae0c98173021a 0x6620e7c4570a29 0x5cc398421780b2)) (q (w 0x105c0d5872a8443 0x6aa1a2c4f709fa 0xacc39641ab80e2 0xe9a212c3a306af) (w 0xd8a217c2af0566 0xe8221bc0a1013a 0x2da220c70f05e2 0xdfa223c34b069e))) (q (q (w 0x2dc072843f0936 0xa4c1a9835b00da 0x1c92149c0910686 0x2441a183570442) (w 0xd5e17887388443 0x4e21adc71d0bbd 0x73c2014139838a 0x128426a8362838b)) (q (w 0xbc41ab824b013a 0x43431f8220813b 0x9b41d942218216 0x164a1b1c3cf06af) (w 0x14110845d86f6 0x115c0c9850b09da 0x17ac0ad84030a2a 0x12d41f584408443)))) (q (q (q (w 0x110616984bf093e 0x110c223863f0535 0x164c03881ab000e 0x434048817303ae) (w 0x145422b81930216 0x4da003c15b0806 0x107423a822b041a 0xb042c981ab80e2)) (q (w 0x8841c58007052e 0x117c24c81c9000a 0x2440b9851309c2 0x115c0c9810b021a) (w 0x17ac0ad84030a2a 0xaa4149838a800f 0x5cc085810d000e 0x56c00281d70326))) (q (q (w 0x144c270851508ae 0x1092003c5eb0806 0x11041c5420d8686 0x10bc28984e1041a) (w 0x164083850b09da 0x100c28a84570216 0xd1426184368443 0x2741d383eb09f6)) (q (w 0x13c0c88221052a 0x115c085810700b2 0x10bc28a872708e2 0x276201850b09da) (w 0x12fc25a83eb0745 0x61a0c8c42f05a6 0x434048841b08ce 0x6441c542218332))))) (q (q (q (q (w 0x6ac2244191841a 0x6ac07085928357 0xa5c22e838b0582 0x126411080590322) (w 0x138422f847108ae 0x13b428a87270a26 0x72404e84030a16 0xe9204ec15b039a)) (q (w 0x1c04e81918352 0x145422b815b000a 0x17ac201850b09da 0xa0a003c5a90c0e) (w 0xf8c1d1409d80b2 0x15a438d85ec8357 0x17fa106c7410be2 0x167c2b083a501aa))) (q (q (w 0xb441ad422182d6 0xd241ad4085810a 0xa4c16582828527 0x1bc04287230842) (w 0xd4017843908fe 0x2dc036843f0886 0x1ca4085810d0122 0x115c1a6835903ae)) (q (w 0x13b41108515087a 0x144c257820d0a16 0xd241aa835d0806 0xe2a017c1730326) (w 0x8aa037c37f05a6 0xa5c0d880858426 0x8841a6835900de 0x126c1a4835506ba)))) (q (q (q (w 0x1084180861e80df 0xa0c35382cb0476 0x39401a84b900de 0x2dc036843f0886) (w 0x42c086809b0122 0xbc0ad81cd0392 0xd640eb819302e6 0x145422b8499069a)) (q (w 0x142c276822109c2 0x100c28984af041a 0xbe1a4835506ba 0xe2a037c09100d9) (w 0x10341d342938582 0x6c424e824b0456 0x1c6c2af424b8356 0x92a14ac5850b0e))) (q (q (w 0x88424c8359010a 0x13b41a4835506ba 0x100c28a815b0a16 0xd1602c810c8497) (w 0x75c0c8806f0496 0x144c257820d08ae 0xd7428584ed0442 0x56c393834906aa)) (q (w 0xa52125c4030a2a 0xa561a4835506ba 0xe2c160c2c10269 0xa54042844b06f6) (w 0x164027806d0126 0x75c125810b020e 0x115c24c834d06b2 0x12bc10684e108be)))))))) (q (q (q (q (q (q (q (w 0xd541ae82210a26 0x142c27681ab0692 0x100c28a815b0e4e 0x14003802f0392) (w 0xa5602c835a8497 0x8840eb806f021a 0xa5408542218322 0x115c39487270442)) (q (w 0xd6e16882848443 0x834017824b0441 0x142c28984ed095e 0xd541ae84030a2a) (w 0x160028349000e 0x12dc01a84a704d1 0xa041c282cb0216 0x8ec3088059050a))) (q (q (w 0x115c2578301062e 0x145428980d505fa 0xd74201861d0ae6 0x18dc1aa8359069a) (w 0x1e1a480050bfa 0x12439387070219 0x1c31d402f88ae 0x6a41274007800a)) (q (w 0x99402c82cf0502 0x187439d83130c22 0x92e18b86508443 0x42c26c80590c22) (w 0x9a606f80fd01f6 0x2440bb8727084d 0x1194085810d0352 0x99425280590502)))) (q (q (q (w 0x1cec18982210c22 0x17f42d281d704d2 0x14540ad861d08ae 0x8862018513095e) (w 0x1c9a134c0a105e9 0x11d4211846102ee 0x1d2431d417788ee 0x18dc0eb826902ee)) (q (w 0x115c07785fd0b4a 0xe3411081c902b6 0x144c242864b09c2 0x56c20185150a16) (w 0x1600280070bca 0x1e0b9804f0339 0x100a0bbc4990459 0x9a600282218df2))) (q (q (w 0x42c086803300dd 0x83414a86fd0336 0x115c23884af000e 0xd7420185150a26) (w 0x41a003c34903ae 0x714083420d88aa 0xdfe2578512852b 0x9a400280070bd5)) (q (w 0xe161aa85ea800f 0xe121d3c4ed0749 0xc02003c00704d2 0x1ca4003426981aa) (w 0x10363398402800f 0x11c4384441b845e 0x994189442588ae 0x28420e84c0885f))))) (q (q (q (q (w 0x12402982f505a6 0x1aac21244378e42 0x192c12384370873 0x121428a845701de) (w 0x10f615f84030a16 0x17aa220c2a70851 0x10dc212820f0836 0x10f4220845701de)) (q (w 0x13841c68389057e 0x14542858513090a 0x103a212c4030e02 0x10dc0ce82f3073e) (w 0x142a21bc2bf01de 0x10f612084030852 0x110e00282210b01 0xdd4210822d0bb1))) (q (q (w 0x14c16984bd0886 0xafc00285150932 0xe3409587450712 0x142c325851309c2) (w 0x1452221c0070806 0x100c285864b0872 0x10e402c84428873 0x17aa003c007000a)) (q (w 0x1e00380050442 0x109221cc3e30741 0x1ca40034425887a 0x110e0098238800f) (w 0x1794002815b0441 0xaac2074005800e 0x1c43828690800f 0x1a4a155c0ef0e06)))) (q (q (q (w 0x21407780710e0a 0x111e0e4849908ae 0x1d2400382bf0895 0x148c1c683890e06) (w 0xd540e4844709d6 0x11760bb84ea888f 0x119613683bd0765 0x1600284678a2e)) (q (w 0xa6c1f5834f0825 0x1bc213820f09fa 0xe940b7817303da 0xd415e82cf0742) (w 0xc0c11d8281050a 0x17d42d081d705de 0x142c32584ed0c52 0xf042018513095e))) (q (q (w 0x11221a7c0910136 0xb3c14082ab006a 0x3bc38a82410596 0x24428984e1095e) (w 0x115c02c810b021a 0xfae1e084030a2a 0x4341f5834f0c31 0x18341a080590216)) (q (w 0x17d42d083810202 0x100c28a84570c52 0xd0600286270782 0x7b21a7c1930745) (w 0xd3c0cc816f0446 0xfd41f283b5030a 0x71c2b780d5079e 0x17840e6853505d6)))))) (q (q (q (q (q (w 0x142c276851508e2 0xed21a7c3c10806 0x5bc0cb8185079e 0xd3c20d820f03da) (w 0x11c41ae856f01aa 0xf042f084030a2a 0x72403f434f8c5a 0x144c2708389039a)) (q (w 0x1fe11683c10806 0x16840eb834f0c5a 0x178420185150932 0x11da1a7c2ef0782) (w 0xd3c31343a38392 0x18b21a0c341000a 0x84316434f86aa 0xd3c21283890043))) (q (q (w 0x100c28984e103ae 0xd0430c86270782 0x75c03f4341800a 0x100c28a84990b42) (w 0x18b417783c10bc2 0x1431383410692 0x1864010842480ff 0xd241c481d700fe)) (q (w 0x100c28984e10682 0x8600286270782 0x14010815b0bc1 0x1b40b78190800b) (w 0x13b40eb802f03da 0x42c08680910952 0x222010c4b108ae 0x49c007806b00f6)))) (q (q (q (w 0xb440d9829d0a76 0xa1409882610592 0x7b401081bb005a 0x180c2d3818f0202) (w 0x164134823b0c72 0x35417e83170c2a 0x18ac1a4835d0aee 0x88c00283550c42)) (q (w 0x3e002835d0aee 0x1c7c31084470b21 0x86301863d0b4e 0x4340d48091016d) (w 0x16438a86090216 0x75c09480210c2a 0x139425584eb08ae 0x192c3a483a3088a))) (q (q (w 0x169c31e838d09c6 0x15dc10e8412805f 0xe34271864b005e 0x1d2432c808480d7) (w 0xdd42c8407f8896 0xb3c03fc07f0263 0x169c010818f8c2a 0x72431586030c7a)) (q (w 0x1fa0d4c2bf000a 0x1fe301863d0b4e 0x8741f386830829 0x6a403fc57700fe) (w 0x18ac0e4806b057e 0xe320d4c0050c72 0x114435e434188ba 0xaae26d82ab069f))))) (q (q (q (q (w 0xaaa1f5c26d0625 0x180c31e85a70262 0x188422e8341057e 0x4c631586150e3e) (w 0x4c412384930459 0x1854315871f0c42 0x1cec32886ee8263 0x4ac21b8621062e)) (q (w 0x1214325845108da 0x8741178493092a 0x169c30a81310aee 0x1af2098c3410c56) (w 0x6a409880590e16 0xd02098c0050c72 0x1fa035c62b00d6 0x72415f862b0042))) (q (q (w 0x18f42d381c9031e 0x1ae03582bf0c06 0x83c03586c7045d 0x1ae00286390262) (w 0x1fe0488121068d 0x111c05b81730321 0x434239809100fe 0x4ac02c82cb0216)) (q (w 0x15dc010802f0c2a 0x111422c864d043a 0x18f42d381d70746 0x13ac22b862b0c06) (w 0x138c325874909da 0x1431c806b0712 0x1ac1c484eb02ee 0x8b4342819a8043)))) (q (q (q (w 0x17a40078020805f 0x119430a400f800a 0x18ac00786390786 0x3f4187400f800a) (w 0x3c320402184de 0x1254115400f800a 0x1b2c086406b88a2 0x114c256828480ff)) (q (w 0x4c612282808243 0x17a20bbc3170e6d 0x16002800f02b6 0x982007c3cd0d49) (w 0x63e17e82ff0572 0x124a002c00f0009 0x1fc11641918852 0x1c14077841c80ff))) (q (q (w 0x26c35d407180e2 0x1a6c1e683b481df 0x1a620d4c3cd0337 0x8aa123c35d043a) (w 0x1a1411342ab8d3e 0xd0618c82fc8573 0x10621a3c3550711 0xd741c4441986aa)) (q (w 0x10de1aa864c884b 0x52223c0df085d 0x110a22ec0d501ae 0x1172221c26b04de) (w 0x30c17f445d8186 0x9bc143823908cb 0xf74202426f8ca2 0x35411181e8850f))))))) (q (q (q (q (q (q (w 0xd6e02a835a88db 0xb2c13f82c30715 0x11ee0e5822c8587 0x8fe11f83e70741) (w 0x4aa1f3c4a309f5 0xdec1c5412b8c96 0x9b40c583b888fb 0xf3c1d9447f87c2)) (q (w 0x12361e885f68903 0x102224dc21b0821 0x1384289449f864e 0xce619c8408894b) (w 0xa02216c2410859 0x3e418644a78482 0x12c624286de8953 0xeaa25ac0f9061d))) (q (q (w 0x132a25cc3ef0306 0xde41c544bd8482 0xf240cd44bf829a 0x118623084b68983) (w 0x1aca261c31505f9 0xba41cb44cb8446 0x774106848889ab 0xbec01582fc841b)) (q (w 0x14460a8838c89b7 0x41a2b4c3550e41 0xcec1434573814e 0x17fe1fe85f48bb3) (w 0x1826174831d071d 0x184606982570605 0xe92328c2ed0729 0xdfc14046598782)))) (q (q (q (w 0x1a0e05881dc8ce7 0x8cc11a83c50501 0x8cc0b886588d0b 0xdfe1bf84028cb3) (w 0x1a1602c83c50d0a 0x17b2348c25505fd 0xc6418646938cba 0x1a2610d86888d33)) (q (w 0xe2234dc2710615 0x734116469f829a 0x1aae1e684048d47 0x1ace18580430619) (w 0x2bc17b46bd8632 0xc842ff46c78466 0x1b7e10d81da8d97 0xe22378c1550455))) (q (q (w 0x8040fc46f986f2 0xf142d786fb8316 0x8d41bf82808dfb 0x62c0fc42358466) (w 0xeb40de83a886ff 0x8141fe86028e03 0x1c260c581a48e0f 0x6061e285af0302)) (q (w 0x47205ec0bd0d21 0x3e42ff411d80ba 0x100c33a85688e17 0xf1c38046078c0e) (w 0x59404d81148ceb 0x14be242852f05ee 0x180a386c3330811 0x1c1e38383fd0dce))))) (q (q (q (q (w 0x13b4387c50b0805 0x180c2d783c10cb2 0x7f410282010b8a 0x3e418d830c8cb3) (w 0x1c7638385f50e2f 0x3e430383bf0d25 0x181c2f846938be2 0xc942f6871f877e)) (q (w 0x1c1c2fa871d0d26 0x180a349c6750bfa 0x17f432c8693093e 0x196638385f50cea) (w 0x81432c83390bf1 0xff425485f48d27 0x1c8634987078c06 0x180c32c86cb0bf1))) (q (q (w 0x46a32cc7210d26 0x1c3a015c0270056 0xcec20446938a32 0x180c13685fe8677) (w 0x14bc28546cb8dce 0x8d4201804700ae 0x1b9c30182330dfa 0x17fa11ac71d0be2)) (q (w 0xedc0c682310dd6 0x8d42f686cb066e 0x19642a686e70c06 0x1b2e192865c8a5f) (w 0x19642a683fd0bea 0x181a387c6e70c06 0x17c438785ed0dfa 0x17e432c854d0e3a)))) (q (q (q (w 0x14be37386030a5e 0x14be29785f70b5d 0x16bc12c82350bd9 0x14bc013802d0e12) (w 0x181c2fc42358cb2 0x60438e85f1046a 0x1b9c30182590bda 0x1c2c32c852f004e)) (q (w 0x6061e386e70c06 0xac190871f0bf1 0x1c7432c827b04c6 0x17d407c81810bfa) (w 0xae373860307fa 0x3e401586cb0bd9 0x1b9c30183fd0bea 0x17fc190830c8057))) (q (q (w 0x81430185f90e16 0x181c30141818056 0x17c40c0802b040a 0x81438341818e3a) (w 0xc942ff42358056 0x6041e285ed046a 0x81410086030b5e 0xfbc1d5402b8056)) (q (w 0x8d60fd81e88303 0x96601586850a95 0x6da131c21b0455 0x534294452f85ba) (w 0x56c345454d82ba 0x17f61aa84288bef 0x3400880130a01 0x15ce09f85728bff)))))) (q (q (q (q (q (w 0xc42303c0cb0d75 0x1b7a32cc0f90642 0x1ac083468582d6 0xec611d83b080d7) (w 0x1fe02981cd00fd 0x85e0b5816d042d 0x1aea22dc0fd08b5 0x116c345c4910186)) (q (w 0x7ec35d46cb83f6 0x1bf61fe85a08dbf 0x1b2e00785a70d96 0x15ec10e814300d5) (w 0x6340fc80df0b32 0x33c06a85430ac2 0x158634586bb0136 0x9be18b826f0dd5))) (q (q (w 0x12422bdc6ff042d 0x167418b826f0042 0x150c1fe85a10af6 0x1b2c2ca856103fa) (w 0x167c00785a7077a 0x3c1fe85a684df 0x167c12585a10ac3 0x35c35d468b84de)) (q (w 0x150a365c59f04de 0x167436581fd0af6 0x35c36f85950d16 0x169c1de859f04de) (w 0x9041d2426f801e 0xf1c2d2468b82d6 0x100c28584ed0d16 0x169c1de83cf0b3a)))) (q (q (q (w 0x9be2d4826f001e 0x1242365c0f90df9 0xdfa36fc0bb0196 0x8c0d246fd83f6) (w 0x5e40d2402382fa 0x7dc01184910072 0x1bf404a81fb04de 0x3ec2d884908047)) (q (w 0x7ec22d802303f2 0x8e2b085a10316 0xff40d2c3630b41 0x8c2ca83c50b3a) (w 0x1b7a137c00f0b4e 0x12460fe81f9031a 0x1664115820f03d1 0x12642488115027a))) (q (q (w 0x14542388199008e 0x5b400785a70806 0x8c2ca826f02d6 0x3c2d386cb03fa) (w 0x16742b081a4822b 0x169c08a85430af6 0x9bc0118595001e 0x456029810c8047)) (q (w 0xe320b5c35505e9 0x1a142cb416d85a2 0x52437c41a58046 0xcbe197828684df) (w 0x1692248c2030815 0xce22b0c59d0d16 0x6a42d34339840a 0x80c203457b87fa))))) (q (q (q (q (w 0x56c1a245b187be 0x150c2ce80af0d17 0xc7c19383230b46 0x8c2cb857b0b42) (w 0xf5c1ee8560864f 0x11541938405077a 0x165424384890dea 0x81424f43278b62)) (q (w 0xc9c36285430913 0x8c2cb857b0b42 0x85c1028542864f 0x16a210bc48708de) (w 0xf742ce82170d0a 0x165c346869d077a 0x1684193859f0046 0xf7c24840238af6))) (q (q (w 0x167c18c80230b2a 0x8e2bd85a1064e 0x166210bc09b05fd 0x3cc32e40238046) (w 0x167423f8594864f 0x15ec2d083bf0782 0xe5a243c0230b4e 0x1672248c16505da)) (q (w 0x17ec1b18595078a 0x168420184870b4a 0x142c01185a70af6 0x16642d481a50cd2) (w 0xae015854a8047 0xcc405e41a58d8e 0xc9e1928326817b 0x11ea095c35f0255)))) (q (q (q (w 0xf0c38a447b8296 0x91e0aa8246890f 0x1fa24fc3170041 0xaa4220407f82ae) (w 0x1e1af80068883 0xd2e1a583530535 0x14c6298868f0a9d 0xe3a151c0cb0545)) (q (w 0x12422a1c2e90652 0xd44179454b8642 0x105c21f80b48ac3 0x2ec08c40b58046) (w 0x133418340f381e6 0x105e1fe8632860f 0x10fe17283690729 0x133607381470215))) (q (q (w 0x15ee1c582a90711 0x1072213c023084d 0x8c211441d8046 0x11de01184768847) (w 0x11d223cc02308f1 0x8c0d844758046 0x112601184488363 0xe8a225c0230895)) (q (w 0x8c03843a38046 0x1b6011806c80e3 0x112a011c02300dd 0xc6c315406f8596) (w 0xccc2a945958ab6 0x1812199c5950632 0xd5a05cc0b9018a 0x108c23b40c58796))))))))) (q (q (q (q (q (q (q (q (w 0xf2e213829a86af 0x2d2212c1550849 0x86434140b58122 0x8f611e83ca8b2b) (w 0x14521e5c3550d3d 0xf1c1da448b8916 0x16660b8819c8b2f 0x42a2cec0f903f1)) (q (w 0x84423c4145828a 0x139e27382288b3f 0xa3e1928069051d 0x103a2d0c15b0459) (w 0x764117440f86a2 0x77633881dc8b47 0xbe22d2c0af0855 0x5d41d245a78482))) (q (q (w 0x16a600e802282eb 0x13da32ec2410ac1 0x108c1d146718362 0x1a161d1822e8d07) (w 0xe3216ac73305a9 0x1a361678285055e 0x109a347c0590509 0x98a071c0e301d2)) (q (w 0xd4c1c646c582b6 0x1b2e17683f68d8f 0x123a36fc59b0805 0x57435146f586aa) (w 0x6740e181868df3 0xda438941878332 0xf3c17482888dfb 0x180611186008dff)))) (q (q (q (w 0x1042383c1fd03f1 0x7f42ae47098426 0x1c3e1e783b88e17 0x76a38ac3c70765) (w 0xcdc26a4215842a 0xac615883e88e3b 0x134140471f882a 0x165c31b426784ce)) (q (w 0x1c8e1e383a88e43 0x2d2392c00d0a09 0x105205ac02b01da 0x4c27c441586c2) (w 0xee61e883b88e4f 0x1c92082c0470209 0x602392c0130022 0x4c26b417b82f6))) (q (q (w 0x443934181801a 0x84423b4727801a 0x1cae10e85628e53 0xe40bc81d1033d) (w 0x1cb611186648073 0x159a397c1890e0d 0x344280473182c2 0x602399c53f017e)) (q (w 0x90c11e41818022 0x2840568426847b 0x1cde16e83948487 0x156a154c2a904fd) (w 0x67a054c5770152 0x1b9c2ea419f836a 0x3be07783fd0e73 0x18140c4803903f1))))) (q (q (q (q (w 0xff439680bf01a2 0x5f40c5819e8073 0xdfc1fe856b00c6 0x181205fc17903de) (w 0x32c05d856b0e5e 0x41205fc3fd017e 0x5e4320819f06c2 0xdfc1fe80df0316)) (q (w 0xff42bb814f0cca 0x25400580da820b 0xdfc18282ef0017 0xe405f855b020a) (w 0x79a01cc0ef07fa 0x3be11180bf82f2 0x43c0cf41058072 0x2fc04a80ff03ca))) (q (q (w 0xe435d83050316 0x2407a80da8073 0xbbc35d8039012a 0x17a2004c37f020a) (w 0xe600480ef07fa 0xbbc35d82a30015 0x2401c837f060a 0x1752004c3fd0e72)) (q (w 0xff4004820303f6 0x8741b0842c8013 0xe60ae816c8017 0x1b2205fc2ed0731) (w 0x88c0f740db890a 0xda400940ef818e 0x43e1a7810a820b 0x1942090c1210215)))) (q (q (q (w 0xda428e416d82c6 0x15ac03185f282fb 0x1a7a0c4c55b0402 0x1bcc11c419f86f2) (w 0x79e163828a83cb 0x622151c67107d1 0xff42ad86fb07fa 0xd3e07385908313)) (q (w 0x86c2c881470419 0xff4004834f015e 0xff42f481890c82 0x62617083fa8013) (w 0x41a004c5b10011 0x19a42ca434f828e 0xb44141437f889e 0xd3e073834e85a3))) (q (q (w 0xe660b882410cd9 0xa1a1fdc2050811 0x8cc11e4287866a 0x8f602e86048467) (w 0x77a19ac3c10aad 0x5c431c44098cd2 0x3400884dc885b 0x1ae40f145f38026)) (q (w 0x8f6032823c83c7 0x101c20282050679 0x12f60b884bc8ccb 0x8a2336c3c70755) (w 0x12408546718926 0x2d607380b48093 0x43234fc1fb0e59 0x41a02ac15700aa)))))) (q (q (q (q (q (w 0x55c08746b9829e 0x1464235410f80a6 0x1b2628b85b288d7 0x16ea19ac3350a89) (w 0x1b2628b86c9077e 0x113a379c0130b05 0xf0c2e844098812 0x9f41c546fb8b56)) (q (w 0x10d621a81068e5b 0xf140e2c1c50219 0x8441d1472f80b2 0x1cf61d1822c8e73) (w 0x14123a0c4570d9d 0x30430247438182 0x1d2e0e6819c8e8f 0x96c0088013046d))) (q (q (w 0x56c36f474d84be 0x1d4609e810a8e9f 0x672024c0e90091 0xf0c0c340e98b46) (w 0x11c4074418782e2 0xff42ad40e98932 0x139e27385068b47 0x15ca3a9c4830219)) (q (w 0x432204c0a70812 0x86405381e383c6 0x1d5602c84cc8ae7 0x9141d247578c2a) (w 0xe3a0b9c3c302e6 0x5c42b9424585ca 0x15c3a54759829e 0xcc417d474b82de)))) (q (q (q (w 0xcc4348475b84aa 0x38e02780e28d23 0x1b3a052c04f0149 0x64127404f809e) (w 0x100a00cc28304fe 0x27c21344a5894a 0xb84006475d8156 0x144098475f85b2)) (q (w 0x1d8600e82808263 0x16f4309847f0c51 0x184a23fc3fd0782 0x17ec06285bd078a) (w 0x18dc1df847e8ec7 0x9a430f447f8ec6 0x10e621c823b0482 0x18dc39081f10995))) (q (q (w 0x174c1a485750872 0x126c3a2821d0c26 0xf8c31f871906c6 0x100c28584ed0c96) (w 0x11fc31481f18bce 0x7c21ffc62907fe 0x18f20f8c62908fe 0x187a21cc1f10336)) (q (w 0x18dc0b886b10d32 0x12242ac447f8b7a 0x6ac27a843308fe 0x10e41e4863702e2) (w 0x7c431e85b10b7a 0x1adc17b44398c52 0x19a4242847f0d62 0x11fe18c861f015e))))) (q (q (q (q (w 0x4ea203c1f3080d 0x524018812306fa 0x42c0cc8187013e 0x115c238845f0212) (w 0x1640b881ab09ea 0x18dc30985bd0812 0x101c1e483d307aa 0x37c07c858f0ab2)) (q (w 0xa640d782970872 0xffc26284590c52 0x7c425984690c7a 0xc400785d28063) (w 0x1a2a018c1f10c7a 0x11fc3098631089e 0x4ee2de8323063e 0xc6409d80af0c3d))) (q (q (w 0x19e42ac85e7080a 0x1a942e984070b62 0x7c431e8031077a 0xc5418540318c52) (w 0x5740e6841a8277 0x6ae1f2849a830f 0xa0a0d7c3fd0c31 0x115c257810b088e)) (q (w 0x109a0f8c5150a26 0xa5e14d80e101ca 0xa660ab81470a51 0x672081c4830205) (w 0x5c402c86d10386 0xc8e12083a08387 0xe621bec31d0e21 0x14c42d943a1815e)))) (q (q (q (w 0x14c0a243d38d7e 0x8dc22186fe828b 0xc740088013001a 0xffe172872487ab) (w 0x8da203c2710765 0x41a204c0fd01f6 0x165a00bc10b002e 0x1cd2022c715008a)) (q (w 0x35426141cb8396 0xf261e483ac8837 0x672102c2050dcd 0x6760e680570572) (w 0xf3417681d307f1 0x86c0a3819d0a66 0xf0c10285510bbe 0xae6311858702e2))) (q (q (w 0x16d415c800f0b95 0x199215cc61d0b62 0xae4182827b079a 0x10e61fe85cc8573) (w 0xaa21ebc3d70e01 0x53436f42a9855e 0x11a610e86de855f 0xe1a23fc0a305e9)) (q (w 0x55c08a448386f6 0x106e1b3841a822b 0x28605080ad0845 0xbfa056c31505fd) (w 0xd9c17d44898632 0x42c2d4810c8967 0x33606682fe8987 0x131607880f509fd))))))) (q (q (q (q (q (q (w 0x196a265c0cf03d1 0x52c11744f582ba 0xd641c64529839a 0x53c2b94531859e) (w 0x15d610d851a8ae7 0x78e0ad821b03c5 0x322c7c05903e1 0x25c09745a986d6)) (q (w 0x29c0f045e7812a 0xe2415f82d283c3 0xa9c12742d3871a 0x8740a9822e854f) (w 0x184e13686fe82a7 0x1a8a066c2570199 0x11cc39e461d8296 0xe3435785248c6f))) (q (q (w 0x622003c355000e 0x9ac006418987e2 0x198417e44438886 0x1496177834906ba) (w 0x2fa191c4ef0645 0x79c02f416582ca 0x1c9202fc06505b6 0x90c02a41e785be)) (q (w 0xffe16e83fe85b7 0xfb63a683ed0e45 0x13be1de84070e4a 0x13be27781770bdd) (w 0xf142d583bd02f5 0x10720bdc5ef0b92 0xe322f7c0510096 0xc6c18544a5894a)))) (q (q (q (w 0x198615b836c8c7f 0x11638a804504f1 0x19840bd82d70e49 0x13bc21c417b856e) (w 0x56c252417b82f6 0xffc1b642798b86 0x56425242d7856e 0xb7c31f852d0a8e)) (q (w 0x5ec1a482c9058a 0x1c9416b83ff0b9e 0x173a0acc439056e 0xadc0f3417b87fe) (w 0x1c3437c820683cf 0xdb42e184eb0932 0x175415b817b0702 0x5741c6854702b2))) (q (q (w 0x5ec2e183490592 0x5740f3852c82bb 0x79e18c830a82bb 0x16402484c30d1d) (w 0x81c1ef85aa840f 0x4a417785c50b92 0x12ac275845706de 0x79c2e6838d09ca)) (q (w 0xe041b68725058a 0x56c1648349056e 0x170c2ea817b02ba 0x101416c83bd02b2) (w 0x5642ea82b70e4a 0x81c26086fa85af 0xb5c32a85b10b56 0x13ac27284570956))))) (q (q (q (q (w 0x56c0f385cd071a 0xb14177812902ba 0x1714392836d06de 0xe0415b83490592) (w 0x5642e185d502f6 0x576221831082b3 0xe3a0bdc3c7080d 0x5641c9420787fe)) (q (w 0x127c2e44159872e 0xb5e1ba844a858b 0x8e2069c0d30e85 0x79c35e8699012a) (w 0xb660ea85aa83cf 0x68e1e8818b0345 0xc5c16280d305f9 0x97c180431184f6))) (q (q (w 0x944069830284bf 0x9462e482c5062e 0xc6426d81e70681 0xd2418a820683cf) (w 0x1d401f8088840f 0x14b40ea831305ce 0x1542d580df008e 0x34c3978295038a)) (q (w 0x1594128815b0136 0x100c28a845706ba 0x1c5c2a382070b9e 0x175427785c30bae) (w 0x22214ac34903ce 0xfc162c6a705b2 0xc4a01dc2650076 0x14b401d803f81fa)))) (q (q (q (w 0x13bc38b854706b6 0xee1a481e70baa 0x17bc08584470501 0xec282808f05b3) (w 0xad416185d1096e 0x8ec12d825d0576 0x12bc27082950602 0x1454289825108ae)) (q (w 0xd741a684030aca 0x171410385cf02b6 0x1c5c2a384ef0ba6 0xd240f385d5054a) (w 0xe4201dc5c30bae 0x9dc01f425182c6 0x96e165847c807f 0x1b342d581d50345))) (q (q (w 0x145422b815b01be 0x144c257835b0a5a 0xb120d1c5470806 0x68c1898265058e) (w 0xd6c013852d05be 0x8ec130802d0052 0x12bc01d83010e4a 0x17242e184030a26)) (q (w 0x13bc38b85470622 0xe6c1a481e70baa 0x9e2e7803f01a6 0x23c16182d9096d) (w 0x97c18085050476 0x56c2e985c501a6 0x1384257851508ae 0x17242e184030a26)))))) (q (q (q (q (q (w 0x13bc38b85470622 0xa61a481e70baa 0x3f418982730e49 0xd3401385d10052) (w 0x175c01d85cf06b2 0xd742eb4027840e 0x81c01385650b9e 0x1074072857e804f)) (q (w 0xccc17e40298b8a 0x95c204873a805b 0xfe1e284028077 0xa9a0d1c3d30211) (w 0x7c1cf82b107ce 0xf140a386de803f 0x384072841c83ab 0x177c10e856c840f))) (q (q (w 0x98611c83b284bf 0x1641e28673007d 0xa561e384b884e7 0x157a152c14f08d1) (w 0x3d427942a7828e 0xac63a683a881eb 0x9d60c682750775 0x16da15ac3650301)) (q (w 0x7340a942bb87fa 0xb0e12a867482a7 0xe241c5834d00dd 0xa542e3406f8af6) (w 0x60c002857c858b 0x83c06a81ed046a 0xb14152874f0abe 0x16220c1c587060a)))) (q (q (q (w 0x15fc0c1823587fa 0x118c05086ec8307 0xd9428e42c58096 0xb6607c84c4858f) (w 0x12ca069c0d501a5 0xc7430942df8656 0xc061df84a685cf 0x72a087c1cd021d)) (q (w 0x4040d141ad835a 0x6b60d6844a8347 0xfe2060c0c10cc5 0x2bc2eb41cb85d2) (w 0xbc428d43118aba 0x6e409942f18436 0x8e438a41b98376 0xc8e1df83228633))) (q (q (w 0x12d2199c3fd0c81 0xd0c20943418472 0xb3e16786c68687 0x17021adc3650be5) (w 0xf0c2cc439f8b62 0xece1cc863a8753 0x164a007c00f0bad 0xf4e19c855d028e)) (q (w 0xbdc11d86950791 0x4342278669090a 0x185c02c85eb07a6 0xce42ae80af073e) (w 0xecc1958623001e 0xcac311800f015e 0x185c19c855d073e 0xccc143c2870d56))))) (q (q (q (q (w 0xbe0e6802e8657 0x18ea007c00f0665 0x113c334871503be 0xe7e21a810704ca) (w 0x56c1cf80e70b25 0xcac31a855d0622 0x17042f5800f03ae 0x164a007c3330bb2)) (q (w 0xcac31a800f06f2 0xe7e1028332801f 0xc141cf833d0809 0x3c199832b05de) (w 0x260048333079a 0xa2a007c26d051d 0x1c2c35d428b8ebe 0x13e2147c0cf0202))) (q (q (w 0x1aec30380bb09e6 0x188c004862d01f2 0x2ec0f2428f851e 0xc9408e41e58196) (w 0xf1c31d40f781ee 0xcae1bd84b6823b 0xa3e080870b051d 0xcce1a8835f05a9)) (q (w 0x45408580350485 0xaf414d82d502ae 0x4ac257865d090e 0x9cc2858513090a) (w 0x16412083c30806 0x55e1b185c8822b 0xa40c18375096d 0x9e415f85c50ba6)))) (q (q (q (w 0x7425780590d1a 0x244189826504e6 0xe2439d85c90e5e 0x13bc201851309c2) (w 0x17542e580df004e 0x37c2e5869902b6 0x41c071810c804f 0x38e1ff81b68053)) (q (w 0xc340ac80df0ea1 0x9741814159862a 0x9761bd844a8307 0x67a13cc29d06d9) (w 0x1a9a15fc379060e 0xfa420742d5885e 0x272183c4fd0536 0x9c432c409d878a))) (q (q (w 0xcf61ae8510861b 0x170c0ad80270d99 0x16417781590b9e 0xfa013c7170a8e) (w 0x6a42ea8027039e 0x16ac1b185c90bae 0x6a42ea85cb0872 0x1c12e83ca804f)) (q (w 0x175c0a68703010a 0x192c270822d0392 0x145428585130932 0x5660a685c50ba6) (w 0xff42e483630b99 0x9c2d58159007e 0x175424685c30afe 0xfc0ab41598352)))))))) (q (q (q (q (q (q (q (w 0x17541fe85cd0b56 0x17420abc48d0352 0xf1c2a385d7022a 0xd8c071854b0b92) (w 0x17342d585c50ba6 0x17542e1802707fa 0x5642e7848d0352 0x126422b861d0a5a)) (q (w 0x15fc2d581570a2a 0x90a013c48d0b86 0x17bc086810b01ca 0x38e382829b096e) (w 0x38a08ac2cb0715 0x38e38182cf04b6 0x1e603c80930269 0x942071c14901c5))) (q (q (w 0x7f435d413586ce 0x5661fe860c82af 0x73e01382950bc9 0x188a0c1c3650305) (w 0x5aa128c62d0012 0x5ae2858485015e 0x122a12ec3fd0aa5 0xff42b74389815e)) (q (w 0xa3e147855c873f 0x15421d9c3fd0c4d 0xa1c31a4205840a 0x826104849a850f) (w 0x177215cc2b90c15 0xe862f285df0742 0x1ba1e4c51909c5 0x534042822f0392)))) (q (q (q (w 0x86c28c43cb86f2 0x160028026879b 0x1522093c127025d 0xae430c412f8742) (w 0xe861b4800c8573 0x1a0a106c21b0419 0x146422743d3842a 0xffe2d484da87cf)) (q (w 0x101635d84f308b9 0x63a20ec4e10db1 0x1bf41c9418f87fe 0x16d21ffc5670e62) (w 0x170221ac5b30482 0x111e2d684398e56 0x11762f0821d0add 0x82610d820903b5))) (q (q (w 0x118e085809f0bdd 0xe3c1cb816106e1 0x1afc1684469853a 0x1aa41fb42d18a56) (w 0xdac18b80c088fb 0x109c10386d48183 0x109e1bd829b096e 0x1bac060c0c10885)) (q (w 0xc5c010861109ae 0xdac38881808917 0x5ec36444a5862e 0x41c09c8078894f) (w 0x14402585ef040e 0x1e61a685c080a3 0x12c1348427004d 0x9fc14181310476))))) (q (q (q (q (w 0x145422b83830032 0x144c25782a90692 0x74103401985de 0x144140810d0216) (w 0x168421d849d0032 0x56c14d8421096e 0x145422f84570932 0x1e428984af0552)) (q (w 0x56c2de85af04b6 0x12bc168807d09c2 0x9942d684030a26 0x660d485bf0afa) (w 0x642b1835d0b81 0x16d4071857c8033 0x115c2de85af0032 0x100c28984e10a2a))) (q (q (w 0x22200cc1a90b7e 0x1ec0f680250376 0x10e410d802701a6 0x168411581c7041e) (w 0x16d413882770b82 0x15f413780e30b6e 0xb4400c838d0592 0x126422b84af09c2)) (q (w 0x16fc20185150a26 0x4042de85af0352 0x9ec2d6815b04ca 0x760d485be8033) (w 0x9a012c3cf0395 0x354013404b8836 0x1e6230817480a3 0x45203ec5ef0d9d)))) (q (q (q (w 0xd542ba40d386ee 0x31e063802681ab 0x372071c34d0c99 0x3761b383a1020a) (w 0x9a082c223004d 0x7ac013411582f2 0x4e60f480268263 0x9a0bcc1ff004d)) (q (w 0x7b401340cf819e 0x72e0f780268377 0x9a06cc1d701b1 0x2ec01340d181a2) (w 0x30e06180268177 0x9a065c0cb004d 0x7ec01340d781ae 0x7ae0fe802683d3))) (q (q (w 0x9a0bfc17f004d 0x11b401341ed8d76 0x7ee38d802683df 0x9a0fec24b004d) (w 0x1c1c01340f381e6 0x88e399802683ff 0x9a125c601004d 0x3bc01342698d3e)) (q (w 0x9be265802681df 0x9a13bc465004d 0x75c1884295852a 0x7960f280268553) (w 0x9a147c28f004d 0x55c01342d1880a 0x3760eb80dc804f 0x2ce28580b30855)))))) (q (q (q (q (q (w 0x55e008800d0de5 0x1d1a0ebc3450c29 0xc5c38843118c22 0xe0e1a08500868b) (w 0x150c1b2837d07a9 0x74c1d0816686cb 0xb941fb838f072e 0xc24138871307e2)) (q (w 0x3f427481f70776 0xa5400241f781f6 0xdf61cf85768613 0x104c24d82b307d1) (w 0x32434842b38436 0xe8610f842a873f 0xa44144805d0471 0xadc174836e8513))) (q (q (w 0x1d6c06683d90512 0x95405e8331073e 0x3361fe85e0817b 0x193412ac3790b21) (w 0x95612a862a8513 0xa601480490eb9 0x1b2425383ed0301 0x2fa1b7c3650523)) (q (w 0x2fe08381a3027a 0x26c18181830811 0x37c18a8365017e 0xc5434d82b50302) (w 0xdbc201851508ae 0xaec27887170a8a 0x16e40a6822a817f 0x124c2d6821b017e)))) (q (q (q (w 0xeac2dd41078afa 0x126c0b7839d07ca 0x86c20183bd03b6 0x41e08386690b5a) (w 0x60e1fe87170b6d 0x12640c186c50a89 0x16e42d681070a2a 0x3e41684107817e)) (q (w 0xff42db812903d6 0x111c2094183820e 0x41c18d85250306 0xff42db80bf0b72) (w 0xff414885b68307 0xc4c0f981ee8347 0xff42db81a30032 0x16e40c18545020e))) (q (q (w 0x7ea00cc5b3017e 0xff42db8019094a 0x111c33e4019820e 0x2fc2dc80190ac6) (w 0x16e412385ac8033 0x1bac26b40bf817e 0x122c010826d0b52 0xef420381a3062e)) (q (w 0x143405f85630806 0xff42db80190a3e 0x15200cc01d0b82 0x86c2d24055815e) (w 0x41e1fe801c817f 0x5ec1e383f30301 0x6a42df83fd0b6e 0xec417941818b72))))) (q (q (q (q (w 0x6e428f865f07de 0xe4295815f0826 0x151427185630136 0x354043821b083e) (w 0xd542d982950a42 0x16b400c85b50b82 0x12a201cc181018a 0xf1c01c40c58642)) (q (w 0x6060d685a08073 0xe600e80390575 0xbcc0b783bd0d69 0x143432f81db0806) (w 0x104c291851f0866 0x16fc00c85b50436 0x16b401c83490352 0xc2a01cc5c1052a))) (q (q (w 0x17f42e041838886 0x16fc36484030a16 0xe42dd84350352 0x68e00c85b506c6) (w 0x7601c86c90039 0x100c2e0812b0a15 0x642da81a90b7e 0xd8c00e80390b76)) (q (w 0xa1415e8300835b 0xc84333811e8373 0x5d4162854502c2 0x6c21a84ed0b5e) (w 0x1bb404d81a30b72 0x142c24280390b76 0x642da801d0806 0x16fc02383630b66)))) (q (q (q (w 0x6e403c411f8352 0x6c2e08561023e 0x6b421a85af0b7a 0x1bb428984af09da) (w 0x142c24280390b76 0x740d485bf0806 0xd8c2d980190b6a 0x204041822e8037)) (q (w 0x10d400d83a480f3 0x13b401c85bb0032 0x6a42df84030a16 0xe4a00dc363003a) (w 0x15141a481610642 0x16d410d85a50852 0xe42dd8019086a 0x100c28581a30b72))) (q (q (w 0xd8c00e81a90b7e 0x6e2d685c10036 0x6e00d81070b6d 0x20608383630b6d) (w 0x158c2e083610851 0xe42dd84350036 0x642da84030a16 0x20400e81a90b7e)) (q (w 0x6e0d4851c8033 0xaaa00ec0cf004d 0x97201cc21d0286 0x62c1dc854f04da) (w 0x2062ab8335077e 0x641b183c50a9d 0x2041fe85fb0aa6 0x20e1a4847c8103))))))) (q (q (q (q (q (q (w 0x23401b82230266 0x1cc17681630da6 0x96c16b40cf8a7e 0x41e11f806f80de) (w 0x9a4111845b04b9 0x41a08fc53f03d2 0x13b4270822d0392 0x145428585130932)) (q (w 0xabc0a682130806 0x15441f28322820f 0x33c02583f70a3e 0x64083855505da) (w 0x1564015853f023e 0x155c04085410a92 0x74c1fe8553052a 0xf9436585548097))) (q (q (w 0x153a01cc039048e 0x14fc082804b06c6 0x15042a481d30072 0x6da01cc3fd0aa6) (w 0xf3c20385ff05c2 0x6402b802e8097 0x1872017c1850316 0x7a40d040cf881a)) (q (w 0x641e881d1022a 0x12c2a7802f019e 0x154c01c85270296 0x2042a0854907fa) (w 0x139c2cb85568073 0xbe0a581cd005e 0xf942ab81710411 0xbb41fc83f7078e)))) (q (q (q (w 0x64017852703a6 0x153c1578555091a 0x86c1fe85530096 0x15242a080810072) (w 0xe619083fe805f 0x1812025c17f0031 0x20619280f701e6 0x62067c6ad0011)) (q (w 0xf7c00c405b80b6 0x3de0bc86e481e7 0x41403985e7024d 0x16241fe8590820f) (w 0x31c0828138822b 0x10c1dd411f83d6 0x10608f80ff0082 0x7cc08286430395))) (q (q (w 0x4f40208095012e 0x53c0a185408083 0x10c153853e8087 0x6a40a1837c8087) (w 0x1060d481150082 0x156c04ac02f0ab9 0x3e40d48147012f 0x34408340ff8082)) (q (w 0x3fc2a085830532 0x3e407d80fd0086 0x1552020c13d0082 0x3462fb858b028e) (w 0x3f60aa814d0abd 0x3f42c581430ae1 0xc4c138815681fb 0x51c2c88235087e))))) (q (q (q (q (w 0x25c09e80410352 0x10e06880430352 0x153429b814b0b15 0xf41b682b70da6) (w 0x3bc12581b304f2 0x4f407e80c703de 0x10402181eb03fe 0xdf40a1811481a3)) (q (w 0x7ac0d481190642 0x10402180d1023e 0x50c2c14041827a 0x10406580bb002a) (w 0x10c0f580f5023e 0x14d41fe853a802b 0x16440a3855a8083 0x15dc0a7855a8087))) (q (q (w 0x3be12c85ec81a3 0xeea07ac07108e9 0x3f6138831303ea 0x158419982db0535) (w 0xd0c07140ff85e6 0xa841fe801a822b 0x8e4189401b853e 0xf8400c411981be)) (q (w 0x49e3708008823f 0x70a09cc29d07d9 0x1064004414f8786 0x5d60f581e482af) (w 0x10aa0bfc3e30545 0x2bc26341a18436 0x6b61df81b88347 0x620d9c1d10031)))) (q (q (q (w 0xf4400c41b987b6 0x72e10180188387 0x62031c0630031 0x62c00c41d18402) (w 0x19e03380188317 0xbea00cc1a70031 0x2b418a80d901ba 0x3761a686c0815b)) (q (w 0xeda025c04b0759 0x8e426e811f0316 0x76e0e18260834f 0x7961fe834109fd) (w 0xf1426c82c309b9 0xc6c0f241e98782 0x9ba0f2c3fd09fe 0x6e402541ef83d6))) (q (q (w 0x40419083828097 0x13620f9c3fd09fe 0xc941a041f58632 0x100c285848f09ba) (w 0x13fc0f9850306aa 0x13e40fa83c107fa 0x7960ed81e509be 0x7940f9c1a90c09)) (q (w 0xf041c4840283cb 0x14040d4860502e2 0x69a0fac1f503ca 0x76a0d3c4d9077e) (w 0x72c36d41f583ea 0x3ce0fa84df01e6 0x72e0fa869d09bd 0x137402c81e309d1)))))) (q (q (q (q (q (w 0x13640b881cb07ba 0xb7c28180f307ae 0x13e4244809b01b2 0x137c0f28501046e) (w 0xcc1ab40d983ea 0x5c436b814f042a 0x3cc33a84d881e7 0x8c439786cd013e)) (q (w 0x10cc238823709a6 0x100c28a8457009e 0x13e40fa84df03d2 0x79428080d90c0a) (w 0x3640bb84dc81b3 0x56c0ed81f509be 0x3660f2850109d2 0x79411b869b0159))) (q (q (w 0x137c06c8503062a 0x6c27f40ad83ea 0xb9a056c0ad0037 0x12c0d340d9846e) (w 0x2b411b8403007e 0x464085404b83e6 0x1374025851508ae 0x12e0f2850101b2)) (q (w 0x1404025805903b5 0xb9c26e404b83ca 0x13a2025c2370096 0x12e02580ad002a) (w 0x2b4182830903b5 0x12c28181e50a02 0x58c37b401b8036 0x3660e8859c8097)))) (q (q (q (w 0xc1430a866f02b9 0x176a0a7c29d0233 0xdc045415d863e 0x9dc2814037811a) (w 0x16a4308408b83fa 0x174193801a811b 0x17607c811b00ca 0x1a1a01dc03b0115)) (q (w 0xea032c25307b2 0x6a420b403b8042 0x62c0e180188117 0x46e250824e8033) (w 0x9a0d3c005051d 0xb74234402782ea 0x1c9c0b0843e82eb 0x2c419081750af2))) (q (q (w 0xe6412886230552 0xc5434d41cb8c46 0x78e1e383f283b7 0x4c008800d0035) (w 0xfda008c2dd001b 0x19b2009c2e507e2 0xca426a41e587de 0x16c03180ac83d3)) (q (w 0x18e045862480b7 0x120a045c3550a35 0x11ec23b40ad8596 0x7d610d825083e7) (w 0x60a013c0270cb1 0x60e304831d06d2 0x10041be845d0829 0x7660ec82f483f7))))) (q (q (q (q (w 0x17742f286f50bd5 0x7fe0c583b483fb 0x6cc00c42018386 0x7440fc80f100b6) (w 0xb9400640198316 0x3c60db840700b7 0x74611087390dbd 0x12a2101c0150459)) (q (w 0x1a6c0064209864a 0x85613883128427 0xc040d6803501fd 0x16412084870216) (w 0x1be298806e806b 0x1c0c167825b08e5 0x77c1a9824c81ff 0xc051847f05ee))) (q (q (w 0x142c24285150866 0x77e1b1860e8007 0x18ba110c29508cd 0x142a111c3c1052a) (w 0xd8c2ee408b8116 0x1c06e832a8457 0x15a40a48071068e 0x192c38f85fc80e3)) (q (w 0xd8c031423186aa 0x86c00a42358c1e 0x8b40a68592846f 0x18d420185150932) (w 0x8dc11442398bd6 0x100c28a8499045a 0x6140ec8196846f 0xfac0fe85970116)))) (q (q (w 0xd540b5802f01f2 0x142c242851508e2 0x8ca045c2010806 0x1a5c2fe416b809a) (w 0x1c40178209052a 0xff401882010b02 0x192c242851508ae 0x100c28984e10a16)) (w 0x8e411b85e30116 0x8b40a6858880e3 0x145424c86250bc2 0x1c61fe80710806))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,933504716191616708091046076435),(2,8412152194057900466201),(3,14020088499304699371552),(4,8322211925),(5,4612140928723895984157),(6,1687756),(7,8560257638483816030353),(8,15101206732),(9,15101173936),(10,4362502177),(11,1261025489527685125),(12,10268090408),(13,9798992004),(14,14295441460),(15,490938544308133925),(16,118761685852295),(17,207993875794555024665588318212),(18,15101141168),(19,123709487783988),(20,1012719580152844824450391343129),(21,548888),(22,8117526740524746850328),(23,83571273310232),(24,876630),(26,17075727563933681782454784433281144314121088962908804142596121),(27,7674638256168252833927),(28,8302003220349148725276),(29,67707815860250107672526900),(30,13825794191),(31,206716306792489),(32,136353804320784),(33,1116976278525190177),(34,125908444365000),(36,10330568516987066195975),(37,8301827553025110147208),(39,10330415394599735599109),(40,117108525670452),(42,84627943648315083336130577),(45,15101206734),(46,7969961824275678830740),(47,534852666298923245296348700805),(48,62871559003799854209179781),(49,15034138720),(50,1031443075682607240),(51,110510113595432),(53,2398346963153747886100),(54,207993875794555023565875363844),(55,58488567378209362339718681320772337695),(56,1008872843964489776),(60,11806281034482084618249),(62,8052809881137044388154088483864581),(63,292756517445337105),(64,5030569956677818536771427964485684),(65,1711489368395743357),(66,1441220604597854240),(67,68725181423645),(70,7969952819826344042629),(74,10201538584),(75,16644243480),(78,99136381680793537099407385),(80,14942245541958624911366),(82,10330361346456203501573),(84,9150287705672744869909),(86,12986944727638216351775),(89,1697903792789823493),(90,26296055177628833498177540),(92,9150292209824074612856),(93,84122639949876),(94,125908377215129),(95,15385147554160794050585),(96,7933059328930011652243),(97,117107988783156),(98,15101255833),(99,86321931657268),(101,84122639835188),(102,14362288192),(103,1531277205459083332),(104,9150287705672744706081),(105,12986944724889437282336),(106,15385147560759206092853),(107,117107988668468),(108,118208641310760),(109,229261395591253),(110,12987070831177366765599),(113,4612122919274396745760),(116,8782540869556344792471200375939080),(119,109959283499049),(120,15571099863),(121,28137207199068061487763391346882020758644815183876),(122,46525129998359798723265974307985285145),(123,136904298897460),(126,14430101689),(127,8215247431306696700396243467370527),(129,18135842793220184280825864),(130,12684861492),(131,5903665251751614881844),(135,292756517445353489),(138,14020088499305101885472),(140,74961333834877150629396552),(141,14647165200672710238212),(142,15637381220),(143,15638011944),(144,257515709381282286892631638024),(147,1531271707766267929),(149,1878069770868924493),(150,703187724824897537175839735820),(151,68916594038324608461348905),(152,101166076821556),(154,8302007727800758542481),(156,15369674957),(157,123709488275654),(162,10330361345906179227665),(167,74961333848387949511508040),(169,11806479192864413949969),(171,3579091736499086163988),(172,117661166936136),(174,1121520017039089871),(178,1013430876934185105),(181,2150158272886700121074967832051721),(182,123709823361169),(185,1603336997580382213),(186,1013428677642936473),(187,14430150857),(188,16711622708),(189,15369691343),(190,9150598491985956544632),(191,490947340065521710),(192,3568263527607189246880520225697589237027127321),(193,123709488177309),(195,36573843402994766131306513),(196,127557107785904),(197,1368104),(199,68916741670853689235185812),(200,176477790969924),(205,2040040),(206,257513593465914032263744716817),(207,12986944727638753157151),(208,1878069768452743188),(209,3394583744670089814038),(210,186922681524277),(211,8412273797297435213865),(212,249),(213,1711498158917820469),(214,812125239503877955159625072648),(215,117661972242516),(216,213862125617198),(217,1450024),(219,1900752),(220,15638241320),(221,103365100077108),(225,1908776),(226,4464580457792821952520),(229,68009899331312027957633065),(231,6711410740),(232,1000292125659808758376383717408),(234,36572699560744258009030681),(235,693321382779867144933582512148),(237,123709488275663),(238,414377898989232148),(239,123159731503176),(240,11363757328497979400217),(241,15369773261),(242,1876132),(243,136903963369685),(244,123709353959584),(245,12416393268),(246,12349243444),(247,117110606078004),(248,933471773221264109028178599944),(249,122113314174702019280101393),(250,963886872852406325),(251,1013428123860131904),(253,940899113144185559062684549205),(255,1900584),(256,40),(257,175926222946352),(258,136903425425432),(259,14647012049144898576388),(260,14430052505),(261,19647258416743740181053460),(262,37781330178395118065860628),(265,14497276108),(266,14430101654),(267,118761551593493),(272,968340447384993833),(273,8264686338307594289193),(277,14428995648),(280,126043946487515687529652284),(282,15033172040),(283,563016480854646832),(286,9150490368207477612664),(289,15089819494548301324294),(290,123709823844557),(296,14363033724),(298,1117010363385913439),(300,66525352976425),(301,12986944720490987782175),(303,954848891298807869),(305,1441220604597805088),(307,99135754523020228232028167),(313,4464440867097980248089),(314,1695879),(323,16711123040),(324,614056042845067050949196349472),(325,7969898772232433369221),(327,8321925144),(329,12986944728737727643663),(330,1876020),(331,2150158270771006118226982751887364),(333,15053020595190753755202),(338,4612231011161266692121),(344,1062977070777934030),(345,14021164875009810243637),(348,9187505487084370067540),(351,29319845718415974894657558),(352,708130115216726802933680914454),(353,15369674953),(355,9150598491986426708088),(361,871611341004838065631303827472),(362,812153651068491872463934005273),(364,84122774044758),(376,126035128763687424691183637),(380,27808430103891370167140360),(387,8276163990502581445086887209959490),(388,436896446344929305),(390,123709488226457),(392,5030582340612753309935096401281144),(407,16711852233),(412,16711950489),(413,136902688047257),(414,12987070831176628543513),(418,118211795869897),(421,123314344747336099095494722),(423,10330568530181138620436),(429,8302030245798761529416),(433,1761481),(434,123709488275657),(446,136353804419100),(447,1265558228897800221),(450,53332555767872),(464,1878069767647240212),(465,14905446628855839596585),(467,1878058225996693540),(468,89464237222577361335427080),(473,125358687854692),(484,1589826197825953833),(485,3925366737142386083887481578132847604015636511),(486,15385147562956887072809),(489,3434484919370786177160433809689903797452718084),(499,1265567024655278121),(509,16711876761),(515,15571017935),(518,21542936680),(519,1711436585126027349),(526,194067829268500),(529,1823994134176776196),(530,12987070831177568362525),(532,229254349103172),(533,229252201357332),(534,9150611947249232846885),(535,14429634631),(536,3514653),(537,3547445),(539,4612122919273994092576),(542,4464580495730469937225),(544,229253879308365),(546,3318037),(548,25994340227052891329839108),(549,32039854985043497655418926),(552,3449113),(554,3514649),(555,3547417),(556,3318043),(559,3547423),(561,8052809881137044388154088483897365),(565,1337624618693206057),(567,3481897),(568,3547433),(569,14942340130748496445506),(570,217710416314414),(571,222108462825518),(572,224857241894958),(575,1531274456545533971),(576,1646790),(578,3416405),(579,99135643833552435346219033),(584,123709554892945),(588,3547457),(591,118211795820679),(593,3318085),(597,3449161),(598,3481929),(599,3514697),(600,1878069769794920477),(603,14610298737421724516418),(605,3318097),(606,267426484283608800525944266793),(607,12986944724889504325663),(612,37782658488106155097006109),(614,10330568530181138620424),(621,120960776315013),(624,3514721),(630,3416421),(632,123709488275606),(634,11806353092076122742801),(643,1387164214594281513),(647,1121524414547656776),(651,1026930674324283433),(652,1878056573977665577),(653,229256563753020),(654,136353267941496),(656,4612122914324849532953),(660,11806208974137992667153),(663,15571099855),(664,12987070831176427577376),(673,123709823819977),(677,123709487784081),(692,1531292599292960835),(693,1116976830361927800),(697,2398315440155648008200),(701,1585320401457225760),(711,933471773221264109028782637081),(714,1387155418836803613),(717,207262304403488),(719,15089914069593136472110),(720,1441205211434975257),(721,136349643104280),(723,250091696365773224897927086088),(749,123709823844559),(782,1441187617638178833),(795,53171269989667405922270528087878082592),(802,12618009843414641926169),(803,4612100396326712680473),(804,3383639),(805,3416445),(806,4612122919274463854624),(807,4612140935322375135264),(808,123709823385745),(809,1387141674135953433),(811,977347095474798616),(813,11806208974137992675345),(820,3416373),(821,29319919505397767626555414),(823,977365239832690760),(824,228702781145136),(827,66498890031579893416296501),(829,169882935853116),(831,7969952819276588228756),(832,1121512867863625752),(834,1000352269719158943043914375200),(836,563000535318700068),(841,4464580495728322191401),(843,1026930671908069440),(845,14497276111),(848,1261090910939324424),(857,14497276039),(860,10330469431197724491796),(865,154487558414356),(866,11806479210458210803737),(870,10330505466592283009046),(873,7674638256169058181262),(876,235299515310100),(878,89464347903039054343880729),(879,544992733879042080),(881,136904298913976),(884,8117414157133615890577),(886,1531279404348022804),(887,1117010915222388856),(888,1441205211435073565),(890,15385147562959034818633),(897,12986944727088862855199),(900,1711436585125814331),(903,13490503846),(904,118761685901513),(906,1876166),(907,14430150809),(910,123708548317337),(916,14905446628856040955950),(918,106389051217816168939388937),(919,4464440851152645595156),(922,262470492148165809933201719312),(923,123709823770784),(926,122113314174702019280183328),(927,118211795820567),(928,15975119076206586167301),(932,1711436584052072507),(933,89466598545441380863647761),(935,4464580493529634537497),(937,2213847997219260760072),(938,84628017435291377369079833),(939,5679688767732671858479633814249497),(940,30527775260712291088408584),(944,99135754459968181027012613)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2749859,get4 s2749859 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2749859 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x51c29e854b0ab9 0x103411685930c3a 0x8dc128820100e2 0xc840ba80388117) (w 0x3c41b183c7025e 0xe62f582010962 0x177434b82d50bc9 0xf1c1b181f70a92)) (q (w 0x12bc01c802701e2 0x804201850b0a26 0x1c41fe808b0bc2 0x35410d86708073) (w 0x22e1b1861680e3 0x882097c201078a 0xf140ef812f00e2 0x942038c2010072))) (q (q (w 0x124c1fe862501aa 0xeca0c2c1f50452 0xf040388185052a 0x8aa038c2010072) (w 0x3340c2c201078a 0x1c601c8071032f 0x3c430682e9036d 0xff410083c5077a)) (q (w 0x74201cc0710072 0x144c270814d01fe 0x100c2858485034a 0xdec149813680e3) (w 0x144c270851508be 0xb4c1658306826f 0x8c41128007071a 0x6c423c84bb09ee)))) (q (q (q (w 0x15a41aa874908ee 0x3d2003c64b090a 0x11041c640f5810a 0x48c09b84730696) (w 0x144c270850b0e06 0xe038800308b2 0xe8c25d801505a5 0x1d2406a812b0dea)) (q (w 0xff40188355000e 0x142c32581c9039a 0x1e201851309c2 0x22c14a80710b25) (w 0x94410083fd0062 0x128c001859280e3 0x89410887290b3e 0x16540d2863b0a0e))) (q (q (w 0xe40e483fd0062 0x142c24285150866 0x69c03882010806 0x18d403883fd0402) (w 0xdd40b540038bd6 0xb241c3828304fe 0xfbc2c083f5015a 0x12bc270847f0456)) (q (w 0x100c2858513090a 0x17840188355038e 0x80401c8003000e 0x1c5413283c707fa) (w 0xc003839b039e 0x8aa038c2010072 0x100c28585e50dea 0xe400180070bc2))))) (q (q (q (q (w 0x1e03883fd0402 0xa040c9804d07a5 0x2cc0d080a305e2 0xa540ef82650436) (w 0x178c31885f90e2a 0x12bc28a84330a16 0x414374404d8a26 0x162a038c0c702be)) (q (w 0x15c4038855501ea 0x18c42fc834906c2 0x12640e685370392 0x18bc1e6801508ae) (w 0x142c28a8039009a 0x178c10080030806 0x1c61fe80070c4a 0x18bc038843d03bd))) (q (q (w 0x100c0018039009a 0x8041fe80070c4a 0xc09782508007 0x155c175800e800f) (w 0xa5418485170a72 0xc140c281cd0d12 0xc0ca83c1077a 0x1c1aa82010072)) (q (w 0xa541aa8688801f 0x80401c8003032a 0xc1e083b3000e 0xc0cb800f0402) (w 0x80400183c5046a 0xc08e80f08007 0x26c098400784a2 0x3439781bd01fa)))) (q (q (q (w 0x4c2ae801507ee 0x14f406281cb05da 0xc0e380250c2e 0x1c01c8201039a) (w 0x14fa003c5eb04a2 0xd241b0852702da 0xe0412c843d006a 0x145422b8039039a)) (q (w 0x1c285812b090a 0xc2018513095e 0x51c07a400f8402 0xd6062858d0aae) (w 0xbc00780f50b09 0xd41e68027002a 0x1454285849908ae 0x724003840301de))) (q (q (w 0x941fe80310402 0x3c41e38039038e 0xef4078400f8006 0xe5a007c003001e) (w 0x11c0d6402782c6 0x12c09582410896 0x189c0fd840f0e12 0x18341e383e50382)) (q (w 0x12bc01283f907ee 0x100c28585130c96 0x18a40e48007038e 0x10417683fd0bea) (w 0x8040e68401001e 0xfe201ac0030072 0x1041768035077a 0x80420081cd001e)))))) (q (q (q (q (q (w 0x3e0018039038e 0x7dc017842f04e5 0x17740038201018a 0xe40e380250d2e) (w 0xff42f080f1078e 0x1ba001c00f0006 0x86c36f4007810a 0xd60018623001f)) (q (w 0x186c01a814d0b0d 0x1c30540358006 0x80c10485870392 0xd418480150aa2) (w 0x188c2f8861f0c32 0x145424c851309c2 0xc100861b0806 0x6ac1fb400787fa))) (q (q (w 0x14a429982ed03a6 0x192c28a84990436 0x161c10084030a16 0xd600180070c46) (w 0x71c176808302d9 0x1b7c116853304be 0x192c28a84990c3a 0x161c10084030a16)) (q (w 0xd400a80070c46 0xd8c0d740078006 0x80400383c50c16 0x78c00640078006) (w 0x96c2988296806b 0x37428a84570d9a 0x1d0428984e10292 0xe60a4851500b2)))) (q (q (q (w 0xe00180070bbd 0x99413e86a10625 0x12e10e859a800f 0x7c401180070ec1) (w 0xc177810b038a 0x144c257851508ae 0x12e0aa804a8047 0x1cba026c1c301e1)) (q (w 0x46a038c05901d2 0xb2c13984b701e6 0x1c2988115013e 0x1b34397804f0b1e) (w 0xc177821b02b6 0x10cc2388457078a 0x1384285864b0a2a 0x20e100803f0a26))) (q (q (w 0x754103821108e9 0x13c03881c90b26 0xc42f5815b0d9a 0xf142ae80ef060a) (w 0x185c01f851508ae 0x13e00187170402 0x1c60018717005e 0x1c404180390b01)) (q (w 0x3bc1828031007e 0xac201cc201009e 0xef428b840707de 0x86c3a782010006) (w 0x1c5c01c854f0bba 0xc0bb804f0006 0x15540ea858a8073 0x8042f1821b0e2e))))) (q (q (q (q (w 0x13e00180390c6a 0xe402781770c1d 0xc2414740398006 0x13e01c8201060a) (w 0x374042825b0c6d 0x138429885150932 0x1504038c03f0a26 0xc140188549002a)) (q (w 0xe438b802b0402 0xc22018c04f0006 0xe40188201060a 0x1c5c184854e8063) (w 0xc40018201060a 0xc601c800302ee 0x11141d1801f0e11 0x2dc13986dd0332))) (q (q (w 0x24400380010066 0x1cbc2c7810b0046 0x18c417785e3002a 0x145423884570bf2) (w 0x88c201850b0c96 0x1c5c2aa863500b2 0xc410080390006 0x104400f81988003)) (q (w 0x1c22482730066 0x42c05281d50122 0x5410e872f0b1e 0x11c422b85f905de) (w 0x100c285864b0a2a 0x155431a80590446 0x80401c80030e2e 0x178c0008031060a)))) (q (q (q (w 0xc5c01d40018062 0xe401880010c1e 0x4d42bc40018006 0x27429e813f0592) (w 0x115c25781450216 0x16401f85150a26 0xba003c55d0b26 0x42200fc0030e2e)) (q (w 0xfc28a8457042e 0x7c13980590476 0x37c18a8201000e 0x1c5c09d826509e2) (w 0x136a003c0010006 0xd9418a869b06b6 0x1acc27880fb0036 0xc0008007062a))) (q (q (w 0x1e0a3800e8003 0xb2007c18b01b1 0x15dc182855b0192 0x118c035401f8c42) (w 0x38403e82068047 0x138412d84b70046 0x1b1424a849708a2 0x1472011c15b0436)) (q (w 0x127c38883110cfe 0x18f4011402d862e 0xb42c886150c06 0xd341ac8349003e) (w 0xd742bb83550c42 0x4e428e401f8c82 0x6a400f402f82f6 0x574122800c803f))))))) (q (q (q (q (q (q (w 0xb941094031863e 0xc541a48033871e 0x7c0d486330c42 0x113c05f86408073) (w 0x5b430a853b00aa 0xd2401c855b0306 0xe60d4801f0c66 0xb7401dc2e50a39)) (q (w 0x13e19081610722 0xd2400f86330072 0xdfc0eb40398352 0x18cc18a831d0c42) (w 0x156c05380d1003e 0xcc0d480390aee 0xd240d4801f0c66 0x7c02686328067))) (q (q (w 0x16a019c0330352 0xc8401cc38f0bb6 0x7c0d486330066 0xe142f1401f8692) (w 0x7c1a481e70bbe 0x7e00f85e88067 0xc400f40338066 0x3200fc3490066)) (q (w 0xb6016834506d6 0x19c12b826b0515 0xe843204031811a 0x14843204033889e) (w 0x98a02dc62100ab 0x8a033c455092e 0x8e0ad853101ba 0x8c27584990d89)))) (q (q (q (w 0x180c31e86410b22 0x156c30a86330bd2 0xcc39f86b880d7 0x188203ec0a70bd2) (w 0x86400f807d03ba 0xc3a03ec0a70bd2 0x84377801b0182 0x1f42bb83170062)) (q (w 0x156c03585e900b6 0xcc08640218c66 0x544010861500b2 0xc62ad80a70c66) (w 0x190410f867b03c1 0xc4161863902e2 0x842ad801f0aee 0x43403386408063))) (q (q (w 0xb40ad861500b2 0x84319855b0bd2 0x21434240338062 0x39424c842300b7) (w 0x86c01186cd09d6 0x18542c8864100ce 0xb40ad86030c7a 0xcc055809f0bd2)) (q (w 0x84319855b0062 0x8e36181d68043 0x8431080550bd1 0x40a010c6330ab6) (w 0x156a016c21f014e 0x104c29184330ca6 0x1882018c21f003e 0x13401040338c8e))))) (q (q (q (q (w 0xc541b38676809b 0x17a410d8021003e 0x1882019c6410066 0x37c01640238046) (w 0x29c011864109e2 0x8400f857701a2 0x185402680590bd2 0x17a400f80330ab6)) (q (w 0xc42bb40238ab6 0x74c044402d8c82 0x8c0c1802c8063 0x21c31040218042) (w 0xb638b80208047 0x8a007c00f0041 0xb62bb8641005a 0x53428d849300b5))) (q (q (w 0x1a6c0c740338436 0x84064831b005e 0x138c07f402f805a 0x180c320803301aa) (w 0x18840a686150c7a 0x3c319801f005e 0x5f2007c5e90b22 0x84007804f061a)) (q (w 0x3e0d48363005a 0x7e0c581b90769 0x3c31580e70419 0x29c033810c8043) (w 0x842c8402d82b6 0x18e40b781e48043 0x80402c87590ae6 0xbe2f4855b0c2a)))) (q (q (q (w 0x17a402180210ab5 0x196c29d40218c82 0x2bc310836702da 0x125c01785770042) (w 0x1644021875508aa 0x3c30a862b0402 0x190410d806b0ab6 0xab439a402f8bd2)) (q (w 0x124c096833d00f2 0x1b64215843109c2 0x8641b98377005a 0x47c297402d814e) (w 0x150c31c82c70eb2 0x121409386210586 0x3c315810d089e 0x156c053802f0bd2))) (q (q (w 0x624297851c8067 0x92021c11f0366 0x14c29d802583a6 0x156c01780330086) (w 0x190401686330067 0x18f4301857701a2 0x156c2f4800f0c56 0x952016c02f04f6)) (q (w 0x1d4c2ad404d801e 0x13e2f486410436 0x194202ac3670a85 0x14ec0d181630692) (w 0x10c2c8805301ce 0x18842ad80af009e 0xb4026863300aa 0x10e007862b005e)))))) (q (q (q (q (q (w 0x4f41ca83490c8d 0x188417485e90c82 0xb4026863300aa 0xb6021855b005e) (w 0xb4320841d0849 0x15dc05385e90432 0xcc2bb40438ab6 0x10c31985e901a2)) (q (w 0x10e08f81fe8067 0x1464267404d805e 0x13c15e8644809f 0xa414d83c90716) (w 0x134326835907ce 0x180c0ad80e30b22 0xb4007862b0c7a 0x2bc31082c30c72))) (q (q (w 0x86c017855b0042 0x18ca014c5e90c82 0x2bc310802900aa 0x156c01780330042) (w 0x10440e4817e8043 0x192c042822f0a0e 0x13ac27184990866 0x141c15940298436)) (q (w 0x11cc334864b09f6 0xa41e580d30926 0xde4071864d06b2 0x190410085910436) (w 0x18542f4863d0c06 0x10da014c00f0c56 0x1642016c0090436 0xa62f48029029a)))) (q (q (q (w 0x1bc2017c0190041 0x8641ae851b0926 0xce32085e90aee 0xbc16185190c71) (w 0xa42f486410436 0x1842b58116809b 0x71c0af806905d6 0x124c27a822f0a76)) (q (w 0x3242c8814d009a 0xbc32080330436 0xa42f480210662 0x5341bc802c8053) (w 0x17a401486210b22 0x18e2014c00f0c56 0xf941de83c7097a 0xb610083f707f2))) (q (q (w 0x1cc369803700f5 0xea2017c133036a 0xec1c7403388d6 0xee01486330bb6) (w 0xea026c32d0921 0x840148633065a 0xf1c216819c8077 0x80416e81b7077a)) (q (w 0x16440a182190c2a 0x15dc2f480290c66 0x1884163803a809f 0x13c01a86390992) (w 0x185401486330402 0x8a01dc6410aee 0x190401d853b009a 0xa431980210aee))))) (q (q (q (q (w 0xcc02286388047 0x18541008057039a 0x17a400786410436 0x18cc01181610e6e) (w 0xda007c0210052 0x1d401780b903a6 0x3c29d82ed0a3a 0x8c01081610e6e)) (q (w 0xeba007c0290c66 0x124c0b783ef01b6 0xcc113819d0c72 0x80402b81cd0296) (w 0x16442f486410436 0x18541b386210692 0x5f416e81b7077a 0xa43198023001e))) (q (q (w 0x14ec0e9802c805f 0x5f431082dd005e 0x8c007834906ce 0x3e01486330c2a) (w 0xcdc16181750069 0x18e40b8820a8047 0x864100809b0046 0x8400785770bd2)) (q (w 0xdc2011c0290c66 0xba41c782c300ca 0x18cc010800f066e 0x8ec1d3402d8052) (w 0xef411382ff0926 0xba41c782c70a5e 0x2c4105402f8c72 0x18e40b8802f0c42)))) (q (q (q (w 0x8640a08023005a 0x164410085e9039a 0x8400783370aee 0x262011c0290c66) (w 0x8c11e81110226 0x1c74010800f024a 0xa43198021001e 0x8c248853a8047)) (q (w 0x18cc010800f066e 0x58438e40238052 0xa4319800f0046 0x4007c1a90042) (w 0x18b2011c62d0043 0xff401140298002 0x42c4402d801e 0xce00085e0805f))) (q (q (w 0x43124035801e 0xefc00f8626806f 0xbc000800f000e 0xbc0074007801e) (w 0xd410d800703aa 0x42a003c02d001e 0x19141bc81490e5a 0xff4003401f81ce)) (q (w 0xb940084007801e 0xee00085528023 0x3c1fe800f000e 0x1141e3852e800f) (w 0x1360008626808b 0x10c027c0010c19 0x3c1fe800f000e 0x1341e086928087)))))))) (q (q (q (q (q (q (w 0x86c001800f0586 0x3c0278033001e 0xff40038043005a 0x95c00d4007801e) (w 0x6600c8006805b 0x62019c0bd0765 0x8c10d800f030e 0xac038860c8087)) (q (w 0x3c00c80070202 0xae0a680210c52 0xb6412b805f0119 0x3241988069022e) (w 0xac2c4404d82be 0x15bc0218535009a 0xc00380210046 0x8403185e1001e))) (q (q (w 0xd9c06482fc8057 0xac2b78007065a 0xae00780030042 0x8c007804b0805) (w 0x8402240438056 0x1c0218063017a 0x59429a40458042 0x124c34481530692)) (q (w 0x11431381710a32 0x8c015821f0032 0x840218063065a 0x3c0018035000e) (w 0x562011c00f07fa 0xf1401080070066 0x6400780230782 0x13a003c00f0006)))) (q (q (q (w 0x9ec08c400f87fa 0x8600381048033 0x142011c0070375 0x1c05d402b800e) (w 0xd600380c28067 0x35a021c0070195 0x1c0f64045800e 0x13e003806c809b)) (q (w 0x2d2002c0070009 0x1c14a4051800e 0x15e00381ea80a7 0x31a02dc00702f1) (w 0x1c040405f800e 0x18e003810680c3 0x3da00ac0070029 0x1c00e4065800e))) (q (q (w 0x1e00381ee803b 0x1882033c2870c81 0xdc31940698006 0x1b6001862a80d7) (w 0x6e01a80450035 0x12ac14d82cd090d 0x1fc24a80e50486 0x5b429d861d021e)) (q (w 0x180c1a4835106be 0x9040c8861c806b 0x2a41b085a6808b 0x1c62bb81010c42) (w 0x154430586810675 0xec2ad407380d2 0x1d61fd854e8077 0xea026c0570099))))) (q (q (q (q (w 0x74039403b803a 0xee039803b0b46 0x195c20583dd00e9 0xee01d840100b6) (w 0x18ca039c3fd0009 0x1cc01d4075865e 0xda039c0530402 0x1902039c07307fa)) (q (w 0x6340164079865e 0xb61e7870f051a 0x134439a845f0581 0xafc322866b069a) (w 0x24c327802d04ca 0x13c02382eb011e 0xd3c26680170a76 0x1e40ad8049028a))) (q (q (w 0xcbc30186390c7a 0xec002837901ce 0x60200bc0530402 0x12fc06e857b057a) (w 0x125c2758645010a 0x113422a84570c92 0x140ad8379002e 0x180c31e80790076)) (q (w 0x16440298201065e 0xa2200bc32f0252 0x5c2bb835d043a 0xec002815b065e) (w 0x1cc029820100f2 0xb619785e8802f 0x1cc016801700e9 0x1852016c00f002f)))) (q (q (q (w 0x5e00b802d0352 0xec080802502cd 0x9600b805503d2 0x94032800f0c29) (w 0x143c0cd400f802e 0x1b7a007c00f00d2 0x145c00a8007041e 0x254100805304f6)) (q (w 0x740d4855a800f 0x13a003c00f000e 0x7c024858d02e6 0x13b413d80ef000a) (w 0x138428486490a16 0x115c08580910a26 0x1cbc02c803f0a2a 0x14c1008015001e))) (q (q (w 0xdc3aa858a802f 0x80401f851508ae 0x164c0258016804b 0x115c0128005003e) (w 0x138428486490a2a 0x1c007803f0a26 0x168200bc20100a6 0x13ac042806f0392)) (q (w 0x133422a8457092e 0x18f430185910c82 0x14c100800500b2 0x18ca00fc0150352) (w 0x1c00b801f0352 0x40664007801e 0x17a200fc007002f 0x1e003801f0352)))))) (q (q (q (q (q (w 0x81415c83050009 0x9ec00380690c36 0x1e1008053001e 0x7e03483390aa1) (w 0x7c032801d012d 0xd9c0b6401d800e 0xa9430e856f0a6a 0x9ec28b82010002)) (q (w 0x7401f85150932 0x8040038029001e 0x61fe802f00a6 0xc5401c81db058d) (w 0x1d2c29d401f80ca 0xd9c010816d0046 0x80431c83c30056 0x6c011402180a6))) (q (q (w 0x340de81bf04ea 0x89c0e3801307ee 0x540108577043a 0x441c0806700ca) (w 0x114c22a846f092e 0x7c3158591099a 0x7402c80650002 0x61008007001e)) (q (w 0x1a415c805b0dc5 0x1c007827b0002 0x5c2f4400180a6 0x1c00085df00ca) (w 0x14c002806a8003 0xbbc00040058402 0x1dc1718030800f 0xf4030823d02d2)))) (q (q (q (w 0x53c02f80430066 0x3e402e81f90032 0x142ad866f00ae 0x1c00186150c56) (w 0xafc1328480800b 0x36000800906aa 0x3ac10e84230d09 0x92400680ed00a2)) (q (w 0x121432580cf0e92 0x55c27584e30932 0x18f42c88379033e 0x5400186390c06) (w 0x4100800906aa 0x18542f4800700a6 0x1c0018633000a 0x804042873c800b))) (q (q (w 0x10a424984e301fe 0x180c31e864106aa 0x18cc31c8241002a 0x1c00080030b22) (w 0xc00285e900a6 0xf3c0db4005800e 0xc002861505d2 0xc3204009800e)) (q (w 0xd4022400d800e 0x80400086390c7a 0x8540be400f80a6 0x26c0b1865100c6) (w 0xd400782f90a76 0x156c02c80710b22 0x17a40068015018a 0x18e400482410c7a))))) (q (q (q (w 0x410080050006 0x132006c053000e 0x2840f9400f80be 0x1bb413380850082) (w 0x12142568497004e 0x113c22984550592 0x16407387570242 0x1644007855b067e)) (q (w 0x90413d86030c7a 0xc12886390786 0x1c000801500da 0x142f480530402) (w 0x1c004800d0006 0x14005837c800b 0x17a4004800d04a2 0x1c00080030c72))) (w 0x1a900a6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h58 h59 h64 h81 h91 h111 h115 h120 h122 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u119 := (R u127 (R u120 (R u115 Z2837 115) 120) 127)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u125 := (R (R u127 (R (R (R Z3258 u111 111) u119 119) u123 123) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3262 u111 111) u119 119) u123 123) 127) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u93 := (R u125 (R u95 (R u85 Z1488 85) 95) 125)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u127 (R u95 (R u91 Z1586 91) 95) 127)
  have u87 := (R u127 (R u95 (R u91 Z1597 91) 95) 127)
  have u79 := (R u127 (R u95 (R u91 Z1598 91) 95) 127)
  have u117 := (R u125 (R u101 (R u85 Z2746 85) 101) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u126 := (R u127 (R u125 (R u121 Z3132 121) 125) 127)
  have u109 := (R u127 (R u125 (R u121 Z3143 121) 125) 127)
  have u86 := (R (R (R (R u85 (R (R Z1075 u69 69) u81 81) 85) u87 87) u93 93) u117 117)
  have u22 := (R u86 Z1076 86)
  have good : Claims4 f s2749859 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u91 Z1428 91),Z3052,Z4093⟩,⟨Z371,(R Z1842 u44 44),Z3550,Z371⟩,⟨Z565,(R (R Z2168 u105 105) u122 122),Z3830,Z565⟩,⟨Z925,Z2435,(R (R Z3966 u79 79) u96 96),Z925⟩⟩,⟨⟨Z61,(R Z1521 u22 22),Z3323,Z4121⟩,⟨Z463,(R u101 Z1894 101),Z3635,Z463⟩,⟨(R Z639 u5 5),Z2256,Z3878,(R Z639 u5 5)⟩,⟨Z1037,(R (R Z2562 u49 49) u58 58),Z3997,Z1037⟩⟩,⟨⟨(R u65 Z128 65),Z1726,Z3413,(R Z4165 u126 126)⟩,⟨Z492,(R u37 Z1962 37),Z3691,Z492⟩,⟨Z779,Z2274,(R Z3919 u79 79),Z779⟩,⟨(R u86 (R u85 Z1112 85) 86),Z2662,(R Z4032 u126 126),(R u86 (R u85 Z1112 85) 86)⟩⟩,⟨⟨Z180,Z1761,Z3491,Z180⟩,⟨Z513,(R u120 Z2049 120),Z3758,Z513⟩,⟨Z816,Z2348,Z3941,Z816⟩,⟨(R (R Z1313 u25 25) u58 58),(R u120 Z2692 120),(R Z4069 u96 96),(R (R Z1313 u25 25) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1436,(R (R (R Z3101 u122 122) u123 123) u128 128),(R Z4100 u126 126)⟩,⟨Z402,Z1865,Z3569,Z402⟩,⟨(R (R Z589 u28 28) u44 44),Z2205,Z3858,(R (R Z589 u28 28) u44 44)⟩,⟨(R u91 Z970 91),(R (R Z2458 u44 44) u64 64),(R Z3971 u79 79),(R u91 Z970 91)⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z1628 u28 28) u31 31) u64 64),Z3328,Z4127⟩,⟨Z472,(R u37 Z1907 37),Z3653,Z472⟩,⟨Z671,Z2260,(R Z3897 u79 79),Z671⟩,⟨(R u21 Z1049 21),(R (R Z2588 u113 113) u122 122),(R Z4013 u126 126),(R u21 Z1049 21)⟩⟩,⟨⟨Z149,Z1732,Z3427,Z149⟩,⟨Z498,Z2011,Z3710,Z498⟩,⟨Z784,Z2329,(R Z3925 u96 96),Z784⟩,⟨Z1187,(R u115 Z2675 115),Z4038,Z1187⟩⟩,⟨⟨Z185,(R Z1791 u51 51),Z3503,Z185⟩,⟨Z521,(R u120 Z2054 120),Z3763,Z521⟩,⟨(R (R Z827 u79 79) u96 96),Z2370,Z3947,(R (R Z827 u79 79) u96 96)⟩,⟨(R (R Z1337 u89 89) u122 122),(R (R Z2776 u22 22) u56 56),(R Z4076 u96 96),(R (R Z1337 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1501,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4106⟩,⟨(R u1 Z408 1),Z1870,Z3613,(R u1 Z408 1)⟩,⟨Z596,(R (R Z2221 u111 111) u123 123),Z3862,Z596⟩,⟨Z995,(R Z2483 u111 111),(R Z3978 u79 79),Z995⟩⟩,⟨⟨(R u1 Z100 1),Z1659,Z3337,Z4135⟩,⟨Z478,(R u37 Z1911 37),Z3660,Z478⟩,⟨Z722,Z2264,Z3906,Z722⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u22 22),(R Z2593 u122 122),Z4021,(R (R u21 (R Z1059 u5 5) 21) u22 22)⟩⟩,⟨⟨Z156,Z1749,Z3434,Z156⟩,⟨Z502,Z2029,Z3724,Z502⟩,⟨Z790,Z2335,Z3929,Z790⟩,⟨(R u120 (R u86 Z1221 86) 120),(R u120 (R u115 Z2680 115) 120),Z4042,(R u120 (R u86 Z1221 86) 120)⟩⟩,⟨⟨Z284,(R u115 Z1808 115),Z3515,Z284⟩,⟨(R u91 Z541 91),Z2135,Z3780,(R u91 Z541 91)⟩,⟨Z898,(R (R Z2380 u109 109) u126 126),Z3952,Z898⟩,⟨(R u95 (R u91 Z1372 91) 95),(R u120 (R u86 Z2795 86) 120),Z4081,(R u95 (R u91 Z1372 91) 95)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1512,Z3318,Z4114⟩,⟨(R (R Z455 u89 89) u105 105),(R u37 Z1885 37),Z3619,(R (R Z455 u89 89) u105 105)⟩,⟨Z614,Z2252,Z3868,Z614⟩,⟨(R Z1013 u28 28),(R Z2487 u128 128),(R Z3987 u96 96),(R Z1013 u28 28)⟩⟩,⟨⟨(R u65 Z116 65),(R u101 (R u65 Z1698 65) 101),Z3376,Z4145⟩,⟨Z486,(R u101 Z1936 101),Z3668,Z486⟩,⟨(R Z749 u31 31),Z2268,Z3910,(R Z749 u31 31)⟩,⟨(R u86 (R u85 Z1107 85) 86),(R (R (R u115 Z2645 115) u119 119) u123 123),Z4025,(R u86 (R u85 Z1107 85) 86)⟩⟩,⟨⟨Z161,Z1754,Z3447,Z161⟩,⟨Z506,(R u120 Z2043 120),Z3750,Z506⟩,⟨Z795,Z2343,Z3934,Z795⟩,⟨Z1305,(R u120 Z2685 120),(R Z4065 u96 96),Z1305⟩⟩,⟨⟨(R Z323 u5 5),Z1813,Z3525,(R Z323 u5 5)⟩,⟨(R u91 Z548 91),(R (R Z2143 u44 44) u58 58),Z3811,(R u91 Z548 91)⟩,⟨(R u86 Z920 86),Z2389,(R Z3959 u126 126),(R u86 Z920 86)⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R u120 (R Z2910 u119 119) 120) u128 128),Z4085,(R (R u91 (R Z1391 u89 89) 91) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u91 Z1429 91),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4097⟩,⟨Z372,(R Z1843 u44 44),Z3564,Z372⟩,⟨(R Z586 u28 28),(R Z2169 u122 122),Z3854,(R Z586 u28 28)⟩,⟨(R u86 Z927 86),Z2437,(R Z3968 u79 79),(R u86 Z927 86)⟩⟩,⟨⟨(R u65 Z63 65),(R u86 Z1543 86),Z3325,(R Z4122 u126 126)⟩,⟨Z469,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z3639,Z469⟩,⟨(R Z643 u5 5),Z2257,Z3879,(R Z643 u5 5)⟩,⟨Z1038,(R (R Z2563 u49 49) u58 58),Z3999,Z1038⟩⟩,⟨⟨(R u65 Z129 65),Z1727,Z3417,(R u65 Z129 65)⟩,⟨Z495,(R u37 Z1969 37),Z3692,Z495⟩,⟨Z780,(R u37 Z2278 37),Z3920,Z780⟩,⟨(R u21 Z1130 21),Z2663,(R Z4035 u96 96),(R u21 Z1130 21)⟩⟩,⟨⟨Z181,Z1762,Z3495,Z181⟩,⟨Z516,Z2050,Z3759,Z516⟩,⟨Z818,Z2354,Z3943,Z818⟩,⟨(R (R Z1314 u28 28) u58 58),(R u37 (R u21 Z2710 21) 37),(R Z4070 u96 96),(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1440,(R (R Z3102 u122 122) u123 123),Z4103⟩,⟨Z403,Z1866,Z3570,Z403⟩,⟨(R (R Z590 u28 28) u44 44),(R (R (R Z2217 u105 105) u111 111) u123 123),Z3859,(R (R Z590 u28 28) u44 44)⟩,⟨(R u115 (R u91 Z971 91) 115),(R (R Z2460 u44 44) u64 64),(R Z3972 u79 79),(R u115 (R u91 Z971 91) 115)⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1629 u28 28) u31 31) u64 64),Z3331,Z4130⟩,⟨Z473,(R u37 Z1908 37),Z3654,Z473⟩,⟨Z693,Z2261,Z3900,Z693⟩,⟨(R u21 Z1050 21),(R (R Z2589 u113 113) u122 122),Z4017,(R u21 Z1050 21)⟩⟩,⟨⟨Z150,Z1734,Z3428,Z150⟩,⟨Z499,Z2016,Z3713,Z499⟩,⟨Z785,Z2330,Z3926,Z785⟩,⟨Z1190,(R u115 Z2676 115),Z4039,Z1190⟩⟩,⟨⟨Z191,Z1796,Z3509,Z191⟩,⟨Z525,(R u120 Z2056 120),Z3764,Z525⟩,⟨(R u21 (R u1 Z836 1) 21),Z2373,Z3948,(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R Z1338 u89 89) u122 122),(R (R Z2777 u22 22) u56 56),(R (R Z4077 u96 96) u126 126),(R (R Z1338 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1504,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4108⟩,⟨(R u1 Z411 1),(R u37 Z1873 37),Z3615,(R u1 Z411 1)⟩,⟨Z602,(R (R (R Z2222 u105 105) u111 111) u123 123),Z3863,Z602⟩,⟨Z1001,(R (R Z2484 u111 111) u128 128),(R (R Z3979 u79 79) u126 126),Z1001⟩⟩,⟨⟨(R u1 Z102 1),(R u37 (R u1 Z1666 1) 37),Z3339,Z4138⟩,⟨Z479,(R u37 Z1913 37),Z3661,Z479⟩,⟨Z723,Z2265,Z3907,Z723⟩,⟨(R u86 (R u85 Z1103 85) 86),(R (R (R u115 (R Z2641 u113 113) 115) u119 119) u123 123),Z4022,(R u86 (R u85 Z1103 85) 86)⟩⟩,⟨⟨Z158,Z1750,Z3436,Z158⟩,⟨Z503,(R Z2034 u56 56),Z3735,Z503⟩,⟨Z791,Z2340,Z3930,Z791⟩,⟨(R u120 (R u86 Z1224 86) 120),(R u115 Z2681 115),Z4044,(R u120 (R u86 Z1224 86) 120)⟩⟩,⟨⟨(R u86 Z287 86),Z1809,Z3517,(R u86 Z287 86)⟩,⟨Z542,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3782,Z542⟩,⟨Z899,Z2383,Z3953,Z899⟩,⟨(R u95 (R u91 Z1373 91) 95),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z4082,(R u95 (R u91 Z1373 91) 95)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1513,Z3319,Z4115⟩,⟨Z459,(R u37 (R Z1888 u5 5) 37),Z3620,Z459⟩,⟨Z615,Z2253,Z3874,Z615⟩,⟨(R Z1014 u28 28),Z2541,Z3990,(R Z1014 u28 28)⟩⟩,⟨⟨(R u65 Z118 65),Z1712,Z3390,(R Z4146 u126 126)⟩,⟨Z488,(R u101 Z1938 101),Z3670,Z488⟩,⟨(R Z750 u31 31),Z2269,Z3915,(R Z750 u31 31)⟩,⟨(R u86 (R u85 Z1108 85) 86),(R (R (R u115 (R Z2646 u113 113) 115) u119 119) u123 123),Z4026,(R u86 (R u85 Z1108 85) 86)⟩⟩,⟨⟨Z175,Z1755,Z3456,Z175⟩,⟨Z507,Z2044,Z3752,Z507⟩,⟨Z796,Z2344,Z3937,Z796⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),(R u120 Z2686 120),(R Z4066 u96 96),(R (R (R Z1310 u25 25) u28 28) u58 58)⟩⟩,⟨⟨(R (R (R Z352 u69 69) u79 79) u87 87),Z1818,Z3545,(R (R (R Z352 u69 69) u79 79) u87 87)⟩,⟨(R u91 Z554 91),(R (R Z2164 u105 105) u122 122),Z3816,(R u91 Z554 91)⟩,⟨(R u86 Z922 86),Z2391,(R Z3961 u79 79),(R u86 Z922 86)⟩,⟨(R u91 Z1422 91),(R (R u120 Z2911 120) u128 128),Z4086,(R u91 Z1422 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u91 Z1430 91),(R (R (R Z3099 u122 122) u123 123) u128 128),Z4098⟩,⟨Z375,(R Z1844 u44 44),Z3566,Z375⟩,⟨(R Z587 u44 44),Z2170,Z3855,(R Z587 u44 44)⟩,⟨Z936,Z2450,(R Z3969 u79 79),Z936⟩⟩,⟨⟨(R u65 Z64 65),Z1620,Z3326,Z4124⟩,⟨Z470,Z1905,Z3641,Z470⟩,⟨(R (R (R (R Z668 u69 69) u79 79) u93 93) u109 109),Z2258,Z3881,(R (R (R (R Z668 u69 69) u79 79) u93 93) u109 109)⟩,⟨Z1039,(R (R Z2565 u49 49) u58 58),Z4001,Z1039⟩⟩,⟨⟨(R u65 Z130 65),Z1728,Z3418,(R u65 Z130 65)⟩,⟨Z496,(R u101 Z1985 101),Z3694,Z496⟩,⟨Z782,(R u37 Z2291 37),Z3922,Z782⟩,⟨(R u21 Z1132 21),Z2667,Z4036,(R u21 Z1132 21)⟩⟩,⟨⟨Z182,Z1765,Z3496,Z182⟩,⟨Z517,(R u120 Z2051 120),Z3760,Z517⟩,⟨Z821,Z2366,Z3944,Z821⟩,⟨Z1331,Z2753,(R Z4071 u96 96),Z1331⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1455 21),Z3178,Z4104⟩,⟨Z405,Z1867,Z3599,Z405⟩,⟨(R (R Z591 u28 28) u44 44),(R (R (R Z2219 u105 105) u111 111) u123 123),Z3860,(R (R Z591 u28 28) u44 44)⟩,⟨(R u115 (R u91 Z982 91) 115),(R (R Z2461 u44 44) u64 64),(R Z3973 u79 79),(R u115 (R u91 Z982 91) 115)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1631 u28 28) u31 31) u64 64),Z3333,(R Z4131 u126 126)⟩,⟨Z474,(R u37 Z1909 37),Z3656,Z474⟩,⟨Z697,Z2262,Z3901,Z697⟩,⟨(R u21 Z1052 21),(R (R Z2591 u113 113) u122 122),(R Z4019 u96 96),(R u21 Z1052 21)⟩⟩,⟨⟨Z151,Z1735,Z3432,Z151⟩,⟨Z500,Z2018,Z3716,Z500⟩,⟨Z787,Z2332,Z3927,Z787⟩,⟨Z1199,(R u120 (R u115 Z2678 115) 120),Z4040,Z1199⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),(R u115 Z1799 115),Z3510,(R (R Z270 u5 5) u22 22)⟩,⟨Z530,(R u120 Z2057 120),Z3776,Z530⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2376 u109 109) u126 126),Z3950,(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R Z1339 u89 89) u122 122),(R u120 Z2791 120),Z4079,(R (R Z1339 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1507,(R (R Z3184 u58 58) u64 64),Z4111⟩,⟨(R u65 Z434 65),(R u37 Z1879 37),Z3616,(R u65 Z434 65)⟩,⟨Z612,Z2250,Z3864,Z612⟩,⟨Z1002,(R (R Z2485 u111 111) u128 128),Z3981,Z1002⟩⟩,⟨⟨(R u1 Z103 1),(R u37 (R u1 Z1672 1) 37),Z3341,(R Z4139 u126 126)⟩,⟨Z480,(R u101 Z1932 101),Z3663,Z480⟩,⟨Z746,Z2266,Z3908,Z746⟩,⟨(R u86 (R u85 Z1104 85) 86),(R (R (R u115 (R Z2642 u113 113) 115) u119 119) u123 123),Z4023,(R u86 (R u85 Z1104 85) 86)⟩⟩,⟨⟨Z159,Z1752,Z3437,Z159⟩,⟨Z504,(R Z2035 u56 56),Z3745,Z504⟩,⟨Z793,Z2341,Z3931,Z793⟩,⟨(R u120 Z1227 120),(R u115 Z2682 115),Z4047,(R u120 Z1227 120)⟩⟩,⟨⟨Z288,(R u115 Z1810 115),Z3521,Z288⟩,⟨(R u91 Z546 91),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3783,(R u91 Z546 91)⟩,⟨(R Z904 u22 22),Z2386,Z3955,(R Z904 u22 22)⟩,⟨(R u91 Z1375 91),(R u120 (R Z2908 u119 119) 120),Z4083,(R u91 Z1375 91)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1516,Z3321,Z4116⟩,⟨Z460,(R u101 Z1889 101),Z3632,Z460⟩,⟨Z616,Z2254,Z3875,Z616⟩,⟨(R Z1015 u28 28),Z2554,Z3993,(R Z1015 u28 28)⟩⟩,⟨⟨(R u65 Z126 65),Z1723,Z3399,Z4156⟩,⟨Z489,(R u37 Z1959 37),Z3689,Z489⟩,⟨Z777,Z2271,(R Z3916 u126 126),Z777⟩,⟨(R u86 (R u85 Z1109 85) 86),Z2647,Z4028,(R u86 (R u85 Z1109 85) 86)⟩⟩,⟨⟨Z176,Z1756,Z3458,Z176⟩,⟨Z509,(R u120 Z2045 120),Z3755,Z509⟩,⟨Z797,Z2345,(R Z3938 u126 126),Z797⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),(R u120 Z2690 120),(R Z4067 u96 96),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩⟩,⟨⟨Z353,Z1825,Z3546,Z353⟩,⟨(R u91 Z558 91),(R (R Z2166 u105 105) u122 122),Z3817,(R u91 Z558 91)⟩,⟨Z923,(R Z2403 u63 63),(R Z3963 u79 79),Z923⟩,⟨(R u91 Z1423 91),(R u59 (R u57 Z3002 57) 59),Z4087,(R u91 Z1423 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1434,(R (R (R Z3100 u122 122) u123 123) u128 128),(R Z4099 u126 126)⟩,⟨Z401,Z1847,Z3568,Z401⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z2192 u41 41) u44 44),Z3856,(R (R Z588 u28 28) u44 44)⟩,⟨(R (R Z962 u27 27) u51 51),(R (R Z2456 u44 44) u64 64),(R Z3970 u79 79),(R (R Z962 u27 27) u51 51)⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1627 u28 28) u31 31),Z3327,Z4125⟩,⟨Z471,(R u37 Z1906 37),Z3645,Z471⟩,⟨(R (R (R (R Z670 u69 69) u79 79) u93 93) u109 109),Z2259,Z3895,(R (R (R (R Z670 u69 69) u79 79) u93 93) u109 109)⟩,⟨Z1040,(R Z2567 u58 58),Z4011,Z1040⟩⟩,⟨⟨Z141,Z1729,Z3422,Z141⟩,⟨Z497,(R u101 Z1997 101),Z3708,Z497⟩,⟨Z783,(R (R Z2299 u41 41) u61 61),Z3923,Z783⟩,⟨Z1182,(R u120 (R u115 Z2674 115) 120),Z4037,Z1182⟩⟩,⟨⟨Z183,Z1774,Z3500,Z183⟩,⟨Z519,(R u120 Z2053 120),Z3762,Z519⟩,⟨(R (R Z824 u79 79) u96 96),Z2368,(R Z3946 u96 96),(R (R Z824 u79 79) u96 96)⟩,⟨(R (R Z1336 u89 89) u122 122),Z2770,(R Z4073 u96 96),(R (R Z1336 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1500,(R (R (R Z3179 u58 58) u61 61) u64 64),Z4105⟩,⟨Z406,Z1869,Z3602,Z406⟩,⟨Z593,(R (R Z2220 u105 105) u123 123),Z3861,Z593⟩,⟨Z989,(R (R Z2482 u111 111) u128 128),(R Z3975 u79 79),Z989⟩⟩,⟨⟨(R u1 Z99 1),(R (R Z1632 u28 28) u64 64),Z3334,Z4133⟩,⟨Z475,(R u37 Z1910 37),Z3658,Z475⟩,⟨Z718,Z2263,Z3904,Z718⟩,⟨(R u21 Z1057 21),(R (R Z2592 u113 113) u122 122),Z4020,(R u21 Z1057 21)⟩⟩,⟨⟨Z155,Z1737,Z3433,Z155⟩,⟨Z501,Z2022,Z3718,Z501⟩,⟨Z789,Z2333,Z3928,Z789⟩,⟨(R (R Z1206 u22 22) u56 56),(R u120 (R u115 Z2679 115) 120),Z4041,(R (R Z1206 u22 22) u56 56)⟩⟩,⟨⟨(R (R Z272 u5 5) u22 22),Z1800,Z3512,(R (R Z272 u5 5) u22 22)⟩,⟨(R Z538 u27 27),Z2117,Z3778,(R Z538 u27 27)⟩,⟨Z883,(R (R Z2379 u109 109) u126 126),Z3951,Z883⟩,⟨(R Z1340 u122 122),(R u120 (R u86 Z2792 86) 120),Z4080,(R Z1340 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1510,Z3317,(R Z4112 u126 126)⟩,⟨(R u65 Z443 65),(R u37 Z1880 37),Z3618,(R u65 Z443 65)⟩,⟨Z613,Z2251,Z3866,Z613⟩,⟨(R Z1011 u28 28),(R (R Z2486 u111 111) u128 128),Z3983,(R Z1011 u28 28)⟩⟩,⟨⟨(R u65 Z115 65),(R u101 (R u65 Z1692 65) 101),Z3373,Z4142⟩,⟨Z484,(R u101 Z1933 101),Z3665,Z484⟩,⟨(R Z748 u31 31),Z2267,Z3909,(R Z748 u31 31)⟩,⟨(R u86 (R u85 Z1106 85) 86),(R (R u115 (R Z2644 u113 113) 115) u123 123),Z4024,(R u86 (R u85 Z1106 85) 86)⟩⟩,⟨⟨Z160,Z1753,Z3439,Z160⟩,⟨Z505,Z2042,Z3747,Z505⟩,⟨Z794,Z2342,Z3932,Z794⟩,⟨Z1288,(R u120 Z2684 120),(R Z4048 u126 126),Z1288⟩⟩,⟨⟨(R u86 Z289 86),(R u115 Z1811 115),Z3524,(R u86 Z289 86)⟩,⟨Z547,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3810,Z547⟩,⟨(R Z908 u22 22),Z2387,Z3958,(R Z908 u22 22)⟩,⟨(R u95 (R u91 Z1384 91) 95),(R (R u120 (R Z2909 u119 119) 120) u128 128),Z4084,(R u95 (R u91 Z1384 91) 95)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1519,Z3322,Z4118⟩,⟨Z462,(R u101 Z1890 101),Z3633,Z462⟩,⟨Z617,Z2255,Z3876,Z617⟩,⟨Z1036,Z2560,Z3995,Z1036⟩⟩,⟨⟨(R u65 Z127 65),Z1724,Z3412,(R Z4158 u126 126)⟩,⟨Z491,(R u37 Z1960 37),Z3690,Z491⟩,⟨Z778,Z2273,Z3918,Z778⟩,⟨(R u86 (R u85 Z1111 85) 86),Z2661,Z4031,(R u86 (R u85 Z1111 85) 86)⟩⟩,⟨⟨Z178,Z1758,Z3467,Z178⟩,⟨Z512,(R u120 Z2047 120),Z3756,Z512⟩,⟨Z814,Z2346,(R Z3940 u79 79),Z814⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R u120 Z2691 120),(R Z4068 u96 96),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩⟩,⟨⟨Z369,(R Z1839 u44 44),Z3548,Z369⟩,⟨(R Z560 u79 79),(R (R Z2167 u105 105) u122 122),Z3823,(R Z560 u79 79)⟩,⟨Z924,(R Z2408 u63 63),(R Z3964 u79 79),Z924⟩,⟨(R u91 Z1424 91),(R (R u59 (R (R Z3024 u27 27) u51 51) 59) u63 63),Z4088,(R u91 Z1424 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
