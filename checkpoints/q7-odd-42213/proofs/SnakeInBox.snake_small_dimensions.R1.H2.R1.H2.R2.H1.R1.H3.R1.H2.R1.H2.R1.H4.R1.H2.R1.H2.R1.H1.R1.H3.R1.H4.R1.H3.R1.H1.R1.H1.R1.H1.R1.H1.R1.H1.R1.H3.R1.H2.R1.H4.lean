import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2732746 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033720928) (lf 57349) (lf 57349)) (lf 876589) (lf 14832836757) (lf 1711436586065690684)) (node (node (lf 92919001391241) (lf 16643981384) (lf 92919001391241) (lf 92919001391241)) (lf 12550840499) (lf 15101305037) (lf 3277079)) (node (lf 5838675991) (lf 139100905971885) (lf 129757741859012) (lf 3277139)) (node (lf 10551960982613777367054) (lf 745539) (lf 140203773452463) (lf 138548129792016))) (node (node (node (lf 873787397950718084) (lf 13087604776) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315267629) (lf 119311441649815) (lf 1720444884831944766)) (node (node (lf 7674638247921714299016) (lf 138553498501216) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 103915996881045) (lf 69825498701911) (lf 3522847)) (node (lf 1261021641035644936) (lf 8523341871) (lf 1108016365720617126) (lf 3440993)) (node (lf 29140078370853) (lf 7315628109) (lf 811091) (lf 15771828248))) (node (node (node (lf 1105927) (lf 125356405981236) (lf 1105927) (lf 1105927)) (lf 7449485359) (lf 16711884953) (lf 17249067233)) (node (node (lf 29138736029715) (lf 16913358972) (lf 29138736029715) (lf 29138736029715)) (lf 101716906541208) (lf 140202833862863) (lf 3375413)) (node (lf 50029859676187) (lf 1614019) (lf 1007723) (lf 3391859)) (node (lf 8412526037914533249156) (lf 14027448519) (lf 16712130791) (lf 10469859356))) (node (node (node (lf 1122313) (lf 15436636262) (lf 1122313) (lf 1122313)) (lf 3288703017) (lf 16846119067) (lf 3449251)) (node (lf 10268876933) (lf 4094124061) (lf 123710025113761) (lf 3473729)) (node (lf 10478164998020038606868) (lf 127008023109831) (lf 139104127590605) (lf 3506557)) (node (lf 26940786663461) (lf 14027432081) (lf 2056315) (lf 1925150)))) (node (node (node (node (lf 548871) (lf 15436374118) (lf 548871) (lf 548871)) (lf 1417379) (lf 120960776290452) (lf 141304224653501)) (node (node (lf 112710479126669) (lf 125358687682646) (lf 112710479126669) (lf 112710479126669)) (lf 1482805) (lf 123709890863261) (lf 3473689)) (node (lf 2080563207) (lf 1135011022429847708) (lf 129757741613220) (lf 3473751)) (node (lf 123705863905425) (lf 1794253) (lf 16040960209) (lf 10200834072))) (node (node (node (lf 2483101701) (lf 125355600674856) (lf 2483101701) (lf 2483101701)) (lf 11879686309) (lf 9076798002144061571222) (lf 141304358887647)) (node (node (lf 1543675923) (lf 15772450916) (lf 1543675923) (lf 1543675923)) (lf 846776247694688404) (lf 69825498701855) (lf 3211559)) (node (lf 153933305790472) (lf 17047216302) (lf 6913040425) (lf 3391845)) (node (lf 55528894275589) (lf 14832738501) (lf 2056439) (lf 10469228572))) (node (node (node (lf 4764803079) (lf 136351522422836) (lf 4764803079) (lf 4764803079)) (lf 11879702695) (lf 6376104027) (lf 17249018081)) (node (node (lf 29138736029701) (lf 139654620758136) (lf 29138736029701) (lf 29138736029701)) (lf 8254873627) (lf 1144037465621479630) (lf 3522869)) (node (lf 120407060603027) (lf 1613893) (lf 2056427) (lf 3408249)) (node (lf 2751782919) (lf 16040714439) (lf 16577781975) (lf 139648446742556))) (node (node (node (lf 40133315338245) (lf 16643981379) (lf 40133315338245) (lf 40133315338245)) (lf 11879702697) (lf 53332555816989) (lf 3383707)) (node (lf 12147990677) (lf 4094074909) (lf 9445746397716005191840) (lf 3227975)) (node (lf 103914654638235) (lf 963883583311200390) (lf 1957999) (lf 3408255)) (node (lf 101716168335525) (lf 5839151123) (lf 8523833435) (lf 11274616867)))) (node (node (node (node (lf 1204357) (lf 16643981347) (lf 1204357) (lf 1204357)) (lf 1532079) (lf 1761367) (lf 1153060609606910140)) (node (node (lf 113811198697607) (lf 136353804124246) (lf 113811198697607) (lf 113811198697607)) (lf 1387141674136010772) (lf 16980353181) (lf 3277083)) (node (lf 84023517438318590189256710) (lf 8523341883) (lf 61029808136231) (lf 3178845)) (node (lf 319523) (lf 1925327) (lf 140753462198480) (lf 10201096216))) (node (node (node (lf 11074084997) (lf 136350717116456) (lf 11074084997) (lf 11074084997)) (lf 11611185293) (lf 15101272279) (lf 9445881521099197104318)) (node (node (lf 12013707411) (lf 15435915366) (lf 12013707411) (lf 12013707411)) (lf 170428463464470) (lf 69825364418639) (lf 3195179)) (node (lf 101715631349909) (lf 175926021685296) (lf 8121000009) (lf 3342701)) (node (lf 99517145063557) (lf 1695823) (lf 2056419) (lf 98966515908636))) (node (node (node (lf 2617434119) (lf 1597512) (lf 2617434119) (lf 2617434119)) (lf 11745419407) (lf 14967087323) (lf 3195139)) (node (lf 10182836931262867980292) (lf 16845873339) (lf 1585320401457348688) (lf 3473719)) (node (lf 981886983818403986) (lf 1026932878448541828) (lf 68726792233005) (lf 3539321)) (node (lf 88859811084653856798556166) (lf 53331750412361) (lf 141303956299961) (lf 12080021534))) (node (node (node (lf 40134926082057) (lf 17046683715) (lf 40134926082057) (lf 40134926082057)) (lf 11879653521) (lf 68725987057693) (lf 3293455)) (node (lf 17044108140563) (lf 8389107741) (lf 1859683) (lf 3457353)) (node (lf 121508719730843) (lf 44535120453641) (lf 13503516619794991923246) (lf 83572547584016)) (node (lf 6789194545579406164104) (lf 1728659) (lf 16980599003) (lf 548899)))) (node (node (node (node (lf 1335431) (lf 17046683683) (lf 1335431) (lf 1335431)) (lf 1053944579064430754) (lf 1540282755446259734) (lf 2089087)) (node (node (lf 44533509398537) (lf 126458870415456) (lf 44533509398537) (lf 44533509398537)) (lf 103915996995749) (lf 53332690034775) (lf 3490077)) (node (lf 117657945956498) (lf 4228243487) (lf 1108016365720846534) (lf 3211615)) (node (lf 1368227) (lf 6241787981) (lf 140753461969072) (lf 123155503644696))) (node (node (node (lf 11074183301) (lf 13087703092) (lf 11074183301) (lf 11074183301)) (lf 1433647) (lf 123709622509721) (lf 17249067261)) (node (node (lf 14161240211) (lf 139653412798566) (lf 14161240211) (lf 14161240211)) (lf 101716973658265) (lf 123710025195735) (lf 3326251)) (node (lf 7969822190145161576584) (lf 565315) (lf 1925227) (lf 3309935)) (node (lf 125906229436549) (lf 5436465167) (lf 1859763) (lf 117658213859356))) (node (node (node (lf 13355786375) (lf 15033983072) (lf 13355786375) (lf 13355786375)) (lf 8781505959783715618958) (lf 14967070931) (lf 3293443)) (node (lf 12147925139) (lf 16845856923) (lf 193520556802128) (lf 3350935)) (node (lf 51129237069845) (lf 47833655336967) (lf 15906676941) (lf 3375485)) (node (lf 127005338427527) (lf 53331750363153) (lf 140754200477880) (lf 14362001438))) (node (node (node (lf 92919001325703) (lf 15301640264) (lf 92919001325703) (lf 92919001325703)) (lf 3959857203) (lf 15101305051) (lf 3277077)) (node (lf 2080579607) (lf 103916399665309) (lf 1876069) (lf 3244363)) (node (lf 8117414157133615890572) (lf 12101424440460528091144) (lf 17114718415) (lf 9664225296)) (node (lf 828759099802173576) (lf 14564352197) (lf 16846119099) (lf 1335368))))) (node (node (node (node (node (lf 155653) (lf 15301640227) (lf 155653) (lf 155653)) (lf 385059) (lf 14564237461) (lf 1711436586065559612)) (node (node (lf 15944059559941) (lf 16912449608) (lf 15944059559941) (lf 15944059559941)) (lf 12148170899) (lf 16980386013) (lf 3375385)) (node (lf 2080563219) (lf 139100905971869) (lf 129757741858980) (lf 3359063)) (node (lf 88521223381137) (lf 12175328519692063703106) (lf 131407143362735) (lf 139647641436176))) (node (node (node (lf 1089541) (lf 11274879016) (lf 1089541) (lf 1089541)) (lf 7315234853) (lf 135804250415255) (lf 1720444884026638398)) (node (node (lf 7674638256168252850312) (lf 139653010145376) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 846777897163571364) (lf 53332690001951) (lf 3178789)) (node (lf 1261021641035644936) (lf 8523341855) (lf 9076870067985174806694) (lf 3490145)) (node (lf 29139809902597) (lf 14027432133) (lf 811059) (lf 136349643374616))) (node (node (node (lf 1006706695) (lf 126455917625396) (lf 1006706695) (lf 1006706695)) (lf 4228243495) (lf 136904298930329) (lf 17249050873)) (node (node (lf 29139004465171) (lf 17046683755) (lf 29139004465171) (lf 29139004465171)) (lf 136351858458792) (lf 140202699612375) (lf 3391797)) (node (lf 10404369013426366930962) (lf 1630403) (lf 1941739) (lf 3506547)) (node (lf 8412526040113556504708) (lf 14966989007) (lf 16712130775) (lf 15771861020))) (node (node (node (lf 13745036271623) (lf 876611) (lf 13745036271623) (lf 13745036271623)) (lf 3288702993) (lf 9224371956933029675162) (lf 3457285)) (node (lf 12147957909) (lf 8389107771) (lf 123709622460577) (lf 3506497)) (node (lf 10478164998020038557708) (lf 118211393151111) (lf 139104127590573) (lf 3539325)) (node (lf 26940786663433) (lf 15101206673) (lf 8523849851) (lf 16643981342)))) (node (node (node (node (lf 548883) (lf 876579) (lf 548883) (lf 548883)) (lf 1532077) (lf 118761350267028) (lf 141304224522429)) (node (node (lf 1171471) (lf 126458199326806) (lf 1171471) (lf 1171471)) (lf 1387141674136125476) (lf 139103322218653) (lf 3490073)) (node (lf 47830836371463) (lf 1564735) (lf 1892455) (lf 3490135)) (node (lf 88521156264080) (lf 1925325) (lf 17248936113) (lf 10939990040))) (node (node (node (lf 2483200005) (lf 126455112319016) (lf 2483200005) (lf 2483200005)) (lf 12685025453) (lf 9076770979996205891734) (lf 9445881521099734106334)) (node (node (lf 1812111379) (lf 136354743648356) (lf 1812111379) (lf 1812111379)) (lf 846777897163456660) (lf 69825364451415) (lf 3227943)) (node (lf 153933305774088) (lf 175926021685296) (lf 8121016393) (lf 3457383)) (node (lf 88255274378863047984037892) (lf 15906480325) (lf 2023651) (lf 10469269532))) (node (node (node (lf 1543626759) (lf 138550545711156) (lf 1543626759) (lf 1543626759)) (lf 12819243183) (lf 6241869851) (lf 1157564759124410592)) (node (node (lf 29139004465157) (lf 139654889193596) (lf 29139004465157) (lf 29139004465157)) (lf 12819341499) (lf 1144036915530088654) (lf 3359031)) (node (lf 102265051635858) (lf 15369609413) (lf 1941613) (lf 3424633)) (node (lf 6912548903) (lf 16040845519) (lf 2039929) (lf 286750))) (node (node (node (lf 22541666164741) (lf 16644595832) (lf 22541666164741) (lf 22541666164741)) (lf 11879702673) (lf 68725718605853) (lf 3211529)) (node (lf 12147925125) (lf 8389107765) (lf 9445746397716005126304) (lf 3260743)) (node (lf 121506840682651) (lf 1035941177349128326) (lf 69826438291535) (lf 3441023)) (node (lf 92919941079177) (lf 12470404365078690807826) (lf 8523833403) (lf 11275624488)))) (node (node (node (node (lf 1335429) (lf 16644333688) (lf 1335429) (lf 1335429)) (lf 1925295) (lf 1540282755446358086) (lf 1153060609606779068)) (node (node (lf 95667176464518) (lf 138552827412566) (lf 95667176464518) (lf 95667176464518)) (lf 103916265447603) (lf 139103053652125) (lf 3293467)) (node (lf 118207768879251) (lf 516143) (lf 13208364209366475784230) (lf 3277149)) (node (lf 417827) (lf 1794243) (lf 140753462198448) (lf 13087473688))) (node (node (node (lf 13221568645) (lf 138549740404776) (lf 13221568645) (lf 13221568645)) (lf 15906218149) (lf 16711885015) (lf 9445881518900173848766)) (node (node (lf 10403111059) (lf 15772467302) (lf 10403111059) (lf 10403111059)) (lf 170427658059798) (lf 69825364418591) (lf 3244331)) (node (lf 7969714099905612644488) (lf 21475344432) (lf 8120999977) (lf 3211631)) (node (lf 125906229469349) (lf 5436465223) (lf 2056403) (lf 10469531676))) (node (node (node (lf 4765048839) (lf 14362001475) (lf 4765048839) (lf 4765048839)) (lf 16040452263) (lf 14832853203) (lf 3227907)) (node (lf 99516071190675) (lf 12819325083) (lf 193520556818524) (lf 3506487)) (node (lf 119859250946194) (lf 1630279) (lf 13429720636300764741676) (lf 3187075)) (node (lf 96218610196615) (lf 44535523123217) (lf 136905775325369) (lf 548894))) (node (node (node (lf 79791760605864921497911300) (lf 17047249022) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 797232803100295312) (lf 68725718491165) (lf 3457297)) (node (lf 1677910035) (lf 68723570810925) (lf 6913040483) (lf 3490121)) (node (lf 103914654638229) (lf 4899528713) (lf 17114718439) (lf 9663922192)) (node (lf 828759099802173604) (lf 14698602707) (lf 16980598971) (lf 1335363)))) (node (node (node (node (lf 1597575) (lf 17046986878) (lf 1597575) (lf 1597575)) (lf 1417261) (lf 12617996332616565440534) (lf 69826438225983)) (node (node (lf 10035389073414974177288) (lf 15033262176) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 103916265447589) (lf 69825498701915) (lf 3522845)) (node (lf 117657945956486) (lf 8523341871) (lf 1108016365720846502) (lf 3318163)) (node (lf 1466531) (lf 7315529805) (lf 140753327751344) (lf 125354526933016))) (node (node (node (lf 13221666949) (lf 12080185396) (lf 13221666949) (lf 13221666949)) (lf 3288719399) (lf 136903762043033) (lf 141304359002337)) (node (node (lf 7748434236364146507923) (lf 16643981419) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 136901614280873) (lf 140202833862875) (lf 3178801)) (node (lf 7969822190145161560200) (lf 581699) (lf 893035) (lf 3342703)) (node (lf 6641602578041397330052) (lf 6375989319) (lf 1728691) (lf 123155772080156))) (node (node (node (lf 11208417415) (lf 15301640259) (lf 11208417415) (lf 11208417415)) (lf 1450033) (lf 16846151899) (lf 3326211)) (node (lf 99516339658901) (lf 9224227824150620029082) (lf 141302345490653) (lf 3375425)) (node (lf 51131384569877) (lf 56630687948871) (lf 15906676909) (lf 3391869)) (node (lf 783718705347707014) (lf 15101206735) (lf 1153058410315055288) (lf 15033171998))) (node (node (node (lf 84122371432581) (lf 15435874376) (lf 84122371432581) (lf 84122371432581)) (lf 3557187603) (lf 139103322218715) (lf 3293461)) (node (lf 47830836387863) (lf 139100906021045) (lf 13134568224772871192612) (lf 3260747)) (node (lf 10551816850382935736334) (lf 647245) (lf 17114718383) (lf 13087408144)) (node (lf 828759099802157192) (lf 14832787653) (lf 9372081034554964132026) (lf 14362001443))))) (node (node (node (node (node (lf 548869) (lf 15302156388) (lf 548869) (lf 548869)) (lf 10994736881380318609442) (lf 14832672917) (lf 1711436585126035516)) (node (node (lf 9887797121270329483268) (lf 17046683720) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12550824083) (lf 15101304989) (lf 3408153)) (node (lf 47830836371475) (lf 139100905906333) (lf 125909249589412) (lf 3408215)) (node (lf 123705863938201) (lf 1695949) (lf 9372022478413690945710) (lf 85772107743256))) (node (node (node (lf 872488965) (lf 117659019165736) (lf 872488965) (lf 872488965)) (lf 7315365933) (lf 9076798002144061571270) (lf 14093884496544365527102)) (node (node (lf 7674638256168252833928) (lf 126459138850916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 846777897163571348) (lf 69825498701903) (lf 3227941)) (node (lf 153933305790484) (lf 12819316910) (lf 8121016421) (lf 3514795)) (node (lf 55528894308389) (lf 14832771277) (lf 679987) (lf 138548666662936))) (node (node (node (lf 1543577607) (lf 12080472116) (lf 1543577607) (lf 1543577607)) (lf 3154436111) (lf 1117015867454570648) (lf 141304224751841)) (node (node (lf 15944596496389) (lf 17047576702) (lf 15944596496389) (lf 15944596496389)) (lf 136351858360472) (lf 140202699579599) (lf 3424565)) (node (lf 10404369013426501148690) (lf 1728707) (lf 1958123) (lf 3252619)) (node (lf 1368103) (lf 16040730831) (lf 17114783975) (lf 136349911810076))) (node (node (node (lf 22541666164743) (lf 1925187) (lf 22541666164743) (lf 22541666164743)) (lf 3288670225) (lf 1810525) (lf 3514795)) (node (lf 99516339626117) (lf 68723570860085) (lf 9445746397716005191888) (lf 3522881)) (node (lf 88521223397525) (lf 127007486173319) (lf 130307497500845) (lf 3359103)) (node (lf 3288670247) (lf 1728595) (lf 8389615707) (lf 16912449566)))) (node (node (node (node (lf 9518817198302440767492) (lf 1335403) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925293) (lf 120960373522580) (lf 139104127525053)) (node (node (lf 43432789811215) (lf 14362173526) (lf 43432789811215) (lf 43432789811215)) (lf 1387141674136125460) (lf 16980353229) (lf 3522841)) (node (lf 5838725143) (lf 516155) (lf 7449927719) (lf 3539287)) (node (lf 123156108116112) (lf 1695939) (lf 17248919761) (lf 92369177608216))) (node (node (node (lf 78582687194285503361908741) (lf 11275165736) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 15906250925) (lf 9076798002144061472918) (lf 9445881521099734106302)) (node (node (lf 10134659219) (lf 138553766936676) (lf 10134659219) (lf 10134659219)) (lf 1396149972701069334) (lf 52232909938719) (lf 3309863)) (node (lf 101715094462613) (lf 175926021685296) (lf 8121016361) (lf 3178861)) (node (lf 99517413531813) (lf 13758931085) (lf 2023635) (lf 10940022812))) (node (node (node (lf 2617368583) (lf 139650057355316) (lf 2617368583) (lf 2617368583)) (lf 16040468655) (lf 8255135771) (lf 3162371)) (node (lf 10182728842672787832836) (lf 12685107379) (lf 1843297) (lf 3408183)) (node (lf 119857237680274) (lf 13758931077) (lf 68726792429645) (lf 3449251)) (node (lf 6912598055) (lf 8781650092566125265038) (lf 3080313) (lf 1335326))) (node (node (node (lf 40133852209157) (lf 16912449603) (lf 40133852209157) (lf 40133852209157)) (lf 11879686313) (lf 68725987057741) (lf 3293453)) (node (lf 6641530511650192507012) (lf 4094009373) (lf 9445746397715736690848) (lf 3342663)) (node (lf 103914386186389) (lf 1035945575395639430) (lf 69826438291503) (lf 3506559)) (node (lf 101716705222823) (lf 1761491) (lf 114248139091603012690067514) (lf 12080021539)))) (node (node (node (node (lf 1597573) (lf 16912449571) (lf 1597573) (lf 1597573)) (lf 1532067) (lf 1540282755446358038) (lf 1139548160517701820)) (node (node (lf 26939175854089) (lf 139652339056726) (lf 26939175854089) (lf 26939175854089)) (lf 101716973740197) (lf 9298167940976811278492) (lf 3391773)) (node (lf 118207768879239) (lf 516127) (lf 127008828350631) (lf 3293533)) (node (lf 811043) (lf 1053962173398220994) (lf 130857723101360) (lf 10201137176))) (node (node (node (lf 11074117765) (lf 139649252048936) (lf 11074117765) (lf 11074117765)) (lf 15906349229) (lf 14564384921) (lf 9408965512754617893054)) (node (node (lf 12013723795) (lf 136354877866086) (lf 12013723795) (lf 12013723795)) (lf 170428463366166) (lf 69825364353055) (lf 3260715)) (node (lf 7969822190145161576596) (lf 21475328048) (lf 6778593321) (lf 3244399)) (node (lf 125905424130181) (lf 6376005711) (lf 2056371) (lf 13087506460))) (node (node (node (lf 10134560903) (lf 14362894422) (lf 10134560903) (lf 10134560903)) (lf 12819226767) (lf 16846135515) (lf 3252619)) (node (lf 10268876947) (lf 16845889723) (lf 1585320401457348688) (lf 3522871)) (node (lf 1286173) (lf 47834058006599) (lf 13429788191944845393964) (lf 3219847)) (node (lf 127005338443943) (lf 53331750395977) (lf 141303956054201) (lf 1597470))) (node (node (node (lf 84122371432583) (lf 14362001480) (lf 84122371432583) (lf 84122371432583)) (lf 1466419) (lf 12839366271999406604316) (lf 3522833)) (node (lf 47830433718291) (lf 68723570810909) (lf 15504023779) (lf 3162443)) (node (lf 121508719763613) (lf 5436416069) (lf 16040911055) (lf 10939924496)) (node (lf 792726454291169416) (lf 14430134419) (lf 17114816731) (lf 1597603)))) (node (node (node (node (lf 1335443) (lf 98967321215016) (lf 1335443) (lf 1335443)) (lf 3288703013) (lf 122610110881991) (lf 1720444884832075870)) (node (node (lf 10035389090457605734408) (lf 15772418144) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 103916265447573) (lf 53332690034719) (lf 3359007)) (node (lf 1253401) (lf 8523341855) (lf 1071983720075411622) (lf 3375457)) (node (lf 1859747) (lf 5436448781) (lf 1007699) (lf 126454038577176))) (node (node (node (lf 13221798021) (lf 117659824472116) (lf 13221798021) (lf 13221798021)) (lf 4228259887) (lf 16711950553) (lf 17249067257)) (node (node (lf 1220629) (lf 16644923512) (lf 1220629) (lf 1220629)) (lf 136901614280857) (lf 123710025162959) (lf 3211569)) (node (lf 1269787) (lf 680003) (lf 909419) (lf 3482023)) (node (lf 8412526040113757855906) (lf 7449731143) (lf 1126035161941164210) (lf 125354795368476))) (node (node (node (lf 13355901063) (lf 15302418532) (lf 13355901063) (lf 13355901063)) (lf 3288719401) (lf 14967070875) (lf 3350935)) (node (lf 10537345173) (lf 1548349) (lf 123710025179345) (lf 3408193)) (node (lf 51131384569869) (lf 56630687883271) (lf 16980484301) (lf 3416479)) (node (lf 1035923583015338118) (lf 14027448465) (lf 136905708208312) (lf 15301640222))) (node (node (node (lf 92918464454789) (lf 876616) (lf 92918464454789) (lf 92918464454789)) (lf 483379) (lf 16980353243) (lf 3211543)) (node (lf 1677910023) (lf 139100906021021) (lf 125909316706469) (lf 3293515)) (node (lf 10551960982613777399830) (lf 630851) (lf 16040714415) (lf 126453501706256)) (node (lf 385069) (lf 14161584277) (lf 2072701) (lf 14362632278))))) (node (node (node (node (node (lf 155655) (lf 15435874339) (lf 155655) (lf 155655)) (lf 1433773) (lf 120960776290500) (lf 141304224653533)) (node (node (lf 86321394720901) (lf 123159664394326) (lf 86321394720901) (lf 86321394720901)) (lf 837768498751226002) (lf 139103322218701) (lf 3424537)) (node (lf 5838659603) (lf 851282596235411612) (lf 1062975421309026468) (lf 3424599)) (node (lf 123705863938193) (lf 1679555) (lf 17248936173) (lf 10200793112))) (node (node (node (lf 1409359877) (lf 123156577386536) (lf 1409359877) (lf 1409359877)) (lf 7315234829) (lf 8191327264458147414166) (lf 141304358985951)) (node (node (lf 1204243) (lf 15301697636) (lf 1204243) (lf 1204243)) (lf 828761849185206420) (lf 53332689936415) (lf 3309861)) (node (lf 1261021641035644936) (lf 17047216314) (lf 6913040457) (lf 3539297)) (node (lf 55528894341157) (lf 15906513101) (lf 1666398938913718322) (lf 139648178307096))) (node (node (node (lf 2617319431) (lf 15772057652) (lf 2617319431) (lf 2617319431)) (lf 7449468967) (lf 1794139) (lf 17249050849)) (node (node (lf 29139004497941) (lf 138555109113976) (lf 29139004497941) (lf 29139004497941)) (lf 8254890043) (lf 1008928926708973774) (lf 3506485)) (node (lf 102814874558611) (lf 1859779) (lf 1925347) (lf 3375481)) (node (lf 3154452519) (lf 14966972615) (lf 17114783959) (lf 138548935098396))) (node (node (node (lf 40133852209159) (lf 1597547) (lf 40133852209159) (lf 40133852209159)) (lf 11215841098488869093392) (lf 68725987057755) (lf 3547567)) (node (lf 10537312389) (lf 4094074925) (lf 8302034753247350751392) (lf 3547567)) (node (lf 88521223397517) (lf 127008023044231) (lf 9298226494919463764140) (lf 3383707)) (node (lf 3288670217) (lf 6107619411) (lf 8389615675) (lf 17046683678)))) (node (node (node (node (lf 1106053) (lf 1925283) (lf 1106053) (lf 1106053)) (lf 1433763) (lf 120960776175764) (lf 1153060609606910172)) (node (node (lf 9961593105863934074886) (lf 15772336214) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1387137825643986964) (lf 14832738461) (lf 3244315)) (node (lf 5838659591) (lf 4228341791) (lf 6912794663) (lf 3490139)) (node (lf 303139) (lf 1794255) (lf 17248919729) (lf 98966247473176))) (node (node (node (lf 10000343173) (lf 15771959336) (lf 10000343173) (lf 10000343173)) (lf 12684992677) (lf 9076798001593970114710) (lf 9445881521099733975230)) (node (node (lf 10403094675) (lf 139653278580836) (lf 10403094675) (lf 10403094675)) (lf 170428463464486) (lf 69825364451359) (lf 3162411)) (node (lf 101715631349911) (lf 21475344444) (lf 6912811049) (lf 3309933)) (node (lf 125905692598437) (lf 15906611405) (lf 2023603) (lf 92369446043676))) (node (node (node (lf 4764852231) (lf 589891) (lf 4764852231) (lf 4764852231)) (lf 12819226791) (lf 104576584825608357357961242) (lf 3187075)) (node (lf 10182836929063844724740) (lf 12685107355) (lf 53332690051153) (lf 3424567)) (node (lf 119859250954395) (lf 15369543813) (lf 68726792429613) (lf 3506553)) (node (lf 6912532487) (lf 1712209) (lf 141303956299993) (lf 11274616862))) (node (node (node (lf 40133852274697) (lf 16913031292) (lf 40133852274697) (lf 40133852274697)) (lf 11879686289) (lf 53332555702301) (lf 3211535)) (node (lf 1237015) (lf 8389107757) (lf 9445746396616225063072) (lf 3424585)) (node (lf 121506572230797) (lf 5436416071) (lf 69826438094895) (lf 3539327)) (node (lf 97318121808009) (lf 1794259) (lf 17114833147) (lf 12080930868)))) (node (node (node (node (lf 1204359) (lf 16912769148) (lf 1204359) (lf 1204359)) (lf 1925307) (lf 1540278906820018198) (lf 1153060608667254972)) (node (node (lf 44533509398543) (lf 125359358771296) (lf 44533509398543) (lf 44533509398543)) (lf 101716973740181) (lf 1826911) (lf 3440925)) (node (lf 83573018345606) (lf 1040447) (lf 131407143297191) (lf 3342685)) (node (lf 1351843) (lf 1679437) (lf 1153052362329948336) (lf 117657945423896))) (node (node (node (lf 13221601413) (lf 12080144436) (lf 13221601413) (lf 13221601413)) (lf 8707709976289488437388) (lf 136904298930391) (lf 141304359002361)) (node (node (lf 12013756563) (lf 138553901154406) (lf 12013756563) (lf 12013756563)) (lf 1396149972701069334) (lf 105784551419033653416149022) (lf 3309867)) (node (lf 7969822186296669536392) (lf 1597507) (lf 8120770601) (lf 3285391)) (node (lf 125906229502117) (lf 7449747535) (lf 1859795) (lf 10469572636))) (node (node (node (lf 11208302727) (lf 15033172035) (lf 11208302727) (lf 11208302727)) (lf 16040583343) (lf 14832853147) (lf 3260675)) (node (lf 10537312403) (lf 12550824091) (lf 193520556818512) (lf 3277117)) (node (lf 33537051025429) (lf 56630687899719) (lf 16980484325) (lf 3277179)) (node (lf 127004935774343) (lf 53331750395921) (lf 140754200477912) (lf 589854))) (node (node (node (lf 92918464454791) (lf 15033172040) (lf 92918464454791) (lf 92918464454791)) (lf 434227) (lf 12839492372788972978204) (lf 3178773)) (node (lf 17044108140551) (lf 95509714816837451367415836) (lf 8634112179769926238370) (lf 3195211)) (node (lf 8117414155484147122316) (lf 5436416009) (lf 16040911023) (lf 92368640737296)) (node (lf 828755251310133384) (lf 14698569875) (lf 17114816699) (lf 589859)))) (node (node (node (node (lf 1597587) (lf 11274838056) (lf 1597587) (lf 1597587)) (lf 4094042157) (lf 135804250415303) (lf 1720444884832075838)) (node (node (lf 7674566190327676371080) (lf 136354475212896) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 101716973625493) (lf 53332690001999) (lf 3490079)) (node (lf 13745439023113) (lf 69823216705567) (lf 1108012517094375590) (lf 3408225)) (node (lf 1351717) (lf 6241755205) (lf 1007667) (lf 10201423896))) (node (node (node (lf 7231862348606289805445) (lf 123157382692916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288719375) (lf 15101272217) (lf 141304358969569)) (node (node (lf 15944596496403) (lf 16912449643) (lf 15944596496403) (lf 15944596496403)) (lf 136901614182553) (lf 140202833862871) (lf 3326257)) (node (lf 32437673631771) (lf 811075) (lf 876643) (lf 3359091)) (node (lf 8412490009117514285188) (lf 7449862223) (lf 17114800375) (lf 126454307012636))) (node (node (node (lf 13356032135) (lf 15435874371) (lf 13356032135) (lf 13356032135)) (lf 3288719377) (lf 14698569883) (lf 3416479)) (node (lf 99516071190661) (lf 4094124085) (lf 141302345490641) (lf 3440961)) (node (lf 10478164980977407000588) (lf 98531217785703672605851654) (lf 16980484269) (lf 3441021)) (node (lf 1384489) (lf 15101206733) (lf 140754200232120) (lf 15435874334))) (node (node (node (lf 92919001325701) (lf 1925192) (lf 92919001325701) (lf 92919001325701)) (lf 417811) (lf 14832853149) (lf 3227927)) (node (lf 47830433718279) (lf 103915996946589) (lf 130307497435301) (lf 3342667)) (node (lf 10551960982613777399822) (lf 647235) (lf 140203773452495) (lf 136349106503696)) (node (lf 483373) (lf 14832836805) (lf 1711436586065690716) (lf 15033172003))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcba2f6c5410bd9 0xd5c20948cd862a 0xd6c24f8412919f 0x185424887c491a3) (w 0x1c82469c2dd05d2 0x134c46ac6870e9a 0x6c415548d7824a 0x178c31040e581ca)) (q (w 0x188246dc32311b3 0x1d7439448dd8b3a 0x19a438184188e53 0x238609488df8d06) (w 0x128c20c48e38946 0x171c262842491cb 0x23a63b3870291cf 0x1a0c475c7670d95))) (q (q (w 0x9dc09282b111db 0x23c625488da91df 0x1c7c479c75d0eb5 0x16bc2dc851a91eb) (w 0x23e6080812491ef 0x18aa47dc3250c61 0xd4247ec5ad0b66 0x101c20485570076)) (q (w 0x23fe1f785f10c1e 0x5960b280af0295 0x1a0a480c2cf02a5 0xac2481c41511d2) (w 0x1b4c482c6210b3e 0x1c2c33086650ed6 0x169420a49078e0e 0xec06b80209213)))) (q (q (q (w 0x1022485c4070812 0x243e307890d8b66 0x434488c2770561 0x24562f7860e9227) (w 0xdaa48bc5c70851 0x246621384290b92 0x1d6448dc7670ec9 0x247e0868416923b)) (q (w 0x109e21385ad0859 0xba4216c0c70519 0x3ec47249218b4a 0x248e2d4860e91cb) (w 0x1e54492c4411101 0x22042218876924f 0x1d7434a49298f2a 0x1d943b387468d2b))) (q (q (w 0x38c204492b8b9a 0x24be15e85de925b 0x1a5a498c2bf0bbd 0x1b7234bc6c50e9a) (w 0x1d5437b49338eba 0x24de21f8826926b 0x1c7249cc5ef0c25 0x24f63b2893b8ece)) (q (w 0x1cfc2d3493f89ae 0xaf4418473f8cd2 0x18fc2ef49418572 0x251631b85d69287) (w 0x1b024a3c74d0d89 0x155c280494991d6 0x19843a585cc9297 0x24ee49d8702929b))))) (q (q (q (q (w 0x1b8c4a7c7250e45 0xcc619884d712a3 0xcac4a9c9330d85 0x255e4a784d492ab) (w 0x51622682c90289 0x1c7a164c59d0c39 0xafc424444d8eba 0x18424a0c941103a)) (q (w 0x22a410c49598bde 0x256e0cb81ad0366 0x8624aec3170c41 0x1d9c36d495f83a6) (w 0x258e31d893892c3 0x8624b2c8eb0db5 0x38c3d84967835a 0x25ae2d782a492d3))) (q (q (w 0xa3a33ec67d0221 0x170c44a496d84ee 0x38c40e496f8b7e 0x25ce2ab861692e3) (w 0x1a624bac9650665 0x38c42646998cca 0x25e60d981fa92ef 0x1c8c2e686650e9d)) (q (w 0x1adc38d86fc92f7 0x824bec2050706 0x170c2ed497f8162 0x36414182a49303) (w 0x261606c80209307 0x261e2ab857b0b25 0x1ae24c4c2dd0c25 0x177235cc2050cba)))) (q (q (q (w 0x1d743a4498b8b86 0x263e2e6898d8d86 0xfb4204499192da 0x265646e84129327) (w 0x19fa4cbc3030c25 0x3744b4467f8e8a 0x2666248840892d3 0x266e23f848f0729)) (q (w 0x824cec75d0d85 0x185a435c81310d6 0x2686249899f8aba 0x135a4d1c7250d8d) (w 0x25843b249a58942 0x16fc31b85d892c3 0x26a615d85d8934f 0x26ae0cb819903ed))) (q (q (w 0x26b636f874d0e95 0x16424d7c5e90c41 0x121c27249b18aae 0x1ade35b82049367) (w 0x7e24dac48312c5 0xeac2c849b783ae 0x11441d483949373 0xfdc0a484629377)) (q (w 0x26fe46e8414937b 0x270608a81130041 0x1f563e687d50041 0x58a4e1c1150226) (w 0x259419749c588e2 0x19a436582b2938f 0x251e4a3875e9393 0x11c417a8603051a)))))) (q (q (q (q (q (w 0x266c48549cb818e 0x27363a6875e9337 0x26124e7c9470c05 0x159c2ca498581d6) (w 0x38406a802093a3 0x23344a9828c93a7 0x275e12d833493ab 0x12524ecc34f0815)) (q (w 0x10244cd834d08aa 0x26ec20449db8816 0x274e4e989bb8816 0x84422d86270bf5) (w 0xa5c2de46278426 0xa5e10986271376 0xc5446689650559 0x189e4758758855b))) (q (q (w 0xbc407782ad0f0d 0x266c14b87851232 0x84c16087a507da 0xfb44e98428852f) (w 0x180c31382ae855b 0x2702313c5e3062e 0x24661f6812d13b6 0xaba4e0c63d0f4d)) (q (w 0x1b6c19749db862e 0x277e4e382ae93bb 0x9dc4e089e1862e 0xaec3c2878f05d2) (w 0x6643d0878d1336 0x17042ee83ed038a 0x24ce499875a93c7 0x199c38649e5865e)))) (q (q (q (w 0x16f24f3c6d50836 0x18d43d349e98bf2 0x27843d349eb8942 0xec4bf49ed8c6e) (w 0x27b424a84070812 0x66426685bd04ea 0x27aa4bfc155038a 0x1c0c15784130616)) (q (w 0x178c4e049eb8d96 0x27ac33487590c06 0x175c4f687a508e2 0x27b632187a493d7) (w 0x25fc1f2827713d5 0x17c0e283530686 0x190c2eb497f8bae 0x27be251878693d7))) (q (q (w 0x1b1414685a50826 0x1d7c33486610e06 0x102430180bd0eb2 0x27ac3d2849508e2) (w 0xf1c4bf85b30bc2 0xd0c2088369071e 0x55402f84cd06a6 0x2b401046c585d2)) (q (w 0x101c20484290076 0x25fe1f6845508b6 0x278e4f181df0581 0xd0c362879706c2) (w 0x177428a851700be 0x1b163c785c10bae 0x1b141c289e306d1 0x17742eb805f0686))))) (q (q (q (q (w 0x128426946c58b82 0x1c7c31e87a713c7 0xbac301875b0cbe 0x119424887970f4a) (w 0x17844cd890b06c2 0x17c0cc83430b66 0x1e3c2e085d70f42 0x1cca485c6c50f0a)) (q (w 0x27c62b88383126a 0xfb44cd49f38636 0x17c0cc834306d2 0x1dac385899493eb) (w 0x1b3c36986610cca 0x198618b84a1055e 0x1e9418582eb13bd 0x19843d386370c6a))) (q (q (w 0xd841e3879704ee 0x1b143c2890b13ea 0x145c0e283530f1e 0x19962e085d70f42) (w 0x175a362c2f10669 0x1d34383490b8c7a 0x2574209876b0e0f 0x1284330859f0b4a)) (q (w 0x16f44bf85fa8cc3 0xfb4321829704ea 0x1e9c330879706c2 0xaec0ed82111216) (w 0xd0c2ee85d70cca 0x7140cc85c106a6 0xa5e3d0851500be 0x1e1c332c31d0665)))) (q (q (q (w 0x237418e878692ff 0x19a438187650826 0x166412d897f0db6 0x1d3437747658942) (w 0x7b42cc46ef8e42 0x18cc127897f83b6 0x6642e087650f4e 0x27de2f7862a8ecb)) (q (w 0x27e63b5874d0d9d 0x1e1a4fdc621055e 0x17543b249fd821a 0x1acc3a286528ecb) (w 0xc0410c49ff801a 0x280e232840c9403 0x1982500c2fb1401 0x10cc3cb81c506a6))) (q (q (w 0x1d6c3014a05852e 0x23d43014a078cbe 0xa9a505c4d91413 0x9dc145496792ce) (w 0x176450289c0941b 0xda41e083c70eca 0xd0c14b84330f2e 0x145c02f85c106a6)) (q (w 0x1d962508412852f 0xcca4e0c2810431 0x15842814a05862e 0x284613b82ae941f) (w 0xc1617e83050431 0x135c509c93d0c41 0x196a50ac31d0952 0xa0c05d465b8cba))))))) (q (q (q (q (q (q (w 0x285e0cc81da8cbb 0x1c7c2694a1980be 0x1c2e392870a9437 0x1c742694a1d8da6) (w 0x28863818669143f 0x178c2ff4a238826 0x289e18b8a10944b 0x178c254832313f5)) (q (w 0x113622686c29453 0x180a47ac8f509b1 0x25441974a2b8eb2 0x10742eb4a2d89a6) (w 0x28c6175828c945f 0xcba519c9e50c05 0x28d6146895392a6 0x1642504ca0909a5))) (q (q (w 0xc9251bc599045a 0x18ac31985f7049e 0x17c1a18369078e 0x28ee51786329473) (w 0xc9416a8a2f0c55 0xb5651c8a3b049e 0x1062517c4330bad 0x170416a4a39943a)) (q (w 0x28dc2b342d58a2e 0x17dc10c4a3b8b22 0x24ce4998600947b 0x27824bfc19912fd) (w 0x166251fc27705d6 0xda41e0897f0492 0x25fe28b805f0686 0x1064520ca1d0565)))) (q (q (q (w 0x290e250810104ee 0xda4522c3c10b31 0x238a524c343148f 0x1c9437948e381f6) (w 0x1a36333868c8de7 0x17642e08a2f12fd 0x194c006497f8b82 0x14d442046538caa)) (q (w 0x16641d385668cab 0x12a43e84a4b8b26 0x12845108764949b 0x29461f989e8949f) (w 0x1652529c6551075 0x199c36a4a558a96 0x136437783788dab 0x295e14180208ddf))) (q (q (w 0x86252cc2a501ca 0x199c3644a5b83aa 0x1b264ff82048ccf 0x16f2377c3d90ddd) (w 0x21324ffc5f7050a 0x1acc1024a5d8c7a 0x1be637c83828d67 0xbfe17f82f90431)) (q (w 0x295a52cc2bb14b2 0x295e15582a50362 0x1f2252fc63d1189 0xb444b34a618c7a) (w 0x1e0a168c5490b6a 0x14d441a496787b2 0x232a531c885115e 0xc92532c63d0c86))))) (q (q (q (q (w 0x3e43f24a678416 0x29ae2ab850294d3 0x29b6361875d0d09 0x1662537c22f0549) (w 0x1cf43784a718c86 0x29ce05b82868de3 0x140a53ac6df0665 0x3e415a4a778ac6)) (q (w 0x29ee32185d894f3 0x167c3104a7d8b82 0x4a2540c9db14ff 0x2a1615a8a8391da) (w 0x1936327864d0019 0x1b02327c32314f1 0x290420b4a8791d2 0x2a2608082771483))) (q (q (w 0x286a51ec5491479 0x180a50dc65f092e 0x29640ed4a8b85e2 0x3f40944a598332) (w 0x1a1e3a68686951b 0x2a460928a8f8dbe 0xad2549c31d0fa1 0x17bc3164a95862a)) (q (w 0x40407c87d8952f 0x2a6e1a183689533 0x29b41474a9d945e 0x1b40954a9f8256) (w 0x2a8e13b82b29543 0x2a9605e84650811 0x82553c64312fd 0x16ec141840d0066)))) (q (q (q (w 0x6b411582a703f6 0x82554c98514ae 0xa9c2de81b107e2 0x125455489c1130a) (w 0xe141c7839114b2 0x1774168843306d2 0x17040ea82bb14ae 0x66402f89850a2a)) (q (w 0x169415942d18686 0x18f431949c1882e 0x2a9c28b85c10bf6 0xd0c1b483c7071e) (w 0xd3c2824a5780be 0x2aa601089d114b3 0xa6c52b85bd07e2 0x145428b85c10526))) (q (q (w 0x8441038aa70332 0xf041c28249049e 0x17c109834306d2 0x295e1418aa88527) (w 0xf041c28985054e 0x2742554c34306d2 0x2aae01089d18372 0xf041c285bd07e2)) (q (w 0x2aa414c834306d2 0x81c10982490526 0x17c28b8515154e 0x105a554c5c10332) (w 0x1c0c4e04aad8b4a 0x18f42fd47038d96 0x170414985d91552 0xda41c78211154e)))))) (q (q (q (q (q (w 0xa4e02f82130686 0x10cc1f6899b0611 0x6641a1829306c2 0x8441038aa700be) (w 0xa0c08b42938426 0xea41ca84550b7a 0x26ec204840b0852 0x17041b0843307da)) (q (w 0x66402f89850a2a 0x29124ddc2130686 0xd0c1b485170baa 0xa0c55549c180be) (w 0x295a522c2a50556 0x13fc2ca4a57852a 0x6fc1f8840b1553 0x295c15489d10042))) (q (q (w 0x145428b8a451382 0x2a9c1688199130a 0xa4c1248207099a 0x26ec1b483c1070a) (w 0xa4e02f82130686 0x261619a8a8f0251 0x1334168829303b5 0xa4e553805f0332)) (q (w 0xb462f183171465 0x4aa4ddc2eb0c01 0x125c21449c18192 0x1f1a4e8c4d301de) (w 0x278446082e91336 0x6641a18277147e 0xfb4219805f038a 0x224a4cdcaa706c2)))) (q (q (q (w 0x2a9c4cd8a3f1486 0x266e1a981c5052e 0x180a521c05f1535 0x1d6c1468a458b3e) (w 0x1c7c3adc65f0d86 0xc2c36e832e94af 0x178436186350cbe 0x31c17589cb051a)) (q (w 0x2aac50d86c29557 0x11c406382eb051a 0x290c21989f49437 0x35c1a8840a93eb) (w 0x7a414385030022 0x10cc1f685dd0b7a 0x17c0cc834306d2 0xe2c2a1854903b6))) (q (q (w 0x17044fa8213042e 0x7a628a805f0332 0xcd4300825b14a9 0x1c0c33486db0eb2) (w 0x225454481010b3a 0x7a41e083610c7a 0xa4c28b81c506a6 0x7a617582971336)) (q (w 0xe2e1a1841106d1 0x7a60f4899b14c1 0x10cc1f689d10565 0x197c44a86cb0e3e) (w 0x1b043618a890cd2 0x286c4e5828d0b3a 0xbac0f480c708e2 0x145c0e285c106a6))))) (q (q (q (q (w 0x7a614b82771336 0x49434589a30519 0x266c0f48a64852f 0x106449d84d683d3) (w 0x19a61a7840e8cbf 0x1b0e3eb80710f9d 0x1c0e43a85351111 0x266e41284a11069)) (q (w 0x22ba4d1c4a11109 0x286e44289d18a6a 0x290e41e866114b9 0xa4c1a981c503d2) (w 0x29724bfc97f06c2 0x212c23882f105a2 0x7a442389f50f62 0x25fc54e8293154e))) (q (q (w 0x212a0f4c5c100be 0xa4e0f482bd0c86 0xd4c0e2866114c9 0x177421d86431126) (w 0xa4e0f485c10526 0xf1c4fb86611099 0xaf41b4884b107a 0xa4c2eb85d90876)) (q (w 0xd0c1a985c1038a 0xa4e0f4851700be 0x17724bfc43b0bb9 0x10ec4f549f58882) (w 0x29ea52ac1e90b82 0x29760f485c1057e 0x29740ed824914e1 0xda41e085170332)))) (q (q (q (w 0xda602f834314aa 0x188c26b83b70ae1 0x1d5439987e50952 0x98416f82050d62) (w 0x22fc40a833313c2 0x1c7436d831704ee 0x1d343b586cb0ece 0x8e40e28a270d9e)) (q (w 0x177415f81db1066 0x71433088930876 0x299402f83530332 0xda428585c103d2) (w 0x11042eb42938526 0x7a42e0829306d3 0x1b2e18a8a108527 0xbac367c9530515))) (q (q (w 0x254e51084188e9b 0xc743104a218946 0x297615f89f494ab 0xab2530c3ed0851) (w 0x28fa156c34306c2 0x16f2553c293038a 0x277a555c2d905ae 0xbac4efc277062a)) (q (w 0xa4c0e287e7155f 0x4343f34aa7954e 0xe0c49a87189563 0x1c9437183348e33) (w 0x2a9a391c4d90e46 0x287420b49358c7a 0x167420942b7856e 0x2a9e4e382b4943b)))))))) (q (q (q (q (q (q (q (w 0xab44e989190c69 0xafc0ed8213049e 0x17040cc89f507da 0x133428b805f0686) (w 0x7a421d82930bfa 0xaf42ee49d386c2 0x16f413a8a289567 0xab442689190fa2)) (q (w 0x211c4fa83ed13a6 0x71421d83611566 0x17c1a185c10332 0x17f40f484cd0a2a) (w 0x197a149c9350526 0x290a156c4a3021a 0x7a41a981c5057a 0x7a44fa8293126a))) (q (q (w 0xafc2ec42938b82 0x17c2e0819903b6 0x25720edc29303d2 0x246625085158bc6) (w 0x175c1a1843b148d 0xa4c0ed824900be 0x76e2e0851703d2 0xad20f4c9490519)) (q (w 0x492149c33312ca 0x175a28bc2b511da 0x17042eb48ed886e 0xb54451843d126b) (w 0x14d444242d583b6 0x14141d585029293 0x76c32488a292cb 0xb5616a863d05aa)))) (q (q (q (w 0x1f6a4e9ca910669 0xfb42054a43862a 0x2a4646687da948f 0x164a52ac4b314a9) (w 0x177255ac599074e 0x2a0c53c4ab78866 0x2a0e18b8a7981f2 0x2ae61ab84b30831)) (q (w 0xa8a4c0c4371301 0x8b430885b50452 0x4fc0a0897c845b 0x2aee21e85da8283) (w 0x2af62e084f50a3d 0x109255fc4bd0849 0x25f2560c3f30972 0x236a561c56b0ada))) (q (q (w 0x1cf439548db8966 0xf6c25e84ec8e57 0x2b1e1a98522958b 0x2b2609c802f0269) (w 0x177a565c5c10bb9 0x27343a54acd8c92 0x1d1a4e6c6030e97 0x10c45304acf91d2)) (q (w 0x14dc296887a94c3 0x2b4e2ab861095a3 0x102a56ac0590a3d 0x16c43164ad781c6) (w 0x2b6e2dc82a295b3 0x2b5a56ec5b9054d 0x196c0064adf87da 0x2b862e2851a8cb7))))) (q (q (q (q (w 0x2b8e27a85c90a3d 0x188a572c2110611 0x29bc1534ae792c2 0x1db4385841a94df) (w 0x1b9637386e495d3 0x462575c5e30c05 0x102208cc11b002e 0x13d428c411b8906)) (q (w 0x2bbe019840a95db 0x187a350c6e70d41 0x26b41994af18bc6 0x2bd618e8af38b9a) (w 0x18cc317857b1479 0x22dc17887be95ef 0x220c17887b695f3 0xac4185862e95f7))) (q (q (w 0x141a57ec59f0bc2 0x18ca57fc60f0b62 0x6fa318c6310b52 0xd60cb80350462) (w 0x17ea143c19b050d 0x15142c245fb8a92 0xdae1a1836a8b0b 0xd4227bc34709ed)) (q (w 0x6640ee43518682 0xdb61a1836c83bb 0x6fa2b3c5430acd 0x65c0dd41bf832e) (w 0x7060cb81c08377 0x6f20e1c1970385 0x170c51741bd832e 0x28be16b8a728c67)))) (q (q (q (w 0x2b7a539c5c3156d 0x14ec2aa4ab7886a 0x154e29d85528aab 0xfaa0e8c19103a1) (w 0xcec1af43eb867a 0x15c629e857086bf 0x2ae20d5c18f0355 0x43454a4ab981f6)) (q (w 0x8b6180822c95bf 0x2b0a47fc39311fd 0x19640064ac38a7a 0x1946328800c8cb3) (w 0xb2006c6570019 0x1abc102402d8cc6 0x198e35882048caf 0xe0a102c6b50409))) (q (q (w 0x1bdc1c146af8dea 0x1ad637d83828d63 0xe0a37ac6fd0705 0x1c041f543838dfe) (w 0x113e387844e87d7 0x169a37bc7410b4d 0x1d5c2f645a78e86 0x1a763b3869c8bdb)) (q (w 0x19ca37bc75d0ded 0x1cf401646738e7a 0x1a2e392868a805b 0x113a34fc7250d3d) (w 0x1b9c34d444f8e4a 0x19d637386748d37 0x1aba32bc7530cad 0x1d5432846af8ea6)))))) (q (q (q (q (q (w 0x198e3aa86628ca3 0x1a92358c7550d61 0x1d1435546a58e8a 0x1b9e3a286e88d57) (w 0x32374c7370dd5 0x1cdc102400d8e6e 0x1ad639b86b4840b 0x19c2336c71b0cd9)) (q (w 0x1c6c33d46718e36 0x1a4e38d86928cf7 0x1962375c71b0e29 0x1c6c37a46598e36) (w 0x1afe36c86be8deb 0x821c6c38d0041 0xd040104345868a 0x1b6643380208683))) (q (q (w 0x8219bc3370041 0xd1c01043438686 0xe1e1c38020868f 0x821c9c3930041) (w 0x217401046fb9042 0x1bfe42880208dfb 0x82380c86f0041 0x2154010470f90e6)) (q (w 0x1c6e43080208e2b 0x82392c7930041 0x20e4010473790b2 0x1d063bd80208e7b) (w 0xe52010c7b50041 0x1fd41ca401f803e 0x5600a83948e87 0x1d0a00dc01b0729)))) (q (q (q (w 0x67427b4395901e 0x1d0e0cd8a2e89ef 0xcda36cc80d0db1 0x6741a343378fe6) (w 0x1bee3f586fa868f 0x1bfa37ec8050df9 0x205c38046ff8ff2 0x1c3e40d870e8e03)) (q (w 0x1c6a38ac7fd0e29 0x1e2c392471b9012 0x1cde40087368e4b 0x1d0239ec7ef0e79) (w 0x1eb401047418eea 0x1d161c488fe8043 0x1d4e00d80150689 0x1d561f888fd0af2))) (q (q (w 0x15743aa84c10ea5 0x243c1f883ef0a86 0x1f1a3a9c4830812 0x21e23aac2e905d6) (w 0x1d7629b87578a66 0x9ee13d82790d91 0x68e148828d0346 0x5400d801f10d5)) (q (w 0x43415846c9917a 0x1b541584767862a 0xc223bdc76f0eeb 0xa9c28182810ab6) (w 0x1e4e0d98add0556 0x1eb62ac83df0b21 0x244a3dac2350c25 0xc2415247f58646))))) (q (q (q (q (w 0x20362da85f714de 0xa9a407c98d0519 0x20e60d988218506 0x1734428c9ad065d) (w 0xba442cc31d10ab 0x20ec1ab884290bb 0xfa41ac865290c3 0x1d9a433c4150832)) (q (w 0x6c4153486f84ee 0x221429888ae90e7 0x263629887d691ff 0xbc43d84a2f8fba) (w 0xf6c2724a6f85d6 0xd02581c4c11603 0x103c4968b0587e2 0x2c2618a87d6960f))) (q (q (w 0x2c2e41d85311081 0x2c3645685311105 0x23344d6c9ad0b99 0x1f8a588c2f1161f) (w 0x17ac4ae4b1381f2 0x2c5e2f7862e962b 0x26ba58cc0f30ca5 0x31409549af8936)) (q (w 0x2c7624e84d29637 0x3cc58fc27f0561 0x2c8e24d84d29643 0xac2592c4c30d91) (w 0xc543f14b278b4a 0x2cae2f986129653 0x1b5a596c31d0fc5 0x19e217bc2f7040a)))) (q (q (q (w 0x11a459146d7801a 0xc8c25486229647 0x3640758336965f 0x2cce18a87d29663) (w 0x124459ac0e90811 0x2ce61d78612966f 0x199259dc0eb0811 0x12a426b87270dca)) (q (w 0x2cfe05f8658967b 0x1c3a5a0c59f055d 0x2d0e46280150036 0x2c6218fc31f0c41) (w 0x1c40944b1981fa 0x280e05e8a02968b 0x1a0a5a3c0f90561 0x5f25a4c6211236))) (q (q (w 0x246c4824b4b8d42 0x1c9c38e86d5120b 0x150430088be969b 0x2f42044b4f8a76) (w 0x2d4e2a085fe96a3 0x180a5aac27d0ded 0xbc43e24b578bce 0x8f4120861e96b3)) (q (w 0x8f4120862296b7 0x8ec5a08b5a96bb 0x195c35d4b41847a 0x1556110855496bf) (w 0x28025b0c63913ed 0x2d8e0cc854504a6 0xad25b2c6bf0705 0x2d4a5b3c23d0476))))))) (q (q (q (q (q (q (w 0x87c3024b538a76 0x2d5e1718b5696d3 0x1d4236bc6d701a1 0x15cc2cc4b6b8d1a) (w 0x2dbe0a1817e96db 0x11da5b8c3d10df1 0x1ad43298713017e 0x16d43094b738df2)) (q (w 0x1ae43984b758552 0x18722aac53b0aaa 0x6025bbc5410a7a 0x10325bcc23d047e) (w 0xedc30e4b7b87da 0xcba5bec4a509ae 0xee426b4b7f8622 0x2e0e01e83409703))) (q (q (w 0x2e16171830f065d 0x5ea5b7c23f16dd 0x1f725c3c23d047e 0x1945464b8981f2) (w 0x7c00d86fc951b 0x8845b44b8b802a 0x2e36345812496d3 0x1482379c6f30e9d)) (q (w 0x2e0a5c7c5c70ae6 0x12943104b83832e 0x2e4e18c83329723 0x12525cac5eb0c3d) (w 0x27da5cbc40b0752 0x157c4ac4b998af2 0x18e449c4b9b8602 0x1bd43978552973b)))) (q (q (q (w 0x1cee39d8570973f 0x2dfa5d0c5730a35 0x98435b4b7f85c6 0x18e45cd4ba384ba) (w 0x5400d87149737 0x18825d2c88f003e 0x2ea636d8ba79236 0x22025d5c5b10c69)) (q (w 0x1d745d6c8ab0a6a 0x2ec6372832e975f 0xb845d9cba9065d 0x2ede58a897c976b) (w 0x2ee634386df065d 0x188a5ddca8f0255 0x2b9c1994bbd9236 0x2efe337808e95cf))) (q (q (w 0x1b6c482c8eb1209 0x1ce42b84bc18666 0x167c04786250ce2 0xac402681cb038e) (w 0x23ac48d81810c9e 0x3e409486830d3a 0x94c10c404d8646 0x16c42f9851f0a32)) (q (w 0x189630b86130abe 0x19c632789f911e1 0xd425e1c52910f5 0x2f16204840b0752) (w 0x2baa5e3c01101b2 0x78c32749e593ca 0x1dbc37286d50666 0x18cc31e888511e2))))) (q (q (q (q (w 0x190c3194bc980e2 0x1c45e488831797 0x1c40ef86c31612 0x15dc29046c3975e) (w 0x28042af86109793 0x17408b4bcd8432 0x2e0a5e7c429084a 0x541a84bd18036)) (q (w 0x2f5631e863297a7 0x102420583a917a5 0x18ac2d8851a97af 0x14625ecc63d0ae6) (w 0x15cc0ed862b0b62 0x28ca5ecc63d17b2 0xcba519c47105e2 0x126c37c49339266))) (q (q (w 0x2f645e14bdb894a 0x12a43eb4bdd8b86 0x1c845c0818097bf 0x4a434186870d3a) (w 0x99453a472181f2 0x1c84094804d0d0e 0x2f7c3eb804d81f2 0x1c865ee8885062e)) (q (w 0x29d6462801f1685 0x1f72390c5350e41 0x22945ec88af1506 0x2d0e43c85c30a5e) (w 0x4a25c0cbbd0e39 0xccc36f86871712 0x2f64457831703ca 0x1c845a181cb114a)))) (q (q (q (w 0x1c863618baf0b86 0x1f9a545c4711515 0x2d0e18b831517aa 0x1022540c91b1501) (w 0x22125c4c3ed0866 0x22ba5dec53517aa 0x188a5decbbd17aa 0x14d43eb4bdd8ede)) (q (w 0x2ebc5a18bbd009a 0x2ef402687dd092e 0x1b0c5d78b43092e 0xc5453c404d8e42) (w 0x1c864a884d28d87 0x18d24a8c63712b1 0xf5c26c4a798792 0x2ebe23884d29687))) (q (q (w 0x2ef60cd81970545 0x2f7e09588d509ad 0x2f8607480eb0041 0x2f8e2f183171465) (w 0x2f9636d88eb0561 0x28cc5f3c32f0b3e 0x2fa618a80f905e2 0x2f825f5c0d90685)) (q (w 0xc5c4824be181b2 0x285a5f6c683120b 0x2fbe28f851904a6 0x2f0227bc54709ed) (w 0x72c1494bc1862e 0x2fce06c840a97e3 0x17ea4a8cb3912a1 0xfd41a245fb88aa)))))) (q (q (q (q (q (w 0x226044817897eb 0x5e62ae848d1229 0xa925fbc6c30fb1 0x1c0a5fcc0e905fe) (w 0x14a4445404d809a 0x242e2df890a8e07 0x134a12fc25f1725 0x2ca4197497b92f6)) (q (w 0x2fee35581d09727 0x2ff607c83150561 0x1f8a5ffc3ab06a1 0x2fa43f14c018d86) (w 0x3e418a818097d3 0x2d7e5af82669807 0x301618981cd055d 0x196458c81cf0565))) (q (q (w 0xcd2603c6b70d66 0x135a604c2ef04c6 0x130c2124c0b894e 0x2a5607c8a94981b) (w 0x146416ac2d50a35 0x54a607c5bf0c32 0x10ec2ed4c118166 0x253c3a74c138b86)) (q (w 0x305e1ec84d6982b 0x1da260cc317065d 0x19142ed4c1b8dee 0xc9c1088328983b) (w 0xca6323860e864f 0x183a60fc483081d 0x15c56a4c218aae 0x308e2ce841495ab)))) (q (q (q (w 0x24ee269893b0829 0x1da260acc1509ad 0x2364612c5e3140e 0x2822613c47105ea) (w 0x1ec09d4c298b3a 0x30b6251893a9857 0xdaa617c3570cbd 0x30c62158429078e)) (q (w 0x30ce411852b1055 0x30d609a80550275 0x181261bc59d1275 0xfbc20648f591ea) (w 0x156c0db85029873 0x30f62e085d89877 0x30fe28c81db0a35 0x140a620c4a309ad))) (q (q (w 0x18f42ec4c4389ea 0x311e27a8500988b 0x134a624c3ed0855 0x13d461f4a139426) (w 0x248c53d4c4b8b82 0x16fc58b4c4d8aae 0x31462188992989f 0x24ea629c4830c2d)) (q (w 0x119c24c8c5587ce 0x31665b4833498af 0x24ac30f4c5b85de 0x64c1574c5d8bc6) (w 0x40420b4c5f8322 0x318e037877898c3 0xcec1e783e306f2 0x318c0944c658672))))) (q (q (q (q (w 0x1a4c0a14c63830e 0x2b3c2e641438d6e 0xcf419d8c610d27 0x31a6475874698cf) (w 0x31b61588c6b8b9a 0x13d42de4c6f84ee 0x31ce13b828c98e3 0x1b1a63ac31710e1)) (q (w 0x10cc2144b8d971a 0x101c01d840898ef 0x31e632484e88077 0x1dbc350832302f9) (w 0xcda63dc8f10952 0x10cc21480b30076 0x170c22b845d08be 0x25fe2e1897e98fb))) (q (q (w 0xaac15282831705 0x4441c835098ff 0x320e3b387d29903 0x1c3436a8c8584ee) (w 0x321e19d833d18c2 0x207a644cc7f0819 0xaec645c12900e2 0x29040e281f6991b)) (q (w 0x32045c182a704ea 0x4a40308071103e 0x1c343468c8d1662 0x213c19d833d18c2) (w 0x20dc598840d0202 0x115c22f8389190e 0xc541994c8190a6 0x12cc483841a990f)))) (q (q (q (w 0x32460578336991f 0x324e2508317120d 0xcec20b810d0fa5 0xec6484c95867a) (w 0x115c22f84410812 0x31f663e8c810f22 0x21b2640c5691895 0x12cc5744c978c86)) (q (w 0xcf419d810d11b6 0x318264cc7d315d3 0x1c3264dc33d0676 0x327620d8b4b9696) (w 0x1732648c0e11921 0x328639f8c9f8e8e 0x214a651c43f1259 0x319c4294ca598c2))) (q (q (w 0x1f4a654c431194f 0x8142f64cab81f2 0xc4c18b830d043a 0xba4197828b066a) (w 0x1b941c088630fe2 0xcba2f6c2770cce 0x183c16e863918ea 0x14c442d4c758c2a)) (q (w 0x31d2657c557195b 0x32bc4274cb1935a 0x115c2308caf9962 0x2ccc1974cb190da) (w 0x17343a886e51967 0x191c65ac61305ba 0x102265bc45708c2 0x115c22f8cb99922))))))))) (q (q (q (q (q (q (q (q (w 0x32f61f184ea9977 0x21a265fc531109d 0x2772658cc7d1962 0x178c18b8cc18e7e) (w 0xcf4272864110e2 0x330e1758277067e 0xbbc3318095177d 0x2e145b3812902f6)) (q (w 0x1b5434686a1065e 0x173457987510dca 0x2443187f106fe 0x247a04ac0f9062a) (w 0x213a48fc33d0676 0x17245dfc85f0a56 0x25604a87d2998b 0x33263c88cc7827a))) (q (q (w 0x32ea665c31518dd 0x23a464a4cbb886a 0x214c666c5cd0e8e 0x331c3c88cbb199f) (w 0x31f663e88691962 0x57a658c5ef195d 0x19b433d8085019e 0x218c3f88ba304ca)) (q (w 0x32ee1be800b000a 0xa94140828302a1 0x20dc65d881f0572 0x12443d982e905c2) (w 0xb7410f8cb108ca 0x1b9434d832f0666 0x324408e813d0ea2 0xae40d982aa9977)))) (q (q (q (w 0x17142b9862a99a3 0x3356175832e99a7 0x247c251810d1695 0x2d2e3e98315123f) (w 0xb843d94cd7827a 0x284051866302ce 0x1de404780810cde 0x253c26b83cf012e)) (q (w 0x1fc41bf85cd0e9e 0x87c12d800910c6 0x5fc11f808b065e 0x1b94199813d0d42) (w 0x7941574097862a 0x23c337866304fa 0x8fc04b881f04ca 0xcbc199817f043e))) (q (q (w 0xdfc37286d50d42 0x4f400488630fe2 0x1d442e6408f862a 0x2f4a050c08f012f) (w 0x2adc2bc834d069e 0xb6416988370c6a 0x2cc60882eb066e 0x10d465d891710da)) (q (w 0xcbc2e3886507da 0x1f4c18a87510dca 0x125c25488710b9a 0x28642b87d30142) (w 0xcfc19e82c716a9 0x28605088528147 0x9dc175873f1455 0x2820b3c33f067a))))) (q (q (q (q (w 0x28663e885719ae 0x79621c83ed1971 0x1732163c1850299 0xcec64742d98de6) (w 0x32721bfc10d067a 0x105a337c33d0676 0x207a379c33d0676 0x32544294a2b8a6e)) (q (w 0x1a4c05081e516ab 0x3046260863083cb 0x7c1698c8f8af2 0xcda64ec14d029e) (w 0xf6c65cc01f002a 0x12042428c9c9977 0x279264ec8650c82 0x121443687b305e2))) (q (q (w 0x21c418b84650906 0x31f405081e5193a 0x7961788aea8143 0x6ea64ec5c90855) (w 0xf7c65d4cd98466 0x336e27f840c9977 0xcda66ec4910c29 0x1f4a66fc0af01ce)) (q (w 0x1d4436a8ce197fa 0x33960508cc899c7 0x21b2632cc65109d 0x87c2aa4ce599ca) (w 0x1ca419784fb0146 0x2bcc3a887490dca 0xcfc19c87f10b9a 0x216c11c855586fa)))) (q (q (q (w 0x6b418a81b30432 0xaa43e982c5033e 0x1fcc1818147054a 0x2bc2fe85cb10ca) (w 0x1dd43864147816e 0x1d44350817a8eeb 0x15542e68af3047e 0xb140cf81b310b6)) (q (w 0x3e416782a50552 0x4f43e9814f062a 0x1e4405b80af0b96 0x17f40508c7d028e) (w 0x338c2e6414799ca 0x51c0bdc83704ee 0x216a0a3c0a10f22 0x6c4162423f997e))) (q (q (w 0xbda2aac2a50552 0x2d0413e8277043e 0x1b5437b891b065e 0x1d443a487470dca) (w 0x32bc2f085cd15e6 0x1fc419e87b30922 0xc5c2fe833f10c6 0x1556598855485ef)) (q (w 0x173417480c7101d 0xb3c2aa883704ee 0x31f40aa815105ae 0x51c19b87910b96) (w 0x32c443840a18142 0x2843d982f70922 0x240430940a199ca 0x17bc0a68491028f)))))) (q (q (q (q (q (w 0x128448342f78c6e 0xcf419d81010eca 0xec248814c901f 0x203c429843307da) (w 0xbdc4388317066e 0xec2d9814685ef 0xcdc322843d0906 0x2e245a58852828f)) (q (w 0x1e440a680e10922 0x4f40a3885705ee 0x1b546414147866e 0xcf42f0873e85ef) (w 0x51c434480f867e 0x1bba0a3cc7d0142 0x1bbe19c833b00de 0x10aa16bc2d702a5))) (q (q (w 0x31da480c429078e 0x2d342694b4b8b86 0x320e18a80f918ef 0x131442b87d310e2) (w 0x11945a58497097a 0x219400f80b30172 0x2402657c0af1712 0x7c65787910876)) (q (w 0x170c05980b910ca 0x12340578b88995f 0xaf41524caf995e 0x25162df89449963) (w 0xcf419d8a4f10e2 0x1a5c0b04a4f88ca 0x120c42b4697851a 0xdfc3e94a4f949e)))) (q (q (q (w 0x184c31b8871197f 0x1f4a527cb33149e 0x2ccc09e8857123e 0x32bc4298a4f087a) (w 0x32fe18b8cbe949f 0x191465f88ed10a5 0x10ac1e384c891db 0x3e43c8843b0852)) (q (w 0x214c3b786a102fa 0x1f4c254837f0c42 0xc5c476885710e2 0x21c405980b9027a) (w 0x23b62468b8886ff 0xdfa5a3c277168d 0x293c2d485e10bde 0x293e31b8c4e86ff))) (q (q (w 0x215a0a7c2cf029d 0x102418a843d123e 0x214c0a781710fa6 0x2e4057813d195e) (w 0x53e21e811a815f 0x31f40a380af06fd 0x1a5a057c0a110d2 0x51e13b82f5018e)) (q (w 0x2e5a1bfc3a90815 0x1a5e1f68b890866 0x7e21bfc37f0811 0x3234038881f13ae) (w 0x1022627c12900c2 0x313c4274b97972e 0x40434686e5038a 0xcec19e8c610e1a))))) (q (q (q (q (w 0x20dc598869710a6 0x21b4238813d028e 0x2902627c7b310ae 0x23cc0808c4f148a) (w 0xcec19e8c610e0a 0x20dc598869710a6 0x1ecc42b8471028e 0x21b4178813d10da)) (q (w 0x2e40a641478f66 0x1e446488441172e 0x335c4294147828e 0x14d440f469787da) (w 0x216c427813b057e 0x102c0b5834f0066 0x21a422086970812 0x1a5e19b8cdf0142))) (q (q (w 0x2bac382c90b10e1 0xbac14586670ec6 0xf3c13880a4948b 0x296377877909b2) (w 0xcd45ab831316bd 0x1c7c37288f3065e 0x29140d380a50e4e 0x9dc17582c103be)) (q (w 0x1bbc43187f10512 0xb5c15446ef8f22 0x5bc0b886ef106e 0x216c5c1803302d6) (w 0x21b42048465069e 0x337c205884f0d2e 0x21a463e80af028e 0xb5e42b83370142)))) (q (q (q (w 0x1b9419a825b03f5 0x69440f80a50e4e 0x20dc13b82eb148a 0x216c42782d70556) (w 0x5ac1a780331706 0x102c232817102de 0x21b419b8cdf0812 0x2bc0a386970f22)) (q (w 0x215c63e80a110d2 0x67c12d81f4814b 0x2a241458335038a 0x20dc0b7c27705d6) (w 0x1c42ee881f191a 0x4a403086670dca 0xcf4630870d0d1a 0x214c42781010676))) (q (q (w 0x21b405285ad07da 0x2bc0a386970f22 0x215c63e80a110d2 0xb5e1b088e6814b) (w 0x18433386e502dd 0x3184386868d0252 0x5be080833b067a 0x7dc0fd824905fd)) (q (w 0x1fcc64681b101ca 0x5bc41b40e590ca 0x184038881f01ca 0x3184386868d0252) (w 0x10cc429884f0202 0xcdc34b8791014a 0x215c436833d0676 0x28443480af028e))))))) (q (q (q (q (q (q (w 0xc5433740a598fa 0x214c3c881010946 0x39642b84330882 0x21c442984c51695) (w 0xbac4f2816f923e 0x1194059813d062a 0x5ba337c0b90812 0x1e4407c831518f6)) (q (w 0x7c33788371962 0x394204837f02e2 0x2e405980b70fa6 0x21940a38cdf014a) (w 0x2844348c7d027a 0x29642b80af10da 0xbac059cbe5065d 0x2e613b8315016f))) (q (q (w 0x1b2a072c2650665 0xaf440f88370396 0xafc6224147857e 0x5be2df852f103e) (w 0x23320b8c8651975 0x1db428a466f8db6 0x5c466146978e16 0xaf441b816708ca)) (q (w 0x175a377c5e30886 0x21c448fc5bf0c7e 0x4344f38912948b 0x12fc3e98853062a) (w 0x2a2624b833d0676 0x21c42f18c1b0a29 0xcfc19e84971512 0x1bbc5224c1b84ee)))) (q (q (q (w 0x110c15e88371836 0x313e2218acc8ddf 0x2bc43680a50dde 0x1bbe63e80a110d2) (w 0x1ecc63dc2f105a1 0x13b4272816b08ca 0xc5c30f416b8c92 0x32be080841a9923)) (q (w 0xcf419d84371949 0xcf419d8cae994b 0x2d1e1918b46995f 0x32c62eb85c310a5) (w 0x192434b8ca5195e 0x9dc2d34cbb892e 0x169e2f1833f067a 0x214c42781011919))) (q (q (w 0x5c40b54cc3886e 0x1a3465d8cc302d7 0x1c2c2d388370e1a 0x214c25987d28b4f) (w 0x1a5c2d38acd086e 0x1a5e240840e8b4f 0x169c6528cbb02d5 0x1e4463e80af10da)) (q (w 0x28443480a50dde 0x28443480a5148a 0x28443480a5087a 0x109402e84288143) (w 0x2be1b18426814b 0x2920b5ca27106d 0x169e2e183ed0866 0x271a377c52f109d))))) (q (q (q (q (w 0x1f4c0a38a45862a 0x2acc2ee883705d6 0x1b4a0a3c5c30876 0xc540be8c7d8d3e) (w 0x1f4c07c8a95194b 0x51c3c84cbb892e 0x2ff20a3c1cb1976 0x1f4c652c0f9194a)) (q (w 0x29ca65dc49704ee 0x32ee65d88370576 0x32ec3c882bf14e5 0x169c09e8147103e) (w 0x32ee2e189ea828f 0x2840a38bcb10d9 0x330e1e1801a828f 0x6dc10c83ed1555))) (q (q (w 0x1b5451388370a06 0x15a42c3861f0ede 0x215c18b85e31896 0x1fcc31e864910e2) (w 0x18cc27a85c310ca 0x207c427853510b6 0x21b40e281d903ae 0x19242eb41d99796)) (q (w 0x337e2e1843719af 0x337c2d3845d0991 0x7642908b8f0aea 0x51c42f83670b86) (w 0x16c21541478142 0x1a8418a817c83b3 0x1f4c086841b0e1a 0x4f419e833b092e)))) (q (q (q (w 0x15962b281ba8837 0x1c2c3b68515192d 0xcf419d87650942 0x325e3248856971f) (w 0x242c2eb8871171e 0x338e2e0814710a6 0x9dc672c3170561 0x1a34646883719cf)) (q (w 0x40438685d90daa 0x110442b87910eca 0xcf419d884f087a 0x1762674c8530b82) (w 0x1c34346884f191a 0xcf419d810118c2 0x1762675c5c110a6 0x33ac3c88ced857a))) (q (q (w 0x15cc6254ceb8b82 0xafc40f853510b6 0x110c42788570bb2 0xbdc3864cef8b82) (w 0x1e4419d833d18c2 0x33ac41b827719de 0xbde4298ce910e2 0x2e3e5c7863d10e1)) (q (w 0x51c17b8ce990a6 0x338c17b8c9719c6 0x10f442b42f7828e 0x184c14e811a992f) (w 0x175c2ef85a90b5a 0xa6c2814ce38906 0x52a308c61119d7 0x16a430982cf02da)))))) (q (q (q (q (q (w 0x192464b80170bae 0x175a0b6c8570906 0x33c60a78cef8b5a 0x215c3248c9702da) (w 0x155c2ae835082db 0xf0c1ef801a99e7 0x33d627484ef08ba 0x53267bc06f0251)) (q (w 0x215c00b8457090a 0x21c42df8af699f3 0x52c10582d315d2 0x1fcc163818508ba) (w 0x319427242d38fa6 0x318438486f10836 0x33e467a82d30f22 0xcec324816d10da))) (q (q (w 0x215c00b833d10ca 0x51c0508853192e 0xb4e0e5866082db 0xafc3c881010251) (w 0x15a428981c503f2 0x1de413880770b32 0xcec1e7837707b2 0x1cac386868d067e)) (q (w 0x21c220dcc950e12 0x1bc3c8816f134a 0x5aa4d2c2710ef2 0x7ec43881c50366) (w 0x216c15f816f03f2 0x32344bc416b8a4e 0x1e440808c85106e 0xde403089a502d6)))) (q (q (q (w 0x1c74293885b0836 0x23a436a868d0de2 0x207c64a870d0e12 0xce419d884f0a5e) (w 0x217c0a388530142 0x5b45c7816d05ee 0x21a20a3c14710a6 0x2d7a0b5c147199a)) (q (w 0xac45b3821f04fa 0x1bc5998333065e 0x1a34094884f0a6e 0x218c3f886e50daa) (w 0x25c3c8814710d2 0x31b204bc14710d2 0x11840a8416d8b3e 0x32ac04b416f8be6))) (q (q (w 0x3744cc40978f22 0x57c1ec808485ef 0x24b4232884f09b2 0x19b41748837019e) (w 0x87c10286b70cf2 0x253c1978b410146 0x1b9436a869b1236 0x1d443a487470e9e)) (q (w 0x218c3f885cd15e6 0x4f41be800b000a 0x10d41f68317023a 0xfb421a82f70f66) (w 0x10d417b408590a6 0x21432540a387da 0x33e43884cd10d2 0xcfc19e82771941))))) (q (q (q (q (w 0x8161b38bbe82bf 0x4541f684350856 0x23c3e943398b8e 0xce4067408f892e) (w 0x2840b58853012e 0x6a04bc14710d2 0x24b41b1837f08ae 0x125c41b842701c6)) (q (w 0x21942f1851502be 0x246c21a83ed022a 0x21b2067c5cd0e8e 0x21620880cf010a) (w 0x214438808f122d 0xfb408a85cd0ea2 0x16cc3094085886a 0x21a404280a0811f))) (q (q (w 0x333c4344085828e 0x117c22b8408819f 0x21a40428cce82d7 0x2544364085828e) (w 0x51c43480850f22 0x11840a94085827a 0x53204ac0170be6 0xce600b861308ae)) (q (w 0x5c19c82cf0295 0x28404b8085012a 0xce42488cb48673 0x21a404b80a1012a) (w 0x1e42042c085028e 0x117c651809598ce 0xb3c11a8151060e 0x120c0b786130c1e)))) (q (q (q (w 0x18ec65f8870812f 0x28400b809702a3 0x21442b814710d2 0x13a41d58cc2812f) (w 0x16cc0a8860f09de 0x3740b58409183e 0x2844328185087e 0x21442b80970916)) (q (w 0x2560a38869012a 0x53204bc45d0299 0x214a0a6ccb7002e 0x21442b80950862) (w 0x5ae323885682a3 0x5be2d485b30149 0x122c27481690c25 0x5340a8816f02d6))) (q (q (w 0x21442b809510a6 0x536050814710d2 0x1a7c2cf876d12b9 0x3e418a817d194a) (w 0x125c25f87d310e2 0x215c09e8791029a 0x4f604a8853010a 0xb1c245864719e9)) (q (w 0x5c432845d012e 0x81421340978872 0x4f421c8115012e 0x21a4050809510a6) (w 0x2560428857028e 0x25e21c8cc50149 0x33a09ecc9910d9 0x117422f8869012e)))))))) (q (q (q (q (q (q (q (w 0x25e434886d1992 0x33e1b381d715c5 0x1bca0a6c52b10be 0x45442985cd159e) (w 0x29bc639415181de 0x2f407180dd106e 0x17343a886670266 0x5a403c8a2a82d3)) (q (w 0x5c163815182a2 0x213c21f8cc70f22 0x21b404b8cc70f22 0x2840a38869012a) (w 0x318a042c08510ae 0x10fc3c840959956 0x38c3c940979952 0xae40d985030aae))) (q (q (w 0x2c443d940a1830a 0x5a629b884e828f 0x286050816b903e 0x1ecc2e68b6b0129) (w 0x21b442787d31622 0x207c0d985030aae 0x256050879102d2 0x2862f1892b12b9)) (q (w 0x191c320886d10e2 0x5a627384ef092e 0x17320b8c01b02e1 0xb6463242058e9e) (w 0xf6c0b842c782d2 0x183c27785f107be 0xb6643286470aae 0xf6c0b884591259)))) (q (q (q (w 0x219427784e907be 0x2e0c06c8b068673 0x140c28081510372 0x1fcc0b4858d109e) (w 0x1e4416c886d0672 0x25604b8095058e 0x25604a84f5177d 0x34c14183f50175)) (q (w 0x12fc27242c78226 0xce61f8840885b3 0x8fa0a3c1470fa5 0x12140a34095812a) (w 0x32e21bec48310da 0x26b419a441b8036 0xf6c432817088af 0x2561be809482e3))) (q (q (w 0x165a1bec8650835 0x454057441b8496 0x141222ec4bd015f 0x12240b4445f89ea) (w 0x12f41be448987be 0xc5c19644e78972 0x19b618a8af28b1b 0x3e4366816d0ded)) (q (w 0x1e443e9831517fa 0x19e619f833d030a 0x125c25c841310a5 0x17843a3846311d2) (w 0xcf419d815f0b9a 0x5a40b883ef010a 0x9dc33c8489090a 0x25e04b8095106e))))) (q (q (q (q (w 0x5a625d85f508c5 0x12261e183c50c61 0x25c3d982e91965 0x20dc2e687510dca) (w 0x178c0b34095812a 0x4344f387f4812f 0x101c2d9860e82cf 0x13921d3c3a3074e)) (q (w 0x132a33cc4810c92 0x250c1c483851302 0x1a6e33c8649057a 0x132c4c0813111d9) (w 0x13bc60d8a8910da 0x120434d88370c92 0x132e1c483850cf2 0x19e632485c30bad))) (q (q (w 0x9dc65781010ee9 0x1a6c33c88528d37 0x1e445448871062e 0x139424b809510d2) (w 0x21a432484cb090e 0x306c2724679812a 0x192433c886d0902 0x176a33cc09510d2)) (q (w 0xdfc2d6884f191a 0x1c343468125017a 0x132c3c88caf0202 0x50a34dc4971962) (w 0x5f417882ef048a 0x23345c28a951806 0x1b5435087d301f2 0xc5c28a876f0dca)))) (q (q (q (w 0x18fc322887110da 0x218c3f884970d36 0x132c3c883810016 0x25432488688287) (w 0xe0424084e48703 0x21a433c88370286 0x4046734143812a 0x132e36587d28703)) (q (w 0x59e43881670fa5 0x125c19e833b0976 0xdf426081668cf3 0x125c19e833b0cf2) (w 0x1c120b3c4e710a6 0x1c3436a82b5062e 0x1e440e58101195e 0x20dc15d82bd103e))) (q (q (w 0x125c273885302ce 0x214c671813c82cf 0x4f64858cdf10e2 0x21b404bc09710e1) (w 0x21a423284831216 0x139409e8837012a 0x50c49a885f02ce 0x21a42ef809510d2)) (q (w 0x2544348649012a 0x50e1f980a4827b 0x59e04a8cd710d1 0x21a42e086ef10bd) (w 0x175a273c167012a 0x19e441b469b8c8a 0x118a33cc5df0576 0x4f4042817108f2)))))) (q (q (q (q (q (w 0x5c60b385ad0b52 0xf0c26f867906f9 0x59c2e1885302e2 0x25443484e7103e) (w 0x10f409e83df027a 0x181204ac09510d2 0xbac145413d85d6 0x5c636a8bdc82cf)) (q (w 0x25a1bec93f0c45 0x3745c440978c7a 0x25c23284710f66 0x215c2e18ab3106e) (w 0x33a4321886d012a 0x175c04bc09510ae 0x21c4169885e89bf 0xcec26f85bf0b82))) (q (q (w 0xafc40f809510ae 0x25c65880970bbe 0x100c15340978882 0x216c0d9850509bf) (w 0x17042ef885f0a4e 0x26a415d85ab0b5e 0x20dc13b8ce089cf 0x1c3436a8b8f09ce)) (q (w 0x213c04b87911936 0x1a34645809510ae 0x1e4464d81010e1a 0x214a273c84f012e) (w 0x29ca33cc4e70c66 0x214c04b86ef8582 0x19ec06846f389ce 0xccc09582f11746)))) (q (q (q (w 0x1b943468b7f065e 0x2c00288630fe2 0x187c640885e800b 0xc5c427876f0a5e) (w 0x21c4321886d0bc6 0x215c33c804d0c7a 0x25c3c884e7012a 0xc5c3798289000a)) (q (w 0x190c31e886d10e2 0x213c03881df0cf2 0x3302002c0970f22 0xc5c2f1827705d6) (w 0xaec4368871106e 0x18cc53986430c7a 0x139c429833f067a 0x2142002c005103e))) (q (q (w 0x9d42aa85cd05ba 0x23ac3e9831517fa 0x327c0028869023a 0x21a2005c00510d2) (w 0x74204bc005193e 0x6cc354885b0a4a 0x78c1548663103e 0x233409482dd043e)) (q (w 0x1d445b386e50d1a 0x2a5413e85cd15e6 0xc5404b88eb17fa 0xa0c05d80ef0fa6) (w 0x1fc4598800b066e 0x21a4042800910c6 0x21a2004c3ed000a 0x2e4278005195a))))) (q (q (q (q (w 0x14434884f029a 0x14434816b0012 0x5ec0028869194e 0x164a004c00510d2) (w 0x17b40af40978afa 0x21a42e687510bfa 0x14c443440d1800a 0x5ee427814d800a)) (q (w 0x140c0d980d1106d 0x14ac40f885f09ea 0x53442d85570a6e 0x1ecc427800510d2) (w 0x44c19b40d18922 0x1494434414d822a 0xc2c66a41e3800a 0x1d4437284970c6a))) (q (q (w 0x15cc2e285e10b9a 0x178c43881e310be 0x134c002886902be 0x253c232809510ae) (w 0x1443485cd0e9e 0x215a0f1c0d110da 0x253c232809509a6 0x1443485cd0e9e)) (q (w 0x53407089d889cf 0x10d41f685c70852 0x1e44273849716aa 0x17343a388e90012) (w 0x21a40af85e310e2 0x216c068886d000a 0x54419b414d83c6 0x14434834f109e)))) (q (q (q (w 0x2adc04282c7086a 0x21a411f80090f22 0x60c0a34085800a 0x1443480090f22) (w 0x1de41ec884e828f 0x215c04284d9028e 0x17343a7894f012a 0x23a45aa800510d2)) (q (w 0x1443485cd0e8e 0x21b4232814d106e 0x1fc19b408581a2 0x128c269409580f2) (w 0x51e1b5842481a3 0x6cc0fd88390129 0x257c19b414d8572 0x25452c828103ee))) (q (q (w 0x20e456e82a70456 0x216c0d98cd1029a 0x1fcc15c80e302f6 0x5ac004879110ca) (w 0x132a004c00510d2 0x17142b9851b038a 0x1d4427a88710daa 0x173442f885b0bc6)) (q (w 0x20dc295853102be 0x14434886d0012 0xba44ee4095909e 0x54618b8854829b) (w 0x57e07184351325 0x20dc13b880f18e9 0x1d443a386e50012 0x21400288690b9a))))))) (q (q (q (q (q (q (w 0x1604a800b0aae 0x1732004c3f30851 0x3364280400b982a 0x2562db80858a0a) (w 0x25ca0b5c2e9065d 0x18e4307417b8c8e 0x176a0f1c5ef0aae 0x120c203423f8882)) (q (w 0x120c31d8914858f 0x139e07182a68997 0x140a2aac3890991 0x56c19745ed8b0e) (w 0x6cc06982a68cf3 0x1bde12d8af28de7 0x2e62382c4bf0c55 0x100c28247098982))) (q (q (w 0x1dd648482b28e1b 0x109c214836717e9 0xa0415144278b92 0x9a42c947798366) (w 0x1e4630b83050aee 0x1ece0ea826903f1 0x2a6a407c5c50a31 0x214628d851d0b92)) (q (w 0x217e1d084490705 0x218e2b985c50a41 0x6ea436c43d0bad 0x23b6280822f007a) (w 0x183c2d889438a06 0x257e321855712e6 0x5400d801f0e49 0x36432e49798f42)))) (q (q (q (w 0x2424158465d87e2 0x264e47488eb0202 0x183c11a82cb0431 0x196c42f49a58c26) (w 0x180c14686010056 0x9ec14649d98516 0x171c1f98c0c84f7 0xa2c111860493cf)) (q (w 0x28ae479899d05e6 0x23a41598053082d 0x43c3a887470daa 0x2b3e1d9835e9513) (w 0x2ba618b84a1137d 0x206440383570cc1 0x19860c885bf0b82 0x2cc6330843d0ffd))) (q (q (w 0x59e0c7819302cd 0x64c0c88a290f95 0x2ccc32188149667 0x2ccc31e88189667) (w 0x2ccc32487fe9667 0x233c39985709667 0x237431189af0d62 0x20641ea83d1063a)) (q (w 0x246c4a786391882 0x17343a3874f11d2 0x128c40587f10406 0x24ac46e42038fee) (w 0x12cc18e8693082a 0x11c41788a088d27 0x202e5dc81248fe3 0x24ae038835711c5))))) (q (q (q (q (w 0x201c5aac52f0fed 0x2e3e25484d296bf 0x21ca5ccc44115ad 0xbc4405487381d6) (w 0x2efe1858af29773 0x2dae2e68b6b0255 0x494102c68b0409 0x1a4e07d869297bb)) (q (w 0x105239ac6e70e69 0x120c0af42c98592 0x30362ab8c4297eb 0x16ec1534c158366) (w 0x1fec59887f69837 0x26064c085df0bb2 0x29aa598c1010565 0x149c4018c638366))) (q (q (w 0x16ac2e088070fee 0x17045af4c659352 0x29da633c5d916bf 0x1b0c3e541b7836e) (w 0x1e240c887f700e2 0x31943f48c67057a 0xb160ef82c498cb 0x2a5a633cc6b18bd)) (q (w 0x1f2a636c5730b8a 0x31ac62fcc5f062a 0x31966328c759022 0x2042640c3cf09ad) (w 0x93447b4c858b9a 0x1d1c3218c84849b 0x64c0c889db11d6 0x31d247bc81918ca)))) (q (q (q (w 0x23de63288f70c6e 0x304a632c00f06a1 0x2d543f44c8b857a 0x27e430f4b558576) (w 0x178c4ed8c8d862e 0x23dc40a81930322 0x32542b98818992b 0x2d544038c4b0ad2)) (q (w 0x1e2466f87ff009a 0x104415d82bd0fd2 0x2602403c4331316 0x236c3e549818c92) (w 0x23dc40a863f1032 0x40415986d50ede 0x201c3fd82bd0f12 0x23de0c981911302))) (q (q (w 0xaec3f48b5f10d9 0x2cc247bc8f71302 0x139a4c0c1930322 0x18724c5c9f50b5e) (w 0x27d2598c5e30942 0x1ffc3fb82bd0cc2 0x2d5640387fb11ee 0x20643f4863d1351)) (q (w 0x1dbc0948ae900e2 0x1b54330868b0e16 0x1e2408089810da6 0x23dc3ff87f716aa) (w 0x319a330c8070ff6 0x198463a47e9862a 0x1fde1ec84d88cc3 0x2a6a403c1d51791)))))) (q (q (q (q (q (w 0x2d5628d88f78792 0x19843f6899d02cd 0x2d7e220890a82cf 0x303a5e4c5c113e9) (w 0x59c3664c678ae6 0x110c2ef416798be 0x31d627a8c6698bf 0x184a4c4c9890515)) (q (w 0x23ac5134c958916 0xb7405e82910d82 0x16fc30984091032 0x120c43685a90b5a) (w 0x63c0c88645087a 0x59c40a86610fda 0x184c24887aa992f 0xa2c64cc2dd05d2))) (q (q (w 0x20644ed86cd133a 0x64c0c885a90b7e 0x205433087ed031e 0x17bc4c4419182ce) (w 0x1eac2488ae91032 0x1c2c3b78125018e 0x1b4c36a899d0d16 0x64c4c081010d9a)) (q (w 0x205433087ed031e 0xffc623481982ce 0xda440c87889303 0x64664b87ff0322) (w 0x6423c4c5b30819 0x6460b388150c86 0x1fb240cc4910c25 0xa2a4c4c6611932)))) (q (q (q (w 0x644642498f931e 0x152c27d8802990b 0x103430b89730692 0x26243d585b30922) (w 0x1fb40ca818f05d2 0x59c40a82dd0cc2 0x1ca4145828f017a 0x32143a887490cce)) (q (w 0x19843f6818f0326 0x64e1e184ee831f 0x20520cac31d065d 0x19860c781670c8e) (w 0x19843ff82030f95 0x20540c88811031e 0xe6423b416782ce 0xecc2ce8764831f))) (q (q (w 0x1d8c301419196fa 0x2ccc31942038bc6 0x16120b3c1670ff6 0x19862c9859b078a) (w 0x166a3d5c34909f5 0x13b23f6c55d07be 0x46a3fdc18907c6 0x20423ffc3ed0862)) (q (w 0x59e3e581670fd2 0x31b23e5c3ed1695 0x171462247e98c72 0x20463208b029007) (w 0x30fa40ac5c517b1 0xe941d349898b82 0x2c0e2e08c70874f 0x217a599c6431899))))) (q (q (q (q (w 0xae4379485f8a76 0x262e15e898a8de7 0x20323a2c47d0e89 0x17bc4a8480d8bde) (w 0x1d4e320875292a3 0x1482583c0e3160d 0x311228ec51d0b56 0xa0c37945218b7e)) (q (w 0x2d2e1f88bc68de7 0x22924a8c63712a1 0x2cfa5e3c52d0a66 0x336a59fc167018a) (w 0x184c30b8b750b66 0x2f6607483030922 0x2ffa5e8c01f17a1 0x185c2d9840d007a))) (q (q (w 0x3a4181899716ea 0x2b4461949978922 0x30ce0d4828e96eb 0x32f261fc63b13ed) (w 0x13dc2de4c458c82 0x31b61d58616989b 0x1dd647588e90ee9 0x32161f480f5082d)) (q (w 0x2e2a64bc101024d 0xc0430b4b8b9152 0x3d420a43018abe 0x454089870e9933) (w 0x32861ab84169937 0xaca5f5c0eb17d5 0x30aa653c10704fe 0x34c09a4c2b81be)))) (w 0xd442064ca98226 0x12a425188949957 0x1f6425087e6995b 0xcad995a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,9076798003793396162710),(5,66526963810384),(6,14794586003383372529668),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(22,128450877253388956818538501),(26,125355601207437),(29,120960776290437),(38,1026874047126118425),(66,8449626707038980866180),(68,66498484090639526938181777),(71,1153060607593439420),(74,8449559153044570308740),(75,1153051260871901359),(80,69827377963102),(81,139102650605721),(82,9076798002144061571207),(87,8191327264457945718919),(89,34088887402518),(91,562984041838952470),(92,68723033759766),(103,1040457422433755271),(104,1585320401323089951),(114,175926021529617),(140,14362542231),(141,1139534415280095380),(158,1711436585126035509),(160,17613853160286055090968586459025743899),(161,9076798003793396162695),(162,1270082716897075218),(163,609136020754362200886062203014),(166,226503556505629),(167,1139547610023608468),(168,8523817020),(175,120960708944025),(178,102265387180181),(179,35),(180,9408852908469007302810),(181,175926021627933),(182,67628085788694),(183,1130525566757953671),(184,1400689310483333182),(188,140754603188429),(189,1139536614907412668),(199,12839492372788973019164),(200,945892588104301574292467490895),(201,77379554494593114159308960),(202,175930383761439),(209,419245489656327939787882393942537349005318),(213,10773348923201055662084),(219,1139536614974202029),(221,810742502202318980),(222,1026919682631073957),(223,1026915284316102788),(224,1026919682362613892),(225,1026919682631049348),(232,10847144907794660253702),(236,74356907868128918665224327),(237,1121523314164293729),(238,126455515504774),(241,140204712960220),(242,1711437685778513949),(244,1400652473018236948),(257,1945624866401779772),(258,2302073),(278,9445872477612233072813),(287,1153058410314793113),(294,1040429932092973222),(303,175925014814737),(317,419245489656327939787882393938688118669316),(323,102266662445202),(329,34088081997846),(331,2213848007114865426452),(342,436896997980028959),(347,26297162157932335048474646),(354,136351858229289),(355,1139534415280095428),(356,115465033918161135642271766),(360,69827377725500),(361,4685936918815998263337),(362,75264709141078651300274302),(363,9408879927867479834831),(364,77380661308244735987212496),(379,1139529467074683033),(383,8633927506343123763357),(384,1153060607593193645),(386,9335106447525364908189),(399,14093884496543291498527),(403,2080959),(404,1139548160517742812),(408,3579091732649252192304),(411,80273342496835),(412,120960775782547),(416,887298196832829572),(417,896305396087570564),(418,950348591616016516),(419,124804368744580),(424,125358017388676),(431,12027736546106405347334),(436,140754200477849),(437,126457663250566),(438,126458200121478),(446,4685968444013859700798),(447,118761350340756),(448,1396185709312122905),(449,15053020595190753755202),(451,923326993851793540),(453,113263053422679),(454,932334193106534532),(457,986377388634980484),(458,119860593524899),(467,1153060607324987597),(501,1801489334743490578),(525,9445804952206936891567),(531,69823657410009289765077124),(534,11363464594523139842073),(550,2892085),(551,129661795582611912733114394),(555,8120664112),(558,8302007728900203028615),(559,127008962543780),(580,1153061706366836926),(613,140204713017569),(623,8006774238283755307172),(627,828761849185206425),(635,15436906723),(650,210015244755038),(651,279244069295800340),(654,130857387475110),(656,17114800312),(681,1639370194458083372),(682,1144037465621381325),(690,71637304344289428509073540),(691,1135037413527748780),(696,1648378493358686254),(706,1144045712428351662),(710,175930383761456),(723,136904097587335),(758,1157556511243518116),(765,1144052860663341242),(776,633901773896640338319736512693),(786,5192923330552278053928259091398818),(787,4686035995257209241638),(792,1153061708313116862),(793,17181909207),(806,14351864145614343290884),(807,1396185706023608345),(808,14499438098204019703812),(809,14647012050793696116740),(810,1026919675986346025),(811,14352044302795457003554),(812,14942159955973048942596),(813,15089733908562725355524),(814,99516138307731),(815,3579091736498750930966),(816,9445877009802451091630),(817,14499618255385133416482),(818,175930383663135),(819,3547445),(820,1031445275443626117),(822,8120565791),(823,27649343519),(824,4686035998004511760409),(825,3481873),(826,3547409),(828,1441203012210237461),(829,3318037),(830,118477903297335521668382726),(831,3252503),(835,3449113),(837,3514649),(838,3547417),(841,572023678968258585),(842,3416349),(843,1013428677173084308),(844,3514653),(845,1139547611433017560),(846,3383583),(847,3514655),(848,3547423),(850,3252517),(853,3252519),(855,14352044320389790793794),(856,14499618272979467206722),(857,14610298719827390726178),(858,14794766178158820032578),(859,14905446625006743552034),(860,15089914065743839068194),(863,3350833),(865,20892801507336),(866,175930249445405),(868,1117012568181407864),(869,170427859386399),(871,279256165802983460),(874,3547447),(875,163423802475829895813851561988),(876,80273342496875),(882,3547457),(883,3252551),(884,3285319),(885,3318109),(887,1121514516796211352),(888,3481929),(889,1031423831812808851),(890,14942340130748496445506),(891,11879260222),(892,14610298737421724516418),(893,756685010740740136),(894,1026900988382969956),(895,80273342496840),(896,1134987379439861884),(897,1035945568818085929),(898,77380661420849021799112919),(899,3449175),(900,9445881522749001441487),(901,3514711),(902,1031448574045749397),(903,1143994578694602878),(906,963850593599782998),(908,12950091770787864870978),(909,1035908187637710950),(912,176478126587996),(913,436899746759016496),(914,684627416702812184),(916,3416421),(917,3481959),(922,3006791),(923,1008886589873487968),(925,1837529677708247086),(926,810728206269186100),(927,1860053722890649650),(928,657604719426961424),(929,12081062043),(930,140754468692184),(933,3121529),(934,562984041838952484),(937,9408979012007151026324),(938,138548934582325),(939,125352446328873),(941,15385147558008749203476),(942,15301812265),(946,12618144956902162448454),(947,170430141186079),(954,1860038328989302806),(956,8449455565305607004329),(957,210560637878294),(964,138003474841748),(968,5192923327529963504891684208263325),(969,76170776073269245562290324),(981,13134969048988199436324),(982,1153052361860325581),(985,1040432680737775752),(986,9445872513899875238061),(997,136904097587350),(1002,80273342496798),(1012,140204712976574),(1014,1153060607928934576),(1016,563017030140936221),(1018,1396185709312122911),(1019,1585320401322975249),(1021,9445746397715736240273),(1023,139103322169492),(1025,140204444541112),(1027,1108012515215138985),(1029,279256163923705876),(1030,9408969982265559056532),(1031,1148548762367180998),(1032,1148541614803321039),(1034,1148554809681100897),(1036,1153060609606516893),(1040,828761848245551251),(1052,8449437547607555735699),(1064,8781690634858308878470),(1066,8120680508),(1068,69827109027871),(1070,572023676686557213),(1071,15053034108739421585474),(1072,1035926876180766772),(1073,140203236311206),(1075,8052963392049551181626759792738308),(1077,1116972980930379896),(1078,140754200477921),(1079,170430141210655),(1081,828761849185247365),(1126,21475328031),(1127,12618036868861838114889),(1128,12618036870511105556559),(1129,76473782579684608089497653),(1130,2892057),(1131,3579091739243838619668),(1132,1720444885033271358),(1133,1720444885033213983),(1134,1720444882952806462),(1135,1265563178176659478),(1136,3468379737509561810952),(1137,3579060201952221798408),(1138,12618009843414641926169),(1139,9408812373322977894598),(1140,3383639),(1141,3383607),(1142,71335072983966311997833381),(1143,279252315633008660),(1144,1720444885033295903),(1145,3416445),(1146,4612172460519632535612),(1147,131406002446470),(1148,153937466564628),(1149,77380661420844622678540462),(1150,1153061708313116883),(1151,139653278580857),(1152,9076770979996205965462),(1153,1265563178176757782),(1154,227057674731542),(1155,1544804497485185046),(1156,1540282755446104086),(1157,17114800344),(1158,138003475005588),(1159,9445872506202152960148),(1160,170428463489046),(1161,1396163717401845791),(1162,1153061709319864540),(1163,9408839395470833500310),(1164,1720444885033295959),(1165,3383679),(1166,3137917),(1167,140204444491992),(1168,1387154318519672857),(1169,1153060609405583580),(1170,119307280253000),(1171,119305065267224),(1172,977347096280104984),(1173,31133418915280303409061913),(1174,990910679371653273),(1175,1153058408301502617),(1176,1153058408301404313),(1177,563017030878871612),(1178,140754200355032),(1179,977373488384573480),(1180,1153061709319733436),(1181,3579091739247999860758),(1182,3137889),(1183,210562987049040),(1184,833250051756556328),(1185,8707894651363075195048),(1186,140204713124056),(1187,3121461),(1188,139646433271849),(1189,139103590695108),(1190,3448953),(1191,3514721),(1192,1148557009912176828),(1193,3579091739247999762454),(1194,169878707732528),(1195,1932097572764876880),(1196,1153061709319864508),(1197,6863004042621361627236),(1198,210015244730462),(1199,9335174023513095176360),(1200,3137857),(1201,1148557008301686972),(1202,125909249663140),(1203,9371594577066536345673),(1204,84122639171612),(1205,1112492474403037332),(1206,169328347742228),(1207,136905774579798),(1208,756688860037414952),(1209,1153060608197492924),(1210,20871364656),(1211,1143998427991883828),(1212,981897982155882520),(1213,66526963810396),(1214,2150158270771006118241827568320546),(1215,136903627571353),(1216,1062976521022185689),(1217,103366442524819),(1218,270242367599198216),(1219,9445881522747860189359),(1220,1121527164602957921),(1221,136901345706137),(1222,8120999966),(1223,544968543817842724),(1224,66524010545172),(1225,1860038328989499417),(1226,115465033918152339079348286),(1227,1153060608130064541),(1228,1139529467074683028),(1229,9371909852130196578344),(1230,3416373),(1231,1153060607593390268),(1232,1153060606586618013),(1233,1143967638042107976),(1234,633901773896631326170330546338),(1235,140204713124024),(1236,1153058410314768553),(1237,101166412488840),(1238,2629753),(1239,1720444883154198590),(1240,1153060608801546448),(1241,77380587521269540660576461),(1242,140204712927420),(1243,8523224521153614774407),(1244,1153052360450875589),(1245,1711436586065690677),(1246,9224371956933029240979),(1247,115465033918152339079282710),(1248,1261037034399662085),(1249,968358042658701342),(1250,85838345315539249942134796),(1251,20871364668),(1252,227052506890262),(1253,37783433305389451108917273),(1254,1697925787183448124),(1255,1391681012522254396),(1256,1144039658133987369),(1257,270242367599198228),(1258,270245118056062996),(1259,21476286524),(1260,284377893859581741964303672503540174658025827975970822),(1261,170432825540646),(1262,27649359932),(1263,32988905914399),(1264,69823015305254),(1265,1585336894333091927),(1266,572025878327312444),(1267,1148538315999994054),(1268,9076816018191502762162),(1269,139104933036248),(1270,1157562003633438744),(1271,684600476050317336),(1272,274854729019115366590001463342),(1273,2576140874392781259207890914787391),(1274,136905707946137),(1275,9445881522749001547998),(1276,3137847),(1277,4686022485557972975654),(1278,83568722378775),(1279,9408947487359112798355),(1280,9335106447525834768546),(1281,115461875015701),(1282,21475876912),(1283,1878069772278267964),(1284,4612235510914550038588),(1285,4612235510914415722556),(1286,169328817643556),(1287,1139536614974398628),(1288,170428463489062),(1289,4686022487209388245054),(1290,572024229395562527),(1291,95668787273862),(1292,109413085282471),(1293,139653278580777),(1294,1540298698834763846),(1295,226505905651804),(1296,3579082729298824781846),(1297,3579091739247999860806),(1298,1711437685778645084),(1299,170432825565222),(1300,4686035998005317124127),(1301,15385147558008279416877),(1302,436900847075967036),(1303,15301812254),(1304,1387177408264028180),(1305,563017030140674077),(1306,279256165802983444),(1307,140753461969069),(1308,1400671166997774358),(1309,77380550686334786272362700),(1310,1148555905367113890),(1311,69827377405990),(1312,3210102802481169088534),(1313,15033172031),(1314,20871348255),(1315,118761685811348),(1316,9445804940111704883334),(1317,77380550686334786272100524),(1318,810717758425391156),(1319,1148557009912316094),(1320,9076816018191838306482),(1321,125356405588009),(1322,1720444884831887391),(1323,13023964316573926596628),(1324,125909249327237),(1325,70730683680981960566825122),(1326,136905707823257),(1327,141303956201598),(1328,1108009218291196054),(1329,139653278924926),(1330,141303955308668),(1331,12819218605),(1332,138546786803735),(1333,139103590695076),(1334,2531609),(1335,98966516506685),(1336,1139547610896007344),(1337,16711868600),(1338,1144034165945630846),(1339,1139536614974136484),(1340,77078245480477032680317118),(1341,139104933036216),(1342,139104932913336),(1343,1720444882952634419),(1344,15238406790593871593510),(1345,571978045477560328),(1346,279244069295800328),(1347,2810165),(1348,1697904893777821703),(1349,1711436586065600541),(1350,153934379556871),(1351,2629913),(1352,175936893616188),(1353,98964569841716),(1354,170426852696089),(1355,9445881522749001547966),(1356,14361501719),(1357,117661570228358),(1358,9445854497300261953670),(1359,1955580071587468181512),(1360,1261048029516038149),(1361,170427859386390),(1362,118761349423125),(1363,34088887304214),(1364,8781681617762845589669),(1365,1108009767241474203),(1366,1540278906014556182),(1367,68723033817119),(1368,139646433157143),(1369,1121531561642467481),(1370,140753461944496),(1371,118210654806169),(1372,103367843513964111937658905),(1373,1153058410315129016),(1374,1121523316177813670),(1375,74357239914028594649227462),(1376,9076811514592278274246),(1377,2576140873485644109582156943425570),(1378,9445746394417134690464),(1379,9076870067985174544455),(1380,7969822190145161576581),(1381,136904701575352),(1382,136904298922168),(1383,12027736547755672788998),(1384,15436029993),(1385,1153060609606852796),(1386,1108012517093875847),(1387,972892981387763865),(1388,9445881518900173889726),(1389,1022420481855627428),(1390,1022418282630906004),(1391,170430141087775),(1392,1148548762367180966),(1393,1040457422433992870),(1394,1135011021691650204),(1395,572017632124321840),(1396,14094852773212156780566),(1397,1711437685778513980),(1398,1108016365720871110),(1399,972892978166177925),(1400,1720444885033402430),(1401,8120680496),(1402,69827108929567),(1403,77380661402821425928437922),(1404,1135033560404377661),(1405,138548934672445),(1406,93701196901652660139024406),(1407,77380587570812985120686244),(1408,9445746397716005191887),(1409,9224493560170953719986),(1410,950367834143244420),(1411,66498889887485050399801476),(1412,589887),(1413,125356406153268),(1414,138553766936697),(1415,8120664095),(1416,68727597162525),(1417,136347495112727),(1418,210015244501051),(1419,9445881522749001416894),(1420,14647012050794166018052),(1421,1261023840260128773),(1422,1585320401323122719),(1423,170428463235091),(1424,170428463259667),(1425,1585336894333083677),(1426,77078171589914098054824056),(1427,170429872848918),(1428,16643981375),(1429,1153060607593251003),(1430,136347965653055),(1431,1720444884026662943),(1432,14093884498193632993367),(1433,1139547610292125880),(1434,990910679371653277),(1435,1139529467074879645),(1436,9445872513899875115196),(1437,990910679371653253),(1438,572010484359102495),(1439,14942159953224739758086),(1440,1720545490481061935),(1441,1585320401323008017),(1442,1261048030589820950),(1443,1396185707030241305),(1444,1265581322467524670),(1445,125358822563987),(1446,1589840493758890006),(1447,208924121587772),(1448,120960776290325),(1449,208915598762076),(1450,74357461319992924943204486),(1451,208915598639163),(1452,1116978477884440637),(1453,1720444884831576111),(1454,1720444882952527919),(1455,17114800281),(1456,1148557009711120606),(1457,1139542110049312935),(1458,11252991316006586122306),(1459,170427591024662),(1460,1711436584051941421),(1461,66522131365896),(1462,1153061707843240112),(1463,389329884951174371177439045442866040242194),(1464,980480551227314684194674253890),(1465,1382790497486574173689316830798016512346079236),(1466,15436415097),(1467,210015244607582),(1468,10551960975468025602070),(1469,120960709066900),(1470,14094897809210108289103),(1471,175930384293947),(1472,1589840494832894014),(1473,108312969494662),(1474,175930249535519),(1475,10551758312384208519190),(1476,136903963369620),(1477,1026940575633997924),(1478,169876224393236),(1479,1585336894333091871),(1480,14093884496543492988990),(1481,175938504425532),(1482,1720444884026376251),(1483,76170591758970140002320532),(1484,1121511769090990233),(1485,140204712566957),(1486,140204712886460),(1487,269902968788186869195566759980),(1488,1148553160413692070),(1489,14905446625006944854050),(1490,981902380337037398),(1491,1860056473280430142),(1492,1445725307562344510),(1493,9408947493957323702462),(1494,136354743648297),(1495,1585335794821480477),(1496,29058646076),(1497,572024229194088508),(1498,4686022485557973049373),(1499,519972560299795235629690440237427221430306),(1500,4611965257548881379348),(1501,176473294143496),(1502,103366442524835),(1503,12818784304),(1504,69825296990230),(1505,126450615779369),(1506,1026939476390346884),(1507,126459139006505),(1508,136904701313177),(1509,16980582615),(1510,633901773896631307477961785506),(1511,74357129233564152391467154),(1512,8634058124478226407589),(1513,8634103167071704154309),(1514,17114800343),(1515,70730573144656898392965268),(1516,1153060608197173405),(1517,119688342092277903713206338),(1518,66522131382292),(1519,3579091732646768836616),(1520,99515802632220),(1521,69827377766429),(1522,176475777417238),(1523,67624126349334),(1524,9150148076490566377497),(1525,896315842521899142),(1526,154489907298326),(1527,9076838540037124849798),(1528,463904849701183510),(1529,972892981387763859),(1530,1139534415212748953),(1531,963817601807622152),(1532,70728949664524332602507421),(1533,14647174186978827886598),(1534,170427658002457),(1535,130307430326404),(1536,1116958680835891208),(1537,1288081172555046926),(1538,170431214927919),(1539,3456759802610970293227335504126470134083764228),(1540,175930249420817),(1541,1585320400517718047),(1542,139103724937380),(1543,1148554810150936802),(1544,9445881514501254799550),(1545,1153058408234418329),(1546,1139537714687156393),(1547,1585320401457192977),(1548,21475876924),(1549,950360688592978068),(1550,9335174032859279851704),(1551,1139534415279980692),(1552,1153060609606852828),(1553,1540298698834763798),(1554,1724948484660625468),(1555,38388006895683748747452445),(1556,4612122919274464043068),(1557,65288783476248604302254213),(1558,3579082729299630088214),(1559,31133418946813199999639574),(1560,74357424381469331744276614),(1561,11363649242107861958661),(1562,7969822190145161560199),(1563,4538335942979625869334),(1564,120960977502356),(1565,125909249466541),(1566,140754200355000),(1567,9408979023553500029150),(1568,1585320400987488287),(1569,129757876101284),(1570,9408852909568585629841),(1571,129757876101316),(1572,1108004270018969750),(1573,1121527164602982497),(1574,9224480048822248685746),(1575,136904298659993),(1576,123709823836308),(1577,1153060608667295932),(1578,3579091739248268337174),(1579,563003285842878486),(1580,14020966716625669029933),(1581,1711543788650594349),(1582,572025880273862718),(1583,1153058408905506969),(1584,1540278906820018201),(1585,1139536614974202025),(1586,125358017388679),(1587,140204444541154),(1588,3088695),(1589,2547833),(1590,9445872497405053149372),(1591,66524614664214),(1592,9224480049372071608498),(1593,169328817643540),(1594,140204444541157),(1595,4685909895569302077462),(1596,9187491980684071469216),(1597,69827377725469),(1598,2547999),(1599,7268863942938726662278),(1600,193528073035870),(1601,4685909895569301823513),(1602,1540278906014343187),(1603,21475229727),(1604,66498668558093459783843974),(1605,1153058408234393753),(1606,170982581944430),(1607,1153061707440578750),(1608,210015244730478),(1609,1544804497686716438),(1610,9445872513899069669533),(1611,1261055726097432584),(1612,12617996332616565071891),(1613,9371914347487110922366),(1614,8523368657784919343254),(1615,3375225),(1616,12618036865013211799574),(1617,1013430876531761305),(1618,423365854844108825),(1619,170430141087763),(1620,65289927187903518518485139),(1621,8412706204991989383300),(1622,139652338819167),(1629,139104932790487),(1637,66524010504214),(1640,8449455562006065258644),(1641,1153061709118496990),(1642,175930249560117),(1646,1139548160517439645),(1647,16711950551),(1650,170432825540630),(1651,170432825565206),(1653,8707894651363075236021),(1654,1153058410314768537),(1655,140754200232147),(1656,9445872513349314085012),(1657,139104127328388),(1659,1261048029516054545)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2732746,get4 s2732746 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2732746 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32be2598323137d 0x64c2744cb1821a 0x32ce31b89f68327 0x173265ac431058d) (w 0xbbc30149cd939a 0x9dc5f2832c996f 0x1440884be5862e 0x2d2a65cc2b1055e)) (q (w 0xad241cc0d91072 0x105265ec323021a 0x187a256c0fb095a 0x1bb41af4cbf82da) (w 0x33062db840c8ddb 0x134a661c0fb0251 0x5021ccc4d70732 0x59c561414182ce))) (q (q (w 0x68e0b381a29587 0x32326c1670c99 0x59c328400d82ce 0x196e0b3865a8ca3) (w 0x1962329c1670ca5 0x59c35b465982ce 0x1ae60b386b88d6f 0x195a359c1670d65)) (q (w 0x59c331465782ce 0x219e0b388668cc7 0x25f25dbc167176d 0x59c5d1497d82ce) (w 0x2dce0b38b729747 0x2c6236bc1670dad 0x59c6034b1982ce 0x9ee0b3827a980f)))) (q (q (q (w 0x166a0b3c16713b1 0x25f24ecc25b079e 0x10d44484cc587a2 0x11043cb4cc78f46) (w 0x331e6638cc98866 0xc742548a7f1469 0x196435681d0999b 0x1ad635a8712999f)) (q (w 0x12c32d4cd7831e 0x564061817d02fe 0x1abc388818f0196 0x135c1cc83b70706) (w 0x1b6c34e853d09a6 0x1322025c6e3129e 0x196435b415988a2 0xcbc002804a82ff))) (q (q (w 0x188c46c89af199a 0x7c2025c4a9063a 0xf643c0418f838a 0x2ec43b74ccd9106) (w 0x12e18e804b19b3 0x1a9a66dc15302ed 0x2dba670c1ab0cb2 0x196432986b70d1e)) (q (w 0x2dbe2df8cb28d1f 0x22e260ec4371839 0x1cda659c5bf0b82 0x227400f80150036) (w 0x33a632d838299c7 0xcbc19a830d1745 0x31b61d48c6c99eb 0x33e60fc803103e5))))) (q (q (q (q (w 0x147452dc19914b5 0x1abc388847499f7 0xa340158ce08d5f 0x84418347118516) (w 0xd9c28f4ce1840e 0x1be267ec5c903ae 0xac267fc49f0932 0x2b1a680c315148a)) (q (w 0x4041584ac7838a 0x3ec20a4d0384ee 0x341e02c8a9a9a0b 0x342628d805f0a31) (w 0x2842685c5470a8a 0x12bc5614d0d8396 0x51a561c61f11b2 0x343e2e185a707da))) (q (q (w 0x18b230dc61b0569 0xd4c28e4d118b8a 0x345608087749a27 0x1bb268bc1010831) (w 0x33743e146ed8cb6 0x169463047c39182 0x41c20a4d198566 0x19241f185909a37)) (q (w 0x150c2a28989113a 0x14dc43f4d1d8a8e 0x347445e882f1a3f 0x3476109820d04e6) (w 0x2f02690c31715e5 0x10625e0c4a10202 0xe2a691c4a11926 0x18d21c5cd0b0722)))) (q (q (q (w 0x140a5dfc5c5177e 0x85c10988a912b6 0x23124adc5470a86 0x15144c488bd1a42) (w 0x348644e825b0a8e 0x1d443a386d51501 0x3482692c5cd1503 0x22744c488bd177e)) (q (w 0x96c2a385450a92 0x34865938c60977f 0x23a43a886d50202 0x171431a4d278e8e) (w 0x15241858317118a 0x2a6a694c6f70a8a 0x14640f685dd086e 0x22f42e0851b1a16))) (q (q (w 0x151c1c885451a52 0x32d25dfcbbf1a3a 0xfb401d4cb587da 0x246c4ca4d0b8906) (w 0xc5c2e6874711d2 0x17142e088c5117a 0x17c1b3888f0a36 0x2efc24b85470a8a)) (q (w 0x19b43f04d2986a6 0xc5c692466d84b6 0x19b42ee88bc9a4b 0x151c2a2851b03da) (w 0x2efc20e85c91a3a 0x19b61c88d291536 0x22f268ec5450a39 0x203c2e088c51a4a)))))) (q (q (q (q (q (w 0x151468e81c50a32 0x19b45df84970a8e 0x2efe18a87e08cdb 0xb7417482eb0f85) (w 0x275c3e1c5430a92 0x275e2e687510dca 0x275c423852512b5 0x21fa4ebc66d1166)) (q (w 0x171c3824d1d8a56 0x2a5a382c5450a92 0x84c2a28637064a 0x1e82109c5bf042e) (w 0x18cc1b4888f1a06 0xbac19686db11d6 0x26a431688470616 0x16fc12d85450a92))) (q (q (w 0x22f431e82131182 0x10f445e421393ae 0x149c459432593ae 0xb7c17386b89a4b) (w 0x246c46e88ce9a53 0x2f043d04d2b91d2 0x22742198441111e 0x275c45e825b064a)) (q (w 0x2272192c213118a 0x223c5e08d2d8c92 0x2f9407c87e09a5f 0x34c612d88470f86) (w 0xaec2ef8a731a5d 0x2314192825b1a62 0x34be4eb88bd0426 0xa9430581750611)))) (q (q (q (w 0x38c49681ef0276 0x177c10b820d1316 0xafc4fa85af0b5a 0x59e2588166841b) (w 0x219429c85e30a2a 0x190c460421784ee 0x246c4ce88f3042e 0x1b6c36e8107021e)) (q (w 0x211c3e1832d17ca 0x29cc4478317041a 0x83615f85df04b6 0xafc10bc6430bbd) (w 0x34bc10687a08f87 0x23144eb88bd064a 0x14bc43f420d8426 0x84e417866d1166))) (q (q (w 0x84a192c52f1165 0xbbc4be420d841a 0x19b6328867c8427 0x76233ec5af0545) (w 0x17c1b541d980be 0x34be175845693af 0x140a698c04b0fc1 0x340a699c5470a86)) (q (w 0x8342c949c7938e 0x180269ac5430a8a 0x38c1524d378bc6 0x24243bd86229a73) (w 0x128408083171926 0x34f63218d349a77 0x255a69fc63d1a69 0x1454204876d08ca))))) (q (q (q (q (w 0x11044fa80e30b5a 0x34f42ca83cf1182 0x12842a18545041a 0x34fc462897f111e) (w 0x25fe1758d3092af 0x34fc4628d3d1182 0x297a4abc957108e 0x20bc42381cb147e)) (q (w 0x22cc4ab82bf057a 0x34d42a385451312 0x34d46968d3d1182 0x146c0e28a2692af) (w 0x349252fc5470a8a 0x10f444e887f1312 0x1774692c5470a8a 0x21fc4c483249a63))) (q (q (w 0x151c2a2843d113a 0x1774698895b105e 0x135c226828a864b 0x16542508275079e) (w 0xfe444e888f0b7a 0x15142a4843d14e6 0x230417588c5041a 0x150c2a385011a7a)) (q (w 0x34944548d33033e 0x34fc2ee8325108e 0x242428889fa864b 0x34ec2508c931a46) (w 0x34b4226c101062e 0x17042e188b3111e 0x34fc46285e3064a 0x1e8469e88c11a6a)))) (q (q (q (w 0x1134026432592ae 0x255c3d082bb105e 0x34f446085e3064a 0x151c2a289891166) (w 0x211a2a4cd3f118a 0x230427c854912fe 0x152669f8d3d118a 0x20bc0e586710fc1)) (q (w 0xc944ab87a10576 0x26244598d3d1182 0x151c69f88c50a8a 0xc5c13b86ce864b) (w 0x67c192884705d6 0x23042a488a91a66 0x34b469f88c51a7a 0x37424a43259a6a))) (q (q (w 0xcd22a4c4070816 0x2a3c66147218e42 0x24243bd47a18666 0x22a628a89070ef7) (w 0x25fe18b89578202 0x301a547c1a50515 0x345a692c0c90182 0x256c4174d178942)) (q (w 0x34b613c828a92b7 0x34c6252856b0c39 0x22f2699c6570e59 0x20be41783251a3e) (w 0x1b403386510d79 0xc445ca4d1f84ce 0x34d60358658972b 0x72635981c90ca5))))))) (q (q (q (q (q (q (w 0x196a69ec2ef08ad 0x180269fc0f501fe 0x2a6a6a0c5e705ca 0x11c68c4d4380ba) (w 0x1aa26a2c1010092 0x1ada6a3c1d10cc6 0x19a26a4c31b0622 0x71415a466981ce)) (q (w 0x14dc298895a9a97 0x256e43f8325117a 0x34761928d1d1179 0x3536388821d0515) (w 0x2364028810702cd 0x23cc48d8a270562 0x1d243a386d50cce 0x178c17585cd0ea2))) (q (q (w 0xc5c2c986471182 0x21942a185390a8a 0x211c13b889d041a 0x59e19288bd12b6) (w 0x223c2e48c6b14bd 0x22f468e88b302ce 0x59e4ad8847064a 0x23142e2838b101d)) (q (w 0x3474459854702ce 0x1904382420d8a8a 0x59c462820d111e 0xedc4be4167913a) (w 0x4344848766841b 0x11b45a1438b8946 0x150e1c587e08a73 0x1aca382c10f0ca5)))) (q (q (q (w 0x78450847e1861a 0x343404865865a 0x70c0fa46819972 0x1b542a1888e913b) (w 0x17343a388e90ea2 0x59e0b38325117a 0x14ac4598cfd10a1 0x211c50881c510fe)) (q (w 0x1b540b38bbf12b6 0x151441785cd0ea2 0xc9445e85470722 0x3fc032812882cf) (w 0xe4634987ce864b 0x18022a1c54f0c01 0x15044dd45458bce 0x69c14845478a76))) (q (q (w 0xbbc2a1482f85ce 0x151617185448a87 0x14fe2a0853f0e7d 0x203a18fc5eb063d) (w 0x22fa423c57309ea 0x34b2428cb4f05d6 0xc64359487f85ca 0x1834283488f861e)) (q (w 0x55e0ab832a9167 0x1cfa195c1e31095 0x13d45d048bd84f2 0x16c428048c18b8a) (w 0x17142c08c3e918b 0x297e0838b1e92b7 0x86258fc1cb06bd 0x59c525421982ce))))) (q (q (q (q (w 0xc160b383049497 0x28ea17fc16705fd 0x59c5004a3b82ce 0x560b380149403) (w 0x7a00dc1670035 0x59c312401f82ce 0x2d0e0b38bcc8c4b 0x2f4a5d0c16717ad)) (q (w 0x59c5fc4bbf82ce 0x26960b389a4979b 0x2f423c8c1670f21 0x59c67d4bd182ce) (w 0x59e0b38a5a97a7 0x201440d88c11011 0x5439e4a5b8332 0x2fe618986b697af))) (q (q (w 0x1c6a635c01f0e01 0x32e600a801f0036 0x2f5a67dc5b10c55 0x140a5ebc01f0036) (w 0xa9a68ec1af0ab6 0x4d2696c19b032e 0x7c37d4d4f81de 0x21c01f4d51802a)) (q (w 0x21e2cf828a807f 0x31ae00a801b18d5 0x1c446a9c21d0659 0xb9c35b4d558516) (w 0xbc43d74d5785be 0x356e04386029ab3 0x1f526aec359082d 0x357e00d8015003e)))) (q (q (q (w 0x35726b0c7670fcd 0x60c3b94d5d821e 0x9c40fc4d638f52 0x359e0d9845e9acb) (w 0x492031c0630251 0x9b410c4d6981f6 0x1a8c0d54d6b84d2 0x7c00d80208d47)) (q (w 0x8bc30b4d6d802a 0x35c650086129adf 0xa2a6b9c64119a5 0xcd26bac2e7034e) (w 0x6c6a84d77843a 0x90e12181d09aa3 0x23e26bccca714be 0x1f3a6bdc7510d1a))) (q (q (w 0xf6c2754d7d91b6 0x2d6c1964d7f8c8e 0x30842ab88c49b03 0x360e48d8c90918b) (w 0x33e26c2cb550a3d 0x18dc49c4cf984d2 0x32563228c949273 0x146a6c3c1af14ed)) (q (w 0x15f42cb4d898aee 0x280430682691b17 0x363e3238c209b1b 0x8626c8c5630431) (w 0x28043bc8adb14ee 0x1de60fb81fb0492 0x364e03f80790e01 0x365606d82ff0555)))))) (q (q (q (q (q (w 0x1de60d989ab0ef1 0x246c158859f0c3d 0x18dc4d449ab8daa 0xc6c46c4d978b7e) (w 0xa040d682189b33 0xbfc6cdc2a50556 0x367e6a281289b3b 0x1f426d0c2470c3d)) (q (w 0x1e41a34da3862a 0x1bcc3bc8a6b00fe 0x171461f46f38366 0x130436447798afe) (w 0x59c6c44c3f8976 0x16c42f98da58432 0x360618d8d809b4f 0xa326d4c5690a39))) (q (q (w 0x199c6aa4dab9212 0x16ac2824dad8dca 0x36c612481dc9b5f 0x2462699cd330aa5) (w 0x13ba48ecaeb123a 0x2eec1974db387be 0x36d615f8c4e9777 0x33a26dbc5c11b09)) (q (w 0x36a21adc35d06b6 0x25d41584ce986a6 0x36a63b387e292eb 0x36e623d84870d91) (w 0x2fe26ddc3c50d91 0x16c45354bf9861a 0x339a6dfcd8f1b7b 0xc143124dc18daa)))) (q (q (q (w 0xc143094625900e 0x37160cb8a6a9b87 0x14640e283531481 0x160c4bc4a418a36) (w 0xf0427545838432 0xf2c58b4dc7878e 0x2fba58bc5ef0c5a 0x11445eb4dc991ee)) (q (w 0x373633382909b97 0x147a093ca6d024d 0x29ac4024dcf80b6 0x65c0ce87eb0a66) (w 0x374e2c0851a9ba3 0x261e41489871069 0x7c00a801b0dfd 0x35ee6bd85cc9bab))) (q (q (w 0x374a6ebca6d0521 0x374e2e2821902ce 0x29d26ecc55d0b35 0x8626edc5730aea) (w 0x35a43f14ddd8abe 0x377e14886c70d16 0x37862af822b0b25 0x164a6f1c04b0fc5)) (q (w 0x379e6c48de58492 0x16426f4c55d14e9 0x94c6f24deb8afa 0x3796294887884a7) (w 0x2b4a6f6c96114fd 0x155c2d485ab1286 0x35a43eb4def8c86 0x37ce6f188c89be3))))) (q (q (q (q (w 0x26226fac1c519d1 0xd5c1694df79bb6 0x37ee29788429bf3 0x355a6fec52f1169) (w 0x17cc6c84dff8cb2 0x1584249860e9b23 0x380602587868927 0x2c5c4a88dcb0c25)) (q (w 0xcd418582dd149e 0x372e2df85ef0666 0x185a5efc07117bd 0x364618286131b22) (w 0x29da701c2cb060d 0x1a0a53bc5631ade 0x122c6c84d6f9326 0x381e0d0828a9c0b))) (q (q (w 0x30726f6cded1469 0x10c46854c1d8b86 0x1c2631d87089a17 0x37123f6c6470fd9) (w 0xf9c2564dc5833a 0x343e2198d0e895b 0x3672376c33b0dd9 0xae43794d2d9a5a)) (q (w 0x2ef65de8d9a8de7 0x35e21adc33b06b5 0x3c5ff4d79800e 0x103427f8c891b37) (w 0xa942da86150b76 0xc0c07482ab0922 0x191421e85de9913 0x265e5ec89969b3b)))) (q (q (q (w 0x325a5ecc0fb1859 0x14d43cd4c2d80e2 0x125c4c9878c992f 0x1fa466982bd0616) (w 0x382631b85ef1006 0x20d4705c52f1109 0x29942ef4e0d9172 0x18462ab86109c1f)) (q (w 0x1e6a708c3c10a31 0x1e72709c79d0a4e 0x17cc6ee4e158a5e 0x377618286130c2e) (w 0x318270bc57d0b31 0x9a42cd437386e6 0x386653e884298c3 0x350a62fc2bf18bd))) (q (q (w 0x1cd42b84d438792 0x2ce659c89588e6b 0xcba4e4c9c90d05 0x96c0c74ded9bda) (w 0x22bc29388b8831f 0x387629388ae9c37 0x229270fc52f1171 0x149c4144e218a6a)) (q (w 0x357a712c82b1c47 0x18dc2df89f70af2 0x27f608089fc9abf 0x357e24b84a31abd) (w 0x389e3f4824f1181 0x22d4714c52f1101 0x13d42bf8c0e9c57 0x1b6c0ab817c9c5b)))))))) (q (q (q (q (q (q (q (w 0x55e36988eb0d3e 0xccc717c9930db5 0x23a43438d9e9c63 0x367e36d86df11d6) (w 0xc5c2b681711809 0x38ce321893482e3 0x20aa71ac75d1045 0x2f1e5e388290a4a)) (q (w 0x1d7471a85311051 0x2a046fa86229c6b 0x246c47484a10eca 0x16a46c44e378e8e) (w 0x209c29b88769c73 0x13d44768c429c77 0x38f62ab8b7511db 0x38fe45785251171))) (q (q (w 0x3906298852510f5 0x2294721c52b10f1 0x391e29588849c8b 0x14ac43b4e499172) (w 0x14ac41d4e4b9132 0x14c443b4e4d9086 0x2cac10c4e4f912e 0x14944044b2b9402)) (q (w 0x39047224e51900a 0x206c2b98ae09c83 0x1e52570c199033a 0x2f4a722c79b0a62) (w 0x8442bb87b31a0e 0x201429887f88f67 0x394e2d8861297a7 0x39560ff82df0e21)))) (q (q (q (w 0x395e13b87670fb5 0x37b272cc2e91bc5 0xdbc26b4b2d965a 0x18745be89f29cb7) (w 0x1dbc1cc8b7711ba 0x187619e859d0e4e 0x23244f9c64710d9 0x14d444b4b779146)) (q (w 0x1c40d28a9e9cbb 0x397e29a8794953f 0xa3a481c9030249 0x3d4481428f971a) (w 0x237c09240f587d2 0x240e07f841491bf 0x38cc2ab898112bd 0x11f42468d50971b))) (q (q (w 0x398e2bb85989cc3 0x2964732c039081d 0x1ed448a4e67869e 0x20643c247b58bde) (w 0x191c31c88a29033 0x10541f3861c9cd3 0x1234364461d8942 0x92c10c4e6b88fa)) (q (w 0x39be4d287e89cdb 0x27ca6f6c31d1bd9 0x12346b64e718b82 0x2962739c49108fa) (w 0x398a73ac4f5036a 0x191c6ee827107c6 0xb8417686b69cef 0x39ee1d183509cf3))))) (q (q (q (q (w 0x1d4273ec2790519 0x370608085cd1b82 0x17342b48d131a4d 0x352c080891b197e) (w 0x327c65fc10111d6 0x1dd46fa82c89a27 0x35c39e42c99a2e 0x1a0c4758ce69a2f)) (q (w 0x1f8a6a5c10111f2 0x39fe6b48df59ce2 0x1a0c47587671be9 0x23226fac2771cfe) (w 0x23ac681830b0fd2 0x35ec6a588f90d06 0xd641cf83789cff 0x1aac1ea81d109b2))) (q (q (w 0x126424f86b312fa 0xb9c6bb829086f3 0x35141bc8866873f 0x1acc35581d10002) (w 0x230a1bcc101000a 0x142c1cf83790fd2 0xc2c13b81010566 0x1f6c6818313061a)) (q (w 0x1b8c39382770ece 0x267447588e90de2 0x1a0c344868b0d1a 0x37d40ef88f90d0a) (w 0x36a26a5cd7b1a96 0x339c4424d7784ee 0x1ba43894da98202 0x24840298477159e)))) (q (q (q (w 0x134c1cc84d707ce 0x293c24b84150832 0x37d473f87db1b52 0x340c15987670616) (w 0x267447588e90e4e 0x23e434286830d1a 0x35ec080850b0bfa 0xb22374cd4b04ee)) (q (w 0x128408088e91236 0x1c4e18a89c68593 0x202c13e821f06f1 0x1bc447482b1056a) (w 0x2d9c34687270d12 0x404092868311d6 0xde418587e886f3 0x213431b8dcb1076))) (q (q (w 0x1a0c34582c90dc6 0x17044f9883f024a 0x77c3748849108a 0xde66bd81010a16) (w 0x1b4c3458c2d1101 0x1762374cd771062 0x339c2e085fd14ca 0x404092868311d6)) (q (w 0x35ec1bc82c10dd2 0x142c1608e188dd3 0xde43748d7b1092 0x1ba61cb897c86f3) (w 0x9dc378c7670f0d 0x1e9c250895c959f 0x1bc2616c5e10bde 0x173413b87510daa)))))) (q (q (q (q (q (w 0x35de3c787a31a97 0x237471b4d7b86f2 0x36a625087471236 0x43c15980530831) (w 0x30cc54387649b97 0x91c28e8ccf06a6 0x289c52f810f038a 0x9dc002850b19ce)) (q (w 0x2062543c569062e 0xa3440cc2dd05d2 0x1e6c54386cd133a 0x237431185691896) (w 0xc5c2508277185a 0x1b545674a8783be 0x1762543ca870ede 0x1e642e08a870582))) (q (q (w 0xde43c78d7b1ce2 0x370a543cd7b0c86 0x23ac3784acf8922 0x9dc40c828d0d82) (w 0x1e9c31b85ef0f1e 0xde61bc8d7b150e 0x2a6a378cd6b0fd9 0x147c28d83c90036)) (q (w 0x17c420681670696 0x13d42d485b30be6 0x30b629a88aa950f 0xe5400d801f0681) (w 0x10326bdc34f0696 0x545df801f068a 0x104a5dfc3950036 0x2382209c33b067a)))) (q (q (q (w 0x3fc6e1c06706b2 0x1c2c65787e29beb 0x339c36a876f0da6 0x2ba26e0cdc10202) (w 0xc5c6894e198202 0x287a6e0cdc11092 0x3c54e4a1f8942 0x29c466083c106a2)) (q (w 0x9a46c4855d0aae 0xcec19e8764953b 0x1dbc65887da8677 0x339c36986d50e16) (w 0x32c66e08e710202 0x339c64989f9137d 0x32c471bc4a1062e 0x75454e4cb18202))) (q (q (w 0x15dc2e087910c4a 0x189632184911bba 0x2e3432a47918582 0x2f43f78625103a) (w 0x32c46e083791076 0x2c8c1e88b728c4b 0x1c7426b84d30732 0x31408082c91b86)) (q (w 0x17f441d86250f62 0x20fc2508837108a 0x32c41bc8dc11ce2 0x19561f78d7a8c4b) (w 0x1b5413b8bfd0fb5 0x157425d8d6c953b 0x17142658cd30e12 0x39a43e487bb0bde))))) (q (q (q (q (w 0x20d473b8782971b 0x32c640d807100de 0x1a346e0ccc30fcd 0x17342488cb10ea2) (w 0xde40638b8d1192 0x12ec5df4cb18c4a 0x334c38481e30aba 0x17bc2e284cb177f)) (q (w 0x39a405e8cb11cef 0xde40638b8d0922 0x2a743a84cb18c4a 0x221254ec89f0b9a) (w 0x124454e8cb11cee 0xde406380bd171a 0x2dca54ec6251cd2 0x135c1cc80490766))) (q (q (w 0x239425680d10252 0x21c465687e701f6 0x340a256c4111186 0x253c25687e90616) (w 0x1d3c36a868d11d2 0x17f42e687510e8e 0x2a741bc80c90c4a 0x264c16e866e953b)) (q (w 0xc2c24b86130fc6 0x18e43f48cd30922 0x2a7446487c50bde 0x19be1bc80c70c4a) (w 0x12b23c8c79114f9 0x12b6345870b129e 0x1f9c25686d30ecd 0x18942fe88a304ee)))) (q (q (q (w 0xde43378e710192 0x355c34f8b78895b 0x244c71889c70da6 0x370c32c87e90616) (w 0x1eec3d487b70946 0x2a7608080050f82 0x2de61c28389098d 0x12b454e8ae10f21)) (q (w 0x31c31280bd1ce2 0x19bc1bc80c10192 0x19be2468bd6895b 0x132c241863b177d) (w 0x17142f78379017a 0x2a762568625109a 0x184c16e8e2f065d 0x2a7441f84a30bde))) (q (q (w 0x1fa418586390fa2 0x2e3631284ad109a 0x210402785310dd9 0x23a4423818111ca) (w 0x3141d883c70d42 0x131c393871d07d2 0x11f40688bd90f62 0xc2c5c684650922)) (q (w 0x128c31c87e919a6 0x1f4407d8a9d107e 0xde428584111092 0x1894256884d0bde) (w 0x60623e866e809f 0x1b6c38e867901a1 0xc2c3c889930f62 0x20fc3e884a30fd2))))))) (q (q (q (q (q (q (w 0x1fbc426804f1ce2 0xde405e8625095a 0xc1e1678306809f 0x12ac263c3e70829) (w 0x193433b80cc8c4b 0x42c433464d800a 0xac145466f8ca6 0x2a408588190c9a)) (q (w 0x29546578a7f0bc2 0x1d1c33388e91236 0x173442e831d0ea2 0x1e1c32384b30f1e) (w 0x1e8c3d383790f32 0xfa468d410b809e 0x135c5918b708ddb 0xc5c6d448198732))) (q (q (w 0x1e9c08588e58b9a 0x1d92085c04f0f46 0x237431181c519d2 0x23ac474891b13b6) (w 0x53454ec3170942 0x1e443c28277062e 0x39c43cc878b0f1e 0x1e9c1bc80bd0216)) (q (w 0x13c6bb410b809e 0x184c67089a4829b 0x1e141748a2d08ca 0x1e2c3f487910616) (w 0x1e644f786370bde 0x5341bc80bd1ce2 0x42e027878f0216 0x12cc0868905193d)))) (q (q (q (w 0x2e2c2988dd4829b 0xd141a082c686f3 0x6c00a801f072a 0x13bc0c9874507be) (w 0x1e46323843f0906 0x1f9c4f7c2e91831 0x1b5413b87670f52 0x6142e687510dca)) (q (w 0x244a5b8c10b0f22 0xba419786db11d6 0x1f8c3e2831d171b 0x1e440c28b711192) (w 0x1ae439d4b718216 0x1b543fa87da8e77 0x228c44f85cd0ea2 0x5343e847f596e2))) (q (q (w 0x1fd63fa884d1092 0x2b2a5b8c351058d 0x11047194bbf857e 0x1fd608587f5195f) (w 0xaa24aac955151d 0x29b46394cb1837e 0x31c14b4ce9824a 0x26744748daa852f)) (q (w 0x346e09286850d06 0x244a476c55711d9 0x244e191810d1472 0x9dc0868a390ecd) (w 0x23ac474838a9473 0x1dfc03788808717 0x9fc0558ca49aef 0x299e1038a669b53))))) (q (q (q (q (w 0x16f420680b1050d 0xec5ff84069b57 0x37bc2eb4dc38c1e 0x1e9c49588849c5f) (w 0x375c0954e698fce 0x39de17480c71baf 0x155c59983ff0a01 0x1f0e22087c29cff)) (q (w 0x16a42d685d31b85 0x9dc17482969b87 0x23142f88d7a852f 0x17c461048c59842) (w 0x311c2ba83ff1af6 0x3a0671985571896 0x8fa741c06f0f05 0x8fe2e5878d1282))) (q (q (w 0x285c200800f1961 0x32c61278a011656 0x2e745ff829d1981 0x2a6c23e800f122a) (w 0x32c443183c712f2 0x38cc3f48e810b72 0x1e7440a880318ce 0x2e6c0bc84110a5e)) (q (w 0x1e543c58289047e 0x24ba11fc5bf19da 0x8fc3d3492f8882 0x92c4c3423f925e) (w 0x2b4c7308a01162e 0x1fac71184f903c6 0x261e2df85ef0a5e 0x55c0be813f1745)))) (q (q (q (w 0x194092869f167e 0x2a5454286830da6 0x1f5c25183150716 0x208c43e87b70396) (w 0x140808997130e 0x366c206413f847e 0xf1c7308a9b122a 0x32c40928863017a)) (q (w 0x38242dc85b70d06 0x20546338e330fd2 0x4045cd84111056 0x5f63f487de82af) (w 0x9d440a83ef1899 0x264c15884971abe 0x23ac1c5817d0616 0x55c03881290d06))) (q (q (w 0x4040bc85bf0bde 0xa6c1ff850882af 0x78c2ab8ad31216 0x319c404417d8bde) (w 0x11f46554915833a 0xf1c54d8dd5001e 0x32c4092851d017a 0xe2c2dc85b70d06)) (q (w 0x319c71987e90ae6 0x55c43d87d7102a 0x4045cd81790822 0x5f42904157922a) (w 0x8fc09f815682fb 0x12ec669413f82fa 0x5f60808ce882af 0x245623e848d19c5)))))) (q (q (q (q (q (w 0x361c6b580970431 0x25e2ab85b10be6 0x2272489c4b31225 0x227654d8d07001e) (w 0x120c4b18de918a5 0x39042f78e6e930f 0x6144c38ce111fe 0x120c21f87910e8a)) (q (w 0x1bc66149879c8a 0x4406c8caa9737 0xde41f781690296 0x2cac108899702f2) (w 0x52e47f84830602 0x5cc1b68c650819 0x269412a8e03079a 0x16b42e286311afe))) (q (q (w 0x1c242bc87b50982 0xe1424185ef12c6 0x95620888ff07b6 0x17bc2bc84c111f5) (w 0xdb610782151036 0x21cc1a8425584aa 0x38c15c8c1f0b76 0xde6241843f1946)) (q (w 0xf6c59582691c2d 0x120c12a836d0602 0x120c01d8b7084ab 0x23ee04b88c486db) (w 0xc1a163c345058d 0xfbc0b48ca305ee 0x5a621f848312c6 0x122447e8ca31c05)))) (q (q (q (w 0x64c2728185078a 0x3b2183c4c1087e 0x7a46814489815a 0x264c3418cc283d3) (w 0x31360e5889896e3 0x33aa632c1a51ced 0x2ccc4b9895f0b62 0x2262658c5571842)) (q (w 0x11044984ce986ae 0x33ae29488229263 0x3084676c5a913e5 0x10f46784d5f8906) (w 0x366e1ca834499e3 0x33b62418ced0c25 0x35be18a8d6f1ad1 0x32823bcc4c10ef1))) (q (q (w 0x37a608687670b4a 0x382618b84b316e1 0x23ac47483531a41 0x4a40e286830a3a) (w 0x2caa690c101150a 0x1bd45d14e238602 0x233c1238bfa9cdf 0x23743118a811032)) (q (w 0x1ebc4828317021e 0x104441688351336 0x253c3a3891b11d2 0x8e473c4a818e9e) (w 0x1bd41808b2b19ea 0xe641e8846508d2 0x33d25fdc4d709a6 0x11bc26c4e859cf2))))) (q (q (q (q (w 0xcca744c3d51d0f 0x3a141898e8b84ba 0x126474486f51d0b 0x206c3e48bfb093e) (w 0x1dec4df4bfb9186 0x1dee191810d120e 0x91c1de873506bd 0x29fc15787650a22)) (q (w 0xc5c08788dd0c46 0x3421afc4a115d2 0x1cd61c583bd8e3a 0x23ac474891b06bd) (w 0x3a2a46ecc9f0ecb 0xa2471e49bf8636 0xa842064ae992e6 0x379c5ba4aff95fe))) (q (q (w 0x388c57f8d7b0afa 0x16a42ab87eb103a 0x30842f885b30b62 0x210a71ecae912e6) (w 0x2ba44b988ed0a5a 0x15d46f348ed9c7a 0x35ec6e88b751c46 0x16cc2f888ed15fe)) (q (w 0x30844b985a90b62 0x276426c48ed8aae 0x155c4ecc2dd066a 0x1d3c4a787510dca) (w 0x2ba647684650b9a 0x155c57489590fcd 0x17343a7894f01a2 0x253c4f188ed08ca)))) (q (q (q (w 0x23b423285cd0e9e 0x25661c5871c91db 0x5400f83470a01 0x278e2ab8d7b0036) (w 0x862476c8ed1c69 0x23b471d426b84d6 0x2ba6376864c91db 0x35ec00f83471165)) (q (w 0x123423e801b002a 0x379e071840c9167 0x20d271ec38b0f9d 0x3a2e26688ed0c72) (w 0x1d1c40f8a810ec9 0x5542e68e8b0c32 0x17a452a87ce9503 0x134c26b819119ae))) (q (q (w 0x20b440f85fd0732 0x253c3a3891b11d2 0x266c41a85cd0e9e 0x104426688ed0c72) (w 0x41433745e99502 0x1ad423b410590ce 0x1ad60358d3e8cdf 0x2702433c06b1635)) (q (w 0x64426b406b80d6 0xcd20c8c91b11d2 0x101a52ac2ed04c2 0x3743d44095812a) (w 0x2c6e0a687ce9503 0x18e429b88dd1109 0x17a62f484cd11da 0x193246ec3d50705))))))))) (q (q (q (q (q (q (q (q (w 0xe2c3f348ed8056 0x78c1af888499af 0x1c16083870486bf 0x196a69fc30d0cc5) (w 0x1062745c0c90182 0x3a2467f84d706e2 0xecc2348b729d1b 0x135c26983990832)) (q (w 0x33fc1eb8e8696e7 0x19ac746807316e6 0x9c05f86530ca2 0x1d1c1c5878680e7) (w 0x1cc1f486d687af 0x105420c80270092 0x1ce2098129024a 0x1bb46e58d4d0669))) (q (q (w 0x11945ce82dd04ee 0x1b94292800509a6 0x23a43a886670daa 0x17343a7894f0e8e) (w 0x2dce29287dc8cd7 0x78c569846513b1 0x1b9431c85ef0aae 0x2dcc3a7894f0ea2)) (q (w 0x77c2e6866b0946 0x19ae295883b0bd2 0x1d1c4ecc38b0fbd 0x32042cc4b738b9a) (w 0x1d3c12d894f1903 0xc2c24b85cd15e6 0x2dcc2b987e919a6 0x19ae33585ef0c72)))) (q (q (q (w 0x14ac28587651c7d 0x134c232835e96e7 0x246c4a78b731346 0x1d1c3a786d511d2) (w 0x19ac29585cd0ea2 0xe2c54e87e686bf 0x39042e6874704ee 0xdbc4ca49a38cd6)) (q (w 0x12843b2831709ae 0x1d1c48d88e91172 0x33721b7c74f129e 0xba43e48491150e) (w 0x2a7414580bd05ba 0x1d1c20882771322 0x361c2e687510cce 0x310c0cf85e909ea))) (q (q (w 0x17344d1855706de 0x210a3b2c35f0cd6 0x19ac3b2884d11ca 0x5b4226435f86be) (w 0x142c720466b862e 0x1d9437987948ecb 0x27da379c52b0bd2 0x16ac6c685790786)) (q (w 0x37140f18ad31166 0x18e42f781b318c6 0x142c2f48e411167 0x4043358884932b) (w 0xd7c4ca86f30a56 0x327c1c58a2e8cd7 0x1732379c5e91166 0x239447f436f86de))))) (q (q (q (q (w 0x17a4379836f182a 0x1ca1afc66b06be 0x2d3448386830a7a 0x128418b82c91a76) (w 0x143c20c40738202 0x1ef21b7c8e90eea 0x9a4731450f8a62 0x14ac3ca45e99c46)) (q (w 0x2b7c3ed466b8f3a 0x1dd659f8e788de7 0x395a459cb271941 0x9544c348e586be) (w 0x9540a549878c8e 0x1c920a5c9870c8e 0xfa464c425581d6 0x120c47d8d8e930f))) (q (q (w 0x378470148fb9b8a 0x35ec60f49958af2 0x18ec21f830702d2 0x132c2b1848312c6) (w 0x35ec1ca82c69347 0x5a406a80e10036 0x18ec21f89a3060e 0x158c2b0848312c6)) (q (w 0x191c47d41698996 0xd7c2958877058f 0x3952183ce4116ea 0x2cfc55044cb84f2) (w 0x158e35486ad0ca2 0x3902328c85d0fbd 0xd7c44c8b75058e 0xc5c65f4307860e)))) (q (q (q (w 0x23ee1af8e4e8d5b 0x5e40a587450729 0xc1c30c863b0ef2 0x1fd447d843f023a) (w 0x52e183810b06be 0x258e59f8aa10cb1 0x388a4d1cba70e8d 0x7d2543c2150422)) (q (w 0x14743d98d070536 0x17a46b5857707b6 0xde43c585e99c46 0x59c19486130aba) (w 0x191c2418301150e 0x328c3c58b2a86f3 0x16a42d885b31b12 0xc04543816706f2))) (q (q (w 0x17a21bcc6470906 0x191c1808a8702ce 0x394c2d4851a8bd3 0x388c2f485770c26) (w 0xde40a58e348bd3 0x38d447d83070822 0x59c5e985e88297 0x4740278301150e)) (q (w 0x10443238e350296 0x13e47d8483060e 0x19320a5c6091285 0xd7c71d43798152) (w 0x1d4436a88e48bd3 0x30541af883f0b9a 0x17a6183804f0bd2 0xd7c08581690fe9)))))) (q (q (q (q (q (w 0x38e20b4c04f060e 0x13d46c7855704a6 0x13c1838a010c8e 0x5ec2f481690906) (w 0x374402785e90906 0x13e02785e9058e 0x21e20b4c2e90d9d 0x3a12183c87b19d6)) (q (w 0x14bc40e435f8cb2 0x18260808e368bd3 0x99c35dc6570d75 0x38942978e2090f3) (w 0x370c4f94307860e 0x1e32472c6451b3a 0x20d247dc831125e 0x4046914943827e))) (q (q (w 0x4fe30c813e93e7 0x4042268c931845 0x13c5d6444d8942 0x2a860278a9d9062) (w 0x1a0c34688e90c39 0x2564620461d8252 0x26fc73c832e92b3 0x1bb43828c92964f)) (q (w 0xcbc32c82e10d66 0x12844df8a55164e 0x325c038861c8e0b 0x18740808c968c3b) (w 0x1cc47d461d8a16 0x219c38240738512 0x1b6c34181290092 0xc5c164810113e6)))) (q (q (q (w 0x187443e87b70f2a 0x265c02785fd00e6 0x17041b4810b000a 0x388a024c643060e) (w 0x34842ba8577122a 0x209c3cc8071062e 0x42c02488771002 0x190c18385c106d2)) (q (w 0xc2c69040499542 0x1e642b987e900e2 0x170443b882716ee 0x1b8c3938bfa80e7) (w 0x404094868b0d1a 0x8fc4a1888500e2 0x140248073027e 0x190c1b4810b132e))) (q (q (w 0xc1c55085c1009e 0x17041b4810a8093 0x21dc29a882680e7 0xc5c41a413f912e) (w 0x1247388306847f 0x1dea024c04f153a 0xb7c14543078966 0x333c35481a90cc6)) (q (w 0xac40878d7503a2 0x1b543338a1114be 0xbac49941d184ee 0x187621b891e8967) (w 0x1c163a488f31375 0x1dee1f684310849 0x2bb23afc94d0ebd 0xc7425948fb8aea))))) (q (q (q (q (w 0x250e3218e808967 0x26ea0e3c1c70391 0x15a457341c98a96 0x1be4235864c929b) (w 0x228254ec0050ca6 0xc543d04aa18c92 0x71c58c82b28f43 0x2b9e13b80c10192)) (q (w 0x286628d8a190a31 0x21d444585271111 0x21d42988888964f 0x118c16781649657) (w 0x11ec2f883ef0236 0x11ec27485f10c26 0x66c0ce85bc82cb 0x10942db852288c7))) (q (q (w 0x12e40b24b738b92 0x2e9e1918a1096ef 0x13641ce82f102c5 0x1a1434686950e4e) (w 0x203a0b1c46f024a 0x4921cec57f06c2 0x196c013c129004e 0x1b7c47586871642)) (q (w 0x31f456f46958db6 0x10e02180471806 0x36a401381290dae 0x128c1c58d6f0d06) (w 0x2d5c359480f8202 0x17045764bfb98b6 0x211c02f88c095db 0x35ec2408406982b)))) (q (q (q (w 0x31061798e069847 0x318e0dc8add14b1 0x314263ec4670705 0x31a45b34c5181d2) (w 0x5fa634caf30b9a 0x9c094827d008e 0x1a3463482b1056a 0x17343a886d51642)) (q (w 0xd0c1a28424808f 0x32fe32489349933 0x25a41524ccf886e 0x33ae14482dd05e2) (w 0x12a683c2e90095 0x11c45164d4d85d6 0x7242844d878946 0xa44146819f0b3e))) (q (q (w 0x9dc0f441c985d6 0x23a44908ca083d3 0x4943428683133a 0xbac4c74921818e) (w 0x32862b38594931f 0x2f5a6c6c04d1049 0x1d326e8c4c50986 0x1bf26f0c277034a)) (q (w 0xc543e64e038a52 0x388621d890a9c0f 0x1f540258cdf1001 0x1cf41758e211036) (w 0x7421d85c31566 0x205a710c0190026 0x388621d8e211976 0x139a712c5270ff1))))))) (q (q (q (q (q (q (w 0x38e60cb819b057a 0x6647128db71011 0x644098e21033a 0x17045aa8abc9c77) (w 0x2d560ce81990032 0x206c37d8df91001 0xda448582bf0c92 0x7437f844113ea)) (q (w 0x355271fc0190026 0x289c52f8d0d039e 0x1d8c37286d50cce 0xc5c2f182770c02) (w 0x1c6c71f85bf1036 0x155c40b82eb16aa 0x38ec40285030a96 0x1ff43f9819d032e))) (q (q (w 0x204c71c873d1c42 0x1e2c00e80130032 0x65c6068bd28fe7 0x31745704805902e) (w 0x6742e4851b0ad2 0x20244028e070332 0x66400c8d84900b 0x5343ea4b55833a)) (q (w 0x1ff45aa85c51036 0x640098809100a 0x1c6425b414d803a 0x6740cb8502896f) (w 0x7429586fe8e33 0x534402c0190026 0xdfc1a8414d8fe6 0x17bc31c8ad28fe7)))) (q (q (q (w 0x65c2ab85069aab 0xc341974d85833a 0x38861e0836a9c0f 0x6760ce819712c9) (w 0x25963f78be10551 0x298271cc485081d 0x5cc2774e3b897e 0xbc44b24e3f98da)) (q (w 0x640cd82dd05d6 0x11e42744965832e 0x12146284e558972 0xf9c255890298a3) (w 0x31c06084750cb2 0x2a6a23ac6eb0192 0x18dc31949039b8e 0x395e2e6886a9b8f))) (q (q (w 0x102a05bc277016d 0x10cc2054e638862 0x39e621884069ce3 0x1f52740c485080d) (w 0x127c4be4e8581a2 0x1032743c46d08ce 0x2f86232847117c2 0x42a746c5270e35)) (q (w 0x1522747c5c114ba 0x10fc71c45498882 0x3a4625c80a49c73 0x147a749c63b02c9) (w 0x1c526d7c4f51b5e 0x1b5a74ac0d301be 0x3a5e0028a5f1a06 0x356e4ce88f31ab5))))) (q (q (q (q (w 0x135c11e830d1d0d 0x3a1e19a832f09b2 0x2aca74cccef0811 0x25ac2ee4e9b8876) (w 0x3a7e2d685dc9d3b 0x2b2c705ce0b1171 0x3a8641a8441057a 0x16b43f9c7f31731)) (q (w 0x3a8e22082bd0bba 0x3a8a3f9c4410fe5 0x25dc75081b30362 0x73c34a4977909a) (w 0xe0c5fc832f056a 0x23ac1b7849f0dea 0x16b45e2436f8202 0xdba750c2bb0bba))) (q (q (w 0x1a0c0b188f316d2 0xbc462b89d30d0a 0x4044518471024a 0x177c532896f159a) (w 0x22e443888c30bba 0x2f407487c91596 0x6cc0d882bb1d42 0xdbe70e888482c7)) (q (w 0x2f824e9c2bb1ac9 0x3a1c26c854f0f56 0x1a3439486e30e4e 0x299409486850d16) (w 0x228c46488711186 0x13ea3d5c2dd0202 0x2d9c133854f06ea 0x1a14341872911d6)))) (q (q (q (w 0xe0c4c286bf0252 0xf441ea8a6518ae 0x232443888c30f56 0xdd616e81011146) (w 0x13c415981c51b6d 0x23ac0ef83750b46 0xaec61e81290d06 0x225408088851192)) (q (w 0x13c603b89b686eb 0x59c16781190cb9 0xfc41ba806103f2 0x1e0c13884f10e1e) (w 0x67c3d388c90576 0x6cc45781ad0362 0x1e9c0b18433087a 0x75c4e941199192))) (q (q (w 0x4644c1870f00ee 0x232415d81b10f06 0xa941268bbc80ef 0x13640ae89848233) (w 0x1a343398727013a 0x3a409187c90d12 0xaec12d8119017a 0x13642388a64813b)) (q (w 0x48c3e4868d0e4e 0xf6408080bd01d2 0x2740fc411980de 0x1c3c2dc81d515aa) (w 0xaec4c182a5177a 0x1b8c3938e86813b 0x4a4532868b0d1a 0x27416e898504c6)))))) (q (q (q (q (q (w 0x1dc1ec806f0232 0x22e46598c3d0202 0x2214451889506de 0x6c40b1843d0866) (w 0x21c446182bb0366 0x23244bb87a7109a 0x9847438a6480ef 0x232443888c3130a)) (q (w 0x1c9c34586e305ba 0x27608081290d1a 0x299462b86f519e9 0x1b8c04e83d107aa) (w 0x1c408081290d16 0x10cc44288a3112a 0x230c5658c3d087a 0xa6c16e88c910e2))) (q (q (w 0x27670687a7106a 0x46624f835511c1 0x48e1ea846d09b1 0x238c34687271cb5) (w 0x228c41a80711986 0x228c44a87e7195a 0x1e9c21e8433110a 0x9c1af86d682bb)) (q (w 0x1b6c3418da9151a 0x230c25189931ade 0x23ea0b1c0f910e2 0x35ec45c824d86c2) (w 0x16f454284550396 0x102c44284fd00e2 0x25bc0268b8907da 0x3e418a8163112a)))) (q (q (q (w 0xa5441a89770f4e 0x19820b1c84d053e 0x8a610382290466 0x25dc0ae81630fcd) (w 0xb3e65985dc82c7 0xacc707859f1515 0x23cc47582cf0396 0x4943e486850d06)) (q (w 0x40474e80bd01d2 0xb3e41a88c9109a 0x1e9c1678a731129 0x1dc04e816302ba) (w 0x276464884d12ee 0x21b20aec52f1965 0xb3e0ae81638c92 0x20d404e88a3110a))) (q (q (w 0x20d203bc8c900ee 0x29d204ec885059e 0x123c21587cb078e 0x4a43e480ef08fe) (w 0x356a167c3ed1cee 0x1f2424888cb05d6 0x22521afc4651cee 0x1a1416781290202)) (q (w 0x2214038815d06be 0x23243d38835033e 0xb3e01e8e6482bb 0xff473b8cdb0f91) (w 0xdbe3d383f107de 0x2f41bac2eb1bad 0x232c04a836f0812 0x8c4442807112be))))) (q (q (q (q (w 0x7040dd820b045e 0xa240cf815d059e 0x25646487a7106a 0x1f244658a651b21) (w 0x6ec1038e7706ea 0x2f401c84010382 0x1c4144819f1036 0x57641a87a7110a)) (q (w 0x311c1b7ce691171 0xdd61198433112a 0x376c23087431605 0xa2473488b91312) (w 0x13f41a581771146 0x8c41ba83f907fe 0x228c14481bb045e 0x5742198895013a))) (q (q (w 0x1c40cf8e770f92 0x8c641a87a7110a 0x14042ac8df706dd 0xd3c2068cc107de) (w 0xd7c3428dc086df 0x1c4451836f06bf 0x27411887a7110a 0x67c0ae8433112a)) (q (w 0xfbc0a9409d906a 0xf41af840d02ee 0x704105822f0022 0x1f2404e8035037a) (w 0x2254144819f1cee 0x1e9c44280710866 0x4a201ac15d106a 0x2760808a0d14da)))) (q (q (q (w 0x2520a9c5590a01 0x8a201ac8c9006a 0xa240dd8441126a 0xc543a68a64812b) (w 0x67c04a87e704ee 0x12440b587c8812b 0x1d3447588cb0db6 0x22543f383150ece)) (q (w 0xf4167840b07da 0x67c13b809501c2 0xd646480350882 0x25613b83150e99) (w 0x1f0c465415d8fce 0xd4464819f02ba 0x127c1e8865e806b 0x5ae4e4812882bb))) (q (q (w 0x144a0bbc067039e 0x25d42d0872b0482 0x301418982b70da2 0x39c20dec101039a) (w 0x3246ff41c187da 0x5dc14781bd0182 0x2214080827706ae 0x42c45c8315138e)) (q (w 0x230c3218633112a 0x1e9c144819f10e2 0xd63f380351192 0x67c01a80951195) (w 0x20d201ac0770fce 0x392429b84f519fa 0x6d43874077910a 0x221429b8077106a)))))))) (q (q (q (q (q (q (q (w 0x2562e6803480ef 0x82e44285370069 0x2132117c1b3106a 0x8bc0cf80bd1322) (w 0xf1c6bd422f806a 0x8c6213842b08a2 0xf464d8e490b92 0x206c21a840b0812)) (q (w 0xa3e11783ed006a 0x8c62e483ed0461 0x16f422a824d1af5 0x1dc2e48231016a) (w 0xf41f6881b1c92 0xf2c21242b789fa 0x10221afc5c90a32 0x8bc1f6840b056e))) (q (q (w 0xa1452842b7806a 0x2b8c28c81671bb6 0x16d405d436f8b92 0xd845e889bd0292) (w 0x31c3e4836f083a 0x6cc0d7884d12da 0x392403b8537106a 0xffc04a87510cce)) (q (w 0xfb40cf84fd0696 0xa3c3d3822f110a 0x1f2205dc2b7006a 0x264453a80c708fe) (w 0x6cc1b7884d06c2 0x311c41a82330ab2 0x392403b853709ea 0x4a203bc885033e)))) (q (q (q (w 0x2dea0a4c06700a2 0x1e9c05d822f00ee 0xd203bc035051e 0x1d1c04a40bb9c8e) (w 0x9dc0e282b311d6 0x3bc0d9884d0a3e 0xadc03b84210846 0x1de05d88b909ea)) (q (w 0x20d204acdcf17dd 0xd444280770a6e 0x123c23f801480ef 0x17241b08abe8177) (w 0xd403b88fe845f 0x8ce2408db280ef 0x896112822108ad 0x1aea147c3f117e5))) (q (q (w 0x263a15bc267061a 0x6cc47f436f84ee 0x13c465836f109a 0x67c01a8077112a) (w 0x31a201ac20b106a 0x18c13340778626 0x198c32c86bd01fe 0xcd4197823d0d6e)) (q (w 0x253c65684d280c7 0x82e25c800881ff 0x1d2433388f30391 0x3743e441c98ea2) (w 0x103623f840886eb 0xfa210c6431c5d 0x37471c403f869e 0xfc406c84088847))))) (q (q (q (q (w 0x32cc16a8aec884f 0x31c51a42d589ea 0xefc30f446184ee 0x14448d8a9d0a2a) (w 0x11cc36d802b0186 0xcbc3a68a350166 0x178c13b89e105a2 0x13c6178831708c2)) (q (w 0xc5c27dc2771469 0x3402289c0bd09fb 0xcc582451f81de 0x108c61a813b0812) (w 0x22b2211c185090a 0x19045b645a18a66 0x197629388428b47 0x1252330c1130855))) (q (q (w 0x1022339c385071e 0x1a26232847112d2 0x145234bc34b0d2d 0x32f235dca6f184a) (w 0x213441e88db13f2 0x72c3e8891f19be 0x24d44218c5f103a 0x108442546bd8886)) (q (w 0x19242218c5f0d7a 0x1af62218cbe8843 0x210c2e585291281 0x2b3421088410d7a) (w 0xc744f244218886 0x24ca368c2f10d7f 0x44c39e472997ce 0x17439e472b822a)))) (q (q (q (w 0x2f142db83f1012a 0x1762208bbf0b82 0x312c27a8d430129 0x108441f872b00ba) (w 0x1762208bbf0b82 0x2074205834f14a5 0x1d0e220805d177e 0xfb404a88f71311)) (q (w 0x108441f87430b6e 0x3c2208bbf0b82 0x33ec291405d80ba 0x13565a684d48a47) (w 0x212a3a1cdc71095 0x42c32e4783928a 0x212c3c1883b0882 0x1d0e4208743107a))) (q (q (w 0x1d0a1dec9930779 0x2654569432b8656 0xcac2488181162e 0x212c31b85ef0b7e) (w 0x10ec16041818e86 0x1d0e12b82188657 0x1f0c3c1c44d0f1d 0x172c4a087828f57)) (q (w 0x1eac421478383be 0x212c0c0884d1d1e 0x17044fa810a8f57 0x1eac40e8df91086) (w 0x212c41d8181109a 0x17a62f4883a8f57 0x17a4421864300e5 0x1e0c42140739096)))))) (q (q (q (q (q (w 0x212c3d580731d1e 0x20f2039c181109a 0x1ce42580731796 0x3b20c0c3e11bb1) (w 0x12245e243e1801e 0xf6c1ef8bd68bd3 0x1eae293883a8f07 0x212c438c6451abd)) (q (w 0x1eac4208073107e 0x20f421b89348f57 0x19143d588430216 0x212c039883f0842) (w 0x18fe31f893480e7 0x166c2cc82350e85 0x2b644c447438596 0x9f40e347ab8b7e))) (q (q (w 0x23de2508956838f 0x10224abcc2317ad 0x255c23c820b015a 0x207467e8e750e7a) (w 0x14dc2e484f5045e 0x10c441d8e4d1616 0x116c2de495787da 0x2c605680b10852)) (q (w 0x115411880b50b79 0xfb405884090816 0x93205ac4f50b92 0x156462342318b92) (w 0x8c45eb824d9af6 0x33f473a873d016a 0x393429b84f5103a 0x4a222ac7ef1076)))) (q (q (q (w 0x11545854205840a 0x4a40b68b4888ab 0x1e3c3e8832301f2 0xddc005445b886a) (w 0x12a422a883b08b6 0x27fc6e9400b8fa2 0x1154005884c88ab 0x33f473a873d1a3a)) (q (w 0x14dc2e484f5103a 0x1fbc41d8e4d1616 0x255c41f400b87da 0x4405a400b8016) (w 0xd7e1b0835e88ab 0x116e4f3814306d5 0x1cf603680670ca5 0x20761f684350849))) (q (q (w 0x255e4238c151535 0x27324afce4d1616 0x172440e496d8bc6 0xf0447e88e692eb) (w 0xfb421248e7878a 0x25f247ec5c30866 0x2c42448d191a2 0x17340b689a292ef)) (q (w 0x5b6254832301f2 0x2d822aac3850aa9 0x26562bc84c50b8e 0x2bba4d1c3671939) (w 0x17432e49b781c2 0x70441d834f1082 0x2c39580e11092 0x19765ff832880bb))))) (q (q (q (q (w 0x2132395c5c90851 0x2c42488419216 0x56420449bd886a 0x55435d415992d2) (w 0x1a244de861902b2 0x10844808497107e 0x212403985c30f96 0xfb421a805d0016)) (q (w 0x246c549862080bb 0x39c68b41598e3a 0x1f2c05683428d77 0x25722d3c8fd0b4e) (w 0x178c269871d1236 0x12a463b495d80e6 0x1f2c07787d1062e 0x125c0ac84d292d3))) (q (q (w 0x1cc2f1846512d2 0x5663198649107e 0x87c078806d0d1d 0x19940ca81250256) (w 0x1b9434686a116fe 0x188435d876f0082 0x11c4233831d0f62 0x2f424b895d0fa2)) (q (w 0x56401d8b890b4e 0x1fbc42288371076 0x20fc03985e307da 0x1743c786330c92) (w 0x5c1f0404192ee 0x1042198976802f 0x5665ed88188083 0x25f21f0c21f008d)))) (q (q (q (w 0x2a5426b82450772 0x1a7447587271806 0xbbc17186830d1a 0x119c05e880b024a) (w 0x2c42480731712 0x125c2328845106e 0x12fc41f8dd1072e 0xc5402e878f01f2)) (q (w 0x916020884d0fa2 0x27da0bcc63902f1 0x17bc31789a504ae 0xec2d38b8884af) (w 0x25dc1dcc3ed0866 0x9163f78465048a 0x95a332c3d11815 0xc5c072468f8c72))) (q (q (w 0x107420f86348d3b 0x1a866638408883f 0x1aee41982bf0f49 0x39b20c8c4a10321) (w 0x2642165c2cb0456 0x1ec64e080c90052 0x21163cb80c70f71 0x1ecc1c283c11941)) (q (w 0x16e45e68269100e 0x170415d8a731312 0x149c292892692bb 0x2a6c1e38a7892d3) (w 0x3c407b865292ef 0xc64187865681ef 0xc661fb89e8861f 0x1f921fbc8db0fb5))))))) (q (q (q (q (q (q (w 0x162427249a58d26 0x14dc43545898b0e 0x17343a58a24937b 0x274e6bd85009393) (w 0x35ec4e9856508bd 0xcfc45e456589ea 0x1ccc3588663067a 0x9041d082210ae2)) (q (w 0x26ec5a783bf0892 0x188430f832d15d6 0x199c48d86dd0ec6 0x178c2fe86c1133a) (w 0x11244f8433d85d6 0x188430f8241077e 0x246c3a886e5065a 0xe842fe8b4f0e8e))) (q (q (w 0xbac57585e31376 0x354219fc74911e6 0x952310c4790902 0xe6c4be425581b2) (w 0xcd41978605047a 0x194a331cc5b16ae 0x296a358c867064a 0x3112399c5310a56)) (q (w 0x1ccc3fc48bd830e 0x9c0298e968e67 0x40469388f9056a 0x14e3a8868d0daa) (w 0x168c669824b1479 0x27962e38e3a8ff3 0x134c26b84671989 0x48c4be49e98732)))) (q (q (q (w 0xac412182b293eb 0xcb411086008487 0x120436449f785de 0x120c48a49ff88f2) (w 0x28962e18e9a922b 0x24d216ac50b05a9 0x12ec7494a538c7a 0x956071825494df)) (q (w 0x33b253cc64519e1 0x3ac6314a8b8c8a 0x2a4e1f98e90951b 0x198254ec43d1d01) (w 0xfb473143f587ea 0x239e26288e68cc3 0x369a04bcdc5012d 0x39c01f4abf8b52))) (q (q (w 0x1d0e1658742807f 0x370a39dc53d0e75 0x38c3f945d18ba2 0x5761aa815c8fe7) (w 0x4121aac2070f65 0x2bfc30b41058826 0x185e1788d868827 0x5da1dec4a30779)) (q (w 0x2d4c5fd417781fa 0x198e5a986628f67 0x2b66441852b116d 0x2b8e08082771481) (w 0x165428d82491431 0x19042fa815695df 0x11e177804682af 0x1f9257fc54b1a6d))))) (q (q (q (q (w 0x26e451d4b05860e 0x28f4124851a9373 0xf32124c5c50b62 0x14ac3df43cd87b6) (w 0x14dc4194a3d8f6e 0x81c5724b0b9106 0x1794224860295cb 0x236c4b08194962f)) (q (w 0x10b617a842c92c3 0x22645a4c52f10ed 0x2d4e0dc834f08be 0x54c00d836511f5) (w 0x2b3247dc5c109ea 0x2d8641d8443057a 0x2da62e384bf0149 0x32425b6c64718a5))) (q (q (w 0xce25bdc31719b2 0xaec565433981ae 0xb7405e8dec97a3 0x184c45c87df029e) (w 0x125c2f88a6f08b2 0x122c0c984e91972 0x19144cb8843087a 0x64e445804f116a)) (q (w 0x64c53c81731515 0x22d421e8645074e 0x21b20c9c88b009e 0x13bc0b98c950b52) (w 0x10f424586450326 0x29e4445804f116a 0x64e445804f116a 0x12f465c83a71c7d)))) (q (q (q (w 0x202465a83b91712 0x10dc3228b770916 0x5bc0a344598326 0x5be2d985a9070a) (w 0xb7418e8ba90329 0x5bc24b87df1342 0x64c2f085ef1172 0xbf43788bc682df)) (q (w 0x22d424988091342 0x2c020b7c16f08b2 0x5bc65c8493897a 0x191c0c9848b16ee) (w 0xf7c6bf8cb882df 0x363c72041938916 0x191c27581930be2 0x64e2458459116a))) (q (q (w 0x2dd4702855718c1 0x2024271848b9c82 0x116445a816f0c8e 0x64c26e848a89c7) (w 0x22d40b7864709c6 0x21520b7c80908b2 0x13c419419385d6 0x122e15e85da88b3)) (q (w 0x27a26ecb470fc9 0xa343c08755030e 0x220c090806100de 0x10241d683a3017a) (w 0x10dc1f68481080e 0x1a2c34f8c030116 0x1b3436980f9133a 0x12f426e87e518d6)))))) (w 0x22e13b84970972 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(4,9076798003793396162710),(5,118209580572724),(6,1805979735667294212),(10,119860593524869),(11,810733705035423879),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(19,153933305790469),(22,128450877253388956818538501),(26,17047003262),(29,120960776290437),(31,8449347462419258081413),(32,118209580621876),(33,3468379716069084962823),(35,309521583738395426548101619734),(36,139103523110999),(37,572010483016966175),(38,1026874047126118425),(39,16979533911),(41,1697904892435464217),(46,118209580834868),(49,3568500365629886830936668127471297031057850372),(53,1261037035473543173),(57,136901278269492),(59,8120557590),(66,8449626707038980866180),(67,1387176309222187044),(68,66498484090639526938181777),(69,5111783782270090635735119820136473),(71,1153060607593439420),(74,9076838540037124849815),(75,9445872514449094074537),(78,3210003713942578470920),(80,69827377963102),(81,139102650605721),(82,9076798002144061571207),(87,8191327264457945718919),(88,609134811717862121814629720211),(89,34088887402518),(90,571997517233665424536315781252),(91,68723637919766),(92,68723033759766),(93,121509860581509),(103,1040457422433755271),(104,1585320401323089951),(114,175926021529617),(122,423386195406520339),(123,14647012049144898576388),(127,1932183892480761948),(130,119998505593084561550729220),(133,1139537711398584407),(140,29319661214948087363190792),(141,1139534415280095380),(145,1585335794821341257),(147,1391626030229389320),(158,1711436585126035509),(159,125359359328352),(160,2150128559605231334346751075393563),(161,9076798003793396162695),(162,1270082716897075218),(163,609136020754362200886062203014),(164,1261048030455603207),(165,77682818994189793674821800),(166,1335320),(167,1139547610023608468),(168,8523817020),(169,125909249663172),(171,140203236532443),(172,8032705751221024314995693410861085),(174,436896997912944662),(175,120960708944025),(177,16712122593),(178,9445872500154973249752),(179,1040433780048076967),(180,279252317310844957),(181,225200873767354376),(182,572023679639347225),(183,1139537164662710374),(184,572013783833526319),(187,463910897149222919),(188,17114833101),(189,1139536614907412668),(190,391846156487041044),(191,262463237744553761983627837444),(192,1153060606586519697),(199,6789163017631221293095),(200,15238595941778422685775),(201,68727597416501),(202,175930383761439),(206,15369609379),(209,51177427936563469212387987541813526534),(213,10773348923201055662084),(219,1139536614974202029),(221,810742502202318980),(222,3800421130838011666457),(223,1026915284316102788),(224,136903627669652),(225,1026919682631049348),(227,262463237486290336104581316612),(228,13909876463652198326292),(232,71946615459846855299177081501678682152),(236,9076770979996205637767),(237,1121523314164293729),(238,126455515504774),(241,140204712960220),(242,1711437685778513949),(244,3210012724991264759828),(257,1945624866401779772),(258,66522131382280),(261,9076811514592278274198),(262,2251609936497483573855380341899308),(265,2535563670948496279326199804018734),(267,139104932790456),(268,102266259734690),(274,8121065517),(276,1153061158020030629),(278,9445872477612233072813),(279,8523409190731657134287),(280,127008962699471),(281,1153045214162165920),(287,139649251532840),(289,93702598165043754723098630),(290,118209580343348),(292,77078282337941328869294242),(294,1040457422635385037),(297,140753327480999),(298,99515802632216),(299,77380661434359819607441570),(303,175925014814737),(309,837766849014022289),(317,51177427936563469212387987540404125700),(323,102266662445202),(327,118760410620051),(329,34088081997846),(331,29139004497942),(342,436896997980028959),(347,32038858730242633994928144),(354,136351858229289),(355,139103590686889),(356,15238051006223510855705),(357,105016045478050),(359,120960775921797),(360,69827377725500),(361,4685936918815998263337),(362,1121527164602982526),(363,9408879927867479834831),(364,77380661308244735987212496),(379,1139529467074683033),(383,851279847053607069),(384,1153060607593193645),(386,1139514621251829917),(387,8523538463),(391,1751958533391613983),(396,9076816018189959184531),(399,1720444882952609823),(402,1261055727171215367),(403,2080959),(404,1139548160517742812),(405,9187455948036412702888),(408,3579091732649252192304),(411,80273342496835),(412,120960775856275),(413,1540300898059345987),(414,11400659863431501299765),(415,113945944534679554886189109),(416,887298196832829572),(417,896305396087570564),(418,950348591616016516),(419,124804368744580),(424,125358017388676),(426,8523359645636117258409),(429,262474421489161483201370275844),(431,8523413694331284504783),(436,140754200477849),(437,126457663250566),(438,9335079445721628950732),(439,68727597342756),(441,12617964804669790429193),(442,1143998427991883804),(444,1033125767164584837124),(446,4685968444013859700798),(447,118761350340756),(448,1396185709312122905),(449,15053020595190753755202),(451,923326993851793540),(453,227055661408287),(454,932334193106534532),(456,6198678032445377675289),(457,986377388634980484),(458,119860593524899),(460,193520556818509),(462,1148544913740849359),(463,1441321209106374676),(467,1153060607324987597),(476,1121518367771648162),(478,3579082729298287910937),(486,8781663611061588770958),(491,1697940628912660504),(496,299613528476531288643668746262),(501,1801489334743490578),(506,9076770979995400216723),(507,14094321348458006184023),(518,986407079744086164),(521,633901773380099974109601497269),(525,9445804952206936891567),(527,77078245444445487419154622),(528,1121520014354227252),(529,68010047175514136018886804),(531,120960776052883),(534,11363757328498918924313),(550,572013784035155993),(551,129661795582611912733114394),(554,69823915677937673893593235),(555,8120664112),(556,756672915240050728),(557,631423777459952433327488295118),(558,8302007728900203028615),(559,127008962543780),(560,279256165802811417),(561,137455463973027),(570,551314261484843848226273820464185927213077),(580,6641530511650326749316),(581,9445854497300932894873),(585,9445746396616225120463),(598,76473081297118850762317849),(601,4686036011753104908319),(603,2150173131189928875084353894891550),(611,1540282755714834454),(613,762601289780520574314646487046),(618,38386973864503723826855958),(623,8006774238283755307172),(627,828761849185206425),(632,572025879266762781),(635,15436906723),(637,34088887427092),(638,69823015329812),(647,1026906485068210204),(649,81922139586613),(650,210015244755038),(651,279244069295800340),(654,130857387475110),(655,83017154838559),(656,17114800312),(657,633902378211985201343145492646),(668,1585335794821341201),(671,227056332455986),(673,1711436586065633325),(674,208915598770235),(675,208915598762037),(676,623997043697225914418342690969),(681,1639370194458083372),(682,139653010940109),(689,730469250679269274514310184966),(690,571997517196726894896272965764),(691,1135037413527748780),(696,1648378493358686254),(705,4848067889464883355353859535077400),(706,1144045712428351662),(708,8818611144054810575064),(710,175930383761456),(720,1135032458745421865),(721,1148544913673683120),(723,9187478466033005797508),(744,9335174033409237024953),(756,564565947656835839992481898628),(758,1157556511243518116),(765,1144052860663341242),(772,572010484828905497),(776,77380587633863380306436277),(779,4612122915424159653917),(781,11437553343881869049878),(782,140204444491991),(784,1013431426019033128),(786,1540300897656692758),(787,4686035995257209241638),(792,1153061708313116862),(793,17181909207),(799,1148554809681125592),(806,1033125766064871882756),(807,1396185706023608345),(808,8486074297586368815133),(809,1787965337157812228),(810,125908243038405),(811,1751958533056086060),(812,1823994134176776196),(813,1842008532686258180),(814,76473782489606574940135556),(815,3579091736498750930966),(816,123709488136340),(817,7708107968795103873711117114556476),(818,1585320400450560031),(819,3547445),(820,1031445275443699845),(821,126454038732824),(822,212945635140021792123253735428),(823,307041169708493860410606764060),(824,4686035998004511760409),(825,1135030266232430748),(826,3547409),(828,1441203012210237461),(829,3318037),(830,1112492474403037348),(831,3252503),(832,51509329287318229499362734643490111492),(835,3449113),(836,65289742580820402420555828),(837,3514649),(838,3547417),(839,9408979023552426246306),(841,572023678968258585),(842,123624508162562816590659590),(843,1031448024223162516),(844,3514653),(845,1139547611433017560),(846,175930383605777),(847,3514655),(848,8117513229725864738840),(849,14315123785353289572356),(850,3252517),(853,3252519),(854,15238051006225121468441),(855,262472305979671133941301526556),(856,983009019209995691254937231378),(857,1783483730447679532),(858,123615875086324775648419849),(859,1819512527466643500),(860,1842030525603495980),(861,9298280511169976664088),(862,136904701649049),(863,572025878327296031),(865,20892801507336),(866,175930249445405),(868,1117012568181407864),(869,170427859386399),(871,279256165802983460),(872,572025878327058461),(874,3547447),(875,19949194611137382822494212),(876,80273342496875),(882,3547457),(883,3252551),(884,507587455961990950708201242668),(885,3318109),(886,188022797295635),(887,1121514516796211352),(889,1396239036230328358),(890,14942340130748496445506),(891,11879260222),(892,14610298737421724516418),(893,756685010740740136),(894,1026900988382969956),(895,80273342496840),(896,1134987379439861884),(897,1035945568818085929),(898,1697925787183579189),(899,3449175),(900,1148557009711014095),(901,3514711),(902,1031448574045749397),(903,1143994578694602878),(904,51177306242105847302383458256748167174),(905,391846156487090201),(906,963850593599782998),(908,15839568035),(909,1035908187637710950),(912,436900847075950640),(913,436899746759016496),(914,684627416702812184),(916,563009331210453014),(917,8523395679932775022742),(921,10939777145),(922,53332488675359),(923,1008886589873487968),(925,4095636594410358423596),(926,14647043593583743614985),(927,1860053722890649650),(928,657604719426961424),(929,1153035866635477154),(930,140754468692184),(933,3121529),(934,562984041838952484),(937,9408979012007151026324),(938,138548934582325),(939,125352446328873),(941,15385147558008749203476),(942,15301812265),(943,3121273),(946,15301812327),(947,170430141186079),(954,262463237855234218180017823750),(956,1148557008704381135),(957,1108009218291196102),(961,1013429776953016372),(964,138003474841748),(968,139103321718937),(969,76170776073269245562290324),(976,391839557940879368),(981,77380661416341023655182433),(982,1153052361860325581),(984,1261074419674193925),(985,14611532850166615474222),(986,1153061709319733421),(993,139104932405401),(997,136904097587350),(1002,80273342496798),(1008,1783483730783223852),(1012,140204712976574),(1014,139103322087600),(1016,563017030140936221),(1017,9187505484883266052228),(1018,9372085527155850346583),(1019,1585320401322975249),(1020,5192928277778631289962178324824226),(1021,9445746397715736240273),(1023,139103322169492),(1025,140204444541112),(1026,10939736167),(1027,1108012515215138985),(1029,279256163923705876),(1030,9408969982265559056532),(1031,29319661156389747737985049),(1032,1148541614803321039),(1034,1148554809681100897),(1036,8032705751221024315005589015511069),(1038,1108007568553853081),(1040,828761848245551251),(1047,1387164214124453908),(1052,972878686729871507),(1056,1121515066551681076),(1058,7895909108658213396501),(1059,140203236565190),(1064,208924121587765),(1068,69827109027871),(1070,572023676686557213),(1071,15053034108739421585474),(1072,1035926876180766772),(1073,140203236311206),(1074,96725502829752199701405733),(1075,1261030437598470149),(1077,1116972980930379896),(1078,140754200477921),(1079,170430141210655),(1080,139104932896993),(1081,828761849185247365),(1084,32038674262801896899411984),(1087,1387177408666705956),(1095,1783483730783207455),(1102,4624919290236417324457070511333542),(1108,4686035996358532907030),(1113,103374595022295089633804310),(1118,9408852909568585605265),(1120,140203236565158),(1122,1153060608197492942),(1126,21475328031),(1127,12618036868861838114889),(1128,3813571725788089097428966604677465285943738412),(1129,76473782579684608089497653),(1130,2892057),(1131,3579091739243838619668),(1132,1720444885033271358),(1133,1720444885033213983),(1134,1010191112170163810792387452994),(1135,3468379737509561810964),(1136,3468379737509561810952),(1137,3579060201952221798408),(1138,1139547610225058012),(1139,9445881502405955821775),(1140,3383639),(1141,3383607),(1142,1365185175439622160390),(1143,279252315633008660),(1144,1720444885033295903),(1145,3416445),(1146,4612172460519632535612),(1147,4686035998007800348697),(1148,153937466564628),(1149,9187519006129992007815),(1150,136904097587398),(1151,139653278580857),(1152,9076770979996205965462),(1153,77379554481079015601078406),(1154,227057674731542),(1155,1544804497485185046),(1156,1540282755446104086),(1157,17114800344),(1158,138003475005588),(1159,9445872506202152960148),(1160,170428463489046),(1161,572004986129915935),(1162,139103053660256),(1163,9408839395470833500310),(1164,1720444885033295959),(1165,3383679),(1166,4686035998008136097852),(1167,140204444491992),(1168,31133049917337438513209366),(1169,1153060609405583580),(1170,119307280253000),(1171,119305065267224),(1172,977347096280104984),(1173,31133418915280303409061913),(1174,990910679371653273),(1175,140754199945369),(1176,140754199847065),(1177,563017030878871612),(1178,140754200355032),(1179,977373488384573480),(1180,1148557009912299708),(1181,3579091739247999860758),(1182,3137889),(1183,210562987049040),(1184,833250051756556328),(1185,1139547610426417249),(1186,140204713124056),(1187,3121461),(1188,139646433271849),(1189,139103590695108),(1190,1076430136238653488),(1191,3514721),(1192,1148557009912176828),(1193,3579091739247999762454),(1194,30527664611779644701933609),(1195,1148544913942167758),(1196,53332153073695),(1197,9408979015306290380975),(1198,343046002905460259560323355973024113467489),(1199,9408803361173906858036),(1200,572025877991751711),(1201,1002816059322052934992117514246),(1202,10939768893),(1203,9371594577066536345673),(1204,119303924654104),(1205,1112492474403037332),(1206,572025880273715260),(1207,136905774579798),(1208,756688860037414952),(1209,1153060608197492924),(1210,1040453574143295641),(1211,77078245480472634096861318),(1212,981897982155882520),(1213,66526963810396),(1214,262470492037476332793191841836),(1215,572025878461734937),(1216,1062976521022185689),(1217,103366442524819),(1218,270242367599198216),(1219,1540282755445891091),(1220,1121527164602957921),(1221,136901345706137),(1222,8120999966),(1223,563016477431971876),(1224,66524010545172),(1225,1860038328989499417),(1226,140204712845519),(1227,140754468380829),(1228,1139529467074683028),(1229,9371909852130196578344),(1230,3416373),(1231,1153060607593390268),(1233,8523368657784918950023),(1234,9297731038480131874841),(1235,140204713124024),(1236,1153058410314768553),(1237,15976740424304946561046),(1238,2629753),(1239,1720444883154198590),(1240,1153060608801546448),(1241,77380587521269540660576461),(1242,140204712927420),(1243,972892978501722245),(1244,9445868003702574022853),(1245,1711436586065690677),(1246,9150242659781671723049),(1247,175930383654953),(1248,1261037034399662085),(1249,968358042658701342),(1250,85838345315539249942134796),(1251,391847256468660249),(1252,572025880273846364),(1253,37783433305389451108917273),(1254,563017031751532604),(1255,1391681012522254396),(1256,1144039658133987369),(1257,1062975421309206734),(1258,270245118056062996),(1259,126457663250599),(1260,1860113096787107927),(1261,170432825540646),(1262,27649359932),(1263,32988905914399),(1264,69823015305254),(1265,1139536614437535948),(1266,140202833797270),(1267,1148538315999994054),(1268,58488567378209363114513462012817031212),(1269,139104933036248),(1270,1157562003633438744),(1271,175930383704093),(1272,274854729019115366590001463342),(1273,572010484829044761),(1274,479138343962291101425352960164701283926060),(1275,14020966716627682312237),(1276,3137847),(1277,4686022485557972975654),(1278,10201260055),(1279,1117016417478754424),(1280,1139514621721690274),(1281,115461875015701),(1282,21475876912),(1283,1878069772278267964),(1284,4612235510914550038588),(1285,4612235510914415722556),(1286,169328817643556),(1287,1139536614974398628),(1288,170428463489062),(1289,4686022487209388245054),(1290,572024229395562527),(1291,95668787273862),(1292,9076870067985174610088),(1293,139653278580777),(1294,1540298698834763846),(1295,1855552871975321687),(1296,3579082729298824781846),(1297,3579091739247999860806),(1298,136903627546777),(1299,170432825565222),(1300,4686035998005317124127),(1301,15385147558008279416877),(1302,436900847075967036),(1303,15301812254),(1304,1387177408264028180),(1305,563017030140674077),(1306,279256165802983444),(1307,140753461969069),(1308,423386198426689567),(1309,9445868003702574022860),(1310,126454307168284),(1311,69827377405990),(1312,609138438938087789090121859094),(1313,15033172031),(1314,20871348255),(1315,118761685811348),(1316,9445804940111704883334),(1317,9445868003702573760684),(1318,810717758425391156),(1319,1148557009912316094),(1320,9076816018191838306482),(1321,140204444541144),(1322,175924880678941),(1323,13023964316573926596628),(1324,125909249327237),(1325,89618654216292),(1326,136905707823257),(1327,170430141284371),(1328,1108009218291196054),(1329,139653278924926),(1330,141303955308668),(1331,1564845),(1332,138546786803735),(1333,139103590695076),(1334,2531609),(1336,1139547610896007344),(1337,16711868600),(1338,1144034165945630846),(1339,9445872502354264948909),(1340,139104932864148),(1341,139104933036216),(1342,139104932913336),(1343,1720444882952634419),(1344,84122638991388),(1345,571978045477560328),(1346,279244069295800328),(1347,1153060607593242805),(1348,1697904893777821703),(1349,139104932864188),(1350,125906430894213),(1351,11363649245956354228265),(1352,175936893616188),(1353,9076811514592278274183),(1354,170426852696089),(1355,9445881522749001547966),(1356,14361501719),(1357,117661570228358),(1358,1121520016367845533),(1359,30528070408622419048865812),(1360,1157563659410440288),(1361,170427859386390),(1362,118761349423125),(1363,34088887304214),(1364,8781681617762845589669),(1365,1108009767241474203),(1366,1540278906014556182),(1367,68723033817119),(1368,139646433157143),(1369,1121531561642467481),(1370,140753461944496),(1371,118210654806169),(1372,103367843513964111937658905),(1373,1153058410315129016),(1374,1121523316177813670),(1375,9335183031808640229538),(1376,9076811514592278274246),(1377,519972560685230346670207241320874834755615),(1378,9445746394417134690464),(1379,9076870067985173766183),(1380,7969822190145161576581),(1381,136904701575352),(1382,136904298922168),(1383,9445872513895646904477),(1384,15436029993),(1385,1153060609606852796),(1386,1108012517093875847),(1387,972892981387763865),(1388,138553901154425),(1389,1022420481855627428),(1390,1022418282630906004),(1391,170430141087775),(1392,15503483006),(1393,609138438938087789090121883673),(1394,138551150108828),(1395,65969227100266819955268136196873854997),(1396,846779399837820634627183788036),(1397,1711437685778513980),(1398,1121527164602982598),(1399,74357719619455300811751592),(1400,1720444885033402430),(1401,8120680496),(1402,69827108929567),(1403,77380661402821425928437922),(1404,1135033560404377661),(1405,138548934672445),(1406,93701196901652660139024406),(1407,1711498159052529724),(1409,9224493560170953719986),(1410,138546988941399),(1411,66498889887485050399801476),(1412,589887),(1413,138549740404857),(1414,138553766936697),(1415,8120664095),(1416,68727597162525),(1417,136347495112727),(1418,210015244501051),(1419,1711436584253612092),(1420,1787965337627713540),(1421,756674564507492392),(1422,1585320401323122719),(1423,98530332314965985013850118),(1424,170428463259667),(1425,1585336894333083677),(1426,77078171589914098054824056),(1427,126459139768406),(1428,16643981375),(1429,125358687854678),(1430,74958086829585367415824404),(1431,1720444884026662943),(1432,14093884498193632993367),(1433,1139547610292125880),(1434,990910679371653277),(1435,1139529467074879645),(1436,9445881522749269713084),(1437,990910679371653253),(1438,572010484359102495),(1439,14942159953224739758086),(1440,1720545490481061935),(1441,77380587633839737786450082),(1442,1261048030589820950),(1443,1396185707030241305),(1444,123152215310377),(1445,125358822563987),(1446,1589840493758890006),(1447,208924121587772),(1448,120960776290325),(1449,8449617691590234210345),(1450,135255434117283),(1451,208915598639163),(1452,1116978477884440637),(1453,1720444884831576111),(1454,1720444882952527919),(1455,17114800281),(1456,1121520012541624372),(1457,1139542110049312935),(1458,11252991316006586122306),(1459,170427591024662),(1460,9408852906269715611783),(1461,66522131365896),(1462,139104060448956),(1463,1148557009912447198),(1464,3468379733111917977608),(1465,71939609662750368669941926),(1466,15436415097),(1467,9445872500154771898583),(1468,123160269340877),(1469,69827176546364),(1470,14094897809210108289103),(1471,175930384293947),(1472,1589840494832894014),(1473,108312969494662),(1474,175930249535519),(1475,10551758312384208519190),(1476,136903963369620),(1477,1026940575633997924),(1478,391847255998717981),(1479,1585336894333091871),(1480,14093884496543492988990),(1481,175938504425532),(1482,210015244632123),(1483,76170591758970140002320532),(1484,1121511769090990233),(1485,10330568534579185131537),(1486,140204712886460),(1487,269902968788186869195566759980),(1488,8412697201091672653972),(1489,1819512527466668073),(1490,981902380337037398),(1491,1396185707030298655),(1493,9408947493957323702462),(1494,136354743648297),(1495,1585335794821480477),(1496,29058646076),(1497,572024229194088508),(1498,4686022485557973049373),(1499,63473212927221098099327446318045315116),(1500,4611965257548881379348),(1501,279256163923689480),(1502,6936804533563708219540),(1503,1121523315305160857),(1504,572010484828864537),(1505,126450615779369),(1506,1026939476390346884),(1508,136904701313177),(1509,16980582615),(1510,6789217068525882196125),(1511,74357129233564152391467154),(1512,1121523315305259177),(1513,15302156409),(1514,17114800343),(1516,3579082729299630088217),(1517,119688342092277903713206338),(1518,66522131382292),(1519,29319919473868719998050324),(1521,69827377766429),(1522,571990141582049302),(1524,9150148076490566377497),(1525,896315842521899142),(1526,154489907298326),(1527,9076838540037124849798),(1528,463904849701183510),(1530,1139534415212748953),(1531,963817601807622152),(1532,222108462866476),(1534,170427658002457),(1535,130307430326404),(1536,1116958680835891208),(1538,170431214927919),(1539,421967749342159459622477478531062644752388),(1540,175930249420817),(1542,139103724937380),(1543,1148554810150936802),(1544,9445881514501254799550),(1545,1153058408234418329),(1546,140203236565127),(1547,1585320401457192977),(1548,21475876924),(1549,950360688592978068),(1550,1139547610023649464),(1551,1139534415279980692),(1552,1153060609606852828),(1553,69219305189674169667272909),(1555,38388006895683748747452445),(1556,4612122919274464043068),(1557,65288783476248604302254213),(1558,1117018059967111209),(1559,31133418946813199999639574),(1560,74357424381469331744276614),(1561,11363649242107861958661),(1562,7969822190145161560199),(1563,4538335942979625869334),(1564,120960977502356),(1565,125909249466541),(1566,140754200355000),(1567,9408956494009484279928),(1568,11363757328498919055401),(1569,129757876101284),(1571,129757876101316),(1572,1108004270018969750),(1573,1121527164602982497),(1574,1035951066040311847),(1575,136904298659993),(1576,123709488013469),(1578,3579091739248268337174),(1579,563003285842878486),(1580,14020966716625669029933),(1582,572025880273862718),(1586,3726481016211514793992),(1587,140204444541154),(1590,1153060606586691772),(1591,66524614664214),(1592,9224480049372071608498),(1593,169328817643540),(1594,140204444541157),(1596,9187491980684071469216),(1597,69827377725469),(1598,1010196854899879905402200621122),(1599,7268863942938726662278),(1600,12987660880249826844766),(1601,4685909895569301823513),(1602,1540278906014343187),(1603,21475229727),(1604,139100570427549),(1605,1153058408234393753),(1606,170982581944430),(1607,1153061707440578750),(1608,210015244730478),(1609,1544804497686716438),(1611,1026904282823467032),(1612,609133602681357510002217107588),(1613,9371914347487110922366),(1615,3375225),(1617,1013430876531761305),(1618,423365854844108825),(1619,170430141087763),(1620,65289927187903518518485139),(1621,8412706204991989383300),(1622,139652338819167),(1623,139104932913305),(1624,9445872513349582553256),(1625,136905774579814),(1626,139103322169540),(1627,1711436586065559597),(1628,1035947774888738918),(1629,139104932790487),(1630,1396185709312000031),(1631,136904701649112),(1632,124809335308436),(1635,119305065381912),(1636,136903760986136),(1637,66524010504214),(1638,1134986279256858705),(1639,136904701649111),(1640,8449455562006065258644),(1641,1153061709118496990),(1642,175930249560117),(1643,1860126292537253975),(1644,25703202876),(1646,1139548160517439645),(1647,16711950551),(1648,103915929854108),(1649,1008926177124515936),(1650,170432825540630),(1651,170432825565206),(1652,8486511133005321936967),(1653,6789217068524472606781),(1655,140754200232147),(1657,139104127328388),(1658,1819630178432155689),(1659,1261048029516054545),(1660,828758550046359685),(1663,119687567288493311217205314),(1664,32988704530454),(1665,1396163717401845785),(1666,12617996332616565121049),(1667,572010482547023901),(1668,1108016365720846471),(1669,139103322169477),(1670,1396172513494868009),(1671,1121522765952377038),(1672,9445881521099197178046),(1673,8522967785732781359129),(1674,1860038328989302809),(1676,103374594950228147397926934),(1677,28412966764657727445843988),(1679,12130544221903226470881691335905116169),(1680,8781690558432585916424),(1681,572010484829044758),(1682,421967749342159459622588177011004198297621),(1683,1697904892972613657),(1684,1842030525804879918),(1685,124826276812127629019258942),(1686,6789217066326523355284),(1687,68727597342768),(1688,14093884496543895789647),(1689,32947139744644019507281964),(1690,122406174390860263425384454),(1691,1711437685778645052),(1692,846777897163571353),(1693,572017632325853209),(1694,68727597301805),(1695,1769972931901112364),(1696,1711436585125765173),(1698,12618969110132251762695),(1699,262474118076930293647676858374),(1700,1819524075560099884),(1701,684613669652701208),(1702,572025878662783007),(1703,7969822190145161560087),(1704,981897982156013608),(1705,1441185969645920293),(1706,140204712960188),(1707,1819512527668027438),(1708,756690507694317608),(1709,15385147558008749203492),(1710,1540278906820042759),(1711,1153060609539743969),(1712,1396255530918010930),(1713,725163654659670032),(1715,1040457421158785193),(1716,1261055726500126740),(1717,102266461036706),(1718,981897982155915292),(1719,423386195809214484),(1720,77380587633858429484122274),(1721,1148555359436939486),(1722,1387164214124494893),(1723,1116971880478351369),(1724,11438305440071300743187),(1725,125908712800453),(1726,14094069146878873362472),(1728,14094753694022032130095),(1729,227057674961006),(1730,139103590449315),(1732,1108012517094187174),(1733,9445795929614452129967),(1734,8412679160297299820569),(1735,1139548160047980764),(1737,9297920205609078169724),(1738,55617266207344130883035289),(1739,1148557009911980201),(1740,1720444885033271343),(1741,65894242622850078675615876),(1742,139104932864184),(1743,1445703310819639303),(1744,14093884496541143916583),(1745,12080111668),(1746,74357461319977529968500898),(1748,423355409080950803),(1749,619044376919515665840421159092),(1750,71946493676245762537683182017566621702),(1751,8523427195233286537380),(1752,126455716831366),(1754,136904298537113),(1756,9335169517714511872120),(1757,9150661540731674001528),(1758,139105067114660),(1759,1139536614907412644),(1764,74357756490422700509298822),(1765,12618969113984703545351),(1766,1950091627557322772),(1770,119860593524808),(1771,2213847999418284015624),(1773,1076487319165960318),(1774,9445872497402972487837),(1775,614054530470140769167785271316),(1776,563005482919698473),(1777,9150157083689821372469),(1778,125351238369321),(1779,990907379897245849),(1780,12618969118932506058783),(1781,1153051260939264175),(1782,4685896366076104794132),(1783,9335174033409303806120),(1784,1261055729251590164),(1785,9372062948129247821877),(1786,423386198627786759),(1788,4685936918815998287913),(1789,1035926875241087017),(1790,1117019159478738985),(1792,5608382208890720657432),(1793,8412372896833289904169),(1795,21475328059),(1796,572004983512440840),(1797,139653412798505),(1800,9076870067985174896847),(1801,1035953268821925912),(1802,1035911482078208024),(1803,1153035867709112495),(1804,14094852773212156780569),(1805,1144040764491153481),(1806,1144039658134233161),(1807,1144040757645615145),(1808,126457864577158),(1809,9445872497403442348194),(1810,10939588709),(1811,1148557008704413871),(1812,136347495751721),(1813,136354877866025),(1814,1148554809681158351),(1816,423386197889777689),(1817,139104932913368),(1818,15302197369),(1819,572010484828905494),(1822,1860079011591020584),(1824,15436906617),(1825,125352446582884),(1826,125354527105048),(1828,139653412798585),(1829,126458870571104),(1830,126455917781044),(1831,125359358943328),(1832,126459139350649),(1833,1153060608063275196),(1834,9445746396066469306528),(1835,1693489809132142724),(1836,9150157083689821315101),(1838,1026943866785833001),(1839,83569662042136),(1840,1139532215585407016),(1843,1031448574247501957),(1845,1139547059999326328),(1847,262470492037476332793191866409),(1849,139103053660188),(1850,127008962322565),(1852,1013430876867543236),(1853,125358352932996),(1854,1387141674538803220),(1855,9335174023513498132664),(1856,1013428677508628637),(1857,9371594577064925274121),(1858,106390859178911814908608599),(1859,58492522495126516876928237622786490412),(1860,1585320400316342301),(1861,15089733919008555704326),(1862,8486159873128128094281),(1866,7896021699202881994838),(1867,767549120781034768296862334980),(1868,1153058408570224788),(1870,9187451429593311256724),(1871,136903694901432)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2732746 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ca04fc43d1599 0xee407784850eaa 0x22c13b88170f96 0xc5c35d82bb1096) (w 0x20cc04f861d1196 0x220c55c87e48117 0x22dc1c086d30e16 0x10f448f89351196)) (q (w 0x22c44982bb1096 0x1334550809f0d76 0x1c45b8408b9066 0x38243f24121862a) (w 0x32fc45b43ad80e2 0x324221bc08b0a5e 0x1e9226ec51b0ad2 0x22c21b8443075a))) (q (q (w 0x10de29a808a875b 0x22dc271ce2d12ad 0x232c208808b0a5e 0x220c21b88ad075a) (w 0x2a82045c6331126 0x220a045c08b099a 0x29cc44943ad8a5e 0x1b543728864886f)) (q (w 0x1a3439381908bb7 0xe2c3f2461d8d06 0x212e29a88828de3 0x2fba42ac3ad116d) (w 0x15cc3d548659536 0x148446547ab8c7a 0x16b40d887f29343 0xae43c98a5d1316)))) (q (q (q (w 0xae43c98b0c94df 0x1c023c9ca6f118e 0x1c0203ac07b00ea 0x231a03dc1150226) (w 0xb7474e8aa19616 0xad447586db119a 0x2c060aa8793062a 0x2dc645b8acb1541)) (q (w 0x1f940778b010396 0x2c060aa87931066 0x2c04550c2bd1541 0x328a580c1550f26) (w 0x2c2a23cc3ef08f2 0x231c40b84230f26 0x1e4e21f80e30116 0x231c3c982b91615))) (q (q (w 0x9ca3c9c8a10116 0x20e46c942738496 0x2ea607182b90276 0x20cc441852f16e1) (w 0x2dc65d48aa11752 0x1e0416e898300e9 0x10da03ac0e5065e 0x231c03a86db0716)) (q (w 0x1f943c983151616 0x38c55081371066 0x20e46c9813680eb 0x1d603a80e30572) (w 0x2e5c2288bc91a1d 0x45463f81750ce6 0x38c0af8ab707da 0x1d40978793099a))))) (q (q (q (q (w 0x994149443796e2 0x22dc0c181cb0f02 0x231c5808acb0f8e 0x1f9407183151616) (w 0x2dc403a812f01de 0xd3c58642659066 0x327a41ccab700f6 0x20e44498aa18716)) (q (w 0x20e63f2879300ea 0x60c4418ccd185d 0x22dc44984a314de 0x20e44638acb086e) (w 0x1d4077812f04ca 0x2dc43c980e30fca 0x26dc0188c1a80eb 0x1bc43c9403181c6))) (q (q (w 0x327c03a84351126 0x1d603a8441118e 0x1f62097cbfd0fb1 0x1ad40954265919a) (w 0xe2c3e84437824a 0x1bc62508d988d6b 0x212425f84c112bd 0x1fe23c9c83f0842)) (q (w 0x55c3188783146e 0x393432087ef0ae6 0x1f42210c4211092 0x1fe642687ef860e) (w 0x2ca41cc4a112fd 0x367a4afc2e304fa 0x2ab415849b78202 0x103a537c8eb11d2)))) (q (q (q (w 0x242c3fc4aad869a 0x9bc13547f9887a 0x1fe466f883c84d7 0x294c1b589e684df) (w 0x293450947f9871e 0xc742548a1293cf 0x20fc2f187d1149b 0x916122807304de)) (q (w 0x169e1f685a71789 0x1a763b786e50d39 0x2932122c2451081 0x20e44204b018bc6) (w 0x91441e826f107e 0x253c0c8484180e6 0x1c8a0c8c6db0dc6 0x2462391c2f108e2))) (q (q (w 0x294c6fd469d8d3a 0x1fbe3f7883c9617 0x2c2c4264245848a 0x1e3c4a0883b048a) (w 0x279a122c5cb1082 0x16b42f183170d12 0x91429085dd109a 0x1e3c039826f107e)) (q (w 0x167450342459082 0x128c0688a230e3e 0x2106220824481a3 0x32024f3c4330489) (w 0x38c44c9825b0e3a 0x15cc3d584970616 0x2134503c63d102a 0x1e3c039883d1072)))))) (q (q (q (q (q (w 0x21044f3826f107e 0x12641f38a2293cf 0x2dc6238880e9617 0x1cc41b80fb1442) (w 0x1e3c3e8826f107e 0x1ce4f3884110c2 0x91403984331079 0x9161128d3680e7)) (q (w 0x135a137c47109b1 0x14ac42447d187a2 0x20de421883b00e6 0x17fa331c66309b1) (w 0xe6e23684d10736 0x218a2ffc3130cad 0x12840504657838a 0x1cc64f88488143))) (q (q (w 0x20ec35a883e9077 0x1ad4005883c8d6b 0x1082005c0731092 0x108600584cd0f26) (w 0x1084426805d0fdd 0x233407c804680bb 0x77602b81dc808f 0xc5c68980411079)) (q (w 0x1743c780731092 0x1bdc2cc4041906e 0x55c2b987831b46 0x20dc020884d0c82) (w 0x2e00580731092 0x1b543a3861b1a29 0xb6a020c1010ea2 0x191c4d8405d8bf2)))) (q (q (q (w 0x135c10f820c80e7 0x2d744d7831f0732 0x246c4a78195165e 0x1d443a3874f0dca) (w 0x165a0cac31d15e6 0x15e41ed86310596 0x11ec2438ba50982 0x1ff46c7855715a6)) (q (w 0x121c5d2420d8bde 0x1b9402342db88f6 0x2e92023c5cd0ea2 0x24ca18fc4bb0982) (w 0x301a210c3170bc6 0x13d461d461b81e6 0x1bde2188e548d6b 0x1c3656d870d0555))) (q (q (w 0x19323c1c6471365 0x2cc01581030212 0xc5413b874d146a 0x13ee18a84fa8c9b) (w 0x4cc09a80810585 0x297c18987e08e9b 0x1a9c352867b019a 0x2ca33dc02b0356)) (q (w 0x1a9e64984a11212 0x176e33385db1419 0x268a3c7c4c51649 0x20340054793822a) (w 0x71e13f81c68fc3 0x284a3f7c57305a9 0x2036250893b0b3a 0x2241bc02b15d1))))) (q (q (q (q (w 0x291a004c5c70986 0xebc2b3483b98fe 0x20fe4a78b8e907b 0xa42420cb430015) (w 0x210e1798d370446 0x19ba424c0750f49 0x13c445484d8732 0x2426027888690c3)) (q (w 0x268a4d8c04f1111 0x7a04ac367012a 0x35343ec43198632 0x279e6a687869367) (w 0x288614680c10e21 0x228252fc59f1375 0x178c2594adb8116 0x17e42298b028967))) (q (q (w 0xfde48d83f688a7 0xb02592c9870d61 0xbbc35c4b2f8512 0x297e52f828c9687) (w 0x247a5aec91f1069 0x30dc3f84b8f887a 0x1fc436b4ba588e2 0x24ec01381250b3a)) (q (w 0x23a44c387270d1a 0x1be249dc4d30e3a 0x30408f873d02ba 0x2ea60ed842a823f) (w 0x319c2b985b11a21 0x25762bb895c978f 0x2f5e0748d2d040e 0x2f86441810b10e9)))) (q (q (q (w 0xea5f3c3cf0cbd 0xd8428e4bf38176 0x279c3d24bfb8aea 0x300e56a870e93cf) (w 0x3622518c2771461 0x302e7298c0783aa 0x159a612c58705a9 0x3641544235846a)) (q (w 0x17b449a45678506 0x252445784f505aa 0x2ea40fa42d5806a 0x3bc080825b112a) (w 0x4ac092833500c2 0x1b1c4ce868b0dba 0x2c01a82eb18e6 0x170452e87a717a2))) (q (q (w 0x20d449a8a651293 0x2f420183fd05aa 0x2b540fa42d59146 0x376c1a6834503ae) (w 0xfbc0058ae30b16 0x24d41f285b707e2 0xd440d840917a2 0x1e9c16a8b89112a)) (q (w 0x26121a6c5c114ba 0xff612d82711d06 0x7cc03081c502d5 0xbac1fe816b83f6) (w 0xa2413b810b1196 0x300a201c7a70202 0x8ac0b3458b8066 0xa0c2c581f703f6))))))) (q (q (q (q (q (q (w 0x2b7415382ab0502 0xd42ea84030016 0x59e2e08a5d110a 0x162e08082eb07f9) (w 0xcd4060821d00c5 0x1b6c639828b004e 0x1b4c475899d0d16 0x2cc18680050d9a)) (q (w 0x2b5613b810105d6 0x1c9c4be83d51d0d 0x1a2c346821d0dc6 0x1840948985013a) (w 0x2b5415981c503ea 0x2cc189830d0b16 0x9dc46582eb18ae 0x59c4d4800b0216))) (q (q (w 0x1e9c080815d069a 0x142e0883514ba 0x2e2444a80351186 0x59e44288a305aa) (w 0x261447581e10565 0x4a41758683013a 0x42c03881011196 0x78600582770f4e)) (q (w 0x25f41cb8ddb1481 0x230c00285c104c2 0xd4c55e88ae869b 0xacc20b8a8f038a) (w 0x1b7447588e9133a 0xc341a683350db6 0x5740598c570626 0x2ac41758277110a)))) (q (q (q (w 0x16dc1f2800b1196 0x784220840907de 0x228c5c4889502ce 0x3a621a6c2d5110a) (w 0x11041a685fd14ca 0xb545c4889503c2 0x10220f0c167110a 0xd3622082bd1836)) (q (w 0x376c67a83970de9 0xaa44c48c5705ba 0x16ec2db83ef14ca 0x230c0028409126a) (w 0x4a434586e30232 0x1e9c080888500e2 0x2e2444a8035069a 0x15d46bd89d08233))) (q (q (w 0xa042fc8c70869b 0xe2465586b50432 0x37242bb800f069a 0x77c40d85c11312) (w 0x4641fc8b89110a 0x46427a89d08233 0x12642634119910a 0x59c08c81e0869b)) (q (w 0x32fa08cc8a305aa 0x46608c8167887a 0x140a0f0c22f1741 0x286c16ac4f5184a) (w 0x228c5328949106a 0xffc01a8cbf126a 0xb521fcc11907f6 0x2fe405942d5806a))))) (q (q (q (q (w 0x179437c86f51632 0x4f4301854f0a9a 0x131e1758277000a 0x35d43fb8313056d) (w 0x199c4a78cd5066a 0x131c3b187610dca 0xbac3e480bb0762 0x1e9c00580c704ee)) (q (w 0x274441a8a5d17a2 0xb544578bc50046 0x32fc49a88a314ca 0x119444288c30b82) (w 0x46420283fb07fe 0x10cc203411987f2 0x133c74342b787da 0x1b8c39389e9098e))) (q (q (w 0x1a340d481a711e6 0x4a404e86850d16 0xc340e281f500c2 0x162c68182b30626) (w 0x9dc4658ad505d6 0x26a404ec00b0216 0x22bc4618005106a 0x57401a811908be)) (q (w 0x22141b487a70202 0x22542e0886d1146 0x22bc44285350c66 0x6a601a811908be) (w 0x38464d89a30e1d 0x235a159c3ed01aa 0x2f41f689a301de 0x136c451849708ca)))) (q (q (q (w 0xacc3d381a9056e 0xb5621981190382 0x232c39386670859 0x9dc53a848d09a6) (w 0x35c00589010f92 0xb543878b4b015a 0x125c22884db1146 0x117c40d85c10b4e)) (q (w 0x11941f681a9006a 0x70415987a7056e 0x295a16ac4330232 0x123446584d305ea) (w 0x114426d8a751146 0xfb448087cb092e 0xa5a1fcc4650866 0x39c3e483f901de))) (q (q (w 0x1e9c16a80eb0016 0x70405e84330566 0x17040d48119056e 0x77c5e8809c8383) (w 0x117c45788c3000a 0x57408e80350232 0x32fc45188850202 0x117c53181c1112a)) (q (w 0x1b0204ec0350232 0x9dc0d2828b19ae 0xaf400582eb106a 0x225402488cb1792) (w 0x70465f88a3177e 0x46401a845f115e 0x298a04ec09d0f4e 0x46601a811908be)))))) (q (q (q (q (q (w 0x9d41408d6b02d5 0xff40eb81f282d7 0x21cc16e80d90e1e 0x206c0b582a3054e) (w 0xd444284030016 0x1e9c08081a90baa 0x70444a809d0882 0x299c525409d8232)) (q (w 0x5405d8aac8233 0x23cc3718c588177 0x5ae17786850d16 0x19320d4c30d12bd) (w 0x2c17587870c2e 0x1eac4d482bf0616 0xace2e0863d1006 0x1e1216ac1b30e19))) (q (q (w 0x12842f187f117ae 0x18f453d809d1092 0x30f43c585c109f2 0x10f43cc8a730f2e) (w 0x6cc2f643f99596 0x1e6c1fdc4f51896 0x10f43cc8c3d07f2 0x8ec0e843f99596)) (q (w 0x41c3728dad065a 0x28fc71b876f00a2 0xacc04e83171232 0x2c08582770f4a) (w 0x1e5c21e879907f2 0x142858a731596 0x20da0e8c79f03be 0x339c145828d021e)))) (q (q (q (w 0x1dac36a86670e0e 0xc5c48c8c270ede 0x9dc159809d0942 0xace15d800b05d6) (w 0x33245298e010381 0x2c17582b30f2e 0x42c66341c18576 0x172c0e086bb1c66)) (q (w 0x19b2085c2bb03be 0x5a451a802b0186 0x7064f080b300a2 0x22159c2eb0c99) (w 0x2f46808b9701de 0x42a004c315146a 0x246c26e410b857e 0x2bac3138759038a))) (q (q (w 0x59c3cc432d8bc6 0x42e15f810b02cf 0x42c1758a5d03a1 0x200c04e43f98b82) (w 0x7542dc8d8887fb 0x1e140748d2d054a 0x29740e882dd05e2 0x42c2e083f90016)) (q (w 0x29744f68c3c83a3 0x42e0e8810b0b82 0x1f620e8c10d1a01 0x339a1fcc5e3149a) (w 0x125c077862313f2 0xffe18b84250856 0x1415881c70569 0x100e18b809c838f))))) (q (q (q (q (w 0x18fa212c57f1821 0x59c2018a430886 0x209c3f78e5c8807 0x172c52989290c32) (w 0x11040b344c78216 0x9744aa8552899f 0x1bd44f8872f03fa 0x187c22483a1077e)) (q (w 0x2bac0fec6010a2a 0x9dc2ed87630ede 0x142c2678ab30016 0x100c0b380050b82) (w 0x178c08588271136 0x2f22201c4c7013a 0xbac00584cf857a 0x221a201c1670806))) (q (q (w 0x29ec21d82bd0fea 0x100c56d85c11c66 0x7f2201c167098e 0x1d8c3b78aeb169e) (w 0x9dc00285e30bb6 0x1af420141fd85d6 0x20ec005416782ce 0x35ec05883408807)) (q (w 0x2e24733809506be 0x172c66383ed056e 0x2c627a810b0b82 0x1e1a206c3ef0819) (w 0x136e04e84c7860e 0x2de44ac83cf1475 0x18f42b988150f0e 0x1e5c0b385fd099a)))) (q (q (q (w 0x137627c879709b6 0x1e6c27a8c6709b5 0x7f226dc79709ba 0x133c26d44dd862e) (w 0x15fe0fe87ce899f 0x133c2c5c00b1a9a 0x13d4633809d062e 0x17f40b3810b0a16)) (q (w 0xaf418383fc8bf3 0xc5408680b70016 0xff626d85f90fba 0x136c2e08ab31992) (w 0x319c26e809c8bf3 0x17e400585fd0a16 0xff4412888909ea 0x332455943fd8216))) (q (q (w 0x378400545f98b82 0xff426d83150bf2 0x2721fec10b104a 0x17e618583170f56) (w 0xff43ec461782ce 0x2742208a5287fb 0xcbc36d891b1232 0x185c267800b05d6)) (q (w 0xff61fe84db02ce 0x2a267c5fd09b9 0x14d43c644db944a 0x1e541fe8a250216) (w 0x1e3226ec3fd144a 0xcac401461f9cbe 0xcae1fe810b14a6 0xcac04e804b0afd)))))))) (q (q (q (q (q (q (q (w 0x142c26e800b05d6 0x185c0b385fd0216 0x142c512858a8657 0xff40b385fd0216) (w 0x9344bc44dd8c2e 0x15dc10c828114a2 0x312c118800b1876 0x1e343cd81fd09ea)) (q (w 0x5342e0850b09ba 0xff40b385fd0216 0x1e6a0fec32b0c2e 0x2743f78a530876) (w 0x7f61fe832b03fa 0x2222195c43b14a5 0xcac63a88ad0092 0x25e2195c1fd0216))) (q (q (w 0x8644a8828108a6 0xb040db8a011ae2 0x17bc31b89a70b02 0x1e9427a8c4b1c5a) (w 0x59c085832b0f36 0x1842195c1fd029a 0x1e9461e82c109ea 0x160a1fec10b03fa)) (q (w 0x5341fe85f10be6 0xb040db81671896 0x7f43d2810b187a 0xa6c63641b789ea) (w 0x6dc2b08a0f188e 0x1e940858c3d0582 0x18520dbc4f503fa 0x11f41f78c710532)))) (q (q (q (w 0x190c0db42998be2 0x6de0fe879b0f4a 0x15d46258caf1159 0xa6e0db816703fa) (w 0x7f44568caf036d 0x181c1d7854887fb 0x2c46bd89d307da 0x13d40a68167099a)) (q (w 0x6dc21d89350822 0x1592058c3fd0536 0x3c00d84411566 0x42c2e080b110ca) (w 0xff427a829b036e 0x38cc58288928163 0x1104195809d03fa 0x2d45c1429b836e))) (q (q (w 0x161c2818c47007a 0x10ec1f98935012a 0xff427a8c4b0536 0x42c2e081b70162) (w 0x20ca058c14d02ce 0x2c40fe810b1096 0x6de31b825682cf 0x1ee20b3ce3302cd)) (q (w 0x11040b341fd8922 0x2c6058810b0c3e 0x2dea085c1171201 0x546cd411785e2) (w 0x2b6c63d87ba82cf 0x1c544f98ae08537 0xcae1a983430e6e 0x20ca1f9c3171019))))) (q (q (q (q (w 0xb2450f43fd9ab2 0x161c38c804c89bb 0x24d45aa851b0822 0x1bec1a3834303b6) (w 0x2f4405885c10e6e 0xf244c4813e83b7 0xfb42078a9b069e 0x76c59d80eb0b6e)) (q (w 0x2fba0edc42717a2 0x2f442e08b3b0b6e 0xd1c5f743c983b6 0x2f442e081db0792) (w 0x18a42aa41db884e 0x15a45bd43c986a2 0x155618387da884f 0x159631e8561813a))) (q (q (w 0x220a2bfcbd1027d 0xb243418b451072 0x294c04e45838202 0x2f446c680490b06) (w 0x18f404e458b8162 0x24d42c588331072 0x2f440588d8d0092 0x14722bfc57f0b17)) (q (w 0x23f40ec82b70792 0x3c2e0857f07da 0x17b21e4c93503b6 0x177449a8409053e) (w 0x23ea2f6c4f50b82 0x117a308c5751af6 0x184214fc40f053e 0xf2457685ed07de)))) (q (q (q (w 0x35ec14f43c983b6 0x162c09f429f9596 0xd9c1b283ef053e 0x4fe5e883c903b6) (w 0x76c1e483670afd 0x13d42f6851a853f 0xf2402f813f053e 0x1ee202fc5c103b6)) (q (w 0x17a08bc5e3022e 0xd9c28e405f997e 0x17e02f800a827f 0x2cec07582cf1835) (w 0xa7e17887b883b7 0x1a0a167c46505a1 0x221a1b2ccf714de 0xa5422943c99b1a))) (q (q (w 0x1c6462189d30432 0x1ad427a85770b0e 0xa54625829a852b 0x18f404e867308ca) (w 0x20cc1fe82d088a7 0x114c14d84dd009a 0x38cc49a863d013a 0x17c65f84651596)) (q (w 0x114e0058bd10162 0xd84509849711f9 0x1344198d510bc6 0x2c418b84dd0792) (w 0x24d431e809d17a2 0x81c41e8aee88bf 0x15d428c8a190782 0x2f1401e840a89bb)))))) (q (q (q (q (q (w 0x13742dc85b70552 0x2b6c67182d105ba 0x2f4465f846508be 0x24d431e809d0b82) (w 0xfc42fd8b0288bf 0x286439b82110506 0x2d4c67185751a12 0x137627a85c1104e)) (q (w 0x137462585750529 0x24d431e85dd08be 0xa5665f8bd10b82 0xa521f9c10107e5) (w 0x1244074847f091e 0x17e005805f08a6 0x1f6a14ac0f90251 0x2f1c04e44539506))) (q (q (w 0x348222fc30b062e 0x117c43b80710ae6 0x2c42198887104e 0x221c2b0805f087a) (w 0x137602f843d0866 0x169413f8d5d0dad 0x159426e4561800a 0x17c21e8433110e)) (q (w 0x369416684de89bb 0x1ad416a8d670366 0x26dc34a42cd89ea 0x1eec2398383065e) (w 0x1416e82ff0536 0x40444d88010016 0x12ac25883170bfa 0x10cc44380b112fe)))) (q (q (q (w 0x109a14dc05f087a 0x1cdc3dd8d0905e2 0x260c5de80eb01d2 0x2742f18c070536) (w 0x17c21e82bb1006 0x1eea16ac5c10016 0x109e05e80e91772 0xe141e082350b29)) (q (w 0x201c134857706aa 0x16e421382a50536 0x27418b82cd05aa 0x17f426e82bb1006) (w 0x404400800b0b82 0x10f40588433110e 0x2604658423580be 0x190c15d80490aae))) (q (q (w 0x2c11a8adb14fa 0x17c21e8433110e 0xa6e40787ce846b 0x246c3d58e190139) (w 0xb5611a80b111d2 0xb543418b450535 0x2c40808155000a 0x17544cb429b846a)) (q (w 0xb344ae42d59912 0xaec6968b55040e 0x104416a80e90b82 0xa6c005805f046a) (w 0xa04555805c8537 0x184417f821907de 0x1ad46258dc90aee 0x10cc3fe8d8d09ea))))) (q (q (q (q (w 0x17c00580b10b82 0x2d6c502405d846a 0x17614d805c859b 0x29ec103820f12b9) (w 0x17400582bb0b82 0x75c09f4207846a 0x34b209fc989068e 0x2c15d820701d2)) (q (w 0xfec11a41d780ba 0x75c2e0800b1352 0x18f4193405d80ba 0x170400589a900ba) (w 0xd4c24b852283af 0x1a0c0e28a6f1326 0x1c40808b45150a 0x1b4c38586ec840f))) (q (q (w 0x1b40928e970dae 0x264c6908df50d06 0xa4a14dc0050202 0x71455a80f904b6) (w 0x13144318d510f9e 0xa6c1e4841d0986 0xc2c0aa84cd00be 0x18f405881d700ba)) (q (w 0x125c2b986190fde 0x1320ebc235102a 0x1fbc2b981d7040e 0x8d42e086190c7a) (w 0x75e058805d0616 0xc9a0b3c01b02cd 0x27202ec05d03ae 0x34844c985730942)))) (q (q (q (w 0x17e40ebc2350162 0x8d45a2868300e2 0x117a103c0b10202 0x1cf404e81d70c7a) (w 0x23a448d8d791c32 0x8d4002850b11d6 0x1cf20ebc6ab0162 0x1a0c47c8129017e)) (q (w 0x40400286f903ae 0x1743d7882d0162 0x12642348c5483af 0x90c2d283728527) (w 0x4a405f80670ac6 0x1b5434688e911f2 0x75c74487270e3a 0x81c3d7815d0526))) (q (q (w 0x174002850b0202 0x224a0ebc2350162 0x138c4a1809d022e 0x75c6c68c4b0ad2) (w 0x10cc02e82350162 0x2f8c3dc411780be 0xdc469141d79126 0x1a0c38e812909ae)) (q (w 0x75c08082c90942 0x200c53d809d0866 0x8d4058805d00be 0x45c2e0800b0576) (w 0x1a0c33c812480bb 0x220c41c8874822f 0x8d402f80b10866 0x200c53d809d00ba))))))) (q (q (q (q (q (q (w 0x75e00585c10576 0x38c2103c9430091 0xc2c24b8d2103ce 0x2742b987ab102a) (w 0x208c43a82070b06 0x75c05882350866 0x21d202ec05f00ba 0x2e04269405f8866)) (q (w 0x79e5a387d883af 0x79a103c2e908c1 0x2c408e8289095a 0x302c16041e780ba) (w 0x170453e86431bba 0x17414480b1023a 0xcbc3dc82dd0922 0x12b43fe8317040e))) (q (q (w 0x2c408e805d0512 0x79e0f388eb0db6 0x12b43dc8a99052d 0x2c408e805d0512) (w 0xb041e3889c846b 0x92c1278a7d10c6 0x95c3da8581152e 0x170411a8491159e)) (q (w 0x17414484ad0ffa 0x17bc31b80b1023a 0x221a0f3c1e7013a 0x12b40f3843d1286) (w 0x2c408e805d0512 0x8d616f8d4683cf 0x1b44e08a6d1865 0xa4e2b7837c8497)))) (q (q (q (w 0x92a0f3c43303cd 0x79c719424b8192 0xa16142831883cf 0x339a14dc6290139) (w 0x272a16ac5e3191a 0x940068691028a 0x58407c80f301fa 0x1a640958125138a)) (q (w 0xbd423886c70d16 0x31c13b8005085a 0x2a42012c0b100ba 0x10b44ce86dd05ea) (w 0x17413b81e715b6 0x221a07eccbf0162 0x3f607e843d0866 0x9402e8a69052d))) (q (q (w 0x9607e80b103ce 0x1c042c380b513a5 0x39d46258231019e 0x24d40f3881709ea) (w 0x177402e82890582 0x2c408e85c10866 0x2f1406b813e81fb 0x2fca09fc3ed0866)) (q (w 0x1704008800f0216 0xfb421980b1023a 0x2d1c14d89348217 0x1a0c41988eb027e) (w 0x1f940778125153e 0x2f406b87011346 0x9dc4568bc50b4e 0x79c441881700ba))))) (q (q (q (q (w 0x42c1f684330162 0x3f60f387c701fa 0x2d419c848f003d 0xe4c1ff8dda827f) (w 0x15a409f8343070e 0x161c38c413f87da 0x274c1d782b6828b 0x8405a8d7b1ada)) (q (w 0x18cc1af8145027e 0x170421983ed1cea 0x2d606784f500ba 0xa2408e86ef1896) (w 0x51601280b100ba 0x58609480c10e79 0xc5c04e843314a5 0x2e5c3fc809c8537))) (q (q (w 0x1194007810b05a2 0x28d405e8b89178a 0x51421983ed0536 0x13340f3827705d6) (w 0x3f602e802501fa 0x1f6a0a2c317016d 0x42c5e280bd13aa 0x1eec175843307da)) (q (w 0x79c56d8277199e 0x25409f429b80ba 0x10cc1f6810b016a 0x303c27a805d0b82) (w 0x200414d84f51c5a 0x33c1a040958f76 0x29cc15b83390582 0xcb423284330216)))) (q (q (q (w 0x1eec1758095013a 0xa2408e85c11002 0x79c56d80b104ee 0x333c14d84f500ba) (w 0x1f62012c02501fa 0x17404aca990172 0x940f388930162 0x18044a38c72804b)) (q (w 0x33e38987da816b 0x3f606382f50169 0x2c456d8a070049 0x38dc04e410b83ce) (w 0x79c02e8adb0216 0x42e05880250202 0x42c01288390161 0x17040b1889a827f))) (q (q (w 0x26ec1d08aea8537 0x12c412088f313e2 0x25fc16a86cd0956 0x141758be50702) (w 0x1aca16ac5e30202 0x146208c7315ce 0x142c16a431984ee 0x4fc14d80b100ba)) (q (w 0x276012810b013a 0x462085c16310ed 0x104427181e703da 0xd4c43185731006) (w 0x340c369870b0832 0x125c02e8bc70616 0x18f463385b119a6 0x27405880250202)))))) (q (q (q (q (q (w 0xa2408e88030582 0x96058809d00ba 0x174202ec2bb0015 0x145456d8483058e) (w 0x2c67386d50ede 0x2b3443a82bb0202 0x133421e886d0c66 0x2e3c4428649092e)) (q (w 0x7a204ecdb50f2a 0x21d424285ad16a2 0x192466f87b70bae 0x2c21e82eb040e) (w 0x2e3c44283170576 0xe9c1ed8dd48163 0x1914241816509ca 0x27426680b115b6))) (q (q (w 0x1e5204ec09f087a 0x208204ec09d1b6a 0xce204fc2bb01b2 0x2d7441340b1890a) (w 0x4fe18685fe8233 0x22c02484911961 0x2ae4385876d11b6 0x58e41180251056)) (q (w 0x1aca0f3c4c31aa1 0x35ec20341e98bd6 0x2a14dc62103db 0x153437c42bb925e) (w 0x32c54486530e22 0x18142ce85e50186 0xbd451589cd18e6 0x23cc3a8866704ee)))) (q (q (q (w 0xecc50e42c18e92 0x23a417a82c1139a 0x130431042d58e8e 0x13a2193c4ed09de) (w 0xf6c3108d510976 0x38d2193c233064e 0x652196cb750462 0x9146a441958952)) (q (w 0x1a3c0bc81e6848b 0x79e2e387eb132a 0xc5c3a889ab0e8d 0xd562e688308673) (w 0x2a1afc0f91015 0xc54023437198a2 0x3a6074800a808f 0xdce2fe83fd05d6))) (q (q (w 0xdcc18a80bd06bd 0x25c44ce8c7286bf 0xd7c197878d0dba 0xd7e05e831506e6) (w 0x311a1d7c3df0f05 0x18b21d9c5571af6 0x1f3a1e4c57b0836 0x2c2a1fdc5e3149a)) (q (w 0x1cf44e043ff88ce 0x107624f87d08837 0x169413c823d11a1 0xe7c2338cd5066a) (w 0x1d6c47486e3051a 0x1a14341868b133a 0x36c005427985d6 0x20cc1af87ce81b7))))) (q (q (q (q (w 0x109e559800a86bf 0xe3e1c784c308b5 0x2e2423283fb1065 0xfee5ea883506be) (w 0x288a141c2830015 0x25ac559442d9852 0x1e3416e89410882 0x172c4a98101085a)) (q (w 0x94415882306ae 0x3a7c496442d8016 0x2c2e589410882 0x346c08f88e088b7) (w 0x9e613c812a823f 0x11b41ad811f1045 0x17942338a08823f 0x116c232842c86b7))) (q (q (w 0xd7449d442d8946 0x4045b884a312a6 0x20ac40f842d0f1a 0x207c08f442d804a) (w 0xd6c012882b105a 0xbac68d80c90182 0x47c6148bd8823f 0x3ee25182eb01f6)) (q (w 0x20ac411835701a1 0x1f3c21682eb004a 0x344238864c81a3 0x1f3c21682eb01f6) (w 0x3ee69589dc81a3 0xd7c1fd80d11049 0x13c45f40d19066 0xd7e063839e823f)))) (q (q (q (w 0xcd44dd821d010d 0x2a043c2e7044a 0xa2414341ad835a 0xa1e15e800a844b) (w 0x2a151c2a30015 0xa9400542a7854e 0x38e071800a854b 0x2a154c2a90015)) (q (w 0xa2407642ab8556 0x34e069800a81db 0x2a06cc0d90015 0xa7400540df81be) (w 0x3ae075800a853b 0x2a15cc2b90015 0xa0400541b18362 0xaf617c800a8503))) (q (q (w 0x2a17cc2fb0015 0x6e400541b38366 0xb0e14482c28373 0x70a0ddc2890375) (w 0xa8400541c38512 0xbee181800a8543 0x2a181c9a90015 0x2b5c00542ff85fe)) (q (w 0x117e55b800a885b 0x2a116c22d0015 0x2b7400544619402 0x12b659b800a8957) (w 0x2a25dcb070015 0x2d8c00544dd9696 0x138e5e6800a89bf 0x2a276ccd10015))))))))) (q (q (q (q (q (q (q (q (w 0x322c00545239946 0x15965fa800a8ac7 0x2a2b7c8730015 0x57c00544e789ce) (w 0xc06180800a82bf 0x2a2bfc98b0015 0x30ac00545819952 0x161e4cb800a8b07)) (q (w 0x2a2c5cbeb0015 0xa2467045a58cfa 0x17064b5800a8b4f 0x2a2eacd950015) (w 0x322400545ed9b2e 0x17fe1448dee8bf3 0x2a308c2891b55 0xa240a544138826))) (q (q (w 0x185e543800a8297 0x2a30fce230015 0x2a34005462799d6 0x21614480848c53) (w 0x2a244c2890911 0x1fcc005463f9a72 0x19b66f3800a8c9b 0x2a339cb990015)) (q (w 0x260c005428f851e 0x17a614485e88cfb 0x2a348cc3b0015 0xa2400b425584aa) (w 0x11e623c800a802f 0x2a03ac0750015 0xc400546959836 0x1a66424800a8063)))) (q (q (q (w 0x1d3235ece950015 0x1c3400546c78512 0x159e2b3800a8ddb 0x2a144c28917c1) (w 0x122c00546b58d6a 0xa6614c800a8917 0x2a0edc1db0015 0x27c00546ef966a)) (q (w 0x27e0e485cc8017 0x177a05cc10d0171 0x17320e4c5d70ba2 0x1342160c4710582) (w 0x253c160849f05aa 0x17344e6874f0a82 0xb0617a800508e2 0xb562fb82810b79))) (q (q (w 0x134614082bd0551 0x7b621883ed03d9 0x2d0a211c43f0845 0x1a1c59245d185c6) (w 0x175e36d86df11d2 0x175c1978a551a91 0x11a425086f50df2 0x2cfc07a446988de)) (q (w 0x352435983250ca6 0x29544df88670622 0x11a40c8861d065e 0xe645db44698942) (w 0x187448d87271646 0x26fc52a86830d1a 0x3d605f80f488df 0xc2c29487e91169))))) (q (q (q (q (w 0x2e7445582dd065e 0x231c269846503c6 0x11bc39388c9175e 0x22ec2eb86b10d1a) (w 0x1fc2237c0f510d2 0xc5410345d78b3a 0x26744798a5e840f 0x1c3659688c88c3b)) (q (w 0x2b0a3a6c75b0e91 0x112425b475b8bc6 0x17fc34d444988e6 0x17d4261862a8d37) (w 0xb7416747838b8e 0x342c6798cb4859f 0x19242b1478b96da 0x1eae2d782a68ac7))) (q (q (w 0x13be5628db909dd 0x132c6d682e71a8d 0xba405944cb8cce 0x167c5bd47b584ee) (w 0x224a3e3c3170166 0x7f617582e903fa 0x1c0e41280250e05 0x26ec2a9c3a10aa5)) (q (w 0x28fa3e5c2eb0c06 0x14bc43a47e98396 0x25f23f7c0251116 0x14a444447f196fa) (w 0x1c0e38188888fe7 0x222438185270139 0x1c0e44880251116 0x1fd601285271115)))) (q (q (q (w 0x222c0e589df0fb1 0x1a6c44982eb004a 0x209462782870886 0x22446da88910e06) (w 0x1a6e52e88908887 0x1a2422183f9110d 0x1a6c2e785ad110e 0x221c4d988910886)) (q (w 0xfe644889310886 0x110e44882bf0a41 0x22522e7c13f0d45 0x224a1fcc3f90886) (w 0xfe61fc88910f86 0xfe441287ef1121 0x2a5c16585928887 0x122e31e848a8597))) (q (q (w 0x209234dc53710e9 0x110c27686a38a6e 0xabc0c78af289db 0x1e41518275062a) (w 0x17343a886d50366 0x1a8c27686bd0886 0x17320c7c2dd0886 0x63c43a42af832a)) (q (w 0x13b614182a4831f 0x1f62351c0db0275 0x110c4d68265031e 0x35040d28552831f) (w 0x1d4433381ff10fe 0x12520ffc74911e6 0xfbc0b3426593c6 0x113445b416787e2)))))) (q (q (q (q (q (w 0x154e2d58baa87df 0x1af63058deb08c1 0x10de21b83251d15 0xcbc3a488f30489) (w 0x9162e687510dca 0x18042ce8d050f9d 0x2e143e7459d8442 0x8f44b1859d0d6e)) (q (w 0x1b14178832f1bea 0x1a34372881f105a 0x261c3a488f30ea2 0x11642e6874711d2) (w 0x2341e9809a8b3b 0x35440ab8b74811b 0x113a1cbc3970137 0x5041f385e508d6))) (q (q (w 0x20c046839712fa 0x1acc647810500d2 0x8f4131830b170a 0x115c19787cf0eee) (w 0x20d432083270312 0x2ebc41389371636 0x253c2ce878d05e2 0x1d3c372867511d2)) (q (w 0x11642e687510e8e 0x1ebc411881f105a 0xcb41268d5080d3 0x1aba041cb751c6a) (w 0x3262046c4af096a 0x12e401d8409015a 0x1724310820b1526 0x1fac5ba832d0106)))) (q (q (q (w 0x323a056c43107da 0x204441a41058c82 0x17343a3891b1afa 0x506056882508b2) (w 0x35cc41a420b890a 0xff44e68aeb0bc2 0x125c2e6874911e6 0x5042328b7500d2)) (q (w 0x209402784590416 0x2c6c4124141815a 0xf7c04d420b815a 0x26e10588350282) (w 0x61c3c68b9b0eed 0x125c03487cf030a 0x1d44346809b09ca 0x2b441288230b9a))) (q (q (w 0x190419381410c42 0x2dd204dc20b106a 0x20d432086310ae6 0xc2c03484970722) (w 0x1e3402783fd065e 0x17343a886e5087e 0x1a605688250136 0x22f42d18a3704e5)) (q (w 0x15cc1e383c1020a 0x20d4320884712ae 0x2b45ba8e350416 0x1d1a034c069090a) (w 0x1a441385cd1c7a 0x196458a86b68137 0x1f3c1758b0e815b 0x8845bf87f08283))))) (q (q (q (q (w 0x360422b846d08ce 0x178c1758aeb1376 0x1d1c48d87510dca 0x82e2e6874f129e) (w 0x9ce24d846709a5 0x1d1c48d88f10f9d 0xc9e2e3883506aa 0x44c37d834f1c69)) (q (w 0x26c412845f022a 0xcb41938900865b 0x209c2e5840d1aa2 0x38c21a837f00d2) (w 0x50404d882507da 0x245c28f87ce864f 0x2bac228859f106a 0xc9c1fe8b970c06))) (q (q (w 0x1a24071815f0bfa 0x1a44138141086a 0x50604d882507da 0x20e04d80831049) (w 0x5043c680470f9d 0x5063af882d103e 0x504419849103cd 0x1f3a193c09b104a)) (q (w 0x209c40f882d055e 0x1a6193883500d2 0x79e0f389951cc1 0xc9e17480c709f9) (w 0x209419381e71069 0x1ebc0a088330136 0xa64606406980d2 0x20c2ab85c903cf)))) (q (q (q (w 0x5044198e3516ea 0x1a604d882500d2 0x1d1430a814b0531 0x303427a847d0be2) (w 0x2dd404185570b92 0x10d40a088331c6a 0x26c41280690f1a 0x1a45e5883080d3)) (q (w 0xfec21981188107 0x26e03488310106 0x26c41986bf0f9d 0xee424283fd08ca) (w 0x20c41fd88270fd6 0x33620a0c08300d2 0xa6c5d088d906e6 0x12f43e7831d0972))) (q (q (w 0x10cc1f68141092e 0x20c1fd88271066 0x20e03488310136 0xf8c0c581630231) (w 0x209408e864909ca 0x20c421e84cd0106 0x2e3204dc7cf00d2 0x6143d78141862a)) (q (w 0x209404d878d08b6 0x1f3c03488310106 0x1a4418843d18f2 0xff44b081188137) (w 0x26c24184851066 0x20c4266843d0f9e 0x26e041882500d2 0x16fc12b85791cc1))))))) (q (q (q (q (q (q (w 0x3445b786370fd6 0x1a4418809b104e 0x1104226878c8233 0x20c441280251056) (w 0x20c08c883500d2 0x20aa0a5c09b104e 0x20c4128025089a 0x2b20b1c0691062)) (q (w 0x5a448d80cb034e 0x43c0b886db09fa 0x9dc414832f020e 0xaec2ff82e90f6a) (w 0x1e3411f864313d6 0x20d44cd814b02c6 0x209440f882d0232 0x344012882b0106))) (q (q (w 0x1a4418809b104e 0x4666588048815b 0x20920a5c5bf036d 0x1ebc24880830232) (w 0x26c41380d1015a 0x34432180691062 0x1a4418809b104e 0xf0c1e585908137)) (q (w 0x26c2ab8cb11cc2 0x12403488310c86 0x20da056c083104a 0x1c1c639828b09e2) (w 0x1dbc3b581cf0cce 0x8fc2f188d913f6 0x20c412882d106a 0x94415809b092e)))) (q (q (q (w 0x20cc034883105d6 0xaec48f8277015a 0x344413843d023a 0x4660348831015a) (w 0x26c24b897f1069 0x4643c68083104a 0x10f448f80ad1066 0x20c405680d1104e)) (q (w 0x344413864900d2 0x1a60348831015a 0x2832041c6431961 0xefc5ca409b843a) (w 0x13f2056cb9f1a66 0x14448840d185d2 0x121c4cf40519422 0x1b240128cb88233))) (q (q (w 0x5a625c86c882c7 0x36720b8c3c51c21 0xc0455f41b780ba 0x204c4558527116a) (w 0x224211fc613009e 0xa6e44482998a62 0x8fe0db8483047e 0x2324180c3070fc5)) (q (w 0x18ec14d804f064f 0x1f8a11fc23f0c8a 0xcb6466829b836e 0x22d21aac1b70f45) (w 0x30fc4ad87e31bd2 0xdce47488eb02f2 0x1f1c45984b10ae1 0xdcc4648317120a))))) (q (q (q (q (w 0x6dc40984610472 0x23a4475810105ba 0x1a1c47c8b3f0e72 0xcb436d86df136e) (w 0x1f12196c2dd000a 0xcb41aa4373836e 0x8fc17d804f06e6 0x22243fa8298847f)) (q (w 0x14c41fc423f847e 0x232214cc23f1112 0x6dc21f80e30ea6 0x4740a6829b060e) (w 0xa640278299047e 0x8fe08088de836f 0x1b2214cc48311c9 0xc9c24181791022))) (q (q (w 0x1f8a14dc6470e8a 0xc9c4da82dd0e26 0xa6414d843f0f46 0xa6e47288908533) (w 0x6de0db84830532 0x34fa14cc0511a8d 0x90c48886a90626 0x1e13b80070152)) (q (w 0x2a60db85311361 0x2a424180490535 0x2a429b8068836f 0x20402441b7836e) (w 0x3e419188ee8537 0x246c6d08a10865b 0x291a190c32111d6 0x2a94301402f805e)))) (q (q (q (w 0x173418b833e86ab 0xe4618a891086e7 0x222a04fc0bd013d 0x20a1cbc0250fe6) (w 0xe5e0ef83970906 0x1a404e82c70151 0x2c640ac409d872e 0x4ac0928e8900da)) (q (w 0x17a054c68b129e 0x177c44482c78a4e 0x222c321805d0366 0xe5e3f78069004a) (w 0x70c01c803d0f11 0x25cc30989390452 0x190c01282dd03fa 0x149c43a4039872e))) (q (q (w 0x8a60128b268387 0x25e61080971189 0x1fbc03486430452 0x1b04475812e8453) (w 0x12444228291025f 0xe5c13b80390452 0x172c2218797033e 0x110c09787968073)) (q (w 0x211451a412f8b96 0x17418b827703fa 0x110c4a28217112a 0x1fbc03484910b96) (w 0x2114097828c8453 0x110c13b81fd025f 0xc0a0fec4910b96 0x10040fe805d0f56)))))) (q (q (q (q (q (w 0x1fbc03486430452 0x74c38a41fd8072 0x16bc6b5856f03e6 0xc0c00586170c3e) (w 0x2e32187fd00ba 0x7146558cf90609 0x13f44f080bd108a 0x248c309855d05ba)) (q (w 0x2ccc2d485ad12de 0x110c32187fd14f6 0x7f400582770b96 0x8a63f780690072) (w 0x174c0e4cc210391 0x8a40fe86430b52 0x69c0f4873e8453 0xcbc3678b190db6))) (q (q (w 0x52c44a81e98166 0x964538830b0786 0x59c0e980910afa 0x18441f283f1068a) (w 0x2234108823904d2 0x13cc27b87fd10a6 0x222412580251116 0xe4005827710ea)) (q (w 0x15742e584430f2e 0x1fbc034822917fe 0x2460fe86430c1e 0x110c3fe8305025d) (w 0xe400582770b96 0x190c30987ef00d2 0xc5c0f4412f83fa 0x29c41e1814b112a)))) (q (q (q (w 0x16f41f281670afa 0x9a40488011044a 0x157409782110472 0x1ff4429888d0c1e) (w 0x9444584f309ee 0x8a443a88890496 0x7f400582770c86 0x1e5c3f780690072)) (q (w 0xfaa008c5cb0886 0x3448d873f135e 0x2cc19780f30db6 0x17842f78895062e) (w 0x2224279824b0022 0x222c43a817710a6 0x172c2218797004a 0x2c13b809d110e))) (q (q (w 0x1fbc034803903fa 0x2c6406088ee801b 0x8e46ab86b30cb2 0x1ee444a8ddd062e) (w 0xba416f82e71272 0x2224006824b05ba 0x9dc43a8177012e 0x223401c81fd0016)) (q (w 0x222c32187fd10a6 0x1e5c3f78069004a 0x21d2005c5cb0886 0x1a6c034400d836e) (w 0x191c241800d012e 0x225416e8858801b 0x2c4488647041a 0x96c57a40118fb2))))) (q (q (q (q (w 0xb6c1ed87d90b36 0x155c44a801102f6 0x2c4488647041a 0xe600684428023) (w 0x23cc3a886e50cc5 0x2463a7894f0e92 0xe0c12282cd0ba1 0x178c29c82730dea)) (q (w 0x1d1c48d87510dca 0x25e2e6874f129e 0x1a204ec1fb00d1 0x16ec15240f38366) (w 0x34c14182a6825f 0x5ee254897a8297 0x13b20d9c50f0f6d 0x45443540d381a6))) (q (q (w 0x4bc21541e98226 0x4be08a813700b2 0x1f8c3e284711499 0x1e403441fb8bc6) (w 0x23cc1aa8c7280f3 0x308c0b141fd933a 0x84606e8422841b 0x34620fbc1f700d1)) (q (w 0x146428d8353038a 0xd4c32b42258202 0xc2c69382b50453 0x15cc08082250aa6) (w 0x23a43a886d50b8a 0x71437942458e8e 0x32441df873a8497 0xa962cf8a7f04b3)))) (q (q (q (w 0x4629880111111 0xcbc1af823d04f5 0x1d4402286e50cce 0x17345b58bdd08ae) (w 0xde2022c0c705d2 0x31bc028827b8056 0xb6e012888a859b 0x2ce208cc6470231)) (q (w 0xabc3eb43058bde 0x12f41ca435590fa 0x944de435f8972 0x1a437f852f1012) (w 0x14ac38d43798682 0x1bfc66f886b072b 0x146c2328588872f 0x1c3c1cb89c90b92))) (q (q (w 0x21ac53587010332 0xd1c281854b19be 0x674218835f1706 0x23041cb419d8682) (w 0x6760ce83410332 0x21aa16cc64105b1 0x1bfc66f835f8a62 0x16420cec19d0dfa)) (q (w 0x9432483978b0a 0xe141af8341041e 0x1bf437f83ab0746 0x3a32107c6190696) (w 0x3a321afc813004a 0xe1454d819910c6 0xd2c37e819d0dfe 0xd441a0820f1036)))))))) (q (q (q (q (q (q (w 0xde405a805c841f 0x10244b285e3017a 0x1c642d687010a96 0x1924566886d14d6) (w 0x83c1a08b83068e 0x1c644798afe816b 0x1c042e689650e92 0x3f21a8c341009e)) (q (w 0x8418482a90bc6 0x121420287010a96 0x10f405a8a6b0e32 0x2e0c1a383511026) (w 0x1c5410a819b0412 0x83c1a0814d033a 0x2e3c399886a816b 0x2d61a080b51036))) (q (q (w 0xd0207ecb1706b5 0x144c204419b97a6 0x17438785fb05d6 0x10cc10a8a731216) (w 0xd042e183ed08c6 0x32ec03487010bfa 0x94219871b0a52 0x1bf41a0819b1026)) (q (w 0x5341a0419b8e2a 0x2df41398bb6833b 0x83e712871a8413 0x83a10ac6fd15c2) (w 0x83e1a086fd004a 0x39442e682c90e8d 0x67410a820f10d6 0x2d439b83410336)))) (q (q (q (w 0x152c4b28420816b 0x29ac38083410e32 0x66e1a38b83016a 0x2d427c880514b5) (w 0x1f320cec3410336 0x14bc03483030172 0x18f431986ff0e2a 0x296c0ce88130b7e)) (q (w 0x29ac380819b1036 0x13e41a08b83068e 0x14dc37f40b5816a 0x2d46c28bd28337) (w 0x1bf437f835f0e02 0x67638080b51b0a 0x304c2e1812d0855 0x26743a48e570c86))) (q (q (w 0x9dc05e82e9051a 0x10d40518a470042 0x6741a28343016a 0x214701412d8e02) (w 0x1b240b187c300d2 0xd1c0968715009e 0xe1c1c9838d016a 0x21aa042c701033a)) (q (w 0x117c3398715009e 0xd1438080b5010a 0x11343874085833a 0x994041412d8bda) (w 0x10f439b812d0092 0x161c0b180850e4a 0xe4c02786c90c86 0x1c040ce8387071a))))) (q (q (q (q (w 0x27ac2df870e8093 0x101c232891507e6 0x1c941a280b50092 0x1c0402786c9010a) (w 0x6741c68393070e 0x101c24880ec8093 0xbf430840838816 0x39cc2f785bf173a)) (q (w 0x113414b870f0042 0x404041843d0e6e 0x13c36481630092 0xe341a280b5068e) (w 0x1c040ce83870726 0x1bf2024c0850e4a 0xd1c4a540838a62 0x2f2c4358083016a))) (q (q (w 0x375438080490e2a 0x6741c38393071a 0x21625f831e8093 0x2ea096c0251a1d) (w 0xe1412640bb81ce 0x58e2e3838e81cf 0x189a0cec53b1a65 0x14ec5cf420f85d6)) (q (w 0x93618b86a6842b 0xb2a132c2eb0c39 0x183435e42738c72 0xafe15f8068852f) (w 0x9b403442c98bbe 0x6b60d6806884db 0x1a2138c27100d1 0x7bc034426984d2)))) (q (q (q (w 0x206040806883df 0x1a203fc07f00d1 0x6c4034407d80fa 0x74e0e980688363) (w 0x1a20eac1d500d1 0x6d403441af835e 0x7ae0f58068836b 0x1a215cc2b900d1)) (q (w 0x7cc034405d80ba 0x7c60f8806883e7 0x1a20fcc1f900d1 0x77c50b406983ea) (w 0x6fe0ef81be83eb 0x2cba0ddc1df0375 0x77c16142cb83be 0x2bcc1f0832e83bf))) (q (q (w 0x10c474080ec8587 0x119c58e42fd8cc2 0xc7e07985048607 0x1772096c38d0259) (w 0x170c21d8341857e 0x15a41918c5c86a3 0x211c2e485190e1e 0xd0c1ca8049068e)) (q (w 0x2f54264435b8faa 0xe341c98cdf025a 0x4b637f835b10d6 0x263c2e6859f0e09) (w 0x253c742435b8a96 0x11946ad435f8e9e 0x11142e684070e92 0x2d437f8083025a)))))) (q (q (q (q (q (w 0x1241758345033e 0xa42096c19710d6 0xd6a1bccd5b1406 0x2d42828501033e) (w 0x1bfc0418049068e 0x4f4501826486b7 0xde40cf85070a96 0x93c0fa437991e6)) (q (w 0x1c541af85cc83eb 0x19b439b846508be 0x5341a2840b087e 0x2d41ad80e3023a) (w 0x1bf429886fe849f 0x313a1afc31f06b7 0x149c37e438f857e 0x2d41c78548872b))) (q (q (w 0xe1c1a280490bfa 0x93c435814d0726 0x14bc37f4387823a 0x21ac1c9c0250e36) (w 0x2472127c387049e 0x16fc245438785e2 0x2b841a185188747 0xd0e38783470ae6)) (q (w 0x1c3c02486bf0fa9 0xbac16843ab85d6 0x1245ea83aa8783 0xade05a82b708ca) (w 0x82e2e6874b0415 0x1334096850506b5 0xadc4358347016a 0x2d417e435b849e)))) (q (q (q (w 0xd6c39b824f07da 0xbac3a685cc85fb 0x102c3248cee86b7 0x31c232835b10d6) (w 0x1240768021081e 0x3b61278725016a 0x3b43248cef1539 0x35a43ea43ab816a)) (q (w 0xf162e687510d1a 0x103c05e83ab10d6 0x1c9405a80ed090a 0x3b617e8715049e) (w 0x1c5412783c50e49 0x3b421e886b05fa 0x6646d7871a8757 0xf941a288cf032e))) (q (q (w 0x1bfc1a380b506f2 0x1d44333874905d6 0x1242e6874711d2 0xbf438a843d10d6) (w 0x13ac24b808301da 0x10f443586ff1206 0x1f520cbc0ed05fa 0x1c940c387411736)) (q (w 0xde40414187849e 0x2d41ed83df02ce 0x199c17586ff068e 0x1242e687490ea2) (w 0x20e076843d10d6 0x23cc2f185310f95 0x1bf20b3c72f0e92 0x11d40b385430a02))))) (q (q (q (w 0x2bac69b854b0742 0x65c320870f0bc6 0x23cc47481870106 0x1d443a487470d1a) (w 0x31c01082eb0b9a 0xd1c05a83370756 0x1c9437f84cd0092 0x3b421e886b049e)) (q (w 0xd6a041c2fd0e2a 0x11942428021018e 0x3b421e886b0106 0x86024824f0e4a) (w 0xf54236855111e9 0x19641c18bf90107 0x1bfc0bb815d0cb6 0x5f462b80c90182))) (q (q (w 0xcdc13b81010166 0xbac12787250db2 0x1c6c02480210e6e 0x2ce17e8715004a) (w 0x194c5d181ff0f65 0x1cc40d180c10cb2 0xbac21b832500d6 0x1d44333868d0dca)) (w 0x35c74911e6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,67),(3,767554864654530064119526236179),(4,347129889485019063885095168137550044217375),(5,139104932773974),(6,1139534415145148502),(8,9335065928869056528457),(10,119860593524869),(11,702645114753835061),(13,119860593524871),(15,119860593524883),(16,1013390189500858421),(18,2040039),(19,153933305790469),(22,128450877253388956818538501),(23,972895730166472837),(24,7969822186295796998196),(26,17047003262),(28,1139534415145410646),(29,120960776290437),(31,8449347462419258081413),(32,13909417049758412095513),(33,3468379716069084962823),(34,36573917050352873370755076),(35,4612231012260845445145),(36,80273342496892),(37,572010483016966175),(38,1026874047126118425),(39,16979533911),(40,170428463489031),(41,1697904892435464217),(46,136901613223976),(47,136903760986184),(49,3568500365629886830936668127471297031057850372),(52,792724804889280552),(53,513166580654360181716427350313532484034585),(57,1139541562978214096),(58,138548733771828),(59,8120557590),(60,84121834545192),(61,9298127371192272715900),(62,79723788017704),(63,84121834528808),(64,84122371432488),(65,4612122909927339950125),(66,1148541615004549206),(67,114859760166774358537576493),(68,66498484090639526938181777),(69,138555177050236),(70,2576128491969815615461235752165404),(71,1153060607593439420),(72,933444572132122415384278614076),(74,963839045505818649),(75,314474553374939047715848863761),(77,1387141674136117293),(78,828759099466383400),(79,8449491573207945125941),(80,572025880273756247),(81,139102650605721),(82,9076798002144061571207),(84,8701468188776658315400226590105620),(86,519972560360672178024530102026839299309612),(87,8191327264457945718919),(88,123709554925715),(89,1121476580557750325),(90,108311694327940),(91,68723637919766),(92,68725315641375),(93,981903479848280197),(103,8264573738418889465881),(104,69822545371156),(105,846777895284269108),(108,10000425012),(109,86321931657268),(111,84122639835188),(113,10268876852),(114,175926021529617),(115,127008962724045),(116,10537312308),(117,10000310324),(121,125905154768936),(122,423386195674996755),(123,14647012049144898576388),(125,38387195225429859092643900),(126,1711436584387829820),(127,1932183892480761948),(130,140202833731774),(133,136905707225160),(139,124531165755382831260049430),(140,139103322087612),(141,1139534415280095380),(143,68177841971287),(144,3468379739159903068185),(145,1585335794821341257),(147,1391626030229389320),(150,614085965419557207324604006453),(151,4990007617581981817374267178803252),(158,1711436585126035509),(159,213862125658156),(160,47832312832029),(161,9076798003793396162695),(162,69827377405974),(163,609136020754362200886062203014),(164,1261048030455603207),(165,828752501658509364),(166,1335320),(167,1139547610023608468),(168,8523817020),(169,125909249663172),(171,140203236532443),(172,8032705751221024314995693410861085),(174,436896997912944662),(175,120960708714548),(176,983009018693486863787871092757),(177,1148544363515281623),(178,9445872500154973249752),(180,74961702855361106359713912),(181,154489773064237),(182,572023679639347225),(183,1139537164662710374),(184,1108012517094465743),(187,463910897149222919),(188,17114833101),(189,572023679639846943),(190,391846156487041044),(191,262463237744553761983627837444),(192,1153060606586519697),(199,8449572657244570042420),(200,1445725305884565583),(201,68727597416501),(202,113945944516667357480370207),(205,657599221734514729),(206,4021840609816753848364),(212,8389091350),(213,10773348923201055662084),(214,95118829191208),(215,125905692565544),(216,90718635196456),(217,125354795540508),(218,125905155432488),(219,1139536065151549513),(220,125905155432500),(221,774709854475821097),(222,3800421130838011666457),(223,1026915284114505769),(224,21103238883738279275726626699654438936),(225,117654657212502),(227,93695662009124756369096708),(228,9445872513900680544472),(232,47832782749727),(233,96218475716648),(234,127005338427432),(235,4685968444013859799102),(236,9076770979996205637767),(237,990910677626429492),(238,126455515504777),(239,136351857418281),(240,571997215223580457516104564884),(241,140204712960220),(242,1711437685778513949),(243,76473634951686081421729844),(244,9150553418602596302968),(245,91820295004200),(246,8449622216636043550926),(247,97317853143080),(248,6789194543930004275240),(249,828759099600830504),(250,105014568730665),(251,828753601908244520),(252,828759099600601128),(253,9150287691929185353825),(254,126038486634089583401730101),(257,1945624866401779772),(258,66522131382280),(259,29139138748441),(260,4259921471596003737765284261618336664658493484),(261,38388007003776739223027765),(262,567044548113810797914298974310),(263,828760198239723581),(264,1013411082101039257),(265,2535563670948496279326199804018734),(266,32946918338680239438708780),(267,139104932790456),(268,102266259734690),(274,846844687699090309777214595097),(276,140203235270695),(278,9445872477611964604468),(279,8523409190731657134287),(280,127008962699471),(281,1153045214162165920),(282,2150187976193165593699170983927814),(287,423386198426460180),(289,93702598165043754723098630),(290,13909993576490473283609),(292,77078282337941328869294242),(293,1396239040995131479),(294,572010484828962838),(295,84122438516868),(297,140753327480999),(298,81922609283096),(299,77380661434359819607441570),(300,945824577910268267877045223468),(303,175925014814737),(306,1878069771338424340),(308,11879702568),(309,102266460979345),(310,11879686184),(311,1585335794821365789),(312,11879456808),(313,77078356160950272976724130),(316,170158797820741757707687475583432677031944),(317,1365185175439756402694),(320,12550823988),(321,12013690932),(322,9076816011044274528403),(323,136901614051380),(324,8523359615945275932725),(327,118760410341428),(329,38386973864497126689980463),(330,153933708468232),(331,76472712488368409553420340),(332,51509735024641985656570093448408137767),(333,9335079406134445023319),(334,103916265185332),(335,963856090553565245),(336,103914923008052),(337,846777896962129972),(338,945824577172218340602133463084),(339,828760198978109492),(340,846774597487591476),(341,846777896022474804),(342,436896997980028959),(343,4686017988557764313119),(345,562979092560052248),(347,9187446902900583858229),(348,101715093651496),(349,140754199715892),(350,103916399468596),(351,136901614051368),(352,37783396411919995588902941),(353,96718530158654020233928726),(354,136351858229289),(355,1121515611139907670),(356,1153058408301273128),(357,101715026550825),(358,767559396650614089233071276053),(359,121508719485053),(360,69827377725500),(361,4685936918815998263337),(362,9408947487359112798260),(363,9408879927867479834831),(364,9408852908468806017232),(365,136903559790678),(379,1139529467074683033),(380,139100906020916),(381,139100905775156),(383,851275997957562420),(384,136347965653079),(385,1585335794821455903),(386,1153061709319610556),(387,8523538463),(391,1751958533391613983),(396,51513832128340463358948482500849377305),(399,1031448572635545640),(400,1860056473280094255),(402,1261055727171215367),(403,139654620708951),(404,1139548160517742812),(405,571996005891846866384056254489),(406,571986291814768660),(408,3579091732649252192304),(411,80273342496835),(412,207266465562646),(413,1540300898059345987),(414,11400659863431501299765),(415,113945944534679554886189109),(416,1121531561642237992),(417,9076838496052364476542),(419,124804368744580),(422,1540284404982276118),(424,136903627317288),(426,572023679639683138),(431,559608140509205825533109501992),(434,26296830116539006598692881),(436,140754200477849),(437,126457663250566),(438,9335079445721628950732),(439,68727597342756),(440,123709487816756),(441,4686036011202946547765),(442,1143998427991883804),(446,4685968444013859700798),(447,118761350340756),(448,1396185709312122905),(449,15053020595190753755202),(451,4686035998008136097821),(453,227055661408287),(454,932334193106534532),(455,136904298405928),(456,170427859329046),(457,1121476580557750313),(458,8412372896833289904201),(459,77380624464301681490378926),(460,193520556818509),(461,114860939934234693262360653),(462,1148544913740849359),(463,1441321209106374676),(465,1148554808673902644),(467,1153060607324987597),(470,138546787442729),(471,1139534415682797773),(473,1139537714687459534),(476,1121518367771648162),(478,3579082729298287910937),(480,69827377725493),(484,77380661420849021664755887),(486,8781663611061588770958),(491,1697940628912660504),(496,299613528476531288643668746262),(503,76170812710020873307480089),(505,572010485164728345),(506,9076770979995400216723),(507,15238019481027998384215),(511,563003285842878534),(513,65289927205919565489946676),(518,120411020042388),(521,633901773380099974109601497140),(525,983009018693486863787871059973),(526,1585320400987480137),(527,77078245444445487419154622),(530,9445881510652964102334),(531,1121531561642238004),(534,972892981387534388),(545,117658012811350),(548,20771337607270500553677534112361201693),(550,572013784035155993),(553,8264713354953663651848),(554,69823915677937673893593235),(555,8120664112),(558,8302007728900203028615),(559,118210654576692),(560,1139514621251829812),(564,21103644608692004916113428338297774105),(567,8052730667180552387098780100698137),(572,123709756219444),(580,5756068781163868618805),(585,9445746396616225120463),(597,1022418281489924148),(598,1139529467074682932),(601,572025879400980511),(603,2150173131189928875084353894891550),(605,66498889801911708402352180),(611,83571407249432),(613,39553070138614904739396481145914623626402731278342),(615,572025878998327337),(616,842263300809064500),(618,38386973864503723826855958),(621,136903627317300),(622,125358822285364),(623,1139542110049198132),(625,6789203555527171481652),(627,828760198978150452),(631,5192923331156408854785504388055160),(632,572025879266762781),(637,32988905857044),(649,81922139586613),(650,210015244755038),(651,279244069295800340),(654,130857387475110),(656,17114800312),(657,1013430876531531828),(671,227056332455986),(673,1711436586065633325),(674,208915598770235),(675,208915598762037),(682,123153825923159),(688,846777283701235576197194358788),(689,1121520016703037492),(690,1139534415212519476),(691,103365100068916),(703,136900204765236),(704,65289927187891973176582196),(705,65288783381669163299807284),(709,896305396288897076),(710,175930383761456),(720,1135032458745421865),(721,1148544913673683120),(722,1112492474402897972),(723,103915594154037),(736,1112492474402766900),(743,32040223852353383504846852),(746,55617007907890002828402740),(747,563003286044172317),(749,1950092727538851881),(756,564565947656727751402334486581),(764,139100570230836),(772,572010484828905497),(781,421967749342159459622477478531062644793348),(783,9445872497402972487732),(786,1540300897656692758),(788,125906430500916),(792,1153061708313116862),(793,17181909207),(799,846777896962039860),(806,9187505484881386831924),(807,1396185706023608345),(808,8486074297586368815133),(809,1787965337157812228),(810,125908243038405),(812,1823994134176776196),(813,1842008532686258180),(814,76473782489606574940135556),(815,3579091736498750930966),(818,1585320400450560031),(819,3547445),(820,1031445275443699845),(821,126454038732824),(823,307041169708493860410606764060),(824,4686035998004511760409),(828,1441203012210237461),(829,51509735019697780769233777973254094869),(830,103366442246196),(831,3252503),(832,51509329287318229499362734643490111492),(835,3449113),(836,65289742580820402420555828),(837,3514649),(838,3547417),(839,9408979023552426246306),(840,125909249400884),(841,572023678968258585),(842,950360687451996212),(843,1031448024223162516),(844,138546787024920),(845,117655865049129),(846,4686035998007800176657),(847,3514655),(848,8117513229725864738840),(849,65288783381671362859958324),(850,3252517),(853,3252519),(854,15238051006225121468441),(856,983009019209995691254937231378),(857,1783483730447679532),(858,127008962355252),(860,1842030525603495980),(861,9298280511169976664088),(863,572025878327296031),(865,20892801507336),(867,614083547383455043128749334581),(868,1117012568181407864),(869,170427859386399),(872,572025878327058461),(874,3547447),(875,19949194611137382822494212),(876,80273342496875),(882,3547457),(883,3252551),(884,507587455961990950708201242668),(885,3318109),(886,8449586170244556423220),(887,990910679371456564),(888,14093884498192760496175),(890,14942340130748496445506),(891,1153045214363574432),(892,14610298737421724516418),(894,1026900988382969956),(895,80273342496840),(900,1148557009711014095),(901,3514711),(902,76775939671073148889374740),(903,1143994578694602878),(904,51177306242105847302383458256748167174),(905,391846156487090201),(909,1035908187637710950),(912,436900847075950640),(913,563003285104361501),(916,563009331210453014),(917,8523395679932775022742),(922,53332488675359),(923,1008886589873487968),(925,4095636594410358423596),(926,14647043593583743614985),(929,1153035866635477154),(930,140754468692184),(938,138548934582325),(939,125352446328873),(941,63473212974265539158703144723340951583),(942,15301812265),(946,15301812327),(947,170430141186079),(954,262463237855234218180017823750),(956,1148557008704381135),(957,1108009218291196102),(961,1153061708313092311),(965,139103322169532),(967,9408956492909435781240),(968,139103321718937),(969,8523368657784918974599),(976,391839557940879368),(981,1112490274037334068),(982,1153052361860325581),(984,1261074419674193925),(986,34088417468438),(997,114861382656092462492590124),(1000,1585320401457242185),(1008,9408969982263881269300),(1012,572025879065436201),(1014,139103322087600),(1015,136903559659561),(1021,9445746397715736240273),(1023,139103322169492),(1029,279256163923705876),(1032,1148541614803321039),(1036,8032705751221024315005589015511069),(1038,1108007568553853081),(1047,1387164214124453908),(1052,572025878663061529),(1055,1932114065640620063),(1056,77380587633839737316589620),(1057,114859316629765052390809620),(1059,140203236565190),(1062,58488547095799759462933123253595029532),(1064,208924121587765),(1066,138553901154345),(1068,69827109027871),(1070,572023676686557213),(1071,15053034108739421585474),(1072,1139537163924217958),(1073,140203236311206),(1077,1116972980930379896),(1078,140754200477921),(1079,170430141210655),(1080,139104932896993),(1084,32038674262801896899411984),(1095,1783483730783207455),(1108,4686035996358532907030),(1118,9408852909568585605265),(1120,140203236565158),(1126,21475328031),(1129,76473782579684608089497653),(1130,2892057),(1132,1720444885033271358),(1133,1720444885033213983),(1134,1010191112170163810792387452994),(1135,3468379737509561810964),(1137,3579060201952221798408),(1139,9445881502405955821775),(1140,3383639),(1141,3383607),(1142,1365185175439622160390),(1143,279252315633008660),(1145,3416445),(1147,4686035998007800348697),(1151,139653278580857),(1152,9076770979996205965462),(1154,227057674731542),(1155,1544804497485185046),(1156,1139533865389334624),(1157,17114800344),(1158,138003475005588),(1159,9445872506202152960148),(1161,572004986129915935),(1162,139103053660256),(1163,9408839395470833500310),(1164,1720444885033295959),(1165,3383679),(1167,140204444491992),(1168,31133049917337438513209366),(1170,119307280253000),(1171,119305065267224),(1173,31133418915280303409061913),(1177,563017030878871612),(1182,3137889),(1183,210562987049040),(1190,1076430136238653488),(1191,3514721),(1195,1148544913942167758),(1200,572025877991751711),(1201,1002816059322052934992117514246),(1203,9371594577066536345673),(1204,119303924654104),(1206,572025880273715260),(1210,1040453574143295641),(1211,77078245480472634096861318),(1213,66526963810396),(1214,262470492037476332793191841836),(1218,270242367599198216),(1222,8120999966),(1223,563016477431971876),(1224,66524010545172),(1226,140204712845519),(1228,1139529467074683028),(1230,3416373),(1232,1135044007644086396),(1234,9297731038480131874841),(1239,1720444883154198590),(1240,1139536064412590180),(1244,9445868003702574022853),(1245,1711436586065690677),(1247,175930383654953),(1249,968358042658701342),(1251,391847256468660249),(1252,572025880273846364),(1255,1391681012522254396),(1257,1062975421309206734),(1259,126457663250599),(1260,1860113096787107927),(1261,170432825540646),(1262,27649359932),(1263,32988905914399),(1264,69823015305254),(1266,140202833797270),(1267,9297843630118472687640),(1271,175930383704093),(1274,479138343962291101425352960164701283926060),(1275,14020966716627682312237),(1277,4686022485557972975654),(1278,10201260055),(1279,1117016417478754424),(1282,21475876912),(1285,4612235510914415722556),(1286,169328817643556),(1290,572024229395562527),(1293,139653278580777),(1296,51177306242105847302383458256748224518),(1297,3579091739247999860806),(1299,170432825565222),(1300,4686035998005317124127),(1301,15385147558008279416877),(1302,436900847075967036),(1303,15301812254),(1304,169333179719700),(1305,563017030140674077),(1307,140753461969069),(1308,423386198426689567),(1310,126454307168284),(1314,20871348255),(1315,118761685811348),(1316,9445804940111704883334),(1318,572024229395660831),(1319,1148557009912316094),(1320,9076816018191838306482),(1322,175924880678941),(1324,125909249327237),(1328,1108009218291196054),(1330,141303955308668),(1333,139103590695076),(1335,1860034479557951510),(1336,1139547610896007344),(1337,16711868600),(1339,9445872502354264948909),(1340,139104932864148),(1341,139104933036216),(1344,84122638991388),(1346,279244069295800328),(1349,139104932864188),(1353,9076811514592278274183),(1354,170426852696089),(1357,117661570228358),(1360,66526963752991),(1361,170427859386390),(1363,34088887304214),(1364,8781681617762845589669),(1367,68723033817119),(1372,103367843513964111937658905),(1373,1153058410315129016),(1376,9076811514592278274246),(1378,9445746394417134690464),(1379,9076870067985173766183),(1380,7969822190145161576581),(1383,9445872513895646904477),(1384,15436029993),(1385,1153060609606852796),(1388,138553901154425),(1389,138555176222816),(1391,170430141087775),(1394,138551150108828),(1396,846779399837820634627183788036),(1397,1711437685778513980),(1400,1720444885033402430),(1401,8120680496),(1403,77380661402821425928437922),(1404,1135033560404377661),(1405,138548934672445),(1406,93701196901652660139024406),(1408,572025878663102495),(1410,138546988941399),(1412,589887),(1414,138553766936697),(1416,68727597162525),(1417,136347495112727),(1418,210015244501051),(1419,1711436584253612092),(1420,1787965337627713540),(1423,98530332314965985013850118),(1424,170428463259667),(1428,16643981375),(1429,125358687854678),(1432,14093884498193632993367),(1438,572010484359102495),(1440,1720545490481061935),(1442,1261048030589820950),(1444,123152215310377),(1446,1589840493758890006),(1451,208915598639163),(1452,1116978477884440637),(1453,1720444884831576111),(1455,17114800281),(1456,1121520012541624372),(1458,11252991316006586122306),(1459,170427591024662),(1460,9408852906269715611783),(1461,66522131365896),(1463,1148557009912447198),(1465,71939609662750368669941926),(1467,9445872500154771898583),(1469,69827176546364),(1471,175930384293947),(1473,108312969494662),(1474,175930249535519),(1475,10551758312384208519190),(1476,136903963369620),(1477,1026940575633997924),(1479,17114800353),(1480,14093884496543492988990),(1481,175938504425532),(1486,140204712886460),(1489,1819512527466668073),(1490,4612122919274128056342),(1491,1396185707030298655),(1494,136354743648297),(1495,1585335794821480477),(1496,29058646076),(1497,572024229194088508),(1498,4686022485557973049373),(1501,279256163923689480),(1504,572010484828864537),(1505,126450615779369),(1506,1026939476390346884),(1509,16980582615),(1511,74357129233564152391467154),(1514,17114800343),(1517,119688342092277903713206338),(1519,29319919473868719998050324),(1521,69827377766429),(1523,7711175923657333063702),(1524,9150148076490566377497),(1526,154489907298326),(1528,463904849701183510),(1531,963817601807622152),(1532,222108462866476),(1533,127008023109798),(1534,170427658002457),(1535,130307430326404),(1536,1116958680835891208),(1538,170431214927919),(1540,175930249420817),(1542,139103724937380),(1546,140203236565127),(1547,1585320401457192977),(1548,21475876924),(1550,1139547610023649464),(1551,1139534415279980692),(1552,1153060609606852828),(1558,1117018059967111209),(1560,74357424381469331744276614),(1562,7969822190145161560199),(1564,120960977502356),(1567,9408956494009484279928),(1569,129757876101284),(1571,129757876101316),(1572,1108004270018969750),(1574,1035951066040311847),(1579,563003285842878486),(1586,3726481016211514793992),(1591,66524614664214),(1593,169328817643540),(1597,69827377725469),(1598,1010196854899879905402200621122),(1601,4685909895569301823513),(1602,1540278906014343187),(1603,21475229727),(1608,210015244730478),(1611,1026904282823467032),(1618,423365854844108825),(1619,170430141087763),(1621,8412706204991989383300),(1622,139652338819167),(1625,136905774579814),(1626,139103322169540),(1627,1711436586065559597),(1629,139104932790487),(1630,1396185709312000031),(1632,124809335308436),(1635,119305065381912),(1636,136903760986136),(1637,66524010504214),(1641,1153061709118496990),(1642,175930249560117),(1646,1139548160517439645),(1647,16711950551),(1649,1008926177124515936),(1650,170432825540630),(1652,8486511133005321936967),(1659,1261048029516054545),(1663,119687567288493311217205314),(1664,32988704530454),(1667,572010482547023901),(1668,1108016365720846471),(1669,139103322169477),(1670,1396172513494868009),(1674,1860038328989302809),(1679,12130544221903226470881691335905116169),(1680,8781690558432585916424),(1682,421967749342159459622588177011004198297621),(1683,1697904892972613657),(1684,1842030525804879918),(1685,124826276812127629019258942),(1687,68727597342768),(1688,14093884496543895789647),(1690,122406174390860263425384454),(1691,1711437685778645052),(1693,572017632325853209),(1694,68727597301805),(1698,12618969110132251762695),(1699,262474118076930293647676858374),(1700,1819524075560099884),(1701,684613669652701208),(1702,572025878662783007),(1703,7969822190145161560087),(1705,1441185969645920293),(1706,140204712960188),(1707,1819512527668027438),(1711,1153060609539743969),(1712,1396255530918010930),(1713,725163654659670032),(1719,423386195809214484),(1722,1387164214124494893),(1723,1116971880478351369),(1724,11438305440071300743187),(1725,125908712800453),(1729,227057674961006),(1732,1108012517094187174),(1733,9445795929614452129967),(1735,1139548160047980764),(1742,139104932864184),(1748,423355409080950803),(1752,126455716831366),(1756,9335169517714511872120),(1757,9150661540731674001528),(1758,139105067114660),(1759,1139536614907412644),(1765,12618969113984703545351),(1766,1950091627557322772),(1771,2213847999418284015624),(1775,614054530470140769167785271316),(1777,9150157083689821372469),(1778,125351238369321),(1780,12618969118932506058783),(1782,4685896366076104794132),(1784,1261055729251590164),(1785,9372062948129247821877),(1786,423386198627786759),(1788,4685936918815998287913),(1790,1117019159478738985),(1795,21475328059),(1796,572004983512440840),(1797,139653412798505),(1801,1035953268821925912),(1802,1035911482078208024),(1803,1153035867709112495),(1804,14094852773212156780569),(1805,1144040764491153481),(1806,1144039658134233161),(1807,1144040757645615145),(1808,126457864577158),(1811,1148557008704413871),(1812,136347495751721),(1813,136354877866025),(1819,572010484828905494),(1824,15436906617),(1825,125352446582884),(1826,125354527105048),(1828,139653412798585),(1829,126458870571104),(1831,125359358943328),(1836,9150157083689821315101),(1845,1139547059999326328),(1847,262470492037476332793191866409),(1852,1013430876867543236),(1853,125358352932996),(1854,1387141674538803220),(1855,9335174023513498132664),(1860,1585320400316342301),(1861,15089733919008555704326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2732746 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x149438d85c50685 0x1c3c09685050dfa 0xcdc059886b0416 0xd1c05a80490db2) (w 0x8612780210e6e 0x1bfc1c9831f0729 0x1c6c0108347016a 0xd7a024c86b004a)) (q (w 0x841a380b50a6e 0x21e2059c6ff0092 0x91c15240b596b6 0x3b615882b504fa) (w 0x1d244798b170121 0x1d3c4a784d9076a 0x4b636a8afc8123 0xc5c648854301d9))) (q (q (w 0xa46e640ed8bc6 0x17340228b6b0ea2 0x320a014c0c705d2 0x9a410c40458952) (w 0x12f40b4416784da 0x15641a5850882d3 0x101c2db8152830f 0xd2c2408891087a)) (q (w 0x65e1f68e7882a7 0x21d429589571115 0xd2c0cb838502a6 0x27c66041538902) (w 0x2b444e980f30333 0x220c0c380e70ab2 0xe241c28875009e 0x68e240834b032e)))) (q (q (q (w 0x218456c819913a5 0x61c073855901e6 0xd2c0cb8389070a 0x68c29b852b0902) (w 0x68e1c480e68333 0x2f43d182eb1bbd 0x16c46608329118e 0x15640cf80f313a6)) (q (w 0x68c45a852f030e 0xe140cc88911102 0x12041a581970712 0x1e920ccc43d087e) (w 0x1e405941a3809e 0xa3401581aa83ff 0xa962068ce28417 0x21dc16b852b1131))) (q (q (w 0x374152888707da 0x3741f6837f0f32 0x2262152c799110e 0xd2c20742b18a4e) (w 0x16fc1a042fd891e 0xd0612d8068866f 0x29621a1c2710139 0x17721a2c4f5036a)) (q (w 0xd3c523434780ba 0xd6e1a7845e8697 0x4cc09c81df01bd 0x77e1238d468267) (w 0x1b54479891b01d9 0x3b63a887490e8e 0xb221afc2870bbd 0x3cc2bf43798c86))))) (q (q (q (q (w 0x37c0d882aa870b 0xe4e1f68c308713 0xba02cc0591891 0x15402c402f8066) (w 0xa0c07982a68067 0x228a02cc2b909ba 0x4ea1cac3370aaa 0x36c40fb43ab80fe)) (q (w 0x11041ca43b5813a 0x9b6136809c872b 0x9444c8b490729 0xf162978898872b) (w 0x22842e683f70e8d 0xe5444f84111212 0xf8e1728e7c87a7 0xeee20b83bb0829))) (q (q (w 0x14c444c88c1112d 0xe5444f88770a56 0x1b5412583d31146 0xe5444f85cd0ea2) (w 0xe561d0819c8497 0x2bc203ec07d0685 0xf221a1c31b0ada 0xc143078461074a)) (q (w 0x272182c5ef0aba 0x74c02b8219035a 0xe9607c87a480af 0xf262bc88e70b31) (w 0x1ee21a807b122d 0x2ca1f2c1d51b11 0x5600a801b003e 0x24a00dc48708f6)))) (q (q (q (w 0x1fec0578b7304a2 0x12f41b083cd0872 0x29dc01e81ba803f 0x2be07985088127) (w 0x171c25f8b69028d 0x35ec2ac80ae828f 0x168c51b82488377 0x15c0f942518ae6)) (q (w 0xf361ed801480af 0x7400980190041 0x1bdc119801487cf 0x310a1f5c431158a) (w 0x221a0d7c1af0ab6 0x3e416143f78496 0x1f5c161c005062a 0xfee16187da87f3))) (q (q (w 0x21d21cfc39f0c35 0x2ca1fec88b0a56 0x9a402b809d00fe 0x52c06d85d509a2) (w 0x1f92200c0f30572 0xae40c744078586 0x102e1d78014831f 0x105645882c30fbd)) (q (w 0x1054295887d07f1 0x17343a886e50cd6 0x199c372808687f3 0x105e3a488f30ea2) (w 0x19ea09ec54d0279 0x28c41b786d5082e 0x105e2e687510cce 0x1a8a0d6c1ad04d9)))))) (q (q (q (q (q (w 0x64059426d830a 0x8d2009c01d0026 0x8ec1978051043e 0x663658315190e) (w 0x2ec200ec3f70f31 0xf7c00a423585ba 0x334c2d88251073a 0xe760ab8641097e)) (q (w 0x18e418287830029 0xa041514305932a 0x108616187dc8547 0x7e613481d503f1) (w 0x1082112c4f50449 0x19da210c7510dca 0x1b5406682cd027e 0x1c01585cd0ea2))) (q (q (w 0x194a09fc1a7019b 0x1e920d3c6ab1af2 0xc543ef4407880e 0x2260c180888847) (w 0x10ae3a886e50585 0x5216ac2d50431 0x10de2d985f5045e 0x7d2227c28114a1)) (q (w 0x102a0fac8c1182a 0x171c320870902ca 0x17d400a4165897e 0x171c32081050c5e) (w 0x15ec2304105897e 0x102e2e38d55060a 0x34f222cc0470fad 0xbac18c445b84c2)))) (q (q (q (w 0xc4c18686670daa 0x1ae12e806a8633 0x1aa12ec2eb0bb5 0x52035c457010e) (w 0x15cc32081570f5a 0x182c097840288c7 0x4be21a815f01c6 0x492166c2cd06dd)) (q (w 0xe7e13b8c05073e 0x28c2037c06f1a3d 0x11f400a42cd859a 0x5e44ca868f08eb) (w 0xe443f2447b8b8e 0x48c186897c8723 0xcbc07e8b09047a 0x1b940028d2f010e))) (q (q (w 0x1d2447987510cce 0xbac2e6874f129e 0xdac1d8839101fb 0x207421480a501de) (w 0x1b541f685c7086a 0x214433585cd0ea2 0x11ec2e6874911e6 0xbc09d423d829a)) (q (w 0x125420180b302ea 0x58c05280590752 0x117c0af80e30572 0xdae1f685c7086a) (w 0xbc45d784710121 0x19aa048c74f129e 0x53423d823d06d6 0x14ac3ef414d9c96))))) (q (q (q (q (w 0x335407e8b090cca 0x1d44372811d080e 0x23cc428874f129e 0xe7a11ec5cd0e92) (w 0xe463d88c7305be 0x23cc428823d07f5 0x11ec3a887490dca 0x5360a683e70b9a)) (q (w 0x8f64eb805b085d 0x1541cfc0f300d1 0x1561b1842f00b6 0xfa1b1c4591105) (w 0x226c1fd403f836a 0x141b141b58dca 0x2440668a3086c7 0x1d4433386d506de))) (q (q (w 0x1f40c6813a819b 0x93c5c1840d00fe 0xb5c1bf8059002a 0x1e4c22f80e30572) (w 0xfe216bc3ed086a 0x4c23d814d06d6 0x1ec1d28c6e829b 0x2c343f28345062a)) (q (w 0x1ee009847b07da 0x93c1a28ccb145d 0x1e4c21480ef0226 0xdae1f685c7086a) (w 0xdbc697821d0199 0x336002879f0b9a 0x1f5c1d2c5310b9d 0x233466a87b110a2)))) (q (q (q (w 0x874372868d11e6 0xdbc69787510e92 0x11ec1b580cd0b9a 0x53403d82eb0a16) (w 0x10d4152407b8026 0x2c4402387bb0f32 0x1ec44d88a10fb6 0x4c002847b0822)) (q (w 0x1ad40ea82d480f7 0xb5600988c109ea 0x2c84100806f10f9 0xc540238077190e) (w 0x1b5437280f9040a 0x28bc72285cd0ea2 0x171c1f682d505ae 0x1ec16a8b0d00df))) (q (q (w 0xfb42e38005029a 0xf2203dc01308f6 0x15e431585f702ce 0x10c41f6814d828e) (w 0xb5e00986410b8e 0xb5c1b5c0130739 0x10c41b5814c85af 0xfb42e3807b0c82)) (q (w 0x6d43a8407b8026 0x1d4418c825c829b 0x1ec29b88828633 0x1ea1cec01308f6) (w 0xd2c3ab43a98a6e 0x294089802101c2 0xea43ca84350852 0x8603d83ed0b8e))))))) (q (q (q (q (q (q (w 0xea443e83190b99 0x861ce802100f6 0x44c059835b0eb9 0x171c21a8429014a) (w 0xd8a03dc07b07da 0x1e54052c87d0bfa 0xea41ce802100f6 0x1e9406e80888043)) (q (w 0xb743aa878108ca 0x253c1978c1709a6 0x17343a8874f0dca 0x5e445087e5062a) (w 0x130c00a84bf092e 0x93a03dc021098a 0x22fc203408981c2 0x1314261801502f2))) (q (q (w 0x17343a886e5023a 0x5203dc02100f6 0x8426284c302f2 0x44c0dd8b0c8227) (w 0x8426284c3002a 0x2ec4e1407b80f6 0x358c3b987a90d8e 0x28c460b8315017a)) (q (w 0x1b54333894f059a 0x17343a8874f0122 0x130c26284970b96 0x2ee21a80050042) (w 0x1f6c1528b110f75 0x104401084bf0176 0x33205dc07b086a 0x1ec05d87990a56)))) (q (q (q (w 0x3f205dc021097e 0x253c2a381b50fa2 0x1d443a4874f11e6 0x12fc24b80bb0b9a) (w 0xdfa05dc07b0042 0x3361f6843501c6 0x6ec25f806f1c81 0x8426284c3002a)) (q (w 0x1be05d807b000a 0x28c3dd407b8a6e 0x2ee17582e91142 0x541f680dd06fd) (w 0x3f621a84c50986 0x39046bd809f06fd 0x2c440d9409f802a 0xfb404f80e701fa))) (q (q (w 0x13142618015086a 0x1e5403d87d70042 0x130c00a81791106 0x27e03d8021098a) (w 0x5404f80cd0f29 0x1ec01084c50986 0x540bc8362813f 0x8404f84c50986)) (q (w 0x2d2010c07b10fa 0x1f5a03dcb7f012e 0x14f46484097832a 0x943ef409f8a82) (w 0xf442b5837c816b 0x5e43c740fd894a 0x44e00985c70d1e 0x126c2258ca50fc5))))) (q (q (q (q (w 0x352414941b584ee 0x1bac6f182e71a52 0x11dc25283d10e2e 0x6ee43488bb0cde) (w 0xb7c127c2410e75 0x12c59e837d05ce 0xa4e3f184a9063a 0x12c50a85e111a5)) (q (w 0x149c45585570fc6 0xf5414981131192 0x44c44088c906f6 0x6d40dd429388ca) (w 0x44c46488810526 0x1e8c0aa85fd08ca 0x1b8a0dacbcb0146 0x23220ddcc190152))) (q (q (w 0xa4e3e281131cb2 0xfb406a87930091 0x6d42328292854b 0x122400b83928527) (w 0x10cc5c4803b06a2 0xa4c01285c307da 0x1a8200bc465036a 0x10440dac7a301ba)) (q (w 0x3402149c3ed0f8a 0x9dc3f1831981f2 0x231c238829305d6 0x202a149c465002e) (w 0x106c07b416182c2 0x199437c816101e2 0x1b7c3718687129e 0xc54078c2eb19aa)))) (q (q (q (w 0x1f8c44088691176 0x58613b831881ef 0xcc0ec83410669 0x35c4ce82b70dba) (w 0x2f43e480351462 0x10cc5c4803b17aa 0x119417585c307da 0x1da2019c4710526)) (q (w 0x144c5c440d783fa 0xa4c232803305d6 0x76653286328067 0x2e2405e832d0fc9) (w 0x29ca0ecc1d908ca 0xa4c01981d90d76 0x39c3644017802e 0x3dc0da40338462))) (q (q (w 0x39e3e283ed0822 0x99207bc2eb09f5 0x1a140d081a5042a 0x2f7c0958dd707a2) (w 0x3dc3eb87d300e2 0xee45c48497017a 0x119c073801305d6 0x119400b847108da)) (q (w 0x6861ba87a681ef 0x6846a68a810f0d 0x3dc6648b891216 0x11c4236846701ce) (w 0x2cf2073c4650822 0x11dc1e886eb1746 0x93c59e40f78cde 0xc741bd83d506fa)))))) (q (q (q (q (q (w 0x14d401988aa8343 0x231c2328112834b 0x111c0d241b581ce 0xb9c16f81a101ee) (w 0x6d446484a90096 0x220443488bb01ce 0x3de3f18017116a 0x3de07b8e29002d)) (q (w 0x31940cf8c0d1155 0xba444080711bae 0x5c07b8e2b018e 0x38aa07bc0e7118e) (w 0x331c350803b054a 0x5c232841107da 0x1f7a01dc0f70f46 0x2f2c45b40f79a0e))) (q (q (w 0x68601d802501ce 0xec0d08bcb0759 0x32ea00bc01701ce 0x5bc44c403b8876) (w 0xbac6f687da81cf 0x228a0b7ccdf092e 0x10cc0b78cdf1216 0x4c1dc8b89017a)) (q (w 0x5c2328bcb15b6 0x68618b8bb282df 0x1e2c323817307d5 0xe8404641738ffe) (w 0x1f8c18e84b31766 0x178c17588691176 0x5bc0b9889e811b 0x5c04641a5802e)))) (q (q (q (w 0x5540d288c702de 0x10dc669408d82de 0xb64320814707be 0x232425f81479022) (w 0x10c41f68465011a 0x23600b816f113e 0x69646484bf05ad 0x13bc27483df02d1)) (q (w 0x12fc38641b58c8e 0x1e8c06382e9092e 0x10c444f41d98f8a 0x52132c16f002e) (w 0x191c1d78b770926 0xade45d84f08527 0xb5e0b7808d0f8a 0xfb416b81471191))) (q (q (w 0x7641328293118e 0x5bc00b889f011a 0xa941cb414788ca 0x12f432387ff1a16) (w 0x5a42ae81b509c2 0x4642d384390526 0x6d621c829302d2 0x23423282658c32)) (q (w 0x5c0b7889f028e 0xa9415b88c6854b 0x2360b7808d0f8a 0xf7c00a815702c5) (w 0x23240b1c2d91022 0x227c0a38439011a 0x5e232801702de 0x2361e8893f1a61))))) (q (q (q (q (w 0x51e39e8b190251 0x5be25c84bd03d9 0x7a20f6c4b512f9 0x273c63942a580fe) (w 0x123c23f8014856f 0xb9417986b285af 0x1f1410387e285b3 0x39ac08942078f46)) (q (w 0x1143f142e5932a 0x124408942f3802e 0xc5424e80f08227 0x5c26981230fc6) (w 0x44c46388691176 0x1c9c3728b9281e3 0x44c46382eb01e2 0x220444f82f31192))) (q (q (w 0x31ca078c7a3040e 0x31e17a80c7024e 0xbfa089c0130431 0x4c23041278026) (w 0x8660098af6840f 0x2102179c0130719 0x4c27142f58026 0xc66009858a85ff)) (q (w 0x187a196c013159d 0x4c3a143358026 0xdd600984548683 0x95a1bdc0130d1d) (w 0x4c12442578026 0x9ae009826a8493 0x8421bfc0130975 0x4c13942118026)))) (q (q (q (w 0xa5e009829684e7 0x59a1c6c0130801 0x4c02b41678026 0x946009825080af) (w 0x102a182c0130609 0x76421440138026 0xfb42188d0b0bd2 0x5bc149439781e2)) (q (w 0x3c40b7c4310906 0x5c35f87e2873b 0x6941d0c7c505d2 0xe741d4c8c701e2) (w 0x120c2d4865c873b 0x3c41cb8d0b196a 0xada1cbc39d0752 0x58c05e88c90bc6))) (q (q (w 0xfb421884850812 0x231c17580f1002e 0xe5c0b1c0f102e6 0x120c0ec8292856f) (w 0x31a0ecc0f10862 0xe8446489e501de 0x3c43e281d9118e 0x1e8c44082b700e2)) (q (w 0x9c40c540c782c6 0x1261ba804881e3 0x1b4a070c0e10695 0x58e1918d0d107e) (w 0x1e4c01980e10091 0xfb4208811d198e 0x30c06586808093 0x73c47580d104ee)))))))) (q (q (q (q (q (q (q (w 0xc5c60c89e10db6 0x104417288c91a0e 0xba4063811d10d2 0x5fa061c7c504ee) (w 0x1b7406585e71456 0x28cc0848103039a 0x34044ef88cd09f6 0x22ec00b87e3062a)) (q (w 0x32e13b82e910d2 0x1f1406580c3118d 0x59424181b48187 0x692065c0c70872) (w 0x22ec06588c709e2 0x22d4061889f0f8a 0x30e45a88810a5e 0x227c17482e51be5))) (q (q (w 0x243f140cb8f8a 0xba4063843507da 0x231c27888c904ee 0x2606587c51176) (w 0x36e400fc575003d 0x191c0b288c904ca 0x30c06380090872 0x32c1d088c68197)) (q (w 0x32c1b588c88197 0x231a004c0090186 0x31c08e80a30566 0x263f1800902aa) (w 0x30e08481030ca5 0x1172063c1cb155d 0x12a426a40cb8872 0x38607b87be81a3)))) (q (q (q (w 0x2402068c32301a1 0x80a07bc2f3022a 0x40e18b82eb04ba 0x4260f981dd0139) (w 0x59646580450fc9 0xbac1e081610fcd 0xf0456d416182ca 0x10cc65d81611146)) (q (w 0x32ec4f3416199be 0x1e9c66f87990866 0xac443b416182c2 0x5840044165912e) (w 0x14bc3ef4161802e 0x245ea816082ff 0x62e26788b682c3 0x62c3f481630fc9))) (q (q (w 0x232c06387e682c7 0x9401d81631172 0x40c56d40c786a2 0x382c1a880c70076) (w 0x10ec485802506a2 0x2600b800902c2 0x5e10681990d91 0x1f8a063c9610fc5)) (q (w 0x9e2081c8c70172 0x33fc1c1873d1d16 0x5861ab83ff093e 0x58e67b88d5182d) (w 0x164c2cd83a71b75 0x149c44041998e8a 0x23241808890834b 0x128407d41b58012))))) (q (q (q (q (w 0x22606a808881f7 0x35623885d71445 0x2444881410fc5 0xb740e887e283b3) (w 0x40c4488491173a 0x7643e28891036a 0x1f8a081c2770012 0x30fc3fd41b58e6a)) (q (w 0x624320843f0466 0xf6c1288cd28313 0x1e5a0ecc4c103a3 0x25843eb41dd8886) (w 0x83638987a88407 0x33a119c00b1125 0x213426940cf85ba 0x2d605a810284a3))) (q (q (w 0x57432f8e8b11b9 0x9dc080823f02ee 0x58404186b2847f 0x6a406480c10ca6) (w 0x4040be8177037a 0x512041c2eb04ee 0x129404641458202 0x2404a8232811b)) (q (w 0x40447740958206 0x282c096872682c3 0x11b41ea8123092e 0x57462b8383047e) (w 0x1f6a096c10106ae 0x386401288991572 0x1b4c38586d50ede 0x21dc08180950702)))) (q (q (q (w 0x1b54385876f1c32 0x97604a83810da6 0x99616e84911739 0x108c3da89c70f7e) (w 0x40c01288b71172 0x237a13cc0950202 0xd5c00488a3195a 0xac604a810104f2)) (q (w 0x22fc2fa86e90029 0x293c31785790436 0x126424f86310432 0xc2c1868313092e) (w 0x40c002816111be 0x184a0b0c0950202 0x1eec2f78491019e 0xd5c158816115b6))) (q (q (w 0x25408082791242 0x36f461040cf8206 0xd43e484911c3a 0x25408089211196) (w 0x1f046ab820c82c3 0x2f9c538420d812a 0xdec2bd8269092e 0x19641068491065a)) (q (w 0xd5c13b81bd02ee 0x40c04a81011242 0x28e43ed41bd8bde 0x1eec248837b092e) (w 0x4044908357037a 0x128c51c41bd812a 0x5840de8adb0fca 0x1406780c90182)))))) (q (q (q (q (q (w 0x40c12e827906ae 0x16fc0b040cf812a 0x40c12e8279019e 0x271c13287b6819f) (w 0x22144418b090f6a 0x97406780950202 0x20c62b823e819f 0x22e446188a306ae)) (q (w 0x5f2041c101000a 0x199c510416185d6 0x8042a387630a4e 0x2d40bb8e8b025a) (w 0x25413b80050172 0x2d608185bf05d6 0x29bc36085270e21 0x5dc1ab810117f2))) (q (q (w 0x354c145412d84ee 0x1b34475899d0db6 0x4b43ed8bfd062a 0x32413b81770cb2) (w 0x2d444c889b0182 0x254002808302c2 0x2d61758103004a 0x40405a8b09016d)) (q (w 0x2d612e80cf012a 0x2dbc12b857908e9 0x6da05bc1790b7e 0x33e08180091abe) (w 0x178c096c1fd0d99 0x5f20b0c2eb0702 0x1f242428409017a 0x16b40b08cb31242)))) (q (q (q (w 0x40c21e886d1216 0x2b6c17580950202 0x2d42668103019e 0x120c2d481c8819f) (w 0x22c21e817790da 0x2212045c0b50206 0x21b448585ad02c2 0x22c0818095087a)) (q (w 0x2b6a045c0b5019e 0x22c32181450c12 0x221205ac103012a 0x9405a8a650106) (w 0x40c04586490c7a 0x9443d4083812a 0x2d60048cac8117 0xb2c44c8d9d0315))) (q (q (w 0x2540418609023a 0x20c2978103004a 0x5160458102819f 0x33c0a2844d0129) (w 0x2b6c6ce8876828b 0x2aec2d6816082f3 0x5e443b8649087a 0x20c16580cf028a)) (q (w 0x2560818095023a 0x40c01285211171 0x47404182cb012a 0x2212067c0830a5e) (w 0xb2c04a81458a42 0x4740418103019e 0x16ac73f85de8107 0x110416440958bb2))))) (q (q (q (q (w 0xa344768a0c819f 0x43c360816184ee 0xc5c71b8d2b020e 0xd5c25080d505d6) (w 0x356004808303ba 0x22e40bec3070fbd 0x27f471b41b7804a 0x2404181dd019e)) (q (w 0x35458241bd8206 0x20c0ee81bd0c86 0x1f9a06ac1030012 0x6dc1ab80d51472) (w 0x20c0ee8cad0206 0x124404740d58012 0x22dc16e89990c86 0x11046a6804b01ba))) (q (q (w 0x943ce87df01c2 0x14bc047c0830206 0x9406a8e1f01aa 0x110419b40d58206) (w 0x1e1a06ec0250f3a 0x77405b84971472 0x40c31e80090106 0x1e1c0a082b281c3)) (q (w 0x3741ab80e10f4a 0x33c041800903ba 0x37608180d50c7a 0x9404183690f39) (w 0x40c06a85bf0c7a 0x35a06ac0dd0a5e 0x35e28a82eb0bc6 0x3763ca83791105)))) (q (q (q (w 0x372070cb051195 0x1e5206ec1030106 0x22120a0c08301aa 0xafc2ee85ad01ae) (w 0x2d406e81030282 0x242c06a8083124e 0x20c06a89270206 0x376041879481af)) (q (w 0x40c012808f1171 0x184c24887bc811f 0x27bc0b082dd15a6 0x23ac2f0899d0db6) (w 0xd744fd81070d9a 0xb4c18b8e3713b6 0x77413b80d5110a 0x35c0e580090106))) (q (q (w 0x23c29481030c86 0x77407080d7016a 0x22e2047c0830012 0x2d608180250316) (w 0x17f405a87e91109 0x242c06b80d5011e 0x20c06a89270206 0x1e9c4898786811f)) (q (w 0xe3c3ce891f06ae 0x7421e81dd004a 0x35608180090106 0x10f4324817715b5) (w 0x24041801d0206 0x17f429780b481af 0x242c04780d501ae 0x20c047801d087a))))))) (q (q (q (q (q (q (w 0x1e5206ac1030012 0x40c041801d071e 0x16b408540d78012 0x3743c881310236) (w 0x7421e8adb02f2 0x37608180090106 0x178c4ed85ad0259 0x40c21e88850216)) (q (w 0x24041801d04ee 0x17f405a81cb05d6 0x35404780dd01ae 0x23c00e843d1216) (w 0x2608180090106 0x1e1a041c0050151 0x218445b408f855e 0x14f464888c28153))) (q (q (w 0xa400440b58a82 0x35629580088053 0x222a06bc2af0fb1 0x132a06ec8b90042) (w 0x281459080510476 0x1b9413b8317144e 0x242e687510daa 0x3860048531000a)) (q (w 0xca42cd85f302cd 0x342c0b78bff1cf6 0x443238cb50906 0x23fc01a8c0c8023) (w 0x255c1e388468207 0x17bc31c888919a6 0x224a081c1030042 0x14c408188cb00de)))) (q (q (q (w 0x84449406f8012 0x1bc06e41039196 0x14f46c1406f8012 0x384083c7470a82) (w 0x1be004806f0b9a 0x24037804f1349 0x15cc1128b0c81c3 0x1d1c47488cb0b8a)) (q (w 0x2a42e687510daa 0x13c07080090822 0x2429b800900de 0x141b9800880df) (w 0x14f4598889a81c3 0x4c619d8856825b 0x5063ec80210fcd 0x33543d885470749))) (q (q (w 0x874372868d11e6 0xdbc22b87510e92 0x58617580090b9a 0x5de44380211145) (w 0x2429b816100dd 0x58613b8d2480df 0x230a0bcc3df0799 0x1ba0c5c88d0042)) (q (w 0x442037c0090a56 0x41218d47174e 0x1a9435581ab0006 0x178c19082d90cfe) (w 0x303463987a507c6 0x1d1c0cf86d50cce 0x1e7c2e689910ea2 0x1e5c01087a70f3a))))) (q (q (q (q (w 0x603782770012 0xe0cf8c0d0f49 0x2088c1950f0d 0x1bc0048e450a62) (w 0x210c001879a8003 0x199c479882f0522 0xb9c03787510e92 0x1e9c3ce80010b9a)) (q (w 0x2403787970042 0x1ffc08887988003 0x843d3879f000a 0x405e806f0f2e) (w 0x26c2c640018012 0x42e6400385ce 0xe544dd40018012 0x25b419f831b0622))) (q (q (w 0x43d285e305d6 0x1d244798531000a 0x1e5c01087a70b9a 0x1e92000c06f0012) (w 0x12c19f87990022 0x41738787063a 0x1e5c01087a70b9a 0x352c03780050012)) (q (w 0x24295800900de 0x4611883b28003 0x155c623801b0125 0x191c11884f5181a) (w 0x1be24684748097 0x19044ab81f50849 0x2429b80008127 0x22dc07387be8003)))) (q (q (q (w 0xc5c14c8a268137 0x446161814081cf 0x22220cac7510dca 0x25a0d5c8af0042) (w 0x242e68001109e 0x6de0b987b6812f 0x213c44188770052 0x246c05a8001012e)) (q (w 0x2401085cd0e8e 0xfac07887ec8053 0xfb41b6864702e6 0x840148884812f) (w 0x1732014c0010012 0xa443a40f1832a 0xa2405441738002 0x2400081730822))) (q (q (w 0x3c60c580f082e7 0x35a0cac0211109 0xb7c0b040d7911a 0x9dc602800505ce) (w 0x8741868160837b 0x6f422b832f141a 0x199c34686e50722 0x1b5413b8c05000a)) (q (w 0x58600485cd0ea2 0x240b0811f1119 0x25a014c1730052 0x21d20b0c43102de) (w 0x65443a4173809e 0x6f62368c7c832b 0x2e14043884f00c5 0x199c34686e505d6)))))) (q (q (q (q (q (w 0x1d2447985470ea2 0x30406480090b9a 0x1d443468df10fae 0x401480090b9a) (w 0xbac42c80088183 0xa400087d70193 0x406081c9832a 0x40e440c18012)) (q (w 0xbac03541c98012 0x23cc3a886670dca 0x213c00485cd0e92 0x304014800110fa) (w 0x43ca40298392 0xdcc0bb40018052 0xfdc01c88928053 0x23fc00283728073))) (q (q (w 0x2532035c0090042 0x1fb424b859104b6 0x5414983df0aba 0x2ddc18b801f0036) (w 0x10e40358b0d0c8e 0x2cac01088ff0002 0x39040048e4f0012 0x1c265406b8012)) (q (w 0xc840018a2700a2 0x1d8c3ac86e50daa 0x67c621854b1a6e 0xbac19e828b051a) (w 0x9dc27c8005062e 0x2140e840078bc6 0x22544ab864102a6 0xfdc01c888d000e)))) (q (q (q (w 0xa12003c06b0002 0x1e4c04480b30d2e 0xd140d783ed0226 0x13d41f282310872) (w 0xa401cc0010b92 0x24003806b000a 0x199c05d8a0c8053 0x17346068751033e)) (q (w 0x1c01480391142 0x1e03580010012 0x37407086510135 0x2c12003c009000e) (w 0x1c004804f01c2 0x2c3405c8a2e8053 0xe60038009009e 0x1ae32081d908c5))) (q (q (w 0x17343a886d51ac1 0xe4004806b04ee 0xa400080070496 0x167c105898e8053) (w 0xc3c352872d0f96 0x1f7c0c98087111e 0x13e405482eb1162 0x23cc3a886670dca)) (q (w 0x104401c85cd0e92 0xa600480070052 0x408e82c1082d 0xb04518813f0012) (w 0x1b54000811d06de 0xa42e687510cce 0x21443f280398012 0x1d243a388f30716))))) (q (q (q (q (w 0x142c01485cd009e 0x640a040858012 0x17343a886e50daa 0x2428580850316) (w 0xa2c13d828c8033 0x1caa042c001023a 0x125c656843507da 0xb7c07382470c46)) (q (w 0x276c028809f010a 0x199c48d89ef0006 0x1d1c07786e50daa 0x42e68c6f0ea2) (w 0x2413b850b0052 0xe00c83170c32 0x141748d070381 0xc5c13b8001023a))) (q (q (w 0x9dc08780848033 0x4746e58ae880a3 0x1d1c47486d50002 0x9dc146828b0056) (w 0x242e687510cce 0x1bd40de813c8057 0x2fe424f84990d72 0xbac166802b061a)) (q (w 0x1460284171aea 0x1b5413b8001023a 0x1d2447987510cce 0xe400482c10b9a) (w 0x17343a488f310a2 0xc56c8009009e 0x1f5a015c009009e 0x1b54014886f01aa)))) (q (q (q (w 0xac00485cd0ea2 0xa6004800307fa 0xae18b81930011 0x2451e80a31105) (w 0xe601480030002 0x1415781070b99 0x14ac01c40858012 0xa420880190012)) (q (w 0x6600180850fbe 0x14ac44181b710ed 0xa42088019000e 0x1f5c004885d0012) (w 0x2400c80070a56 0x392401580290822 0x2401480210006 0x21dc1aa81948007))) (q (q (w 0xc29b8411000a 0x133c44140078012 0x2b443ae81950096 0x14b429b8411000e) (w 0x46a003c0030012 0x5ca00ccc1f0caa 0xc0048537000e 0x14dc00388748053)) (q (w 0x1f5a015c0030012 0xc0048537010a 0x2440288aa28073 0x221446081c505d6) (w 0x1b540028ad10072 0xac2e687510cce 0x2429b80291106 0xc004875d0006))))))))) (q (q (q (q (q (q (q (q (w 0xa406488828057 0xfdc5688093110a 0xc29b80070056 0x14dc3eb80010012) (w 0x243ae80030012 0x12ac53540018006 0xe00080f30572 0xae402c87ab01ed)) (q (w 0xfb421a80e301e6 0x2ca003c00106b6 0x17243c9836107ea 0x2456880068013) (w 0xd6c03a815f00de 0xa6000843507da 0x2445a8e29000d 0xfb40af806f06b6))) (q (q (w 0xa4000803b086a 0x3372014c00100ea 0x63a015c00105f6 0x1d402781730a6e) (w 0xe1201cc0010052 0x38c001403b8002 0x1b944df40038002 0xbb417087270e76)) (q (w 0x28b40eb84d30762 0xaea025c46500de 0xc04028c0010c86 0x78c23281b4810b) (w 0x110c04280511192 0x14bc3bc88b4810b 0x22043f183071192 0xfdc21f8a790032)))) (q (q (q (w 0x110c0718003010a 0x1d401480390002 0x422740038002 0xc7c6bd81130033) (w 0x13d435a823107ca 0x1f92014c0010b92 0xe600187a502da 0xf8412640758206)) (q (w 0x2160808bc1062e 0xd1416a83f10655 0x460a88470b8a 0x14ac0548537010f) (w 0x104400187a5099a 0x220c01c88cb00ea 0x1d629580a88073 0x220c56c85370051))) (q (q (w 0xc3d289a51126 0x22840358ad88113 0xe604488cb0072 0x542044c4050551) (w 0x22430a409b85ba 0x16e404d80898002 0x155c0578a6b0b62 0xa4724800101e6)) (q (w 0x62c088409b8042 0x26e04d8038813f 0x1d2054c03902e6 0xe404d80f3181a) (w 0xaa203ac0010152 0x3a417d84ad0b76 0x79c008409b8002 0x4600085570b92))))) (q (q (q (q (w 0x2a603a803915a2 0x2e6248890d0055 0xe40b9853700e9 0x41a340398152) (w 0x1d4012885480eb 0xe446384330b86 0x2ee2e180748153 0xe400187a3198e)) (q (w 0x2f2c44040c18822 0x3a240a386f88193 0x246c343894f135e 0x1b7c37180bf018a) (w 0xb7419781bb0db6 0x3f401580890f8a 0x29ac45a85b10b72 0xc5c2ab8029015e))) (q (q (w 0x32400280f31176 0x10cc05d402b8002 0x4c01588c88113 0xd2a009c0010112) (w 0x4c060402b81d6 0x227a009c0390152 0xe4044801302de 0x446fe40138152)) (q (w 0xe400988810152 0x22d2008c0a91796 0x4079844d181a 0x40798dbe8027) (w 0x1e8c009889f0906 0x231c00888910006 0xbe40b340138072 0x155c31c8d550332)))) (q (q (q (w 0xc26684450002 0x4c46488c70022 0x120c0f140a98072 0x4c46480a9113e) (w 0x2e2009c039118e 0x2eca054c00101d2 0x1acc3ba8d490bd6 0x29544df812b12c6)) (q (w 0x206439386e50d1a 0x12846fa846f01ea 0x2be03888691176 0x81c2978e271169) (w 0x1f1405788c91aaa 0x444085570152 0xc3d184cd088a 0xe446380111122))) (q (q (w 0x15f403940138026 0x17c42098d7b07b6 0x191c6c783350b66 0x4c44f84830aae) (w 0x4e0008039118e 0x9445b844d1341 0x8cc000805d15b6 0x4c00187a50022)) (q (w 0x220c49587e48073 0x22dc00882330072 0xc3d28adb004a 0x190c04a40398026) (w 0x72039c00100ba 0x1e5443880959bf2 0x2be03980250f3a 0x29e46ce829d1515)))))) (q (q (q (q (q (w 0x2bc11940b98002 0x4401c80130006 0x9cc1e5806e815f 0x155c6aa81e3016e) (w 0x1e9c05bc6370b7e 0xe40098003015e 0x21ec22688768007 0xe40398012815f)) (q (w 0x3065f68b448177 0x2bc1e284a10202 0xc05d80b9004a 0xe400980110466) (w 0x1cc05b8e0a8007 0x1742ec4011804a 0xc00840738002 0x1e8a001c0130072))) (q (q (w 0x50a008c79f011e 0x52c00a80b308a2 0x10d40af835b0f56 0x1e07182b9000e) (w 0x4e000818f0f2d 0x1e00080f3000d 0x61c003866b0f45 0x400980f30052)) (q (w 0xe343488308800f 0x178c0d040138002 0xae415582dd0942 0x4079800301c6) (w 0x23e05087a28073 0xe600380030072 0x1e40f8805b026d 0xc241a7822b0166)))) (q (q (q (w 0x8440a5842d0502 0x10fc1558695054e 0xc2fe80e30572 0x74263800101e6) (w 0x1e00384110072 0xe644080491bf9 0x2b443db823105ad 0x178c01c8a330a6e)) (q (w 0x40af83170006 0xe406b84428073 0x35ea01cc007000a 0x1e4c05983750012) (w 0xd6c22f843507da 0x31ec3e240498002 0x124568889f06e2 0x4001815f08ca))) (q (q (w 0x12434d84428093 0x1f8a01cc039000e 0x12600183070142 0x148c02dc5ad1a11) (w 0x2c424286690336 0x456884f5087e 0x2c457d82028163 0x17f429b8ad10aea)) (q (w 0x38c34b8479002a 0xf4c0008003087e 0xbc406340b18092 0x16c1bf40b78f8a) (w 0x10fc24286690a46 0x15d405b800109ea 0x54001852f116a 0x10fc071869708f2))))) (q (q (q (q (w 0x2c4440804907a6 0xe600380390002 0xe43d185370f29 0xa040094007800e) (w 0xae427384ab0556 0x38c00185fd01e6 0x14dc0ca40138002 0x1d1c1c587d68073)) (q (w 0x1c00980390b9a 0x2b42024c0130a6e 0xe420888850126 0xe4024824b0a6e) (w 0xad2024c0070026 0x245a02dca6f158e 0x3341ad878f03d2 0x40ee8cc707da))) (q (q (w 0x107473783328163 0x1b6c38e8399170a 0xfdc1c584a318ae 0xc540868411000a) (w 0x3940c4877e816f 0x72c04988b48173 0x2e436d88eb15be 0x2dc46483150822)) (q (w 0x2de00188bb1102 0x2e600081b914b1 0x232405880b70fc5 0x4e00380130092) (w 0x1e5c3cc83d70b99 0x1e8c00387a70042 0x37a43c340498026 0x1d4436a806b0f3a)))) (q (q (q (w 0x1e542e6874711d2 0x1243d380210f2e 0x1e00987a3000e 0xc5c57989f700f5) (w 0xa42f1887b1a62 0x21d40ca887d10ee 0x23cc3a886e5000a 0x17343a3891b0e92)) (q (w 0x36415340138006 0xa444c40498506 0x2e4403d83328163 0x1b94002831713ee) (w 0x246c3a488f30ea2 0x1ee2f185cd0e8e 0x14ac00180291162 0x221a058c52b0162))) (q (q (w 0xc058888d00f6 0x11c0a040138026 0x62c0018007000a 0x1ab444c40138026) (w 0x1d1c41c88770a56 0x59a03dc0030b9a 0x3cc1cf87b709a2 0x1b5c65381c50002)) (q (w 0x9c05e80611a8a 0x140488125040a 0x23a43a8868d0daa 0x40400185cd0e8e) (w 0x2c600080070026 0x69c1f4853f0df1 0x9c03385610dae 0x494091841d040a))))))) (q (q (q (q (q (q (w 0x1b54002852b0122 0x1d3c4a787510d1a 0x17343a388e9069a 0x2c400180010202) (w 0x392a048c0070026 0x1ec04888a3010e 0x4e0098411000e 0x1b6c25b88eb0c9d)) (q (w 0x15ac23584730a1a 0x2dec168832f1766 0xc5c43d87b715f6 0x21f401483710bc6) (w 0x142fe8875032a 0x1ee00084cd0006 0x44c2a282390e75 0x222c62181af0a96))) (q (q (w 0xc1b880e909a2 0x28f2048c00101e6 0x14ac04887b90052 0x145464889f7077e) (w 0x1b9404f85e3062e 0x246c3a488f30ea2 0xc03d85cd0e8e 0xcbc18b814080f7)) (q (w 0x1b9403d8b1105e2 0x4c00185cd0ea2 0x4015407b800e 0x24605280028057) (w 0x14f413e835903bd 0x339453789f7056a 0x178c29583171922 0x1d4436a86e50202)))) (q (q (q (w 0x1d1c48d874911e6 0x1ac20a409f8b9a 0x27c29586e50fce 0xc2e687510122) (w 0x2c4418a80528123 0x1ec00185cd0122 0x1a009c013000e 0x1ee00980539626)) (q (w 0x9fc0e28a290fc5 0x18403386d7073e 0x1ec0948125004e 0x1c44080050006) (w 0x1f1407484d102ce 0x24600080f30026 0x26bc5bf89f713e9 0x246c37187270686))) (q (q (w 0x1a0c345868d11e6 0x22ec00280910d0a 0x22d42f1808d062e 0x4c00188810052) (w 0xc2f183171466 0x8f2046c013113e 0xe7c053886b00aa 0x19c6bb86d7007e)) (q (w 0x4a4092802700c2 0xfb44408007000a 0x3a426881670052 0x407980130f8a) (w 0x19940e68212807f 0x1454a88cd0606 0x1b8c39387e30246 0x1a0c345868d11d6))))) (q (q (q (q (w 0x22ec02981a9007e 0x171c01488b51102 0x4c07981870f1e 0xfe00080070006) (w 0x1f8c029ca451529 0xbc40098007038a 0x9c41cf40558006 0x24600080611aee)) (q (w 0x154048807b0251 0x1560038013007e 0x48c18683130339 0x1b8c3938605065e) (w 0x1a2c346816b11e6 0x11c417880550d0a 0x220400184f9007e 0x227c04688c90026))) (q (q (w 0x1124302403f8026 0x29842d585030a96 0x1400180ef01f2 0x89c0164055899a) (w 0x2441a480bd0446 0x65c20480ad0cb6 0x11cc42f81c5039e 0x1ca415a846508d6)) (q (w 0x23cc590805505a2 0x1b7437088eb1236 0x2ecc2b5856d0db6 0x178c18b8b7b065e) (w 0xfb445d800509f2 0x3cc0c381690862 0x1f1400182f1000e 0xa445a803f06e2)))) (q (q (q (w 0xb600080131122 0x21ac71083410acd 0x4142e38b690ef6 0x5a401688c90c82) (w 0xfb407981870052 0x224401f84310056 0x1b5a014c0010026 0x35bc6d48df500da)) (q (w 0x400284a311c6 0xae44f88810fc6 0x23cc03182210c09 0x1c8c393871f0dca) (w 0x4941bb80bf04de 0x6a40028129004e 0xb617884710202 0x1c9c30281230429))) (q (q (w 0x1a14346816b11e6 0xac23882f1005a 0x13e404388b506ae 0x232420888bb000a) (w 0xc0ae8c571072 0x220400380290202 0x122015c013113e 0xc541b2402d8002)) (q (w 0x30fc45e87e30efe 0x220424283011192 0x29bc4ee403f8202 0x40401f8b590093) (w 0xa4001888106ae 0x3cc0c38b29000e 0xfe00080130056 0xfc45a806b064d)))))) (q (q (q (q (q (w 0x4e01580130052 0x26fc5bf82590a29 0x1b9448d80390bc6 0x173422d87510e8e) (w 0x4c0018ad10a16 0x32141dd8b1e8053 0x1b9c32983e9194e 0x1aca015c101000a)) (q (w 0x116c038802b10fa 0x1dc0d48027064a 0x1a3436a8101040a 0x17343a388e90ea2) (w 0x4c00380290006 0x21ac27f802c8053 0x15dc6c48d0904a6 0x18a400c8c390226))) (q (q (w 0x172435a803305ae 0x14bc45a84f50462 0xc2fe86190c96 0xa41b880e91102) (w 0x1c08e8013058a 0x72c60040198002 0x1c009888100e2 0x107c206402b8052)) (q (w 0x211c2b981f50bea 0x232401588b50066 0x3a401480130032 0x6601487c50002) (w 0x7d42fa84c30c69 0xce2e480330ae6 0x64001815503f5 0x232200cc0291122)))) (q (q (q (w 0xac45a80190066 0x6601488910026 0x102454983191581 0x172411789ff002e) (w 0x227c218802b116a 0xa444883ed0032 0x92455440178002 0xcac4bb802d051e)) (q (w 0x211c0fa82c502e2 0x20e446485c5182a 0xc35a85750172 0x4c29788b509ea) (w 0xbf420680151102 0x5c20884cd088a 0x3a40148007023a 0x15a46c140198002))) (q (q (w 0x4040948d210d06 0x38243f1402b862e 0x104404988c900e2 0x14bc45a8019113e) (w 0x22040098007002e 0x178c01540198052 0x14bc45a80710006 0x22040098007002e)) (q (w 0x1f844bb402b8052 0x211c0fa82c50632 0xac46485c5182a 0x14bc45a8411023a) (w 0x22040098007002e 0x1e00080190052 0x400384270f29 0x9426d8e148027))))) (q (q (q (q (w 0x170c00940178002 0x5c0444013800e 0x33240ee8013000e 0x1f5a009c0070b96) (w 0x21ec43b81cb0ce2 0x119452687de802f 0x6600083ed0dde 0x14bc00c8a330f7d)) (q (w 0x114a00cc3170bc6 0x1c400c88990396 0x10cc0448025002e 0x1c66f8003000e) (w 0x72c36187e6802f 0x242c44288b900e2 0x1c2198089004a 0x163c0844017802e))) (q (q (w 0x1eac28180e915ca 0x1d42d285df0b56 0xc2fe80f300ba 0x660008007004a) (w 0x5c00c87ef000d 0x163c02b40298026 0xa9c03985030502 0x2eec05e87ab0956)) (q (w 0x2c840918bdb0e7a 0x1b6c37188eb129e 0x178c18b8bb3065e 0xc4468521112a) (w 0x17401686290166 0xb7400080f3000e 0x14079805d0dda 0xa421e888700be)))) (q (q (q (w 0x40098017000e 0x72c0388bf68057 0x222c014805f0056 0x4c0038025002e) (w 0xb7418b80fa8027 0x1e7402e80f30dda 0x7401d8795004a 0x4003843d0822)) (q (w 0x5c29087a6802f 0x6402e803b0026 0x12200bc001000e 0xc5c12680af19d2) (w 0x9a402b40298202 0xae0008127057a 0x96c13889670e45 0xac3e48ae50212))) (q (q (w 0x17f429081451146 0x10f437680250006 0x3cc01680b30032 0x4003805d0c52) (w 0xb7400980250052 0x3cc376843d002e 0x4003805d0032 0x37e465e87d6802f)) (q (w 0x353c45440198396 0x1e743be82870306 0xc5c01280e90032 0x1dbc36a84a10d3a) (w 0x1eda00cc0011232 0x3062014cdf917c6 0x1b9400c802915f2 0x942fe89190ede)))))))) (q (q (q (q (q (q (w 0x424286ee8033 0xbc44b087868053 0x21b42d680290f0a 0x6400e864906be) (w 0xa200ec0010822 0x94057810b0b5a 0x14bc0be4029800e 0x7447b80250052)) (q (w 0x4c0018007002e 0x2bec5534029862e 0xae080852f0396 0x6a41df8261049d) (w 0x1c45bd89851152 0xa4015887b15f2 0x4c2fe801d0202 0xc2f18017004a))) (q (q (w 0x1e7200ec007062e 0xa62088927012a 0xa447b83c5015d 0xc00e8441087a) (w 0x4c00385cb004a 0x15fa00ec317002e 0x1c48587a7006a 0x249a015c01d0002)) (q (w 0x172c01584411c2a 0xae00b8007004a 0x2e8c6d480651a69 0x2fc428b8a850946) (w 0x4040028b090fae 0x6a4297887d0396 0x404001852f0216 0x740158e0b0b7e)))) (q (q (q (w 0x1c0128013002e 0x4a44ec86828007 0xc045889900e2 0x1c0128e0b171e) (w 0xac080801d002e 0x1fc1da40038026 0xa8c08940078166 0x7dc11681d3040e)) (q (w 0x4e0008079013a 0xe240fb81d5040d 0x4c059800700fe 0x68a003c0010296) (w 0x160c05940138142 0x406d8183186a 0x7600082a6802f 0xaaa015c0010551))) (q (q (w 0x407440338002 0xe600080de806b 0x3aa01dc0010539 0x4140403f8002) (w 0x15600082f88093 0x117a02bc0010541 0x4103405f8002 0x19600087e080c7)) (q (w 0x1372035c00105e9 0x436b40738002 0x1de00084de80eb 0x57a03dc00105fd) (w 0x42c040878002 0x24600085c0811b 0x136a049c00106e1 0x431f40958002))))) (q (q (q (q (w 0x27e000864c813b 0x19f2052c0010d11 0x412a40ad8002 0x2de0008b608163) (w 0x100a018c0010061 0x434c40b98002 0x2f600086ee8177 0x159205fc0010bf1)) (q (w 0x423c40c78002 0x33600080da8193 0x76a06ac00101c5 0x42b140d98002) (w 0x376000829681b7 0xae202ec00100b9 0x406940df8002 0x38600081b081a7))) (q (q (w 0xe22071c0010745 0x413640e58002 0x3a600081ac81cf 0xc1202cc00100b1) (w 0x409740eb8002 0x30e06181c68003 0x1732079c6c30fb5 0x17460e40f7829a)) (q (w 0x5e00b877e81f7 0x220207ec0490225 0x231a05bc795016e 0xb6c448410395b6) (w 0x41e0bb889e820b 0x61407382a50269 0x33606f8439019a 0x39e3cc824b020d)))) (q (q (q (w 0x372084c20f12c1 0x16bc0c6802b07ba 0xf400783930266 0x1bc5e2802f00be) (w 0xc06a83ed010e 0xbe1e780d0801f 0x1aa068c25b17e1 0x15f4089406b9c2e)) (q (w 0x1ac3038595046e 0x16d402480d101ba 0xc5401780dd0056 0x14943f1402b88ca) (w 0x3c077802b0fba 0x1bc5e2803d006e 0x354043805f01be 0xae001850b07da))) (q (q (w 0x6342be83dd0b21 0x4ec031860b0c1a 0x2f1401880e5005f 0x21c03780d507da) (w 0xc401740378006 0x3c08a8bc50172 0x354043806f006e 0x1f8a007c00307da)) (q (w 0x22d2017cb010a5a 0xc01788a50a66 0x20741e189b8805f 0xbc2e4857506c2) (w 0x124416b80bb0c96 0x119406f805f0c32 0xaa01bc003010e 0x5ec3ef402b886a)))))) (q (q (q (q (w 0x1ae0438465116a 0xc540bd804b0f89 0x207424b846501be 0x21c03783610b92) (w 0x12c4bd87e28097 0x17241b0881d092e 0x21c037846500d6 0x14cc3f1402b8056)) (q (w 0x2ec0018b010fba 0x37c23280370056 0xae0028011010e 0x39401bc1750275) (w 0x3541f68bc50062 0x12e0018087086a 0x1ae04384651601 0x11940358c7b0f51))) (q (q (w 0xc401b406b810e 0xbc3c980090172 0x3541f682d70096 0x1ac0438465086a) (w 0x9ac0c6402f8176 0x183409d83c30b2e 0x2e4018897500aa 0x242ba83610002)) (q (w 0x1bc00785c90f26 0x21c21a802f05ee 0xac00883ed01aa 0x35c0ee4001800a) (w 0x25d2000c0050002 0x1d6c16b889906c2 0x32dc24b854d0f76 0x23644e48b1116ae)))) (w 0x21c23283170bc6 0x1d1c48d874911e6 0x3e00188970b9a 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9150593936701967220760),(1,229),(2,67),(3,9445872477611092025384),(4,69823436044574059863941252),(5,139104932773974),(6,1139534415145148502),(7,4543792111680965524753159387889695),(9,5608382222087343497240),(10,14631420108),(11,614083548268916774714450313232),(12,616559426244414564882998173720),(13,139103322218702),(14,101167016476820),(15,9445773420962701238425),(16,17114521721),(18,2040039),(19,153933305790469),(20,4665508871567318144186192247463960),(22,12349374611),(25,103366442385556),(26,1286293),(28,10268876933),(29,12685090965),(31,1220741),(32,13909417049758412095513),(33,3468379716069084962823),(34,572010485164269593),(35,4612231012260845445145),(36,1532083),(37,968375085491757096),(38,1026874047126118425),(39,16979533911),(40,16980582553),(41,32987899224089),(43,12684927125),(44,972861642084868136),(45,8377402763490216417795196804644886),(46,16711622696),(47,14430011545),(49,16980091054),(50,1148555906038071444),(52,792724804889280552),(57,15302590611),(58,2435096330065307287556),(59,139104261480615),(60,84121834545192),(61,101167016558749),(62,828752501121523752),(63,84121834528808),(64,84122371432488),(65,1062190941012775673264146161684),(66,38387859362265206662643737),(67,14765711513),(68,16711868456),(69,16710942792),(70,7969961814928219381907),(71,74959009198331295198535704),(72,135802304004244),(73,15101255837),(74,16711868569),(75,76472970819351584699514920),(77,139102717771933),(78,103366442500249),(79,1121521665634934916),(80,572025880273756247),(81,139102650605721),(82,7969939279885303029853),(84,139104060375197),(86,12617973907),(87,8486511150047752159257),(88,10000318488),(89,9798992004),(90,25637666923),(91,123703111778328),(93,16912449560),(94,120960776290461),(95,16980050077),(96,4685896373222125019158),(97,8052884167513039563330267912593412),(99,139103322169497),(100,15101288601),(101,1013428127551135879),(102,74961702819300419946086440),(103,140754199715880),(105,103366442295443),(106,1253525),(108,120960776077445),(109,136904298913945),(111,12416393256),(112,11074052136),(113,140204444418201),(114,846777895284154408),(115,1117015861346697240),(116,101166680703016),(117,1148557009711120599),(118,13909417057456000638998),(120,69277353426969),(121,1008859095639465992),(122,423386195674996755),(123,123153423269913),(125,1139547610023649320),(126,12013912236),(127,1932183892480761948),(129,138546787582048),(130,117655798071382),(131,1117015861346697302),(132,55617155432283753002229791),(133,136905707225160),(137,12483674284),(139,124531165755382831260049430),(140,139103322087612),(143,68177841971287),(144,3468379739159903068185),(150,14094321348458006274135),(152,1540354226386559043),(163,119996218102232281298124804),(164,1261048030455603207),(167,1139547610023608468),(171,140203236532443),(172,8032705751221024314995693410861085),(176,1139534415212511272),(177,3579091728798478155793),(178,126459139850336),(180,9150598493086072537208),(182,572023679639347225),(185,139102583201864),(188,15101280465),(191,126448736477214),(192,1153060606586519697),(200,1445725305884565583),(210,136347495751781),(212,8389091350),(213,1026889992394014806),(217,125354795540508),(223,1026915284114505769),(225,117654657212502),(234,127005338427432),(238,117655797940248),(240,571997215223580457516104564884),(242,1711437685778513949),(244,9150553418602596302968),(245,91820295004200),(246,21103644603739337658778825546034151455),(247,97317853143080),(249,828759099600830504),(252,1040432680737505320),(255,689131016531509288),(260,4259921471596003737765284261618336664658493484),(264,123707407442073),(267,139104932790456),(276,140203235270695),(281,136903559970902),(282,29059686462),(290,13909993576490473283609),(294,572010484828962838),(296,7139715221655244075063428449320988),(303,175925014814737),(308,11879702568),(312,11879456808),(329,9335065933273747882199),(330,153933708468232),(333,9335079406134445023319),(335,963856090553565245),(342,436896997980028959),(355,1121515611139907670),(359,121508719485053),(360,69827377725500),(363,14832746653),(384,136347965653079),(387,8523538463),(408,3579091732649252192304),(412,207266465562646),(416,140751448563901),(433,1134973633664974873),(437,140203236532439),(446,4685968444013859700798),(451,4686035998008136097821),(453,227055661408287),(460,193520556818509),(461,114860939934234693262360653),(469,65288783381669163501133864),(478,3579082729298287910937),(503,76170812710020873307480089),(505,572010485164728345),(522,1441278332716761113),(528,13909871918819610230809),(533,1697923587085951001),(545,117658012811350),(550,572013784035155993),(557,68727597277225),(564,21103644608692004916113428338297774105),(567,8052730667180552387098780100698137),(650,210015244755038),(651,279244069295800340),(654,130857387475110),(656,17114800312),(682,123153825923159),(720,1135032458745421865),(786,1540300897656692758),(792,1153061708313116862),(828,1441203012210237461),(835,3449113),(837,3514649),(838,3547417),(841,572023678968258585),(847,3514655),(856,983009019209995691254937231378),(857,1783483730447679532),(865,20892801507336),(872,572025878327058461),(874,3547447),(882,3547457),(888,14093884498192760496175),(892,14610298737421724516418),(912,436900847075950640),(925,4095636594410358423596),(942,15301812265),(946,15301812327),(947,170430141186079),(969,8523368657784918974599),(976,391839557940879368),(1014,139103322087600),(1052,572025878663061529),(1073,140203236311206),(1084,32038674262801896899411984),(1126,21475328031),(1133,1720444885033213983),(1140,3383639),(1141,3383607),(1145,3416445),(1151,139653278580857),(1154,227057674731542),(1155,1544804497485185046),(1159,9445872506202152960148),(1162,139103053660256),(1164,1720444885033295959),(1165,3383679),(1170,119307280253000),(1171,119305065267224),(1177,563017030878871612),(1182,3137889),(1191,3514721),(1200,572025877991751711),(1204,119303924654104),(1222,8120999966),(1239,1720444883154198590),(1240,1139536064412590180),(1247,175930383654953),(1274,479138343962291101425352960164701283926060),(1293,139653278580777),(1303,15301812254),(1316,9445804940111704883334),(1336,1139547610896007344),(1341,139104933036216),(1357,117661570228358),(1360,66526963752991),(1380,7969822190145161576581),(1397,1711437685778513980),(1416,68727597162525),(1418,210015244501051),(1424,170428463259667),(1429,125358687854678),(1440,1720545490481061935),(1446,1589840493758890006),(1455,17114800281),(1458,11252991316006586122306),(1459,170427591024662),(1467,9445872500154771898583),(1469,69827176546364),(1473,108312969494662),(1475,10551758312384208519190),(1477,1026940575633997924),(1479,17114800353),(1490,4612122919274128056342),(1494,136354743648297),(1497,572024229194088508),(1498,4686022485557973049373),(1504,572010484828864537),(1505,126450615779369),(1506,1026939476390346884),(1511,74357129233564152391467154),(1524,9150148076490566377497),(1533,127008023109798),(1535,130307430326404),(1536,1116958680835891208),(1540,175930249420817),(1547,1585320401457192977),(1551,1139534415279980692),(1558,1117018059967111209),(1574,1035951066040311847),(1603,21475229727),(1611,1026904282823467032),(1621,8412706204991989383300),(1632,124809335308436),(1635,119305065381912),(1641,1153061709118496990),(1647,16711950551),(1659,1261048029516054545),(1674,1860038328989302809),(1683,1697904892972613657),(1685,124826276812127629019258942),(1693,572017632325853209),(1719,423386195809214484),(1723,1116971880478351369),(1733,9445795929614452129967),(1742,139104932864184),(1748,423355409080950803),(1778,125351238369321),(1795,21475328059),(1801,1035953268821925912),(1805,1144040764491153481),(1825,125352446582884),(1826,125354527105048),(1860,1585320400316342301)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2732746 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x30c44c80230011 0x1b5418b889b0a5a 0x2f12004c5cd0ea2 0x1acc00480df01ca) (w 0xb7417682e11682 0x24543dd88cd190e 0x246c00780bb0146 0x1d443a386e50daa)) (q (w 0x35404384350b9a 0x1e643ed889b07da 0x14000889f110e 0x5b451740018006) (w 0x19c03a40098006 0x4940ad8da91102 0x23340228295004e 0x12a448286db0d06))) (q (q (w 0x1400487e301f2 0x3dc44f40098002 0x562000c0010012 0x20c74480c5028e) (w 0x38400e4009929e 0x2c84004400f807e 0x1b7c37188eb0d0e 0xc51740098db6)) (q (w 0xccc04c81288023 0x2d3436d868309ae 0x2c5200ec317120a 0xca011c4d7127a) (w 0x2b405880b301c2 0xbe01e81be8057 0x2f2018c0890001 0x17742d68091059e)))) (q (q (q (w 0x8cc02e82c7006a 0xc2e58889020a 0x1d82019c0310002 0xa7c2388aeb01fe) (w 0xcc01882330f72 0x592018c0010c32 0xc019c001004a 0xc6f240318062)) (q (w 0x4018802510f6 0xf604a8000806f 0x4012804d1c25 0xc01b803d0062) (w 0x1e5a019c0030066 0xcc2218887009a 0xc00085cb0062 0x13c05080ba8003))) (q (q (w 0x1e8a018c0031156 0xc2009c0df0026 0x2ec000804f034a 0x1cc60b80168067) (w 0xe1a00bc0031102 0x5c01bc7c508e2 0x2843b68969129e 0x400984a11232)) (q (w 0xc401980a10f46 0xc6000844d0002 0x18c08980490139 0x2a6a019c1f901d2) (w 0x98c28e873b0762 0xcc411c81d50aee 0xb74031802306fa 0x1dfc015888107b2))))) (q (q (q (q (w 0xc5c019829b00f2 0x1284208804f116a 0xc00080130062 0x405d804f0f46) (w 0x3a407e807a8047 0x305c3bf402b83f2 0xac00b8081124a 0x14543b6894f006e)) (q (w 0x425080a1116a 0x40098023011e 0x47c04240138062 0xedc5b24017800a) (w 0x135c13383990c4a 0x87c1208b4d120e 0x34ec18b824d003a 0x1425088bb1782))) (q (q (w 0x20e400b401d8202 0x4e0008013003a 0x5e29280031c85 0x7ca00ec05d042d) (w 0x29c4655807700ae 0x1dc430982710302 0x135c60b8465079e 0x1e74695871d09a6)) (q (w 0x33c18b8927001e 0x742d485ad0b5e 0x942508a7b0c86 0xc02e80010b96) (w 0x45a00ec0130176 0x2bc3df88b10012 0x11341f98317120a 0x40400280250942)))) (q (q (q (w 0x741f780bf0002 0x4c02e80250002 0x3c01a8bc48013 0x2943c2401d8006) (w 0x7943c2402388e2 0x14543b488f3013e 0x8c00780010942 0x17742d685af003a)) (q (w 0x1e72007c00300ba 0x3c220879b12d2 0x240098003004a 0x2600480011072) (w 0x26c207855f005d 0x3e00184910152 0x2ec000804f0601 0x94435886f88027))) (q (q (w 0x1684463401d8732 0x11a439040238006 0xbe250826105da 0xc618d83110d65) (w 0x7201bc5eb1769 0x246c343894f135e 0x1b6c36f86e30322 0x3d401b86b3137e)) (q (w 0xbc018802f0942 0x22ec43484a108de 0xd4222800e803b 0x8c027801d0f8a) (w 0x4c000811d0822 0x116c104400f8012 0xe6c3a3891b0de2 0x23cc2f1874f129e)))))) (q (q (q (q (q (w 0x4b425085cd0e92 0x1d1c474891b0262 0xc5d680010b9a 0x1e52007c00f0012) (w 0x144709401380a2 0x3c01280bb0026 0x30405740138006 0x4c00084a10202)) (q (w 0x4e00780250012 0x400c84410051 0x3c00485cb004a 0x4c00088390026) (w 0x3e2dd8bc48013 0xc45589b11159 0x242aa80008027 0x2666f88aa8003))) (q (q (w 0xc0008889002e 0x1d4411a8118802f 0x7c5bb85cd1716 0x9445586470872) (w 0x10842e640198006 0x9445580190f36 0x418b8017114a 0x22b40018889114e)) (q (w 0xec0a740178006 0x42c2d485ad0c26 0x120c452805d0a5e 0x104400980251b3a) (w 0x13344568647002e 0x22aa00bc0030002 0x22243cd80db0eca 0x78200cc0030002)))) (q (q (q (w 0x10e41f680d50192 0x2294000801d8006 0xc444879b0032 0x7e02387dc8033) (w 0x6400b88a710b6 0x222400080090006 0xc1c3ee40098006 0x177a004c0030012)) (q (w 0x31c04b401780ba 0x14cc001800d0862 0x6606f8210801b 0x3912011c0930f2e) (w 0x743dc40298006 0x14940148b110f7e 0x1f7a011c0010046 0xa400087d9003a))) (q (q (w 0x3405d85250046 0x2429980010012 0x5406580b2801b 0x37c08c80e501a6) (w 0x5621c864716ee 0x7609c8ac903fd 0x6c30683db1b15 0x5a200dc0630c8e)) (q (w 0x9a400d82930fda 0x10e407d801500c6 0x6e29a80b6802b 0x2400080bb002a) (w 0xb442328086802b 0x406687c505e2 0x200ac015012a 0x5600a80090036))))) (q (q (q (q (w 0x77400a8cdf0f45 0x2f3a006c001001a 0x5600183ed00e6 0x1d1c48d80b50855) (w 0x34004898d0c32 0x4740b0401b8b9a 0x2242011c4cd0206 0x14d4011400b8016)) (q (w 0x2c0008cdf1102 0x2400084cd0206 0x7b2005c01b001a 0x11cc235854f048e) (w 0x24cc0298b7b1766 0xbe04980008047 0xbc436881a90045 0x22ec19180f90bc6))) (q (q (w 0xbc3e287e310d2 0x24005801b001a 0x412005c00119be 0x6c004800b0386) (w 0xc06f8e448017 0x1d9c13a8108801b 0x4446d876f0daa 0x258200dc04f0176)) (q (w 0x6c014402385e2 0x2ffa006c00b001a 0x120c60f890f01b2 0x35421f80df0c8e) (w 0x8c05d401b8006 0x8443e287e30036 0x343d180df0002 0x1444693400d8016)))) (q (q (q (w 0xce418b804101da 0x2c08080090b9a 0x6c02787e48037 0x36006800b0d26) (w 0x34005c3010015 0x2e00580090a66 0x2c324843d002d 0x14d400440018002)) (q (w 0x2c0128bc2801b 0x400680090002 0x7a401c83aa8003 0x1e8a004c08d003a) (w 0x1ef2005c05d01be 0x2a8444b82111622 0x400180df0356 0x22bc01080130fba))) (q (q (w 0x1e6c00080031156 0x229c00f400d8006 0x84009800d0006 0xc00288ab115e) (w 0x394007400d8002 0x3e00180df013a 0x19e2009c5250019 0xef41c58d6f0db6)) (q (w 0x1d200bc3150946 0x35bc3418da9004e 0x40425180170716 0x6e1718e06802f) (w 0x3600981a50019 0x4e001800111fd 0xc00980211655 0x745508010803b))))))) (q (q (q (q (q (w 0x39c00c81b28023 0x391400080030022 0x2c4451740118006 0x44001804f0176) (w 0x40784011803a 0x8a420c401d8022 0x23a412284971a2a 0x1b9420a81010e8e)) (q (w 0x4c00685cd0ea2 0x12a008c011003a 0x4e44887a30016 0x245c1807d0319) (w 0x35402c8bc50f26 0x2c1f68cc700be 0x1e8c44888c906d6 0x22d400980010006))) (q (q (w 0x27d2004c011001a 0x1c9c12f801b1812 0x129c345868d0dc6 0x3e40b18cf7093a) (w 0x2e1c05580748027 0x145c34f806d00ce 0x2d9c11d86d31802 0x6c64382ef10f2)) (q (w 0x4c18a80f9065e 0x1400888bb0fc6 0xd9c0538b828037 0x1a403a82d71982) (w 0x1845fd851b10c6 0xa5401381c50292 0x23ac34382b5024a 0x9c400d86db0dbe)))) (q (q (q (w 0x3e418a80130efe 0x231c45d80050fc6 0x5542e2857301d6 0xdac0838881006a) (w 0x4445a88c91122 0x4e0008009001a 0x240098be90f89 0x17142b980eb118e)) (q (w 0x2324448836b020e 0x40068011116a 0x1f8c1a982ac8013 0xb41ec81eb10c6) (w 0x1e404080b30efe 0x2c464802b00fe 0x3445a88810f46 0x4e00080090022))) (q (q (w 0x7ac0f78a4910c5 0x18e4019800700f2 0x2e9446340078ae6 0x1f8c08684a3000e) (w 0x22d446480130f8a 0x2c0048411001a 0x1e00080110f46 0xe2c34180430529)) (q (w 0x1f8c009c4a3002e 0x140048007002f 0xd0400740078022 0x15cc32081790c5a) (w 0x32421f80d50b8a 0x1e8c00c80d500ca 0x3445a88c90016 0x40088007113e))))) (q (q (q (q (w 0x9c46bb87a08017 0x5e43f1859904b6 0x22d42b9864102ae 0x227c00488c9001a) (w 0x40058011000e 0x1c0128e1a800f 0x444280030002 0x2e00088848013)) (q (w 0x1c004805d0a41 0x6ac55087dc800f 0x2600080031156 0x244408533000d) (w 0x1e52004c00101ce 0x242e5892701c6 0x1d7400340098016 0x2405b800b8006))) (q (q (w 0xc50d80068013 0x5cc1b140018002 0x1a006c87d0042 0x220404580031bca) (w 0x260008009001a 0x30b2006c537000d 0x325c001800716be 0x240058003000e)) (q (w 0x1400b400b8002 0x3e0018007009a 0x1c026801302fd 0x2400780250006) (w 0x946264003800a 0x1c4001889f01e6 0x2c00680070012 0xc2c02d40038012)))) (q (q (w 0x171466986310b62 0x171c00a40058ae6 0x1b0a007c431097e 0x1f6400381cb00e2) (w 0x3e08e800f020a 0x1a0c24b88eb0009 0x22d43f181290242 0x1c297810100e2)) (w 0x340078641171e 0xc000800b0012 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h16 h27 h28 h32 h44 h52 h58 h59 h64 h79 h100 h106 h120 h122
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2732746 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4000,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1048 21),(R u106 Z2156 106),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z184,(R Z4111 u100 100),Z184,Z184⟩,(R u121 Z1268 121),(R u106 Z2366 106),Z3427⟩,⟨(R u27 Z522 27),Z1544,(R (R Z2588 u116 116) u122 122),Z3703⟩,⟨(R Z749 u16 16),(R u37 Z1882 37),Z2850,Z3916⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4021,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1080 21),Z2205,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z402,Z4139,Z402,Z402⟩,Z1331,Z2388,Z3467⟩,⟨(R (R Z586 u16 16) u28 28),(R u27 Z1571 27),(R Z2645 u116 116),Z3760⟩,⟨Z894,(R u37 Z1913 37),(R u57 Z2926 57),Z3935⟩⟩,⟨⟨⟨Z88,Z4042,Z88,Z88⟩,(R u21 Z1133 21),(R u106 Z2265 106),(R u120 Z3298 120)⟩,⟨⟨Z462,Z4159,Z462,Z462⟩,(R (R Z1441 u91 91) u96 96),Z2416,Z3563⟩,⟨Z622,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2720 21) 37),Z3835⟩,⟨Z933,(R u101 Z1985 101),(R u121 Z3027 121),Z3955⟩⟩,⟨⟨⟨Z141,Z4090,Z141,Z141⟩,(R u32 Z1193 32),(R u101 Z2322 101),Z3333⟩,⟨(R u106 Z500 106),(R u32 Z1503 32),Z2470,Z3617⟩,⟨(R Z694 u16 16),Z1808,Z2796,Z3878⟩,⟨Z990,(R u120 Z2053 120),Z3105,(R Z3976 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4004,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1061 85),(R (R u106 Z2166 106) u122 122),Z3199⟩,⟨⟨Z288,Z4125,Z288,Z288⟩,Z1288,Z2370,Z3436⟩,⟨(R u27 Z529 27),(R Z1550 u96 96),(R (R Z2593 u116 116) u122 122),Z3721⟩,⟨Z821,(R u101 Z1891 101),(R u120 Z2888 120),Z3920⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4026,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1103 85),Z2219,Z3245⟩,⟨⟨(R u1 Z408 1),Z4143,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1339 u122 122),Z2392,Z3500⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z1604 u79 79) u91 91) u96 96),(R u52 Z2651 52),Z3776⟩,⟨Z903,(R u101 Z1936 101),(R u121 Z2935 121),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4047,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1156 85),(R u37 Z2278 37),(R u120 Z3307 120)⟩,⟨⟨Z473,Z4166,Z473,Z473⟩,(R u21 Z1467 21),(R Z2432 u79 79),Z3570⟩,⟨Z651,Z1712,(R u101 (R u85 Z2746 85) 101),Z3859⟩,⟨(R u27 Z944 27),(R u101 Z1996 101),(R u121 Z3039 121),Z3960⟩⟩,⟨⟨⟨Z154,Z4097,Z154,Z154⟩,(R u120 Z1215 120),Z2333,Z3341⟩,⟨(R u106 Z504 106),(R u32 Z1512 32),Z2484,Z3645⟩,⟨Z700,(R Z1813 u100 100),Z2806,Z3882⟩,⟨Z1017,(R u57 Z2080 57),(R u57 Z3117 57),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4011,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1066 85),Z2170,(R Z3206 u122 122)⟩,⟨⟨Z345,Z4130,Z345,Z345⟩,(R (R Z1314 u28 28) u58 58),(R u106 Z2374 106),Z3446⟩,⟨Z534,(R u32 Z1557 32),Z2613,Z3742⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1896 101),(R u120 (R Z2906 u116 116) 120),Z3926⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4031,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1108 85),(R u106 Z2250 106),Z3261⟩,⟨⟨(R u65 Z440 65),Z4148,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2399,Z3519⟩,⟨Z603,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u52 Z2661 52),Z3817⟩,⟨Z923,Z1958,(R u121 Z2939 121),Z3944⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4080 u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1167 85),(R u101 Z2304 101),Z3319⟩,⟨(R Z484 u42 42),(R u85 Z1482 85),(R (R Z2456 u44 44) u64 64),Z3577⟩,⟨(R Z669 u69 69),(R Z1761 u100 100),Z2773,Z3864⟩,⟨Z959,Z2016,Z3085,(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z161,Z4101,Z161,Z161⟩,(R u120 Z1227 120),Z2345,Z3388⟩,⟨Z513,(R u32 Z1516 32),Z2488,Z3656⟩,⟨Z707,Z1825,(R Z2829 u56 56),Z3895⟩,⟨Z1036,(R u121 (R u106 Z2100 106) 121),(R u121 Z3137 121),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4015,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 (R Z1075 u69 69) 85),(R (R Z2195 u44 44) u59 59),Z3211⟩,⟨⟨Z372,Z4134,Z372,Z372⟩,Z1319,Z2383,Z3456⟩,⟨(R (R Z561 u79 79) u91 91),(R u32 Z1561 32),(R Z2641 u116 116),Z3752⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1907 37),(R u120 (R Z2910 u116 116) 120),Z3931⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4037,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1129,Z2256,(R u120 Z3292 120)⟩,⟨⟨(R u65 Z450 65),Z4153,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1434,Z2409,Z3525⟩,⟨Z616,(R u37 (R u1 Z1666 1) 37),Z2700,Z3824⟩,⟨Z929,(R u37 Z1962 37),(R u121 Z2943 121),Z3951⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4086,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1180,(R u101 Z2313 101),Z3325⟩,⟨(R u106 Z495 106),(R u85 Z1493 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3613⟩,⟨Z678,Z1774,(R u120 Z2791 120),Z3873⟩,⟨Z981,Z2029,(R (R Z3100 u116 116) u122 122),(R Z3971 u79 79)⟩⟩,⟨⟨⟨Z175,(R Z4106 u100 100),Z175,Z175⟩,(R u57 Z1242 57),(R u106 Z2356 106),Z3417⟩,⟨(R u27 Z518 27),Z1532,Z2541,Z3665⟩,⟨Z723,(R Z1840 u44 44),(R u120 Z2840 120),Z3904⟩,⟨(R Z1040 u116 116),(R u106 Z2145 106),(R u121 Z3150 121),(R Z3994 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4001,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1049 21),(R u106 Z2158 106),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z258,(R Z4112 u100 100),Z258,Z258⟩,(R u121 Z1271 121),(R u106 Z2367 106),Z3432⟩,⟨(R u27 Z524 27),Z1545,(R (R Z2589 u116 116) u122 122),Z3716⟩,⟨Z814,(R u37 (R Z1888 u5 5) 37),Z2851,Z3917⟩⟩,⟨⟨⟨Z35,(R Z4022 u100 100),Z35,Z35⟩,(R u21 Z1083 21),Z2206,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z404,Z4140,Z404,Z404⟩,(R Z1336 u122 122),Z2389,Z3488⟩,⟨(R (R Z587 u16 16) u44 44),(R u27 Z1572 27),Z2646,Z3762⟩,⟨Z897,(R u101 Z1932 101),(R u57 Z2927 57),Z3937⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4043,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1140 21),Z2268,(R u120 Z3301 120)⟩,⟨⟨Z465,Z4160,Z465,Z465⟩,(R (R Z1442 u91 91) u96 96),Z2420,Z3564⟩,⟨(R Z643 u5 5),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2736 85) 101),Z3840⟩,⟨Z934,(R u101 Z1986 101),(R u121 Z3028 121),Z3956⟩⟩,⟨⟨⟨Z146,Z4091,Z146,Z146⟩,(R u32 Z1196 32),Z2325,Z3334⟩,⟨(R u106 Z501 106),(R u32 Z1504 32),Z2479,Z3618⟩,⟨(R Z697 u16 16),Z1809,Z2797,Z3879⟩,⟨Z995,(R u120 Z2057 120),(R u57 Z3106 57),(R Z3978 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4005,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1062 85),(R (R u106 Z2167 106) u122 122),Z3200⟩,⟨⟨Z300,Z4126,Z300,Z300⟩,(R (R Z1310 u28 28) u58 58),Z2371,Z3437⟩,⟨Z530,Z1553,Z2594,Z3722⟩,⟨(R (R Z824 u79 79) u96 96),(R u101 Z1892 101),(R u120 Z2894 120),Z3921⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4027,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1104 85),Z2220,Z3258⟩,⟨⟨(R u1 Z411 1),Z4145,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1340 u122 122),Z2394,Z3501⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u52 Z2655 52),Z3789⟩,⟨Z906,(R u101 Z1937 101),(R u121 Z2936 121),Z3941⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4048,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1157 85),(R u37 Z2285 37),(R Z3313 u96 96)⟩,⟨⟨Z476,Z4167,Z476,Z476⟩,(R u85 Z1475 85),(R Z2434 u79 79),Z3572⟩,⟨(R (R Z665 u69 69) u79 79),(R u106 Z1755 106),Z2753,Z3860⟩,⟨(R u27 Z945 27),(R u101 Z1998 101),Z3052,(R Z3961 u79 79)⟩⟩,⟨⟨⟨Z155,Z4098,Z155,Z155⟩,(R u120 Z1218 120),Z2339,Z3352⟩,⟨(R u106 Z505 106),(R u32 Z1513 32),Z2485,Z3647⟩,⟨Z701,(R Z1814 u100 100),Z2823,Z3883⟩,⟨Z1018,(R Z2086 u42 42),(R u57 Z3118 57),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4012,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1068 85),(R (R Z2191 u44 44) u59 59),(R Z3207 u122 122)⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4131,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,Z1315,Z2375,Z3447⟩,⟨Z542,(R u32 (R u27 Z1558 27) 32),(R Z2620 u59 59),Z3746⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1898 101),(R u120 (R Z2907 u116 116) 120),Z3927⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4032,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1109 85),(R u106 Z2252 106),Z3262⟩,⟨⟨(R u65 Z443 65),Z4149,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2401,Z3521⟩,⟨Z613,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u52 Z2662 52),Z3820⟩,⟨Z924,(R u37 Z1959 37),(R u121 Z2940 121),Z3947⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4083,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1168 85),(R u101 Z2307 101),Z3321⟩,⟨Z488,(R u85 Z1487 85),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3578⟩,⟨(R (R Z670 u69 69) u79 79),Z1765,(R Z2776 u56 56),Z3866⟩,⟨Z968,Z2018,Z3088,(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z164,Z4102,Z164,Z164⟩,(R Z1229 u96 96),Z2349,Z3395⟩,⟨(R u27 Z515 27),Z1518,(R u57 Z2490 57),Z3658⟩,⟨Z709,(R u52 Z1828 52),(R u120 Z2837 120),(R Z3897 u79 79)⟩,⟨(R Z1037 u116 116),(R u121 Z2102 121),(R u121 Z3138 121),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4016,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1076,(R Z2196 u59 59),Z3231⟩,⟨⟨(R Z375 u16 16),Z4135,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1325,Z2385,Z3458⟩,⟨(R (R Z563 u79 79) u91 91),(R u32 Z1562 32),(R Z2642 u116 116),Z3756⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1908 37),(R u120 (R Z2911 u116 116) 120),Z3932⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4038 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1130 21),Z2259,Z3293⟩,⟨⟨Z455,Z4156,Z455,Z455⟩,Z1435,Z2411,Z3545⟩,⟨Z617,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2710 21) 37),Z3825⟩,⟨Z930,(R u37 Z1969 37),(R u121 Z2944 121),Z3952⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4087,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1182,(R u101 Z2316 101),Z3327⟩,⟨Z497,Z1496,Z2464,Z3614⟩,⟨Z690,Z1782,(R u120 Z2792 120),Z3874⟩,⟨(R Z983 u91 91),(R u120 Z2045 120),(R Z3101 u122 122),(R Z3972 u79 79)⟩⟩,⟨⟨⟨Z178,(R Z4107 u100 100),Z178,Z178⟩,(R u57 Z1245 57),Z2358,Z3418⟩,⟨Z519,Z1533,(R Z2566 u58 58),Z3666⟩,⟨(R Z745 u16 16),(R u37 Z1873 37),(R u120 Z2841 120),Z3905⟩,⟨(R Z1041 u116 116),(R u106 Z2148 106),Z3155,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4002,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u106 Z2161 106),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z270 u5 5),(R Z4113 u100 100),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1280 121),(R u106 Z2368 106),Z3433⟩,⟨Z525,Z1546,(R (R Z2591 u116 116) u122 122),Z3718⟩,⟨Z816,(R u101 Z1889 101),Z2858,Z3918⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4024,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1085 21),Z2217,(R Z3237 u59 59)⟩,⟨⟨Z405,Z4141,Z405,Z405⟩,(R Z1337 u122 122),Z2390,Z3491⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z1600 u79 79) u91 91) u96 96),(R u52 Z2649 52),Z3763⟩,⟨Z898,(R u101 Z1933 101),(R u57 Z2928 57),Z3938⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4044,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1141 21),(R Z2274 u100 100),Z3302⟩,⟨⟨Z470,Z4161,Z470,Z470⟩,(R (R Z1445 u91 91) u96 96),Z2425,Z3566⟩,⟨(R Z644 u5 5),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2742 85) 101),Z3854⟩,⟨Z936,(R u101 Z1987 101),(R u121 Z3036 121),Z3958⟩⟩,⟨⟨⟨Z149,Z4092,Z149,Z149⟩,(R u32 Z1199 32),Z2329,Z3337⟩,⟨Z502,Z1507,Z2482,Z3619⟩,⟨Z698,Z1810,Z2798,Z3880⟩,⟨(R u52 Z996 52),Z2064,(R u57 Z3111 57),(R Z3979 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4007,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1064 85),(R (R u106 Z2168 106) u122 122),Z3204⟩,⟨⟨Z309,Z4127,Z309,Z309⟩,(R (R Z1311 u28 28) u58 58),(R u106 Z2372 106),Z3439⟩,⟨(R u27 Z531 27),(R u32 (R u27 Z1554 27) 32),(R u52 Z2601 52),Z3724⟩,⟨(R (R Z827 u79 79) u96 96),(R u101 Z1894 101),(R u120 Z2899 120),Z3922⟩⟩,⟨⟨⟨Z61,Z4028,Z61,Z61⟩,(R u85 Z1106 85),Z2221,Z3259⟩,⟨⟨(R u65 Z434 65),Z4146,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R u27 Z1362 27) u28 28),Z2395,Z3505⟩,⟨Z594,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u52 Z2656 52),Z3810⟩,⟨Z920,(R u101 Z1938 101),(R u121 Z2937 121),Z3942⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4049,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1159 85),(R u37 Z2296 37),Z3317⟩,⟨(R Z481 u42 42),(R u85 Z1478 85),Z2435,Z3574⟩,⟨(R (R Z666 u69 69) u79 79),(R u106 Z1756 106),Z2770,Z3861⟩,⟨(R u27 Z954 27),Z2009,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z3962 u79 79)⟩⟩,⟨⟨⟨Z156,Z4099,Z156,Z156⟩,(R u120 Z1221 120),Z2343,Z3378⟩,⟨Z506,(R u32 Z1514 32),Z2486,Z3651⟩,⟨Z703,(R Z1815 u100 100),Z2824,Z3885⟩,⟨Z1020,(R u121 (R u106 Z2093 106) 121),Z3129,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4013,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1069 85),(R (R Z2193 u44 44) u59 59),(R Z3209 u122 122)⟩,⟨⟨Z359,Z4132,Z359,Z359⟩,Z1316,Z2379,Z3452⟩,⟨Z547,(R u32 (R u27 Z1559 27) 32),Z2636,Z3747⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R Z1904 u69 69) 101),(R u120 (R Z2908 u116 116) 120),(R Z3928 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4033,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1111 85),(R u106 Z2253 106),Z3263⟩,⟨⟨(R u65 Z446 65),Z4151,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2402,Z3522⟩,⟨Z614,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u52 Z2663 52),Z3821⟩,⟨Z925,(R u37 Z1960 37),(R u121 Z2941 121),Z3948⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4084,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1169 85),(R u101 Z2310 101),Z3322⟩,⟨(R u106 Z489 106),(R u85 Z1488 85),(R (R Z2459 u16 16) u64 64),Z3579⟩,⟨Z671,Z1770,(R Z2777 u56 56),Z3868⟩,⟨Z969,Z2022,Z3097,(R Z3968 u79 79)⟩⟩,⟨⟨⟨Z172,(R Z4104 u100 100),Z172,Z172⟩,Z1235,(R Z2351 u42 42),Z3399⟩,⟨Z516,Z1519,(R u121 Z2516 121),Z3661⟩,⟨Z713,(R u52 Z1830 52),(R u120 Z2838 120),Z3899⟩,⟨(R Z1038 u116 116),(R u121 Z2106 121),(R u121 Z3143 121),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4017,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1077 21),Z2201,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z379 u16 16),Z4136,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1326,Z2386,Z3460⟩,⟨Z565,(R u32 Z1563 32),(R Z2643 u116 116),Z3758⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1909 37),(R u57 Z2924 57),Z3933⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4040,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1131 21),(R u106 Z2261 106),(R u120 Z3295 120)⟩,⟨⟨Z459,Z4157,Z459,Z459⟩,Z1436,Z2413,Z3546⟩,⟨Z618,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2716 21) 37),Z3830⟩,⟨Z931,(R u37 Z1970 37),(R (R u121 Z2945 121) u122 122),Z3953⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4088,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1187 32),(R u101 Z2317 101),Z3328⟩,⟨(R u106 Z498 106),Z1500,Z2466,Z3615⟩,⟨Z691,Z1785,(R u120 Z2793 120),Z3875⟩,⟨(R Z988 u91 91),(R u120 Z2047 120),(R (R Z3102 u116 116) u122 122),(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z179,(R Z4108 u100 100),Z179,Z179⟩,(R u57 (R u27 Z1248 27) 57),(R u106 Z2361 106),Z3424⟩,⟨(R u27 Z520 27),Z1536,Z2577,Z3668⟩,⟨(R Z747 u16 16),(R u37 Z1874 37),(R u120 Z2842 120),Z3911⟩,⟨(R u21 Z1044 21),(R u106 Z2152 106),Z3158,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4003,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1060 85),(R (R u106 Z2164 106) u122 122),Z3198⟩,⟨⟨Z284,Z4124,Z284,Z284⟩,(R Z1282 u91 91),Z2369,Z3434⟩,⟨(R u27 Z528 27),(R Z1547 u96 96),(R Z2592 u122 122),Z3719⟩,⟨Z818,(R u101 Z1890 101),(R u120 Z2887 120),(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4025,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1086 21),Z2218,Z3240⟩,⟨⟨Z406,Z4142,Z406,Z406⟩,(R Z1338 u122 122),Z2391,Z3495⟩,⟨(R (R Z589 u28 28) u44 44),(R (R (R Z1602 u79 79) u91 91) u96 96),(R u52 Z2650 52),Z3764⟩,⟨Z901,(R u101 Z1934 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3939⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4045,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1142 21),Z2276,(R u120 Z3304 120)⟩,⟨⟨Z471,Z4165,Z471,Z471⟩,(R u21 Z1456 21),(R Z2430 u79 79),Z3569⟩,⟨Z650,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2745 85) 101),Z3858⟩,⟨(R u27 Z941 27),(R u101 Z1995 101),(R u121 Z3037 121),Z3959⟩⟩,⟨⟨⟨Z150,Z4093,Z150,Z150⟩,(R Z1205 u56 56),Z2332,Z3339⟩,⟨(R u106 Z503 106),(R u32 Z1511 32),Z2483,Z3620⟩,⟨Z699,Z1811,Z2804,Z3881⟩,⟨(R u52 Z1008 52),(R u57 Z2076 57),(R u57 Z3112 57),(R Z3980 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4008,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1065 85),(R (R u106 Z2169 106) u122 122),(R Z3205 u122 122)⟩,⟨⟨(R Z323 u5 5),Z4128,(R Z323 u5 5),(R Z323 u5 5)⟩,(R (R Z1312 u28 28) u58 58),(R u106 Z2373 106),Z3445⟩,⟨(R u27 Z532 27),(R u32 Z1556 32),(R u52 Z2604 52),Z3739⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1895 101),(R u120 Z2900 120),Z3923⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4029,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1107 85),Z2222,Z3260⟩,⟨⟨(R u65 Z437 65),Z4147,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2398,Z3517⟩,⟨Z597,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u52 Z2657 52),Z3816⟩,⟨Z922,(R u101 Z1939 101),(R u121 Z2938 121),Z3943⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4079 u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1166 85),Z2299,Z3318⟩,⟨(R Z483 u42 42),(R u85 Z1481 85),Z2437,Z3575⟩,⟨(R (R Z668 u69 69) u79 79),(R u106 Z1758 106),Z2771,Z3863⟩,⟨(R u27 Z956 27),Z2011,Z3084,(R Z3963 u79 79)⟩⟩,⟨⟨⟨Z159,Z4100,Z159,Z159⟩,(R u120 Z1224 120),Z2344,Z3384⟩,⟨Z512,(R u32 Z1515 32),Z2487,Z3654⟩,⟨Z706,(R u52 Z1824 52),Z2826,Z3886⟩,⟨Z1027,(R u121 (R u106 Z2096 106) 121),(R u121 Z3132 121),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4014,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1073 85),(R (R Z2194 u44 44) u59 59),(R Z3210 u122 122)⟩,⟨⟨Z363,Z4133,Z363,Z363⟩,Z1317,Z2382,Z3454⟩,⟨(R (R Z559 u79 79) u91 91),(R u32 (R u27 Z1560 27) 32),Z2639,Z3749⟩,⟨(R u85 (R u65 Z862 65) 85),Z1905,(R u120 Z2909 120),Z3930⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4036,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1128,Z2255,Z3291⟩,⟨⟨(R u65 Z449 65),Z4152,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R u27 Z1367 27) u59 59),Z2404,Z3524⟩,⟨Z615,Z1659,(R u52 Z2667 52),Z3823⟩,⟨Z927,(R u37 Z1961 37),(R u121 Z2942 121),(R Z3949 u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4085,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1170 85),(R u101 Z2311 101),Z3323⟩,⟨(R u106 Z492 106),(R u85 Z1490 85),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3602⟩,⟨Z677,Z1773,(R u120 Z2790 120),Z3870⟩,⟨Z972,Z2026,(R (R Z3099 u116 116) u122 122),(R (R Z3969 u79 79) u100 100)⟩⟩,⟨⟨⟨Z173,(R Z4105 u100 100),Z173,Z173⟩,(R u57 (R u27 Z1239 27) 57),(R Z2354 u42 42),Z3412⟩,⟨Z517,Z1525,Z2537,Z3663⟩,⟨Z722,(R u52 Z1837 52),(R u120 Z2839 120),Z3900⟩,⟨(R Z1039 u116 116),(R u121 Z2109 121),(R u121 Z3144 121),(R Z3993 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4020,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1078 21),Z2204,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z401,Z4138,Z401,Z401⟩,Z1328,Z2387,Z3465⟩,⟨Z567,Z1569,(R Z2644 u116 116),Z3759⟩,⟨Z883,(R u37 Z1910 37),(R u57 Z2925 57),Z3934⟩⟩,⟨⟨⟨Z87,Z4041,Z87,Z87⟩,(R u21 Z1132 21),(R u106 Z2262 106),Z3296⟩,⟨⟨Z460,Z4158,Z460,Z460⟩,Z1440,Z2414,Z3551⟩,⟨Z621,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2719 21) 37),Z3833⟩,⟨Z932,(R u37 Z1972 37),(R u121 Z3026 121),Z3954⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4089,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1190 32),(R u101 Z2320 101),Z3331⟩,⟨Z499,(R u32 Z1501 32),Z2469,Z3616⟩,⟨(R Z693 u16 16),Z1788,(R u120 Z2794 120),Z3876⟩,⟨Z989,(R u120 Z2051 120),(R (R Z3104 u116 116) u122 122),(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z181,(R Z4109 u100 100),Z181,Z181⟩,(R u57 (R u27 Z1251 27) 57),(R u106 Z2362 106),Z3425⟩,⟨Z521,Z1543,Z2586,Z3670⟩,⟨(R Z748 u16 16),(R u37 Z1878 37),Z2849,Z3915⟩,⟨(R u21 Z1046 21),(R u106 Z2154 106),(R (R Z3179 u58 58) u64 64),Z3999⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
