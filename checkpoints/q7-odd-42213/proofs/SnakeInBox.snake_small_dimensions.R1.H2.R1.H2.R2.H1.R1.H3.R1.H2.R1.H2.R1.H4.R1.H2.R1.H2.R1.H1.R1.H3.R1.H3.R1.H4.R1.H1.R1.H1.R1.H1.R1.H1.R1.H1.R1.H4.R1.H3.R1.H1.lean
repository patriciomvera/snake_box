import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2443905 : Store4 := (node (node (node (node (node (lf 57349) (lf 499741) (lf 130857454854310) (lf 57349)) (node (lf 1946329093) (lf 56629748359175) (lf 8523833403) (lf 1946329093)) (node (lf 56628540203047) (lf 62128917192783) (lf 3252619) (lf 56628540203047)) (node (lf 62125695672361) (lf 6241755165) (lf 62125695672361) (lf 62125695672361))) (node (node (lf 11074084997) (lf 69823216705591) (lf 7315497005) (lf 11074084997)) (node (lf 117657878806662) (lf 43985364631620) (lf 1153061708313116862) (lf 117657878806662)) (node (lf 26391030841352) (lf 123709085556937) (lf 92369446043676) (lf 26391030841352)) (node (lf 106114751733905) (lf 6510338127) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 13355901063) (lf 35738289045536) (lf 140203907735783) (lf 13355901063)) (node (lf 6375858209) (lf 6241787981) (lf 3211529) (lf 6375858209)) (node (lf 3288703013) (lf 1761367) (lf 139650862661696) (lf 3288703013)) (node (lf 34638307680295) (lf 1144036915530088654) (lf 34638307680295) (lf 34638307680295))) (node (node (lf 95667176464518) (lf 9445602264933327044768) (lf 9445818464107210014928) (lf 95667176464518)) (node (lf 123156108116112) (lf 7449731143) (lf 3342661) (lf 123156108116112)) (node (lf 7449468967) (lf 15101272265) (lf 7449468967) (lf 7449468967)) (node (lf 4228358203) (lf 843875) (lf 4228358203) (lf 4228358203)))) (node (node (node (lf 1204357) (lf 103916332482716) (lf 132506789404841) (lf 1204357)) (node (lf 85771907383428) (lf 12027736546106405347334) (lf 8188035132) (lf 85771907383428)) (node (lf 10847144912193109417990) (lf 44535388905489) (lf 85771570872336) (lf 10847144912193109417990)) (node (lf 62125695639569) (lf 14832853149) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 11074183301) (lf 8523341879) (lf 15906472108) (lf 11074183301)) (node (lf 120407060603027) (lf 7969930299079227113608) (lf 141304358772929) (lf 120407060603027)) (node (lf 6789194545579406164104) (lf 123709085556881) (lf 123155772080156) (lf 6789194545579406164104)) (node (lf 8855234388183685070992) (lf 8523604059) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 40134926016521) (lf 106115691389105) (lf 140203773452495) (lf 40134926016521)) (node (lf 2214830097) (lf 7315628109) (lf 3227943) (lf 2214830097)) (node (lf 7315234853) (lf 47834259308566) (lf 139654083887216) (lf 7315234853)) (node (lf 30239925518358) (lf 53332622934048) (lf 30239925518358) (lf 30239925518358))) (node (node (lf 7674638247921714299016) (lf 42336097181701) (lf 9445818463007429755056) (lf 7674638247921714299016)) (node (lf 2751766533) (lf 4058707078566841466894) (lf 3195211) (lf 2751766533)) (node (lf 11879702695) (lf 6241869907) (lf 11879702695) (lf 11879702695)) (node (lf 1548349) (lf 6577225764) (lf 1548349) (lf 1548349)))) (node (node (node (lf 1409359877) (lf 69823350956091) (lf 131957033337000) (lf 1409359877)) (node (lf 47832446984211) (lf 118210990497927) (lf 69826438225983) (lf 47832446984211)) (node (lf 127005875364007) (lf 53331750363153) (lf 1490998) (lf 127005875364007)) (node (lf 106114751783081) (lf 14832738461) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 2617434119) (lf 106115691372719) (lf 62129856897071) (lf 2617434119)) (node (lf 51129237069845) (lf 745551) (lf 3162371) (lf 51129237069845)) (node (lf 8560118009301034107016) (lf 132505178546321) (lf 105565330604086) (lf 8560118009301034107016)) (node (lf 3959873587) (lf 8523604047) (lf 3959873587) (lf 3959873587))) (node (node (lf 110512261111941) (lf 106115557171361) (lf 1974385) (lf 110512261111941)) (node (lf 6509830161) (lf 14027432077) (lf 3244331) (lf 6509830161)) (node (lf 15906349229) (lf 122060287959238) (lf 15906349229) (lf 15906349229)) (node (lf 855785096552431766) (lf 123710025212065) (lf 855785096552431766) (lf 855785096552431766))) (node (node (lf 1204243) (lf 112713432342661) (lf 811091) (lf 1204243)) (node (lf 95119098552453) (lf 14966972615) (lf 3178833) (lf 95119098552453)) (node (lf 16040583343) (lf 122060556427418) (lf 16040583343) (lf 16040583343)) (node (lf 499771) (lf 61029808136231) (lf 499771) (lf 499771)))) (node (node (node (lf 4630683653) (lf 4362592303) (lf 7584194637) (lf 4630683653)) (node (lf 47832446984199) (lf 1035941177416278150) (lf 69826371108926) (lf 47832446984199)) (node (lf 26940786663461) (lf 123709085573321) (lf 1835104) (lf 26940786663461)) (node (lf 106114751766697) (lf 53332690001999) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 10134560903) (lf 140200551833775) (lf 69826438291503) (lf 10134560903)) (node (lf 8117288054694580748428) (lf 1794255) (lf 3252619) (lf 8117288054694580748428)) (node (lf 1532077) (lf 5839151123) (lf 131953610063926) (lf 1532077)) (node (lf 4026941460) (lf 140202833862871) (lf 4026941460) (lf 4026941460))) (node (node (lf 86321394720901) (lf 7121298999747529801888) (lf 62129789599792) (lf 86321394720901)) (node (lf 106113677893777) (lf 5436465223) (lf 3211569) (lf 106113677893777)) (node (lf 4228259887) (lf 122060220711062) (lf 4228259887) (lf 4228259887)) (node (lf 104465886920854) (lf 9445746397716005191840) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 10403111059) (lf 47834058006599) (lf 1040507) (lf 10403111059)) (node (lf 56628003282983) (lf 8781650092566125265038) (lf 3318163) (lf 56628003282983)) (node (lf 62125695688745) (lf 6241869853) (lf 62125695688745) (lf 62125695688745)) (node (lf 532541) (lf 60480052314150) (lf 532541) (lf 532541))))) (node (node (node (node (lf 155655) (lf 4094009373) (lf 1071984270166769830) (lf 155655)) (node (lf 1243008891726479364) (lf 56630687948871) (lf 7315628093) (lf 1243008891726479364)) (node (lf 56628540137479) (lf 53331750412305) (lf 3187075) (lf 56628540137479)) (node (lf 35737416605713) (lf 12839366271999406604316) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 13221568645) (lf 8523341883) (lf 132507057627309) (lf 13221568645)) (node (lf 1269787) (lf 43985364631560) (lf 140203706269886) (lf 1269787)) (node (lf 26391030824968) (lf 132505178579145) (lf 100066027552796) (lf 26391030824968)) (node (lf 132504104607913) (lf 8523620447) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 13356032135) (lf 35738154827808) (lf 132507192058063) (lf 13356032135)) (node (lf 6375858199) (lf 7315529805) (lf 3178773) (lf 6375858199)) (node (lf 4094042157) (lf 52232641470487) (lf 139652339056726) (lf 4094042157)) (node (lf 34638307581975) (lf 1843297) (lf 34638307581975) (lf 34638307581975))) (node (node (lf 113261375774854) (lf 9445602263833815416992) (lf 9445818464107210014896) (lf 113261375774854)) (node (lf 3020234789) (lf 5302181903) (lf 3227975) (lf 3020234789)) (node (lf 4228243471) (lf 123159866687688) (lf 4228243471) (lf 4228243471)) (node (lf 4501284810151336230938) (lf 7315431461) (lf 4501284810151336230938) (lf 4501284810151336230938)))) (node (node (node (lf 1204359) (lf 1564735) (lf 128108608430249) (lf 1204359)) (node (lf 1237015) (lf 118211393167559) (lf 67077457805372) (lf 1237015)) (node (lf 100617059377319) (lf 62128917192781) (lf 123154966773776) (lf 100617059377319)) (node (lf 91880723694654925561987088) (lf 15101305037) (lf 91880723694654925561987088) (lf 91880723694654925561987088))) (node (node (lf 1543577607) (lf 8523341871) (lf 1957999) (lf 1543577607)) (node (lf 102265051635858) (lf 8560262138234951729288) (lf 141303419248833) (lf 102265051635858)) (node (lf 8560118009301034123428) (lf 132505178579089) (lf 126454307012636) (lf 8560118009301034123428)) (node (lf 450611) (lf 69825364418639) (lf 450611) (lf 450611))) (node (node (lf 9740061023700435124228) (lf 106115691389089) (lf 140203773452463) (lf 9740061023700435124228)) (node (lf 4362346525) (lf 3984911095072614285324) (lf 3309863) (lf 4362346525)) (node (lf 7315365933) (lf 51682885550102) (lf 7315365933) (lf 7315365933)) (node (lf 34088551759894) (lf 436900847076114464) (lf 34088551759894) (lf 34088551759894))) (node (node (lf 7674638256168252850316) (lf 4899512325) (lf 1007715) (lf 7674638256168252850316)) (node (lf 3020201989) (lf 14027448519) (lf 3244363) (lf 3020201989)) (node (lf 16040468655) (lf 4501428942933745877018) (lf 16040468655) (lf 16040468655)) (node (lf 4362575931) (lf 7248314404) (lf 4362575931) (lf 4362575931)))) (node (node (node (lf 2483101701) (lf 35738356211759) (lf 1941613) (lf 2483101701)) (node (lf 3691175943) (lf 127007083520135) (lf 69827176546398) (lf 3691175943)) (node (lf 127005875298439) (lf 62127843385361) (lf 1572928) (lf 127005875298439)) (node (lf 97318524493969) (lf 1826911) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 4764917767) (lf 140200686117047) (lf 69826572574799) (lf 4764917767)) (node (lf 33537319477269) (lf 181425459019852) (lf 3187075) (lf 33537319477269)) (node (lf 385069) (lf 132506252353681) (lf 109963377180726) (lf 385069)) (node (lf 3691405331) (lf 123710025195735) (lf 3691405331) (lf 3691405331))) (node (node (lf 110512261177481) (lf 106115557105825) (lf 62129856946225) (lf 110512261177481)) (node (lf 6510092321) (lf 15906611405) (lf 3309867) (lf 6510092321)) (node (lf 8707709976289488437388) (lf 999917878962077846) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 104465954168998) (lf 141302345490649) (lf 104465954168998) (lf 104465954168998))) (node (node (lf 1543675923) (lf 13490495621) (lf 811059) (lf 1543675923)) (node (lf 11544076420) (lf 16040714439) (lf 3162451) (lf 11544076420)) (node (lf 16040452239) (lf 1810525) (lf 16040452239) (lf 16040452239)) (node (lf 4094124061) (lf 60480052543558) (lf 4094124061) (lf 4094124061)))) (node (node (node (lf 4630814725) (lf 69823350956079) (lf 7584194605) (lf 4630814725)) (node (lf 118209782145171) (lf 1035945575865442438) (lf 140754603065566) (lf 118209782145171)) (node (lf 26940786663433) (lf 132505178595529) (lf 1884262) (lf 26940786663433)) (node (lf 97318390276241) (lf 69825498701911) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 13355786375) (lf 1581121) (lf 13503521126143398363182) (lf 13355786375)) (node (lf 8117414157133615890572) (lf 14631420108) (lf 3293443) (lf 8117414157133615890572)) (node (lf 1532079) (lf 6107586579) (lf 139650191573046) (lf 1532079)) (node (lf 3355738132) (lf 140202833862863) (lf 3355738132) (lf 3355738132))) (node (node (lf 95118293082253) (lf 9445602264933595545776) (lf 62129655382064) (lf 95118293082253)) (node (lf 123708011454621) (lf 6376005711) (lf 3244337) (lf 123708011454621)) (node (lf 7449485359) (lf 15101272279) (lf 7449485359) (lf 7449485359)) (node (lf 106115288719529) (lf 9445746397716005126304) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 84672462880915) (lf 56630151028807) (lf 1007707) (lf 84672462880915)) (node (lf 30239321546759) (lf 1712209) (lf 3211631) (lf 30239321546759)) (node (lf 35737416622097) (lf 6510321741) (lf 35737416622097) (lf 35737416622097)) (node (lf 4362575917) (lf 128108608413863) (lf 4362575917) (lf 4362575917))))) (node (node (node (node (lf 141838207991812) (lf 106115557187741) (lf 127558852591782) (lf 141838207991812)) (node (lf 10537312403) (lf 56630687883271) (lf 8188166236) (lf 10537312403)) (node (lf 10846928735012546469894) (lf 53331750395977) (lf 3219847) (lf 10846928735012546469894)) (node (lf 62126769446957) (lf 15101305051) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 10000375941) (lf 4228309039) (lf 16108069068) (lf 10000375941)) (node (lf 3959660571) (lf 43985364615176) (lf 141304358904033) (lf 3959660571)) (node (lf 101716168319113) (lf 114912724066449) (lf 105563585773596) (lf 101716168319113)) (node (lf 132503030800529) (lf 69825364451415) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 40134925950983) (lf 106115691421873) (lf 140203907735759) (lf 40134925950983)) (node (lf 423355958903881742) (lf 6241755205) (lf 3227925) (lf 423355958903881742)) (node (lf 7315267629) (lf 51682885648454) (lf 131956831289446) (lf 7315267629)) (node (lf 34088551858214) (lf 53332690051105) (lf 34088551858214) (lf 34088551858214))) (node (node (lf 26940249612297) (lf 1613893) (lf 9445818464107209818288) (lf 26940249612297)) (node (lf 2751766533) (lf 7449862223) (lf 3293511) (lf 2751766533)) (node (lf 7449600047) (lf 1794139) (lf 7449600047) (lf 7449600047)) (node (lf 12685107355) (lf 7248560196) (lf 12685107355) (lf 12685107355)))) (node (node (node (lf 9798992004) (lf 35738356244535) (lf 132506789159081) (lf 9798992004)) (node (lf 3691175955) (lf 127007486189767) (lf 7248511036) (lf 3691175955)) (node (lf 100616656707719) (lf 53331750395921) (lf 1277980) (lf 100616656707719)) (node (lf 91882494582086001678942224) (lf 15101304989) (lf 91882494582086001678942224) (lf 91882494582086001678942224))) (node (node (lf 2617319431) (lf 106115691405495) (lf 69826572574823) (lf 2617319431)) (node (lf 119857237680274) (lf 8560262142083443769480) (lf 141304291786944) (lf 119857237680274)) (node (lf 8560081976655523119240) (lf 132506252353737) (lf 139648446742556) (lf 8560081976655523119240)) (node (lf 483379) (lf 6376054863) (lf 483379) (lf 483379))) (node (node (lf 110512261111943) (lf 106115691323553) (lf 1080995317645164718) (lf 110512261111943)) (node (lf 6509830173) (lf 14027432133) (lf 3162411) (lf 6509830173)) (node (lf 12685025453) (lf 119311441649815) (lf 12685025453) (lf 12685025453)) (node (lf 105015777091735) (lf 53332622835744) (lf 105015777091735) (lf 105015777091735))) (node (node (lf 7674638256168252850312) (lf 1459208065542299652) (lf 1007699) (lf 7674638256168252850312)) (node (lf 368677) (lf 16040730831) (lf 3293515) (lf 368677)) (node (lf 12819226791) (lf 14967087323) (lf 12819226791) (lf 12819226791)) (node (lf 4362575931) (lf 1892455) (lf 4362575931) (lf 4362575931)))) (node (node (node (lf 4630585349) (lf 4362592311) (lf 925805) (lf 4630585349)) (node (lf 5838659591) (lf 127008023109831) (lf 69827176546366) (lf 5838659591)) (node (lf 1035923583082487942) (lf 62128917192721) (lf 1638472) (lf 1035923583082487942)) (node (lf 106114751783057) (lf 53332690034775) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 4765048839) (lf 140200686117039) (lf 69826572574767) (lf 4765048839)) (node (lf 51129505521685) (lf 1695949) (lf 3195139) (lf 51129505521685)) (node (lf 163831125229612) (lf 8855446076609906966728) (lf 123157516910646) (lf 163831125229612)) (node (lf 4093943829) (lf 140202833862875) (lf 4093943829) (lf 4093943829))) (node (node (lf 756683911430455428) (lf 106115288670369) (lf 62129789829200) (lf 756683911430455428)) (node (lf 35736342732817) (lf 8707854109071898083468) (lf 3326251) (lf 35736342732817)) (node (lf 1433647) (lf 122060287959190) (lf 1433647) (lf 1433647)) (node (lf 104465954168982) (lf 9445746397716005191888) (lf 104465954168982) (lf 104465954168982))) (node (node (lf 5570207763) (lf 13758931077) (lf 679987) (lf 5570207763)) (node (lf 1368103) (lf 13893165199) (lf 3178845) (lf 1368103)) (node (lf 1450033) (lf 6510321755) (lf 1450033) (lf 1450033)) (node (lf 4362575917) (lf 60480052543526) (lf 4362575917) (lf 4362575917)))) (node (node (node (lf 9463472261) (lf 8523358271) (lf 893005) (lf 9463472261)) (node (lf 118209782145159) (lf 1646665) (lf 140754603065534) (lf 118209782145159)) (node (lf 26391030841380) (lf 132506252353743) (lf 1966192) (lf 26391030841380)) (node (lf 106114751766673) (lf 6510338135) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 13355835527) (lf 35738289143856) (lf 13503584177088541343790) (lf 13355835527)) (node (lf 4228128795) (lf 1679437) (lf 3326211) (lf 4228128795)) (node (lf 12483674284) (lf 1522266157846519826) (lf 123158187999296) (lf 12483674284)) (node (lf 4026826772) (lf 140202699612375) (lf 4026826772) (lf 4026826772))) (node (node (lf 112710479126669) (lf 9445602264933595545760) (lf 132507192107241) (lf 112710479126669)) (node (lf 123708011454609) (lf 7449747535) (lf 3227973) (lf 123708011454609)) (node (lf 4228243495) (lf 14564384969) (lf 4228243495) (lf 4228243495)) (node (lf 12416630952) (lf 9445746397715736690848) (lf 12416630952) (lf 12416630952))) (node (node (lf 1220629) (lf 56630687899719) (lf 1007675) (lf 1220629)) (node (lf 56628540153895) (lf 53331750412361) (lf 3309935) (lf 56628540153895)) (node (lf 62126769446959) (lf 53332555702301) (lf 62126769446959) (lf 62126769446959)) (node (lf 4362575901) (lf 131407143297191) (lf 4362575901) (lf 4362575901))))) (node (node (node (node (lf 1106053) (lf 106115557073053) (lf 132506789404873) (lf 1106053)) (node (lf 10537312389) (lf 12027664488512367419398) (lf 8188166204) (lf 10537312389)) (node (lf 10847144907794660253702) (lf 62127843418185) (lf 1179664) (lf 10847144907794660253702)) (node (lf 62126769446953) (lf 123709890977949) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 11074117765) (lf 69823216672815) (lf 16108069036) (lf 11074117765)) (node (lf 6107144219) (lf 8560262142083443769540) (lf 141304358904001) (lf 6107144219)) (node (lf 128105521160329) (lf 132506252353741) (lf 109961632350236) (lf 128105521160329)) (node (lf 132504104607889) (lf 6376087639) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 40134925950981) (lf 141300197744829) (lf 140203907735727) (lf 40134925950981)) (node (lf 1318945) (lf 7315497029) (lf 3211559) (lf 1318945)) (node (lf 4094009381) (lf 51682885648406) (lf 139653412798566) (lf 4094009381)) (node (lf 34088551858198) (lf 53332622934096) (lf 34088551858198) (lf 34088551858198))) (node (node (lf 6493974569610265067656) (lf 5167980613) (lf 9445818464106941382832) (lf 6493974569610265067656)) (node (lf 335909) (lf 7449731087) (lf 3162443) (lf 335909)) (node (lf 4058562945784431820814) (lf 6376104027) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 104466222637210) (lf 7248560164) (lf 104466222637210) (lf 104466222637210)))) (node (node (node (lf 1089541) (lf 4362592315) (lf 131957033582760) (lf 1089541)) (node (lf 5838659603) (lf 127008023060679) (lf 2089087) (lf 5838659603)) (node (lf 127005875314855) (lf 62128917192777) (lf 1376296) (lf 127005875314855)) (node (lf 91882494649641645491191824) (lf 123709890863261) (lf 91882494649641645491191824) (lf 91882494649641645491191824))) (node (node (lf 4764803079) (lf 140200686117051) (lf 62129856897103) (lf 4764803079)) (node (lf 119859250946194) (lf 8560262142083443753096) (lf 141303352131776) (lf 119859250946194)) (node (lf 8560118009301034123400) (lf 123709085524113) (lf 139649252048936) (lf 8560118009301034123400)) (node (lf 417811) (lf 8523604055) (lf 417811) (lf 417811))) (node (node (lf 92918464454789) (lf 141300197744817) (lf 1144045712428351662) (lf 92918464454789)) (node (lf 4362346513) (lf 15906513101) (lf 3195179) (lf 4362346513)) (node (lf 15906250925) (lf 122609976533143) (lf 15906250925) (lf 15906250925)) (node (lf 105015642742935) (lf 53332488618016) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 7674638256168252833928) (lf 13758963909) (lf 1007667) (lf 7674638256168252833928)) (node (lf 303109) (lf 14027448463) (lf 3342667) (lf 303109)) (node (lf 16040452263) (lf 14967070875) (lf 16040452263) (lf 16040452263)) (node (lf 4094124061) (lf 61029808365607) (lf 4094124061) (lf 4094124061)))) (node (node (node (lf 2483200005) (lf 69823350956087) (lf 7584194637) (lf 2483200005)) (node (lf 5838921751) (lf 127008023044231) (lf 69827176415294) (lf 5838921751)) (node (lf 1384489) (lf 101553901283135817486237712) (lf 1753174) (lf 1384489)) (node (lf 132504104607919) (lf 6510338139) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 9597689991) (lf 140200551866551) (lf 69826438291535) (lf 9597689991)) (node (lf 51131384569877) (lf 1794253) (lf 3227907) (lf 51131384569877)) (node (lf 1433773) (lf 6107619411) (lf 126456051843126) (lf 1433773)) (node (lf 4026941476) (lf 123710025162959) (lf 4026941476) (lf 4026941476))) (node (node (lf 42333143965709) (lf 141300197695649) (lf 62129789829168) (lf 42333143965709)) (node (lf 53330676293661) (lf 1695823) (lf 3178801) (lf 53330676293661)) (node (lf 3288719399) (lf 118761685827734) (lf 3288719399) (lf 3288719399)) (node (lf 101167352037526) (lf 8302034753247350751392) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 10134659219) (lf 1630279) (lf 67076786634802) (lf 10134659219)) (node (lf 30239724216359) (lf 16040714383) (lf 3342685) (lf 30239724216359)) (node (lf 35737416622121) (lf 53332555816989) (lf 35737416622121) (lf 35737416622121)) (node (lf 4362575901) (lf 56631426072614) (lf 4362575901) (lf 4362575901)))) (node (node (node (lf 10000343173) (lf 4228341815) (lf 892973) (lf 10000343173)) (node (lf 100065692762246) (lf 44535120453641) (lf 140754602934462) (lf 100065692762246)) (node (lf 22542538801160) (lf 123709085573265) (lf 2080894) (lf 22542538801160)) (node (lf 132504104607917) (lf 69825498701903) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 11208417415) (lf 35738289143840) (lf 13503584176538181550126) (lf 11208417415)) (node (lf 6375612439) (lf 5436448837) (lf 3350935) (lf 6375612439)) (node (lf 1417261) (lf 120960776175764) (lf 126456722931776) (lf 1417261)) (node (lf 1499191) (lf 140202699579599) (lf 1499191) (lf 1499191))) (node (node (lf 1140973575) (lf 9445602264933595480224) (lf 141303419314353) (lf 1140973575)) (node (lf 105563922071696) (lf 6375989319) (lf 3293509) (lf 105563922071696)) (node (lf 3154436111) (lf 123709622509769) (lf 3154436111) (lf 3154436111)) (node (lf 12886417576) (lf 9445746396616225063072) (lf 12886417576) (lf 12886417576))) (node (node (lf 1946329107) (lf 47833655336967) (lf 8523833435) (lf 1946329107)) (node (lf 56627600613383) (lf 62127843434569) (lf 3342703) (lf 56627600613383)) (node (lf 35737416605737) (lf 6510321693) (lf 35737416605737) (lf 35737416605737)) (node (lf 499757) (lf 130857454854342) (lf 499757) (lf 499757))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x152e0658215047d 0x125a2a6c27d0689 0x1546114854f88f2 0x8be11782350279) (w 0xd422a9c46d092d 0x11cc0e44555877e 0x9f41a5455787ee 0x156e1d185508ab3)) (q (w 0x12522aec37b0791 0x794057455f885a 0xd1a057c0b90176 0x6ac0e341e588ea) (w 0x12222b1c0970ac3 0xa2c1a9456588f2 0xf841f94353876e 0x15a628284e88acf))) (q (q (w 0x144a2b5c4410939 0x15b6288850f03b6 0x143c147810f0809 0x144428d85170a2a) (w 0x146c28a850f0816 0x15c614783568adf 0xd142b9c46d0925 0x15de0cc813c8aeb)) (q (w 0x57e0b1815f0389 0x6ea0b1c26f067d 0x13e427645798356 0x15ee09a82b309a6) (w 0xb8e17182e70ae9 0x1352173c2910019 0xfa226ac135097e 0xb34156457588e6)))) (q (q (q (w 0x21419f42ab8556 0x742166c26f0722 0x8dc09e457d8216 0x134e2698134846f) (w 0x75a2bfc2f3089d 0x2a41b84581821e 0xdfc10084888153 0x16161c881628b07)) (q (w 0x15a6159856909f5 0x12428345878876 0x134428084b68093 0xdec1e34589800a) (w 0x16360d581b68b17 0xd122c7c46b07cd 0x6ac0e245918736 0x165607383e88b27))) (q (q (w 0x47225ec4bf0979 0x8b412e44bf81ce 0x119c0a784608b2f 0x90a2ccc4610852) (w 0x106c243459b83f2 0x167e18a83cc8b3b 0x12de25c84b70009 0x5b60b6816904b5)) (q (w 0x118c23382cf0851 0x168626a84fe8973 0x4d22d1c2c70909 0x134409a45898b12) (w 0x169610584a289a3 0xaca2d3c46b07c9 0x11bc24b44eb89d6 0x12cc25880048b53))))) (q (q (q (q (w 0x12ce119849c8963 0x72a2d5c08b0695 0x8442d045ad842a 0x124c24b81650876) (w 0x16c60d581c88b5f 0x1aa2d9c4750691 0x11bc24445b580b6 0x6e22dcc1b90b6f)) (q (w 0x8542c945bb88de 0x16fe06683c88b7b 0x121a2e0c4150909 0xd122e1c41b03fe) (w 0x99419f45c588da 0xebc10e84968b8f 0x6ec23983e68b93 0x119c16784628b97))) (q (q (w 0x173623883f2859f 0x10b424945cf8692 0x294053857a8ba3 0x2400380a0814b) (w 0x5ac0a681a8814f 0xd420a6c26104ba 0xecc1a8416b876e 0x174e04d83568353)) (q (w 0x175611983b9093d 0x175e10282070279 0x75a2ecc3e107e9 0x15ea2edc0410086) (w 0xfda2eec4370872 0xebc2a845df88e2 0x98c11885d68bc3 0x175c2cb45e384c2)))) (q (q (q (w 0x178c0cf8197027a 0x179623583f28b2f 0x122a2f3c32107bd 0x11e4249448b883e) (w 0x122e101848a8bd3 0x17ae18e83b707b9 0xe1e1d9838707b1 0x153a2f6c415090d)) (q (w 0xfec0eb45ef8416 0x67c09e43fb86ae 0x974131822d0462 0x101613b84048be3) (w 0x4f22f9c5df0691 0x8cc0e945f5845a 0x17e61ad83548bef 0x153a2eac4a90ba9))) (q (q (w 0x12f400245fb875e 0x7a4105825c897b 0x44e08981d68bfb 0x8da2ffc27d07f1) (w 0x5bc0e942378472 0x180e1dc83548c03 0x116a302c42b0945 0xf841fb43138626)) (q (w 0xab2304c27d0c0f 0x822305c32d080e 0x1722104c1370276 0x11e424a45c988f2) (w 0xa4e149860a8c1b 0xd4a305c20b093d 0x25c2d6435386be 0xb8e1d582e28b5b)))))) (q (q (q (q (q (w 0x122dfc37f0b7d 0x12d400244bb8976 0x12d62668134800b 0xaca09ac4cf0269) (w 0x13a415944cd89ce 0x139e27682b2899f 0xcf2159c4ef0565 0x140c25a433d89e6)) (q (w 0x133628184cc896b 0x1219ec5030679 0x141409a40058a0a 0x133e28284ce826b) (w 0x1322262c5010989 0x140426e44c98a02 0x138e28084e289bb 0x139226fc4f909bd))) (q (q (w 0x13e425d44e589f2 0x139e27c84e68977 0x158a274c0e70b95 0x39c1f544ed842a) (w 0x39c2ba81b689df 0x85404b81c689e7 0x14060d581b889f3 0x8fa281c23703a9)) (q (w 0x12da0fbc1f7043a 0xd1c1a5833904fe 0x15c18482ca8a0b 0xc2620e838104ce) (w 0xeb61d683a709cd 0x14ca2bac31d07a9 0x7f42a545cb842a 0x184607381b68c1f)))) (q (q (q (w 0x9740ca819d0be9 0x11bc308419d84c6 0x11ac24245f58bda 0xc3c152461387ce) (w 0x3e407f8588854b 0xc0418582b281f3 0x18561cb83c881ff 0x61c121437786ee)) (q (w 0x18660d981c68c2f 0x126230dc475038d 0x155224cc2290746 0x11bc0e245558516) (w 0x187e18583ce8c3b 0x14aa310c223092d 0xf92293c527051e 0x11e42f64623882a))) (q (q (w 0x189e0d884768c4b 0x7cc314c47d0911 0x5640ad84948c57 0x5640ab861d0c5b) (w 0x18be25a84d68c3b 0x641f54631831e 0xc5c26684f08c67 0x13c61478350862f)) (q (w 0x6413684bd09c1 0x18de1ae83548c6b 0x18a231cc1430919 0xcc1fb463b83da) (w 0x56c0ab85d88c7b 0x18fe1f083e68bb3 0x18f2320c2e507e5 0x1104233463d8062))))) (q (q (q (q (w 0x18ce07486328c87 0x191616282c907d5 0xcf61b480750679 0xda61088481092d) (w 0x121a323c3e10c79 0x8fa324c41f0286 0x169c243464b8422 0x7b4107823e8b4f)) (q (w 0x107c2c786488c9b 0x18e60a286388c93 0x127c2518441095d 0x19461ae85708c9f) (w 0x153a329c3a30a9d 0x86412046558726 0x196624084948caf 0x127227fc4ff0875))) (q (q (w 0x7b4325465b845e 0x5dc0bf84d28c97 0x5fe031806882ef 0x1976148809d06ad) (w 0x127a1b4c3690af5 0x196a32fc4a7045e 0xfa232dc4a7033e 0x1074242466187c2)) (q (w 0x101c22082ce8cc7 0x199625384410cb6 0xab2278c35d09e1 0x105422d4667851e) (w 0x19ae17984a28cd3 0xf22186c30d079d 0x65c09e466d86fe 0xa2c15d466f833e)))) (q (q (q (w 0xafe15f83e48ce3 0x12121f2c271055d 0x8c153467388f6 0x5c422642ad855a) (w 0x19de01c82a88ceb 0x166233cc2c504d9 0x17405d4599888a 0x19f6223849c8cf7)) (q (w 0x190232bc17b0cad 0x712320c3e104f6 0x72233fc2130202 0xb641f946818206) (w 0x13ec21e468385ba 0x1a1e1d083cc8d0b 0x121a344c3bd06a1 0x22c0e8468b83f2))) (q (q (w 0x1a3e21685e88d1b 0x169a178c2f10535 0x110432d4691882a 0x1a4e0fc86908cb7) (w 0x10c0b783fd0229 0x1a5e18783cc8d2b 0x1a66217827b07e5 0xf322efc5df0a99)) (q (w 0x1a76069869b873a 0x4520b8c1710c01 0xb8c1744601807e 0xba6219827905c7) (w 0x127a311c3e10c45 0x5a408a469f846e 0xcb4234416983a2 0x7ec31c82428d43))))))) (q (q (q (q (q (q (w 0xf5412b83d68d47 0x17d212bc3b70632 0x3442cf46a583f2 0xcb41af83d48b3f) (w 0x21c139833e8d4f 0x1aae220849a8d53 0x1114356c3bb0941 0x1abe1ce83c8888b)) (q (w 0xfca358c2010371 0xe341ec46b38856 0xd4402083548d6b 0x85406982408083) (w 0x126c33a849e8d6f 0x1ac60d586b08ceb 0x6da2cec1fb0b39 0x17403746b983f2))) (q (q (w 0x1af614c83508d77 0xaba35fc20b03b1 0x58421e46c1865a 0x7de06581f6887b) (w 0x1662361c1f9047d 0x166625282b5063a 0x1622362c1e50391 0x19fc0e4820d00e6)) (q (w 0x6442bb46c7838a 0xb241b382b28323 0x884113857a8aef 0xfdc0b081048d93) (w 0xb1415046cb87e6 0xc1e20c8307090a 0x15da0f2c1e5038d 0x6e42438017097a)))) (q (q (q (w 0x4a22bbc1b70912 0x4a200ec027003a 0x160a013c029003e 0x7fc244402988f2) (w 0xc4406883cc8b07 0x1b3e0a4848c8d9b 0x1b460b982f70899 0x1b3e0ff86cf036d)) (q (w 0x2640e480350691 0x7f4065823e8da7 0x1b5e20a86128dab 0xd1a36cc393068d) (w 0xb1c15045738ae6 0x10ac1c984a08db7 0x11e41cd85d08dbb 0x11e41cd84928dbf))) (q (q (w 0x129c22084b88dc3 0x4c607881308dc7 0xf722e3c07d0b8d 0x33c32b46e58666) (w 0x95e1af82568caf 0x1922331c2c10cc5 0xeac17446498282 0x1dc1ab42e985fe)) (q (w 0x1ba607385788dcf 0x14522cac3e10b29 0xeec24d40498092 0x1cc31e85888dd7) (w 0x6ec0db815903c2 0x6ac2c981c9023a 0x50c0db46ed81fa 0x3f40d586ed023a))))) (q (q (q (q (w 0x1bb400881ba8ddb 0xf8407e811f0356 0x137413646ed81ce 0xfca378c4eb0ddf) (w 0x1bd61f086f384fa 0x1bde196836107a9 0xd841c680db07bd 0xd2237cc4ab065a)) (q (w 0x6cc0e446fb84fa 0xe742a141b38122 0xe7434b45438746 0x1bfe1bf848c8dfb) (w 0x18fa225c44b0805 0x150c1e44701882a 0x1c0e2c785ec8a87 0x142606680d10a11))) (q (q (w 0x1c160ab816108b1 0x124a383c28f0351 0x15ea23fc47f074a 0x15ea384c3a50756) (w 0x132c083470b85fa 0x34c11f470d8976 0x15ea388c21d0e1f 0x4120c1c3170306)) (q (w 0x1162082c4d10992 0x35c3364713861e 0x1c5e06c825e8e2b 0x82c11985630a21) (w 0x40411385928e33 0x1c7604d83548e37 0xe0a38fc0e70375 0x97a390c4cd09ea)))) (q (q (q (w 0x11520a7c151029e 0x1c8e219849305b6 0x6da392c1b507d5 0x56c21d472781da) (w 0x1cae11b84a28e53 0x9cc19f801f0551 0x1cbe07381228e5b 0x10e200804307fd)) (q (w 0xa2627584e30511 0x157a271c0fd0b25 0xea42ee455f88f2 0x15ea398c4950a9e) (w 0x18040ea47338836 0x3d40e9460183a6 0x1cde06e83de8e6b 0x16aa39cc4790909))) (q (q (w 0x115a2d5c1d904ee 0x8a40e3473b882a 0x1cfe04883468e7b 0x8f23a0c5a90389) (w 0x52c1f3474383f2 0x6bc07c4745828e 0x10435e4747835a 0x177e13e85de8e93)) (q (w 0xa1614280990be5 0x15ea2f9c20b0d19 0x39c31f468d8862 0x11e4243474b882a) (w 0x1d3e25d84ca8e9b 0x1bca3a8c3750bb9 0xa623a9c54d08e2 0x6b40db403d807a)))))) (q (q (q (q (q (w 0xe7c21b84928eab 0xcdc1d283448eaf 0x84432c475984fa 0x11ec1b384848cb3) (w 0x11f40f884868eb7 0x1d7e0a1857a8ebb 0x1d860fd81850479 0x1d8e22c814508a9)) (q (w 0x11523b2c135098d 0x1d9e20c84850582 0x1da616d82df0541 0x134a3b2c765020d) (w 0x15423b5c21b0422 0x11ac1fa476d8726 0x1dc61ba857a8edf 0x12da186c37b0619))) (q (q (w 0x130c04147738132 0x1b12258c4b10eeb 0x40c1424777812e 0x5740b283f4850b) (w 0x164c08c81b68ef3 0xc0c2bd477b847a 0x52c22d46578cae 0x1dfe18783c68efb)) (q (w 0xeac1a282e10bd1 0x1e0e20f84868f03 0x47c09181570211 0x1e1e01a811e8f0b) (w 0x1e0a3c4c47d090d 0xcb4153478b83f6 0x7b43c4478d880e 0x8b4118813c8f13)))) (q (q (q (w 0x48a3c8c1d50f1f 0x11523c9c011002e 0x1882170c2d905c2 0x51409146218902) (w 0x12040f084968f2b 0x1d560f887548f2f 0x1e66107821909a1 0x1e1a3cdc46f0909)) (q (w 0xac08f402f805e 0xbe01783490062 0xfe23c3c0910691 0x8cc24f479d8bba) (w 0x186604886188f3f 0x2de05b80b5047d 0x115421f817908b5 0x11f623e86268f43))) (q (q (w 0x1832313c21309a5 0x1b923d1c16102ba 0x6ac36946e581ba 0x98c0cc822e8f4b) (w 0xac151419984ba 0x15e02b82ca8057 0x976117819104c1 0x1232131c63d0d95)) (q (w 0x11bc0db42cb83f2 0xfae20a83ea8c7b 0x664102820704b9 0x17642bd41998952) (w 0x976179849a840b 0x1e9e196840d08cd 0x902393c1f50e4d 0x41a3d4c21302fa))))) (q (q (q (q (w 0x5240db47ab82ba 0x1254394823c8f5b 0x165e25585968f5f 0x115a3d8c62d0479) (w 0xb0415047b3886a 0xc8413882a88583 0x18161c986048f6b 0x17923dbc2c30541)) (q (w 0x36412c47b9885a 0x1ece31687b284b3 0x10c43ddc10107e9 0x1cce20c87328f7b) (w 0x12e23dfc1610929 0x81e2eb8207088e 0x100a223c21b0f61 0xc9c1ef44b98856))) (q (q (w 0x1f0619184688f63 0x16220ccc0db0331 0x9dc25c45898206 0x66c0c9813c8f87) (w 0x66e10686268327 0x5b60e9816d0c01 0x4ba221c4430805 0xa3420146278322)) (q (w 0x110e14684428f8b 0x4223e1c0f50f85 0x10bc346474f8e9e 0x1f1e07181b68d1b) (w 0x110a383c35f0e0d 0x36c2cb4443880e 0x167e1d1859e8b2f 0x10fa103c4a7040d)))) (q (q (q (w 0x5f426a443f8b42 0x10142c84185830a 0x164611b81d2880b 0x1e12016c02d0211) (w 0x21c05d40e581ca 0x16ac20140bb80b2 0x154c249820b0856 0x100e1cd840508da)) (q (w 0x15ca0d6c1ad0371 0xd41a544058f86 0x14122a9c0990392 0x6da04ac4b7012a) (w 0x1cfa2b9c4b1002e 0x171c0de45ab8672 0x135427f45c789e6 0x1cfe0d5861089ff))) (q (q (w 0x18d60de81af0c69 0x154c3c2c2250ec9 0x1f0e23883448aa7 0x13ba3e4c1570c61) (w 0xed435547cb84ca 0x3a413583e88f9b 0xc9e193846481d3 0xfa61c9842b0ea5)) (q (w 0x22236ec6dd0b9d 0xc841ea475380ee 0x113c23247cf86c2 0x1f4e27381768fa3) (w 0x1aba1bec37d079d 0x9bc15d46af81a6 0x1f5e04581d48fab 0x2521bec30b06f9)))))))) (q (q (q (q (q (q (q (w 0x13ca047c505011e 0x25607386110c6a 0x10ea088c1110895 0xa2221dc49302ca) (w 0xce1a283470066 0x1402144c0170961 0x2443b943478ae6 0x133c0b086848897)) (q (w 0x4d2282c6f50c12 0xce43c34573841a 0x5402584c1000a 0x9f414282a10546) (w 0x12e03f8500800b 0x74a1a3c1ab068d 0xa9a260c627045a 0x1bea313c2af0076))) (q (q (w 0x112c340461b8c36 0x8340cd84d10976 0xc6c19182ba8897 0x173c0e183f88637) (w 0x152e2a585368c6b 0x12c2340c22d03cd 0x7ac0db468580e6 0x1c3426380ef026a)) (q (w 0x71c04c8727020e 0x1dce0d585930c32 0xd423c3c3b90bf1 0xde425847d986b6) (w 0x1f0a3edc4b709d6 0x15f2341c68305b6 0xed43cf457d83b6 0xd7c14583508f87)))) (q (q (q (w 0xa541ff47dd876e 0x26c00643ff8892 0x7fc3e347df813a 0x5ec0be83168f8f) (w 0x1ee04d807a82f7 0x1c4218bc2150e1d 0x3c4094471183f2 0x1a3634684548253)) (q (w 0x177a050c0770141 0xfe421584a10726 0x1f8605f823e8bbf 0x1c82160c2c50581) (w 0xdcc24647e38592 0xf8e13283e3067e 0x6323f2c2df0af5 0xa643ec44db89b6))) (q (q (w 0xf1c06083ce8fcf 0x1fae14c83588fd3 0x179a14cc2eb0531 0x17cc2e742eb8716) (w 0x62a2e7c42d0abe 0xdd433945e78c5e 0x18be1db87d88be7 0x19ce1d9838507b1)) (q (w 0x1f9e15c83b30fcd 0x1cf23f6c4130e71 0xdcc244473d8356 0x7fc076863c8fdf) (w 0x1ecc2bd47f18b86 0xe041bc81f30406 0xc3c1ca83c683e7 0x1fce1db80408f67))))) (q (q (q (q (w 0xd223fac3b30081 0x80c243434988da 0x1cda101c4d50e66 0x17b239bc4ab0666) (w 0x11e439c872303e6 0x16dc30841f3882a 0xc141bd83ce8b6f 0x1bc17780668fef)) (q (w 0x6560ca85d685df 0x1ae23fcc1870e85 0xe2415d47fb8356 0xa540b547fd8722) (w 0x1ffe1c282ba852b 0x1ec2400c3b306a9 0x51412147b18716 0x82c2b0414b8296))) (q (q (w 0x201625286429007 0x18a403c4230f81 0x53424e417382e6 0x2260038088829b) (w 0x11a42308197089d 0x6060c0845a88c3 0x6562f181950339 0x6761c9821d0a9d)) (q (w 0x1aaa0b9c2f702e5 0x1acc25142f7894e 0x1ace06883ce8bc7 0x1c5a404c0f50c0d) (w 0x10ec24b4717834e 0xa5e14b83568877 0x19c2405c09b03ad 0xe5c2bd480d9002)))) (q (q (q (w 0x204640481d8901f 0x902044c00b0111 0xbf434342418286 0x1a0e16c86829027) (w 0x20562ce846f0f8d 0x10ec3cb81650b41 0x11e41d2847f0a9e 0x5600a826c8877)) (q (w 0xd2c1a2847104c5 0x86410784b484c7 0x44e04e811288ff 0xf4e25183d30939) (w 0x114c17283670b0d 0x8f424b849502b6 0x159423c868b0592 0xc8c157415b83f2))) (q (q (w 0xb0c2bd449784de 0x90c11f848d02b2 0x15a22c3c6a30c76 0x159424387af0592) (w 0x11e4244836708f2 0x15a6306854f05ca 0x10f6303843d0acd 0xf241e683750e15)) (q (w 0x1eac0e4455d8aba 0x11ac2f145a1838e 0x1ce413487b68bc7 0x177426982c10976) (w 0xfbc0e242698872 0x9a41a181b108fa 0x153c30c861b074a 0x9a20e2c28504fa)))))) (q (q (q (q (q (w 0x12442d5854d066e 0x9f414281c50442 0xb7413582a0838b 0xb0c36d426989ce) (w 0x12da1a1c2c10e72 0x15ec13482dd0056 0xd2c1a283370672 0x134c26887090bd2)) (q (w 0x153c0b285e88057 0xfbe118857c84d3 0x60a23ec38b0f9d 0x2140b1417b82f6) (w 0x124619688048307 0x20122bec4a50f99 0x5242c646078cb6 0x1ce230dc1ff0e9a))) (q (q (w 0x11e439982030706 0x80e26684f50566 0x133623d83670911 0x4e409d844d0e55) (w 0x2c04d87ea8273 0x13d623c85c0889b 0x159231dc3b90081 0x17a2059c0b3016a)) (q (w 0xfe205ac2dd05b6 0x6e216ec15d02ca 0xfe60d581c70bfa 0x176c0eb83fb0229) (w 0xd5c3c88137069e 0xe361c686a887f7 0x112a098c0510261 0x8cc0a6444b8cfe)))) (q (q (q (w 0x176e2538642829b 0x4a2260c10f0981 0x4a6116878f0322 0x17f620f87450e99) (w 0x1aca321c39b04d1 0x129437b4315862a 0x1ace17083448d47 0xcfa2d9c5b3038d)) (q (w 0x5c4300427584ea 0xf9602883e482e3 0x128a36dc4a90f85 0x1fb21fec35907fa) (w 0x161c1e7470b86e6 0xf1c16184848b0f 0x6540a642c386f6 0x12d20a6c4a90332))) (q (q (w 0x106c0c041958426 0x62e032818a8303 0x179a0ccc2b90ce9 0x106e22a8459028a) (w 0x181a01ec2f50079 0x168a17ac32d080e 0x1fcc15d4485858a 0x6437845a38fea)) (q (w 0x181e1ad86728bcf 0x12040d8822103c5 0xa5e14b800c83c7 0x9d2240c7b90ba1) (w 0x1e0401945d18716 0xef40cc40338736 0x1cae042800c8ce7 0xb0c3644745810e))))) (q (q (q (q (w 0x1e0623c861b0a9e 0xb9a30ec61d02cd 0x18a2054c3bd0152 0x36c35a462983e2) (w 0x1e5e1b985b68d6b 0xdcc24187cb067d 0x7240ae85888f57 0x58a2c4c1ab0ac2)) (q (w 0xcdc1b541638716 0xa3c20782ae8f5f 0xe2c2e8872d003e 0x103e139835f0642) (w 0x13060ed840b0981 0x1a841f281310851 0x12ac0ed81a3081a 0xee434f4131865a))) (q (q (w 0x1ed400f85d087cb 0xedc1d9834f0576 0x10a21a7c79106be 0x101c0b8442985a6) (w 0x12ac12986a108ca 0xa3c1564171865a 0x113c23342ad880e 0x18ba3dac32d0fba)) (q (w 0xbe22bfc44f0afe 0xf5217cc28b076e 0xbe415d83b3070a 0x1842bf84650846) (w 0x9343c782330462 0x1c2f8816d01ba 0x4c419682ad0956 0x15fc23245f186be)))) (q (q (q (w 0x8c412281510aff 0x91619684ab0f1e 0x982300c1970c01 0x1a9a0b8c4ab02e2) (w 0x12ac0a88429069e 0x914300817082a3 0xab42ea816d02a2 0x12ac1af8131065a)) (q (w 0x54412285f082a3 0xcb41af82ad0baa 0xaec169846482a3 0xd4c40083df089e) (w 0x73411882490496 0xcb41af82ad0956 0x18417c87fe82db 0x10a4169814f01ba))) (q (q (w 0x8042864061800e 0x916100874c82e3 0x2b421181e70279 0xecc06d82510576) (w 0x184353825707be 0x5b4255800908ba 0x15fc196835f02a2 0xd7c15684ab0f6a)) (q (w 0xe3c15d4061865a 0x36c1c385eb07be 0x11f43ff40ad8956 0x14ba09ec4ab07a2) (w 0x13a429041e789d2 0x79e0f38249848a 0x1742128c07d0ba1 0x79c20982d5004a))))))) (q (q (q (q (q (q (w 0xcb41af827104a2 0x4f435383b30576 0x2b4104825f0262 0x12ac030832d06be) (w 0xaea030c15102da 0xf7c1d980ad8716 0x544030825507ba 0x12ac196835f0fba)) (q (w 0x1f0c23e82ba80c3 0x12ac3ee80610772 0x4f60cf880680c3 0x1cb41e086650535) (w 0xadc1b0847d0716 0x1c19684ab056a 0x111415d415180c2 0x5b625582330f86))) (q (q (w 0xa6c00f84070d81 0xaec1c2872d067e 0x9cc1b08007065a 0x95e146878c84a3) (w 0x5a6126825502d1 0x119420987390a3d 0x1bdc1b980a702d2 0x12ac17882f307ba)) (q (w 0x4c40b68007065a 0xd84139825104ae 0x15ec05287ae800f 0x122c111822b083a) (w 0xebc23c854f0e72 0xdcc28b850d0a3e 0x94416b80070e5a 0x5b41968361071a)))) (q (q (q (w 0xf741b683de800f 0x1840a88006814b 0x107c2bd40078a3a 0x88c244838106f2) (w 0x11e43a6854f0456 0x1be428683af0402 0x5b415d851f05ae 0x147c122850c80c3)) (q (w 0x19ba053c6f90826 0x29c35082530d02 0xcb41b080a502da 0x12ac1c286f706de) (w 0x10743318056814b 0x17a42ee8381090a 0x153c1f082230bfa 0x1434283851b08f2))) (q (q (w 0xe4c05284070a3e 0xd941c286f70e6e 0xd84255816d00c2 0x15e28e85170df2) (w 0x1f743ef88010575 0x20342e9406186be 0x15a052c35f0136 0x79a02bc00700c2)) (q (w 0x76434a84650826 0x1b041fd81690496 0x15403e80770ba6 0xee439b833f001a) (w 0xe2c175826f0cba 0xcb425586f908fa 0x197202ac3ed06be 0x108c3e8406186be))))) (q (q (q (q (w 0x8b43c782310cde 0x76c02a40a7856a 0x26c30180a703aa 0x12ac1f68061001a) (w 0x146a02ac35f065a 0x36c29340a7880e 0xb4c2e9824507be 0x151c230800d0826)) (q (w 0xd7c15a832d00c2 0x12ac053813d07ca 0x1543ef835f0ae2 0x1861b0816280ab) (w 0x113a053c6f90ea6 0xfbc3d3813d0a06 0x76c0d1840d0b02 0x12ca098c2b50956))) (q (q (w 0x19940ec811502de 0xf0411980890262 0x29c37c847d00c2 0x15c15a82b700aa) (w 0x145428e84ab000e 0x1ec430382ba800f 0x6f202ac35b0bd6 0x15e0ff874d0292)) (q (w 0x18fc33082c70029 0x29e1bd87508113 0xcd2098c7110a3d 0x11bc345414985da) (w 0x58e1da849e82a3 0x184c274807d0f55 0xb440a4416981ce 0x5460a881b88293)))) (q (q (q (w 0x171a0a6c0db0299 0xa5a0b6c79701ce 0x31c34d416f8fbe 0x79e20a870283ab) (w 0xae2d782790055 0x9d2118c2010dfd 0x1402125c2bb0ffa 0x9fc1a5424d83f2)) (q (w 0x55c3b942518132 0x9560fc831684a7 0x66c04c80170975 0x6cc0db81b90e4e) (w 0x2660d585930392 0x1dea0cdc4490d59 0x95e0fc81b38356 0x10542d383e303cd))) (q (q (w 0x95e10b825683cf 0x1222138c58f0d15 0x7ac3b2427586ea 0x9e619082ba83d7) (w 0x9fe0ff87ad090d 0x9761a8825d0e91 0xf2a10bc2170d85 0x8340ca428d81a2)) (q (w 0x15541dc8674832b 0xab6401849e852f 0x1b4c25b841d09d5 0x11b423d807f0102) (w 0x8042448501091a 0xb642e242b58356 0xade10082b50912 0xb4606c81a70d75)))))) (q (q (q (q (q (w 0x60e1c8835d0305 0xf3c3f480bf0ac1 0xec14c42d3878e 0xf402d85b500ce) (w 0xf613e82628077 0xf22131c4070921 0x18b422c42d786ea 0x50431e42d9886a)) (q (w 0x7d40a582430d16 0x80c18781808297 0x18b439d41f58af6 0x13ba101c479086a) (w 0x80c39981f5090a 0x13420fac2e908f2 0x9a414f8181011e 0x7d419b83a5068a))) (q (q (w 0x57c0b34181808e 0x7d603b860282cf 0x1d619e80750ee9 0x1d7a101c0e30379) (w 0x115c3ad81e10c5a 0x17a4306874d0e46 0xad20f0c4790ece 0xadc1e3429f86fe)) (q (w 0xa7e1bf829f0732 0x9e215ac6910a39 0xd7c33342798632 0xba60768700856f) (w 0x1a8a176c35d0aa9 0x9439542f18772 0x104c1bc82d50a4a 0xbe603e874d0b72)))) (q (q (q (w 0x5fa18cc6a90e55 0x109c06f8193026e 0xbc41eb8139081e 0x104c12285410772) (w 0x7c012828f05aa 0x9bc19087dd0e5a 0x197403083190a4a 0x3d43ce413786be)) (q (w 0x88c20f81d905f2 0x14fc2a782450416 0xe4c13b828f0a82 0x1c74373807703ea) (w 0x14941008137001a 0xc8415e865d0632 0x4de1af826f00c2 0x5fe14e81f3000d))) (q (q (w 0x14bc0ed880903ad 0x151c00382010bea 0x1dc2ea829d02fe 0xd7c373828f04ee) (w 0x10540f0419380c2 0x14b400381d7885a 0x1b9c14781930a56 0xd7c030829d0306)) (q (w 0x10b429541938baa 0x7c12481e10982 0x9cc19f841500fa 0xa74003800d071a) (w 0x7842ea852c83c3 0xd7c32e800d071a 0x7d62ea851e83c3 0xd7c39681a904f1))))) (q (q (q (q (w 0x7d40bf81e08353 0x5fc0c980a482ff 0x8fc105881082ff 0x67429685470196) (w 0xa3c09b818303f2 0x26c05283b904ee 0x5fc1af871d0ba6 0xb542098150814b)) (q (w 0x7e403e800d004a 0x1840bf813704de 0xd7c32e80a50642 0x117c09c84ac826f) (w 0xf5c15780df00d2 0x12b41ec406987aa 0xcb4197813901be 0x2ac09d806300d2))) (q (q (w 0xecc1b8801f004a 0xe3413982bb067e 0x5fc3ee835f0cba 0x19740068137014a) (w 0xaea00fc0a506be 0x1f7409b801f0e0e 0x31c10b853e803f 0x1bdc1eb85470956)) (q (w 0xecc1af832d05e2 0x9600f87070a6e 0x1a4c16580ef0cf1 0x662034c4150d72) (w 0x14fc11485470952 0x57426984df00d2 0x15840e487f10eba 0x6ac0128545082a)))) (q (q (q (w 0xd7c14e83550116 0x7c38385370766 0x22c3b685f8804b 0x1a600f85370e7a) (w 0x14ac28081fd0a7d 0xbc414b83190952 0x1f403485470c76 0x7c29b835f00c2)) (q (w 0x1f7401282ba80d3 0x32034c069004b 0x1dc01cc2a90072 0x1a4328828f0352) (w 0x94190826f00c2 0x19dc1ab402586be 0x1dc04f40698522 0x1a4030801f00ef))) (q (q (w 0x2961af832104de 0x120429d86b10a59 0x15242a885388157 0xd5c1c982770156) (w 0xc6405287870bf2 0x18403e8025003e 0xd7c190826f00d2 0x14442a8851e804b)) (q (w 0x9601282f1003e 0x941c980770bf1 0xc84137806100d2 0xd5a012c01f06be) (w 0x168c04f88010ce2 0x7e012801f06be 0xecc1aa807906e1 0x943ee801f0576))))))))) (q (q (q (q (q (q (q (q (w 0x11e4398401f86be 0xaec338816a804b 0x7c1c5838506be 0x1b14202834a803f) (w 0x1a6364860c80c3 0x1d3203bc3bd0935 0x38c0ff811d028a 0x3ec04981c8814b)) (q (w 0x38e07187948157 0x3ee253819704b5 0x4760b081650b25 0x1d5209bc17908b2) (w 0x104c118413981ce 0x5160f4858c8277 0x141a0aec2010a45 0x129c33e416581a2))) (q (q (w 0xa0c2e6834482d7 0x18820bfc399085e 0xe4433d41938746 0xd601a8104832f) (w 0x10b416c87050edd 0x676120823e8333 0x6a61d483b10565 0x15820e4c09b06b1)) (q (w 0x15ca0f0c5930062 0x16842b084c70426 0xe0d5800300e6 0x112c0e183390df5) (w 0x70e10f856280e7 0x7d611387bf0b25 0x144c28e81f90c2d 0x196410d8708842f)))) (q (q (q (w 0x10b42af868f0ece 0x144a120c4790b3a 0xeac17142498b92 0x1462148c0b5086e) (w 0xebc1d185170bf2 0x82c0e6854f0726 0x17e20e6c2330a3e 0x17bc28f42978caa)) (q (w 0x1fbc19f42d58466 0x4a401380230402 0x73423c822d0322 0x8e1ad82330a3e) (w 0x4a61ea870b08c9 0xa641f687290e5d 0xc2427384fd0252 0x19bc37285070092))) (q (q (w 0x18340f9842b0a3a 0x1ad428680230a1e 0xe4c1d883a90fb2 0x2740e7800d05aa) (w 0xd6c28a82970136 0x147c116820b003e 0x17ec28b40238466 0x8cc28f820b0046)) (q (w 0x8c32985188047 0x8e119851f0416 0x147c1d7854f0a3d 0x4a60eb851c8093) (w 0x146c32985190956 0x8cc28f80230416 0x174421281528323 0x5bc0788027003a))))) (q (q (q (q (w 0x761ad810f1016 0x7428781690e99 0x12ac1ad851d082a 0x145c0c886530a32) (w 0x8c123824f0092 0x147c3c7820b039a 0x7e4244401d8466 0x8e23c801d0a26)) (q (w 0x1c82013c1f90a25 0x1d3416483c50196 0x8c1b38027047e 0x82c2a7860d086e) (w 0x144a011c01d0a26 0x74105802302b6 0x135427b83828047 0x1e240be847b058a))) (q (q (w 0x34c3a1868b0596 0x4fc0fc82b5047e 0x105436a8451046e 0x7428980230a3e) (w 0x5cc37540278416 0x16d4037803700c6 0x141c19984a500b6 0x34c06781750a32)) (q (w 0x143411f823d018e 0x204c40740498daa 0x7e402440f18aba 0x8e400e85130416) (w 0x1474011851f046e 0x1d742694023804e 0x54e18d82a88093 0x142429480c90a15)))) (q (q (q (w 0x5be1ff82ba8193 0x9c20bec2530b25 0xb4091419181ce 0x736073802d897e) (w 0x7840e7c0170d09 0x32c28641f38ac2 0x8b606985188197 0x143a11bc4cd05ad)) (q (w 0x21c1254239881a 0x91e1b082ea810f 0x3ea125c32b05a1 0x8d40b540fb846a) (w 0x93e00f87e682d7 0x111a0a8c1f902a1 0xa0c148425388f2 0xa0e158843a84e3))) (q (q (w 0x143a0b4c16902d9 0x68c28741a18342 0xa46204850e8347 0x143a14bc40b0a1d) (w 0x69428741db83b6 0x14e029850e834b 0x143a027c04f0a1d 0x49c287404d809a)) (q (w 0x42e085850e824f 0x143a087c10f0a1d 0x494287405180a2 0x436086850e824b) (w 0x143a095c12b0a1d 0x4b4287412f825e 0x45608b8114825b 0x77a14cc1170821)))))) (q (q (q (q (q (w 0x45c0ee41df822e 0x7fc071874c822f 0x7761ba861481c7 0x1eea158c1a3025d) (w 0x120c1f342d1823a 0x6ec0de847305ab 0x47c32487c88377 0x42c2eb41238246)) (q (w 0xb660ed826085af 0x6dc04a8475005d 0xb6c2668586805f 0xa440964095879e) (w 0x32096c1a5021e 0x8601081251016 0x17da092c1db0561 0x1aa158c10f03b6))) (q (q (w 0x147a01bc06f006e 0x12a428b806f8bc2 0x7c42bb42db8a22 0x40c080e485c7) (w 0xbae19b84768303 0x6040ed810f03a5 0x144428a851b011e 0x82c26884c90a26)) (q (w 0x17ec34782690b86 0x18842f084790b92 0x11c0724181875e 0x6264808f0002) (w 0x5a2056c3850159 0x8740ad40e5882a 0x43404e81d082b7 0x1974395833e813b)))) (q (q (q (w 0x8cc16c41d186ba 0xb663fe86a884d3 0xb6434483890151 0x7e40b640a985da) (w 0x17b403e85ba85e3 0x1f40f342f983ce 0x178c2e043098a02 0xf61d7803c8633)) (q (w 0x6cc11e867f02f9 0x12fa0bec2130356 0x5860bc873b02c2 0x6e00d80190af1) (w 0x1ca0d6c1f10359 0x30c3f040738382 0x1832061c6fb0a9a 0x1f920d9c21b0872))) (q (q (w 0x12542b385e90ef2 0x70623c83e10bba 0x3b620f80ed07cd 0x16443c8803f0229) (w 0x96c07d81a3033e 0x27201fc1db0466 0x49207dc23303b6 0x4360268239021a)) (q (w 0x1f0208ac10b03a5 0xedc2ba419f8472 0xee431d86bc8427 0x1f6425082f30437) (w 0xaea18dc3b906b6 0xaea0b1c19b02c6 0x68c2ed82cf063a 0x66e220857d0522))))) (q (q (q (q (w 0xf741ec838504f1 0xed415d431d86c2 0x91e123831d0776 0x5d4036814900cd) (w 0x19e21586d108b2 0x1df2036c1850565 0x19042bd41438286 0x1fdc11b820d0aba)) (q (w 0x19fc0fc86c30296 0x1a6439941498356 0x11b423883370d16 0x9f416e80c3041e) (w 0x1a2c22986f2830b 0x61423684710e86 0x3d42ff41858186 0x24c0818556841b))) (q (q (w 0x4542eb40938502 0x14442868233007e 0x40e253823b0ada 0x15e208ac1db0299) (w 0x6c15280130022 0x12c40d684d08023 0x4fc0468101096e 0x82c11785610b26)) (q (w 0xdec241868c8027 0xc04343401b86ea 0x8de0d08258829b 0x14c11b82d7025d) (w 0x12da097c1db0342 0x15ec27581ef0096 0x5341be83770097 0x105411841ef819a)))) (q (q (q (w 0x7840ce81ea8463 0x85435b831702ae 0x1aaa0abc5bd01a6 0x10020cec4a50772) (w 0x7ae1488441021e 0x1104253807702dd 0x129c2208291059e 0xdec03640778346)) (q (w 0x90c10783670742 0xc3c3878697079e 0x654261416f81a6 0xc00b808303e6) (w 0x9442d5870c8007 0x158c1ce8777044a 0x11b43d28764832b 0x1fc42f680990eba))) (q (q (w 0x3c204cc1f9082a 0x1ea432687f703f6 0x138a0f9c0d3062e 0xff40ec42598c16) (w 0x5e411281668503 0x59e0d580f7023a 0xf1c3f480bf0395 0x6c4399879a8397)) (q (w 0xe8405f8705038e 0xf1c0e587e9072e 0x62420a8312817f 0x72e3fb80f08313) (w 0x1fe2112c37b0c3d 0x4640a242a58c16 0x25c10585b104be 0x115a08cc1750ac6))))))) (q (q (q (q (q (q (w 0xb7c1d3843f0e66 0x7940d880f701fa 0x13e42d687610b66 0x3de0c38215012e) (w 0x127a0a2c1ab0f8d 0x3c20bac3b9094a 0x39c01740f1841e 0xd540458802805f)) (q (w 0x7e417c4187893e 0x14740f985108363 0x79628985190a2a 0xdd435b864d00d9) (w 0xe4c1e683c90602 0xaf428e85110cea 0x146411686730576 0x79428982ed095e))) (q (q (w 0x7ec0f6801a83e7 0x8b418783cf02de 0x146428e851b0a2a 0x12bc33a41ed8a26) (w 0x1aa40e841fb85da 0x19b41e4850d06e6 0xd742898519045a 0xaec13781fb0726)) (q (w 0x7b417684af0ce6 0x1fdc07841ed83e6 0x52c11f85cb02b2 0x7ce06981f90b36) (w 0x7f438a837f0129 0x7ee3078528812b 0x7ce28981f30a31 0x7f61ad82f90a71)))) (q (q (q (w 0x7e40fe85a50ac1 0x1f6417987870116 0x147401384a283fb 0x144c3ec82f303fa) (w 0x7f60f6835b0436 0x85628081ad0035 0x85403a83e108ed 0x6ac1a085e30b86)) (q (w 0x1d61bf830f0022 0xfc410f876309a9 0x22c2d885610202 0x9dc13d83590566) (w 0xdd41bf801300ea 0x4404982d306f6 0x147428c851b061e 0x4e0fe85110a2a))) (q (q (w 0xd6c25481870a21 0x812009c1fd0026 0x19a407686990eba 0xdec1ba83e1082a) (w 0x19c2514075861e 0xc540638507009e 0x11340068075079e 0x146c0fe80fb0466)) (q (w 0x145428e8519061e 0x16417740678026 0x141c28681a1009e 0xf3c18a80c7019a) (w 0x19ac0e4800d00ea 0x8cc28c830f00ce 0x7f428e851501f6 0xc6a027c0130a36))))) (q (q (q (q (w 0x4c119804f0952 0xb3415d401383fa 0xbb41ae80a9013e 0x166118850c809f) (w 0xd74020804f0a3a 0xc22033c0130c6e 0x19c29a85290402 0xd740208637009e)) (q (w 0x13e009801f0a3a 0x146c286837f0631 0x1464119835104ee 0xb6400f81ed0a3a) (w 0xbb431b804f0fbe 0x5ba009c01306ba 0x35c04a404f83f2 0x4c27881e480cf))) (q (q (w 0x78409f876480eb 0x128c105822f0b26 0x1d7422a842b023a 0x145418783ed082a) (w 0x62c151409589e2 0xb9417084d90d2e 0x115408e843f026a 0xc3c20a86690eba)) (q (w 0x147404a8012813f 0x1d628c80750a22 0x147428981f90611 0x256288807506b6) (w 0x25406bc4a9093d 0x22c28885610416 0x147203ac0750f0e 0x145428c8513009e)))) (q (q (q (w 0x25600984f1009f 0x252080c14b0395 0x25603a80130562 0x99419f807d02a1) (w 0x2b40fc8415056a 0xa5415885130a3a 0x4c03a809506b6 0xb9c16686708027)) (q (w 0xbb41ae82d90152 0x149412a852280eb 0x12242f1854a812b 0x804069823f0416) (w 0x18ac2c440a986fe 0x1404040807f0d9e 0x2a4298853f0356 0x25604a820106fe))) (q (q (w 0x25429a81fb0a79 0xd44045827700ea 0x2560f9835d0c6e 0x77427384fd0879) (w 0x114424787f71026 0x34401d85068153 0x9dc28d80a9018e 0x22c156403b8346)) (q (w 0x145401d816f86b2 0x4c32f84a70a22 0x143406680a88077 0x2a413b816e8153) (w 0xec28885150a36 0x144201dc013094e 0x22c24f820b0ac2 0x129c28c803b0c6e)))))) (q (q (q (q (q (w 0x40201dc013012a 0x34c387820f0432 0x256299853103f2 0x254054c1570a25) (w 0x13c4009807707da 0x93201dc03b0a32 0x144c3fd80670006 0x14443fd859b0282)) (q (w 0x8fc0ac80f08007 0x3c60fc814b0486 0x40611685150fee 0x144c0a0c4a70f3d) (w 0x146401d80130202 0x55e1bf850c8203 0x9a20acc2fb079e 0x56428c416f894e))) (q (q (w 0x14415783310192 0x1c74006807504e6 0x8e41ae804106a2 0xee01d80130202) (w 0x7c0ce84a504b9 0x4e009803b06b6 0xee28e82a50a25 0x10629c874b0a6d)) (q (w 0x4c02086ed0a35 0x4c257803a8083 0x10ac021800c8077 0x12c422a80bb00e2) (w 0x1ba420a80d903d2 0xdcc14c850d0bea 0x6ac05582d303de 0xc3c09b8011028a)))) (q (q (q (w 0x4c27881890a0e 0x13c4288803b0a2a 0xee28c851d0082 0x106009874b0a35) (w 0x133c27d84150f41 0xc3c11281dd029a 0x1ff405d404387da 0xa6408883ff0bae)) (q (w 0xa043ef80e5069a 0x334068850d0a0e 0x4c2478043018e 0x13c11980410a2a) (w 0x147201dc51d0076 0xec1ae804181ca 0x1cfa01dc5190026 0xbdc28d404383f2))) (q (q (w 0x10c28984a704b2 0x10e01d80130a22 0x193412187f70fa5 0x7e4116881303ba) (w 0x145400985130157 0x2ee021803b0282 0x504064c2f10a25 0x4c02180bb06ba)) (q (w 0x14c201dc5190076 0x5740fc84a50d6a 0xd6c072816d0a72 0xec1ad80c88087) (w 0x158410580d70026 0xec3c3808b0086 0x1a9428940438026 0x4c0ba851d0baa))))) (q (q (q (q (w 0x4e02180230076 0xa01dc0950a69 0x144c28c822d0292 0x4c1dc829d0076) (w 0x7fc00d809e8007 0x2bc03e8501035a 0xc3c11d848f0016 0x1314268401b86e6)) (q (w 0x14040aa80830eba 0x175c03884150fe2 0x1740cb80af03d2 0x4c1df83bd0576) (w 0x6c3a2403b8a1a 0x143402e80110076 0x34406683730a0e 0xc3c34b80bf018e))) (q (q (w 0xe4c28885190a3a 0xefc1de82bb0772 0x98200dc0030026 0x18c2338235024e) (w 0x36401b806b02e6 0x141c195805d0496 0xee25381a30d9a 0x10e1c981570791)) (q (w 0xec02180cd0a19 0xe4c1df83bd0576 0xe001801b0026 0x6e00983b90a31) (w 0xee402740038006 0x42c405403b8026 0x17411b80af0bae 0x76c06380d10a0e)))) (q (q (q (w 0xe4c3fe87450d2e 0x4c1df83bd0576 0xec119851d01f6 0x143201dc29d0006) (w 0x4c1c9803b0b7e 0xee00983b90a32 0xee4289822d01e1 0xefc1de82bb057a)) (q (w 0x40a021c01b0026 0x5bc00d80c70cda 0xec02181a300ee 0x4c1c98003037e) (w 0xe4c34b851c8007 0x1f40cb401b8026 0x39c2fa81bb03d2 0xc3c36683c70a0e))) (q (q (w 0x31c066851d0a1a 0xef415d83930036 0x6e0018013077e 0x144c0fc81770485) (w 0xaec15e84e70272 0xf3417e83bf077a 0xe4c00183c906ea 0x5ac03140038026)) (q (w 0xde02e806b006e 0x143428381a701b2 0x19b417d83110006 0xef415d8393079a) (w 0xe00d8013077e 0xda01dc22d0a25 0x141c286832b034e 0x31c01d86cd019a)))))))) (q (q (q (q (q (q (q (w 0x6c1dc83930006 0x4c1df83bd0576 0xe00983b90a32 0x135426b80ff0319) (w 0x90c11f821908fe 0x7e4326814b0cae 0xe4c1e6851303ba 0xefc1de82bb057a)) (q (w 0x1404288401b8026 0x146c10a83ca806f 0xaa40ff829705f6 0x144402685010556) (w 0x1d40e8807d0e8a 0xe4c1c880870b0a 0x1454137835d0a3a 0xefc1de82bb0006))) (q (q (w 0xee28e80590026 0x1f40b78201006d 0x1d419f80e10a1a 0x125c153842900a6) (w 0x9bc191813d033e 0x68c28a823906ba 0xee400d803b094e 0x4c1df83bd0576)) (q (w 0xd74178401b8006 0x6c28980030a2a 0xd74072801a806f 0xee28e80030a2a) (w 0x14341c8808703a1 0x1bb40b685110402 0x6c01d86650a36 0x1454137835d006e)))) (q (q (q (w 0xefc1de82bb0006 0xe41ab401b8026 0xc9403a8183010e 0xd7413785070a1a) (w 0x6c28a80d1019a 0x4c1df83bd0576 0x4c1dc85190006 0x7411b81648007)) (q (w 0x4e289856d0a22 0x16a200dc1e90ac9 0x9ec2f240378d7e 0x1c4a01cc757086e) (w 0xaea01dc43502f2 0x80a021c31f0652 0x28c062404f83fe 0x1760ed859680b3))) (q (q (w 0x187202ac0db00a9 0x18e113815f0e0a 0x8609581130041 0x1ae0f881ff09a1) (w 0x9cc15c828b02a5 0x173a038c2d900a2 0x1d613e842d041a 0x1e0a03bc42b0939)) (q (w 0x1b840c985dd03fe 0x1f8c243408788f2 0x91a04ac4790aca 0x11243e2409f8952) (w 0x10b431a855e8147 0x144026800c815f 0x14607480f8809b 0x2ee1ca83990a09))))) (q (q (q (q (w 0x31615386270535 0x32628e86250a3d 0x18e0d5811d00c5 0xdec1ba872309cd) (w 0x7c427a841509a6 0xc3c0a1806308f2 0x32428e85190a3e 0x10cc1cf849280c7)) (q (w 0x144c00e81d28193 0x336288810f0ada 0x146428d871100c6 0x64c20d40638a3e) (w 0x664388842d0b3e 0x146428f830f00c6 0x156c28840638a3a 0x1dfc2c5877081b3))) (q (q (w 0x170c06483a30326 0x147c01d830f08f2 0xee28e80630a32 0x18e13e86dd0ab1) (w 0xc28b86fd0a39 0x652064c5190076 0xac428840118022 0x145c28c851d0022)) (q (w 0x144c28d803b0006 0x1eca008c0c9045a 0x39400840c986ea 0xec001851d06c6) (w 0x19240244011853a 0x139c33485d9082a 0x46c00281048093 0x18e403283f70062)))) (q (q (q (w 0x116c23583490862 0x894183862908aa 0xa8c024837b0832 0x324008817f04fa) (w 0x147428c8517061e 0xfd2002c03b0006 0x1832008c3f3006a 0x15c2ee857b05ba)) (q (w 0x9f413887590686 0x7840834031835a 0x1ac26482290b26 0xd623c850103ea) (w 0xd401dc23b0199 0x9443c240358a36 0x25c1c985630b62 0x7c40ff871901ae))) (q (q (w 0xac428b85110a02 0x146c01a851f0006 0xb8c3b24035800a 0x164c0f083b1011a) (w 0x7d41148551038e 0x11e401d85c30356 0x147428b80030a3e 0x60428e403b8a36)) (q (w 0x1b62024c29d0076 0x11b424f8057812e 0x11c402b40658952 0x121c0da83e701ae) (w 0x144438c841500ca 0xec024851f0562 0x146c28e8005006a 0xc0ad851e806b)))))) (q (q (q (q (q (w 0x144c024c5170077 0x189428e4057806a 0x19601a851303f2 0x7e428e817d0131) (w 0x26620a8150811b 0x115422b82ff00d9 0x1b421583d280db 0x79c133878908f6)) (q (w 0x1f415a84150bda 0x23428880230132 0x15c0fc80650a3e 0x147400280350a26) (w 0xc0eb851e806b 0x15e01a851d0a2e 0x904288856d00e9 0xd428e827d015e))) (q (q (w 0x25c031406580ae 0x14254806d8e32 0x1d4276851280eb 0x19428f8057006a) (w 0x2363eb806280eb 0x14289856d0952 0x144402b80350046 0x612032c0650a3e)) (q (w 0x147403a806503f2 0x39201ac057006a 0x1428b851d06b6 0xeb40474057806a) (w 0xfe408c82bd0f26 0x82c16d80dd02c6 0x158c28984d109a6 0x25c07b81c302ce)))) (q (q (q (w 0x142888117028a 0x147c0c485070682 0xd428d829d0302 0x1aa032c0570a3a) (w 0xe4c00085f502c2 0x58c021838b07b6 0x1425480dd0db6 0x60428f81890a0e)) (q (w 0x147401a851b053a 0x15c0328023037e 0x3040008798800b 0x144c10b88150ff2) (w 0x15c03281bf000a 0x14743a580350a3a 0x840924005806a 0x43c14881a303b6))) (q (q (w 0xd608784028043 0x10e0ff841f0e99 0x11e431687a30241 0x1d743f1862880af) (w 0x156255805480cb 0x1d621c822b0c19 0x188426683b100c9 0x156c28f406583e2)) (q (w 0x84288808f8006 0x146c28b8513015f 0x1ac428640c1800a 0x30428c80c980aa) (w 0x145c28980210a22 0x15e206bc0050a36 0x35a06ec501028e 0x12a01dc5170076))))) (q (q (q (q (w 0xb243b484cd03c2 0x8a42c6856507c6 0x80404082450aa2 0x146402a835b0a1a) (w 0x7d401d807d0182 0x1444001851f08f2 0x146c28b85130042 0x186c28f403b800a)) (q (w 0x1401085110006 0x145c28d85130076 0x3342f080218092 0x75428c403b8a36) (w 0x1b8c0cd82fb029e 0x129c2ed871908c6 0x144c0d182910882 0x12601080050a36))) (q (q (w 0xee024803b0a3d 0xae23c87090055 0x12601085c90075 0x144401084ed0075) (w 0x146c024851f03d6 0x23c28b4021800a 0x12606480048077 0x20403f80930975)) (q (w 0x134c00280550a1a 0x12e001851f0e36 0x71c0f080b1039d 0x18a40f8875503c6) (w 0x1464024804b0442 0x145c001851f0076 0xee01081ab0a26 0x72c053801b0025)))) (q (q (q (w 0x194c1d1822b0bd2 0x147c014850d0326 0xc9a00dc0210006 0x104c10982bb089e) (w 0x1d341ad824f06e6 0x96c10082090aca 0x146402e84ab0a1a 0x147c01083ed0036)) (q (w 0x27400281a30006 0x144c288801d0ada 0x192a00dc5170076 0xdd41b4857b078a) (w 0x9201dc4790eae 0xb2410e81f700ca 0x11e434581f90aca 0xb2401d80030a3e))) (q (q (w 0x7e4012c5650d16 0x8400d81b308f2 0x6e28b80030a3e 0x84024c3e101d9) (w 0x714034401b8036 0x1d6413e834304e2 0x1d6426784c7007a 0x6c13e82710686)) (q (w 0x1b400d403d8042 0x12e00284a70042 0x14442b6801d0119 0xf428f84a70096) (w 0x144c010801b000a 0x153201ec043003b 0x11b43ed86f305ca 0x9fc07582c108d6))))))) (q (q (q (q (q (q (w 0x3742c680910d9e 0x7fc13e81ab050a 0x14442b685028097 0x8bc031808b0096) (w 0x4fc01e851f094e 0x840028513003a 0x35426d401d8036 0x1b0c11e8347096e)) (q (w 0x5c36380730c32 0xa1433f824d0ff6 0x25200bc1f90356 0x139c01d876b016e) (w 0x1d642b281b30062 0x7e413e82710686 0xa84163848c807b 0x6e202ec30506f6))) (q (q (w 0xce432386b90512 0x2ec2a6855908ea 0x7e413e806700ba 0x8400d801d007a) (w 0x1bd202ec00508a2 0x17428c84a500ee 0x1444011803d0a3e 0x6c0028451002e)) (q (w 0x52a00bc01d0042 0xf600e801701a6 0x1d6401880b30129 0x9fa018c1f904e2) (w 0x9f40d5804b0692 0x1534236878a8097 0x12c288869f0726 0x1464018851f094a)))) (q (q (q (w 0x5c09f814b007a 0x14010801b003a 0x130c02b84b4802f 0x642588083008a) (w 0x6dc0de84f3035e 0x12fa00dc0e70eaa 0x7623c862d0f46 0xe8c0e686cd0c61)) (q (w 0x156c00e8135098e 0x1422880e70eaa 0x8600b80030a3e 0xa401081f90035) (w 0x6e001851f002e 0x154010c17102d9 0x146400b800506b6 0x15a200dc01b0063))) (q (q (w 0x6c28981f9043a 0xc28f800508a2 0xcec02884be8037 0x139c053836b08e2) (w 0x17a416180bd0c62 0xe8c0e586cd09a6 0xe409c80750ca6 0x6c00b800508a2)) (q (w 0x145c001851f08f2 0xc628985170062 0xc40fc81b30049 0xc28f84790036) (w 0x10dc2f4401b8a2e 0x132c0d487db0212 0x121c25d84bd0842 0x11402381af0b06))))) (q (q (q (q (w 0x1f1c052847903fe 0x4cc02780e3028a 0x145c001851f0036 0x4268401b802e) (w 0xebc2f0822b0446 0x600b801b0bf6 0x110425387190939 0xc600d8005004b)) (q (w 0x6bc02280470e9d 0x4cc0718145014a 0x147c23c800104fe 0x146c00b85130062) (w 0x844164802a8003 0x15a43a6856504a6 0x41e180aa8057 0x8c2b54031802e))) (q (q (w 0x1464252873f0a22 0x7e428d80050062 0x292018c0170002 0xac10585110e6a) (w 0xc428f856904ae 0x411d81f903be 0x5c00d800508a2 0x39c3aa81c08003)) (q (w 0xae13e87590686 0x1272018c27d0bbd 0x3f4288879f07d2 0x1425387190062) (w 0x1600080170036 0x1d1a015c0490055 0x1654304861104d6 0x1f1c23a80c28063)))) (q (q (q (w 0x1428981f90062 0x6c000802b0a3e 0xafc22a4001802e 0x10dc1434005882e) (w 0x134c27280110d96 0xf32008c135098e 0x1c9200bc3990d06 0x1f419f81e704ca)) (q (w 0xed43ea401b882a 0x1664056402b818a 0x1bba018c2390d46 0xb240174039858a) (w 0xf60fc81910b6e 0x39c2db8645005d 0x400f8514805f 0x14640018130803f))) (q (q (w 0x2bc28c4045803e 0x88c13a81c0808f 0x1243a6854f083a 0xe8c23c80470a36) (w 0x1474001851f0a32 0x1160228513003e 0x17c042805900f5 0x4400685070c8e)) (q (w 0x82c115810d025e 0x15442a785110026 0x8e4023851b07c2 0x14541ae80710a26) (w 0x147c28c83a30002 0x7fc0f485170006 0x80428681f903e2 0x147428b801f008a)))))) (q (q (q (q (q (w 0x8a404585608023 0x1342e985710a22 0x1c1c1478279056e 0xd7c001851f052e) (w 0x4e28b80010a2a 0x4c00fc1d70a35 0x4428b80030a3e 0x41f6856e8027)) (q (w 0x3d425c8498808b 0xa3c02282290e82 0xe8c0008515052e 0xc28f80130a32) (w 0xc28f801f0a2e 0x32008c0110a2e 0x134360829304e6 0x4b2009c3610472))) (q (q (w 0x141c02d805301e6 0x31c06780cb0172 0x8fc05680a100f2 0x110c0ec821d03f2) (w 0x1c08780230a26 0x2400585e10a22 0x428a85190026 0x2600884510682)) (q (w 0xd4288809700c1 0x145411c80090736 0x37a004c0110002 0xaec12381a5059a) (w 0x98c1b080130b32 0x8e42be84a505ea 0x144401280a88017 0x147c005851903d6)))) (q (q (q (w 0x145400883ed0012 0x1c12440098002 0x178428840078002 0x1e28c8451000e) (w 0x147c01885990055 0x14641968361000e 0x145411c80110682 0x1592003c0090002)) (q (w 0x21a005c1f90076 0x4bc28380d103ba 0xb0c286800b0a26 0x17f401486430046) (w 0x145411c83e108f2 0xe6c004851b0002 0xbaa005c0070022 0xf8428887810356))) (q (q (w 0xe6c005847904e2 0x4400380090a36 0x19341bd817a8017 0x1a7400b81dd0486) (w 0x144c0fc80d30d5e 0x146c00384510002 0x11a2009c0110012 0x81c17d850d0276)) (q (w 0x76c130803f03aa 0x8c00984a70346 0x145400380090472 0x44005851f0002) (w 0xc3400b857a803f 0x141c06381c303ba 0x1c64103871704be 0x143400984a70346))))) (w 0x7c288829f05a2 0x2c28f83e101da 0x8e4004851b000e 0x1e00880010a2a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,73),(1,2089175),(2,62129789747277),(3,1974312),(8,704552),(10,1459208065542299657),(13,120960775495701),(14,8523210793),(16,14496792617),(17,1564855),(19,12819292273),(22,88859811120687052333850660),(23,47833588138025),(25,314467601165960484968708276296),(26,70126220757639103253241896),(27,6752256010987735072819),(28,1787980184189181956),(30,47833588178985),(32,16107896873),(33,1040429),(53,26575609902),(55,17046364215),(68,1459222908949004297),(76,7583834132),(79,1148541613528064160),(81,9408884439712907468966),(83,38387490413872933992087596),(86,15101305038),(90,8523489359),(95,4169401060405117640737),(108,12214853729),(135,127005875298344),(138,77077876451004021784944680),(139,12416630825),(145,33852284393682372506288136),(148,16107167847),(154,216057927548972),(168,7248289812),(176,7583686697),(180,14496399401),(182,14496006185),(191,508963389251969103),(216,14496440385),(221,6241419284),(238,6510305312),(274,62128917159968),(321,38387527302854182846308396),(326,436900847076114449),(331,128108608430120),(344,1148544911525994536),(353,67076719624269),(357,7248511041),(362,53882311385124),(372,7584145453),(376,14496047145),(380,14496440380),(388,118754839593015),(390,53331481591825),(501,7583858724),(602,213858904293420),(618,224854020571180),(622,3252549),(628,7248093204),(631,7248314409),(639,33854018585804027250196524),(673,1144031959606591520),(681,16949563708181030193928527322701692967),(689,5838979127),(694,101709120978984),(701,3320765255823988736044),(714,6912770089),(752,8523538487),(755,3320765255824928448533),(756,8523726942),(761,7248552027),(762,7583793193),(770,140200484135007),(785,7584145476),(793,59376379535365),(801,69825498636335),(807,9408879932265995960510),(813,1148550411634352305),(814,972895730502393991),(837,8188166209),(841,7583858753),(857,4169450601101000327247),(875,7584055332),(879,572019281996030039),(880,69826371133527),(886,6912663593),(888,3320765255824928448516),(892,1085491218744877213),(907,77380144655278989489971345),(908,140200686116951),(911,3355779092),(934,8523710524),(938,483364),(942,884795),(955,51682885427238),(990,508963389318815791),(1016,925741)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2443905,get4 s2443905 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2443905 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x1d340fc856d03a5 0x147401381bf082a 0x542004c10f000e 0x144c05684150036) (w 0x2428f82b10146 0x1c28e8297021e 0x26000851506c2 0x1c00481290a35)) (q (w 0x1c0d8851c8013 0x2e000851506c2 0x454286820105f1 0x14541b0800b0a26) (w 0x147c003851d0002 0x27c03740098012 0x804289850d01b6 0x1c28e83090016))) (q (q (w 0x44000851506c2 0x2628c80090a22 0x193c2f383930d65 0xb2c349846d06f6) (w 0xac428980990d16 0xf0c01380350a3e 0x17cc0008515052e 0x44003851d082a)) (q (w 0x154c2b1400b8012 0x14440d5839d0eee 0x10543f8875d0016 0x4400480070a3a) (w 0x18141e3400b87da 0x1bc41bd830b000a 0x188c1f385f301de 0x9c00083e1082a)))) (q (q (q (w 0x146c36f851f02fe 0x1c28e80090016 0xc2c05f40058022 0x17cc2bd822506f6) (w 0xba420a87bd0eba 0x144428e817f07c2 0x2c28d8009000a 0x82002c0070022)) (q (w 0x1417885130df2 0x1464000851506c2 0x145400283610082 0x63a003c5190002) (w 0x13fc01680b5051a 0x4d426384b509ae 0x39c3aa8043003a 0x1400383a30bd2))) (q (q (w 0x3d404d80368013 0x6408f800d0e3e 0x16541368015001e 0x107424183a30012) (w 0xbc40b681690cba 0x1c000851506ba 0x1d5400e84d509c2 0x147c002804301ce)) (q (w 0x1c06c81bf0006 0xe28b80030a3e 0xcc004847105a9 0xbc0ff80e70506) (w 0xe6c1618001007a 0xc23c8007000a 0x48c06885428013 0x13740048089014e))))) (q (q (q (w 0x123c32186e100d6 0xf407387550682 0x14003802f03fe 0x13ba004c0030002) (w 0x120c0dd83030bce 0xc340ee83c9079a 0x1c5c283839d01a2 0x8c004851f094e)) (q (w 0x7a4073851d037e 0x804286803d0a26 0x40028007005e 0x196c12d40078006) (w 0x178428f8719094e 0x144408b86ed0a36 0xf40f48513000e 0xc28e8001005e))) (w 0x18cc01c4003800a 0x58436b806b09d2 0x42fa841507d6 0x1407380050006)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h12 h15 h28 h44 h52 h58 h59 h62 h64 h76 h79 h106 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u26 := (R (R (R Z3923 u12 12) u76 76) u90 90)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R (R Z3932 u12 12) u76 76) u114 114)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2443905 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u62 (R u26 Z1519 26) 62),(R (R Z2642 u113 113) u123 123),(R u1 Z3 1)⟩,⟨(R u26 Z476 26),Z1775,(R u57 Z3118 57),(R u26 Z476 26)⟩,⟨Z954,Z2019,Z3854,Z954⟩,⟨Z1195,(R u62 Z2349 62),Z1195,Z1195⟩⟩,⟨⟨(R u65 Z64 65),Z1566,(R u62 Z2773 62),(R u65 Z64 65)⟩,⟨(R (R Z560 u76 76) u79 79),(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z3261 u125 125),(R (R Z560 u76 76) u79 79)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2048,Z3943,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1225,(R u15 Z2391 15),Z1225,Z1225⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2837,(R u65 Z129 65)⟩,⟨(R u15 Z734 15),(R u37 Z1907 37),Z3352,(R u15 Z734 15)⟩,⟨(R u21 Z1077 21),Z2170,Z4078,(R u21 Z1077 21)⟩,⟨Z1352,(R Z2434 u79 79),Z1352,Z1352⟩⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z1657,Z2906,(R (R Z347 u69 69) u79 79)⟩,⟨(R (R Z825 u76 76) u79 79),(R u37 Z1970 37),Z3641,(R (R Z825 u76 76) u79 79)⟩,⟨(R u21 Z1142 21),(R u106 Z2260 106),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u21 Z1449 21),(R u57 (R u50 Z2490 50) 57),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z1551 u90 90) u126 126),Z2680,(R u65 Z21 65)⟩,⟨(R (R Z506 u76 76) u90 90),(R Z1788 u33 33),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z962 u17 17),Z2024,Z3896,(R Z962 u17 17)⟩,⟨Z1201,(R u106 Z2362 106),Z1201,Z1201⟩⟩,⟨⟨(R u65 Z69 65),(R u15 Z1572 15),(R (R (R Z2804 u114 114) u117 117) u126 126),(R u65 Z69 65)⟩,⟨Z651,Z1866,Z3300,Z651⟩,⟨Z1036,Z2052,Z3952,Z1036⟩,⟨Z1231,(R u15 Z2398 15),Z1231,Z1231⟩⟩,⟨⟨Z160,Z1637,Z2849,Z160⟩,⟨(R u15 Z779 15),(R u37 Z1913 37),Z3501,(R u15 Z779 15)⟩,⟨(R u21 Z1083 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z4164,(R u21 Z1083 21)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z402,Z1725,Z2911,Z402⟩,⟨(R u50 Z899 50),(R Z1983 u167 167),Z3663,(R u50 Z899 50)⟩,⟨(R u85 Z1156 85),(R u37 Z2281 37),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1500,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1557,(R (R Z2699 u114 114) u124 124),(R u1 Z37 1)⟩,⟨Z528,Z1800,Z3231,Z528⟩,⟨Z980,Z2029,(R (R Z3924 u12 12) u76 76),Z980⟩,⟨Z1213,(R u106 Z2373 106),Z1213,Z1213⟩⟩,⟨⟨(R u1 Z102 1),Z1584,Z2813,(R u1 Z102 1)⟩,⟨Z678,(R u37 Z1879 37),Z3317,Z678⟩,⟨Z1041,Z2056,Z4050,Z1041⟩,⟨(R u57 Z1248 57),(R u15 Z2402 15),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨Z183,Z1644,Z2859,Z183⟩,⟨(R u15 Z786 15),(R u101 Z1935 101),Z3521,(R u15 Z786 15)⟩,⟨(R u85 Z1111 85),(R (R Z2217 u105 105) u123 123),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R Z1388 u89 89),Z2465,(R Z1388 u89 89),(R Z1388 u89 89)⟩⟩,⟨⟨Z406,Z1751,(R u57 Z2926 57),Z406⟩,⟨Z921,(R u101 Z1995 101),Z3689,Z921⟩,⟨(R u85 Z1170 85),(R (R Z2325 u105 105) u125 125),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u62 (R u26 Z1507 26) 62),Z2613,(R u62 (R u26 Z1507 26) 62),(R u62 (R u26 Z1507 26) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u15 Z1561 15),(R u62 Z2767 62),(R u1 Z44 1)⟩,⟨Z532,(R Z1814 u97 97),(R (R (R Z3236 u59 59) u64 64) u191 191),Z532⟩,⟨Z990,Z2042,(R (R Z3931 u12 12) u76 76),Z990⟩,⟨Z1219,Z2387,Z1219,Z1219⟩⟩,⟨⟨(R u65 Z116 65),Z1597,Z2824,(R u65 Z116 65)⟩,⟨Z719,(R u101 Z1895 101),Z3322,Z719⟩,⟨(R u85 Z1062 85),(R u57 Z2080 57),Z4061,(R u85 Z1062 85)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),Z2414,(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z284,Z1653,(R (R (R Z2884 u52 52) u64 64) u184 184),Z284⟩,⟨Z817,(R u37 Z1959 37),Z3546,Z817⟩,⟨(R u21 Z1131 21),(R (R Z2222 u105 105) u123 123),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R (R Z1393 u89 89) u123 123),Z2484,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨(R u65 Z443 65),Z1770,(R u62 (R u57 Z3106 57) 62),(R u65 Z443 65)⟩,⟨Z943,Z2009,Z3756,Z943⟩,⟨Z1189,(R u62 Z2339 62),Z1189,Z1189⟩,⟨(R u62 (R u26 Z1513 26) 62),(R (R (R Z2619 u52 52) u59 59) u179 179),(R u62 (R u26 Z1513 26) 62),(R u62 (R u26 Z1513 26) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u62 Z1520 62),(R Z2643 u113 113),(R u1 Z9 1)⟩,⟨(R (R Z481 u12 12) u42 42),Z1782,(R u62 Z3178 62),(R (R Z481 u12 12) u42 42)⟩,⟨Z956,Z2020,Z3866,Z956⟩,⟨Z1196,(R Z2351 u42 42),Z1196,Z1196⟩⟩,⟨⟨(R u65 Z65 65),(R u15 Z1569 15),Z2795,(R u65 Z65 65)⟩,⟨Z618,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R Z3263 u123 123) u125 125),Z618⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2049,Z3945,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1226,(R u15 Z2392 15),Z1226,Z1226⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2838,(R u65 Z130 65)⟩,⟨(R u15 Z743 15),(R u37 Z1908 37),Z3412,(R u15 Z743 15)⟩,⟨(R u21 Z1078 21),Z2183,Z4132,(R u21 Z1078 21)⟩,⟨Z1358,Z2435,Z1358,Z1358⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1658,Z2907,(R (R Z352 u69 69) u79 79)⟩,⟨(R u26 Z894 26),(R u37 Z1971 37),Z3645,(R u26 Z894 26)⟩,⟨(R u21 Z1143 21),(R (R Z2274 u76 76) u124 124),(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨(R Z1470 u157 157),(R u50 Z2560 50),(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1553,Z2683,(R u65 Z25 65)⟩,⟨Z512,Z1796,(R (R u62 (R Z3183 u58 58) 62) u190 190),Z512⟩,⟨Z967,Z2025,Z3909,Z967⟩,⟨Z1203,(R u106 Z2366 106),Z1203,Z1203⟩⟩,⟨⟨(R u1 Z90 1),(R u15 Z1573 15),Z2806,(R u1 Z90 1)⟩,⟨(R (R Z665 u69 69) u79 79),Z1868,Z3310,(R (R Z665 u69 69) u79 79)⟩,⟨Z1037,Z2053,Z3954,Z1037⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2399,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R Z162 u12 12),Z1638,Z2850,(R Z162 u12 12)⟩,⟨(R u15 Z780 15),(R Z1931 u166 166),Z3505,(R u15 Z780 15)⟩,⟨(R u21 Z1085 21),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2459 u64 64) u176 176),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z403,(R u50 Z1728 50),(R u57 Z2923 57),Z403⟩,⟨(R u26 Z900 26),(R u101 Z1985 101),Z3665,(R u26 Z900 26)⟩,⟨(R u85 Z1159 85),(R Z2299 u173 173),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R u26 Z1501 26),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),(R u26 Z1501 26),(R u26 Z1501 26)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1558,Z2753,(R u1 Z38 1)⟩,⟨(R u15 Z529 15),Z1801,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u15 Z529 15)⟩,⟨Z982,Z2030,(R (R Z3925 u12 12) u76 76),Z982⟩,⟨Z1214,Z2382,Z1214,Z1214⟩⟩,⟨⟨(R u1 Z103 1),Z1586,Z2814,(R u1 Z103 1)⟩,⟨Z683,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3318,Z683⟩,⟨(R u21 Z1044 21),Z2057,Z4053,(R u21 Z1044 21)⟩,⟨(R u57 Z1251 57),Z2409,(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨Z186,Z1646,Z2863,Z186⟩,⟨(R u15 Z787 15),(R u101 Z1939 101),Z3524,(R u15 Z787 15)⟩,⟨Z1128,(R Z2218 u105 105),Z1128,Z1128⟩,⟨(R (R Z1389 u89 89) u123 123),Z2467,(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩⟩,⟨⟨(R u1 Z408 1),(R u106 Z1753 106),(R u57 Z2927 57),(R u1 Z408 1)⟩,⟨(R (R (R Z934 u81 81) u90 90) u114 114),(R u101 Z1996 101),Z3697,(R (R (R Z934 u81 81) u90 90) u114 114)⟩,⟨(R u85 Z1171 85),Z2329,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R u62 Z1510 62),(R (R (R Z2615 u52 52) u59 59) u179 179),(R u62 Z1510 62),(R u62 Z1510 62)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1562,(R u62 Z2768 62),(R u1 Z45 1)⟩,⟨Z554,(R Z1817 u97 97),(R (R Z3258 u123 123) u125 125),Z554⟩,⟨Z995,Z2043,(R (R Z3933 u12 12) u76 76),Z995⟩,⟨Z1220,Z2388,Z1220,Z1220⟩⟩,⟨⟨(R u65 Z118 65),Z1606,(R Z2829 u53 53),(R u65 Z118 65)⟩,⟨Z723,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3325,Z723⟩,⟨(R u85 Z1066 85),(R u57 Z2083 57),Z4064,(R u85 Z1066 85)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2416,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z287,Z1654,(R (R (R Z2885 u52 52) u64 64) u184 184),Z287⟩,⟨Z819,(R u37 Z1960 37),Z3547,Z819⟩,⟨(R u21 Z1133 21),(R u106 Z2250 106),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1425,Z2485,Z1425,Z1425⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z1771,(R u62 (R u57 Z3111 57) 62),(R (R Z455 u89 89) u105 105)⟩,⟨Z944,Z2011,Z3820,Z944⟩,⟨Z1190,(R u62 Z2343 62),Z1190,Z1190⟩,⟨(R u62 Z1515 62),Z2630,(R u62 Z1515 62),(R u62 Z1515 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1529,(R (R Z2644 u113 113) u123 123),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u106 Z492 106),Z1785,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R u106 Z492 106)⟩,⟨(R Z957 u17 17),Z2022,Z3868,(R Z957 u17 17)⟩,⟨Z1197,(R u106 Z2356 106),Z1197,Z1197⟩⟩,⟨⟨(R u65 Z66 65),(R u15 Z1570 15),(R (R (R Z2800 u114 114) u117 117) u126 126),(R u65 Z66 65)⟩,⟨(R u15 Z621 15),(R (R (R Z1844 u44 44) u52 52) u164 164),Z3298,(R u15 Z621 15)⟩,⟨Z1029,Z2050,Z3946,Z1029⟩,⟨Z1227,Z2394,Z1227,Z1227⟩⟩,⟨⟨Z151,Z1634,Z2840,Z151⟩,⟨(R (R u15 Z746 15) u143 143),(R u37 Z1910 37),Z3415,(R (R u15 Z746 15) u143 143)⟩,⟨(R u21 Z1080 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z4150,(R u21 Z1080 21)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2439,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z370,Z1712,Z2909,Z370⟩,⟨(R u26 Z897 26),(R u37 Z1972 37),Z3649,(R u26 Z897 26)⟩,⟨(R u21 Z1144 21),Z2276,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u85 Z1481 85),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1554,Z2692,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u15 Z524 15),Z1797,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R u15 Z524 15)⟩,⟨Z970,Z2026,(R (R Z3918 u12 12) u76 76),Z970⟩,⟨Z1205,(R u106 Z2368 106),Z1205,Z1205⟩⟩,⟨⟨(R u1 Z91 1),Z1580,Z2811,(R u1 Z91 1)⟩,⟨(R (R Z666 u69 69) u79 79),Z1869,(R (R Z3312 u124 124) u126 126),(R (R Z666 u69 69) u79 79)⟩,⟨Z1038,Z2054,Z3960,Z1038⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u15 Z2400 15),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨Z177,Z1640,(R Z2855 u117 117),Z177⟩,⟨(R u15 Z781 15),(R u101 Z1932 101),Z3517,(R u15 Z781 15)⟩,⟨(R u85 Z1104 85),Z2205,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1373,(R (R (R Z2460 u44 44) u64 64) u176 176),Z1373,Z1373⟩⟩,⟨⟨Z404,(R (R Z1734 u33 33) u42 42),(R u57 Z2924 57),Z404⟩,⟨(R u50 (R u26 Z901 26) 50),(R u101 Z1987 101),Z3668,(R u50 (R u26 Z901 26) 50)⟩,⟨(R u85 Z1166 85),(R u101 Z2304 101),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u62 Z1504 62),Z2594,(R u62 Z1504 62),(R u62 Z1504 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u15 Z1559 15),(R u62 (R u50 Z2764 50) 62),(R u1 Z39 1)⟩,⟨(R u15 Z530 15),Z1808,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u15 Z530 15)⟩,⟨(R Z985 u81 81),Z2031,(R (R Z3928 u12 12) u76 76),(R Z985 u81 81)⟩,⟨Z1216,Z2383,Z1216,Z1216⟩⟩,⟨⟨(R u1 Z104 1),Z1588,Z2815,(R u1 Z104 1)⟩,⟨Z684,(R u101 Z1889 101),Z3319,Z684⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2058,Z4056,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u26 Z1305 26),Z2411,(R u26 Z1305 26),(R u26 Z1305 26)⟩⟩,⟨⟨(R Z188 u76 76),Z1649,(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z188 u76 76)⟩,⟨Z791,Z1957,Z3525,Z791⟩,⟨Z1129,(R (R Z2219 u105 105) u123 123),Z1129,Z1129⟩,⟨(R (R Z1390 u89 89) u123 123),Z2482,(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩⟩,⟨⟨(R u1 Z415 1),(R u106 Z1756 106),(R u57 Z2928 57),(R u1 Z415 1)⟩,⟨Z936,(R u101 Z1997 101),Z3742,Z936⟩,⟨Z1182,(R u62 Z2332 62),Z1182,Z1182⟩,⟨(R u26 Z1511 26),(R (R (R Z2616 u52 52) u59 59) u179 179),(R u26 Z1511 26),(R u26 Z1511 26)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u15 Z1563 15),(R u62 (R u50 Z2770 50) 62),(R u65 Z62 65)⟩,⟨Z558,Z1818,(R (R Z3259 u123 123) u125 125),Z558⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2045,(R (R Z3936 u12 12) u76 76),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1222,(R u15 Z2389 15),Z1222,Z1222⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2830 u53 53),(R u65 Z127 65)⟩,⟨(R u15 Z727 15),Z1905,Z3327,(R u15 Z727 15)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2086 u33 33) u42 42),Z4070,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),Z2420,(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z288,Z1655,Z2886,Z288⟩,⟨Z823,(R u37 Z1961 37),Z3635,Z823⟩,⟨(R u21 Z1140 21),(R u106 Z2251 106),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),Z2486,(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩⟩,⟨⟨Z459,Z1773,(R u62 (R u57 Z3112 57) 62),Z459⟩,⟨Z945,Z2016,Z3824,Z945⟩,⟨Z1191,Z2344,Z1191,Z1191⟩,⟨(R u62 Z1516 62),Z2639,(R u62 Z1516 62),(R u62 Z1516 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1540,Z2679,(R u65 Z19 65)⟩,⟨(R u106 Z503 106),(R Z1787 u33 33),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R u106 Z503 106)⟩,⟨(R Z959 u17 17),Z2023,(R (R Z3895 u12 12) u76 76),(R Z959 u17 17)⟩,⟨Z1200,Z2359,Z1200,Z1200⟩⟩,⟨⟨(R u65 Z67 65),Z1571,(R (R (R Z2801 u114 114) u117 117) u126 126),(R u65 Z67 65)⟩,⟨(R u15 Z622 15),Z1865,Z3299,(R u15 Z622 15)⟩,⟨Z1035,Z2051,Z3949,Z1035⟩,⟨Z1228,(R u15 Z2395 15),Z1228,Z1228⟩⟩,⟨⟨Z157,Z1636,Z2841,Z157⟩,⟨Z777,(R u37 Z1911 37),Z3500,Z777⟩,⟨(R u21 Z1081 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z4153,(R u21 Z1081 21)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z400,(R u50 Z1724 50),Z2910,Z400⟩,⟨(R u50 (R u26 Z898 26) 50),(R u37 Z1974 37),Z3661,(R u50 (R u26 Z898 26) 50)⟩,⟨(R Z1154 u151 151),(R u37 Z2278 37),(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨Z35,(R u15 Z1556 15),(R (R Z2695 u114 114) u124 124),Z35⟩,⟨(R u15 Z525 15),Z1799,Z3211,(R u15 Z525 15)⟩,⟨Z971,Z2028,(R (R Z3922 u12 12) u76 76),Z971⟩,⟨Z1206,Z2370,Z1206,Z1206⟩⟩,⟨⟨(R u1 Z92 1),Z1583,Z2812,(R u1 Z92 1)⟩,⟨(R (R Z670 u69 69) u79 79),Z1870,(R (R Z3316 u124 124) u126 126),(R (R Z670 u69 69) u79 79)⟩,⟨Z1040,Z2055,Z4033,Z1040⟩,⟨(R u57 (R u26 Z1245 26) 57),(R u15 Z2401 15),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩⟩,⟨⟨Z179,Z1641,(R Z2858 u117 117),Z179⟩,⟨(R u15 Z785 15),(R u101 Z1934 101),Z3519,(R u15 Z785 15)⟩,⟨(R u85 Z1106 85),Z2214,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1384,(R (R (R Z2461 u44 44) u64 64) u176 176),Z1384,Z1384⟩⟩,⟨⟨Z405,(R u106 Z1749 106),(R u57 Z2925 57),Z405⟩,⟨(R u50 (R u26 Z903 26) 50),(R u101 Z1988 101),Z3670,(R u50 (R u26 Z903 26) 50)⟩,⟨(R u85 Z1168 85),(R u101 Z2317 101),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u26 Z1506 26),Z2607,(R u26 Z1506 26),(R u26 Z1506 26)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1560,(R u50 Z2765 50),(R u1 Z43 1)⟩,⟨(R u15 Z531 15),Z1811,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u15 Z531 15)⟩,⟨Z989,Z2034,(R (R Z3930 u12 12) u76 76),Z989⟩,⟨Z1217,(R u15 Z2386 15),Z1217,Z1217⟩⟩,⟨⟨(R u65 Z115 65),Z1592,Z2823,(R u65 Z115 65)⟩,⟨Z690,(R u101 Z1891 101),Z3321,Z690⟩,⟨(R u85 Z1060 85),(R u57 Z2076 57),Z4058,(R u85 Z1060 85)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),Z2413,(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z262,Z1651,(R (R (R Z2881 u52 52) u64 64) u184 184),Z262⟩,⟨Z793,Z1958,Z3545,Z793⟩,⟨(R u21 Z1130 21),(R (R Z2220 u105 105) u123 123),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R (R Z1391 u89 89) u123 123),Z2483,(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩⟩,⟨⟨(R u65 Z434 65),Z1765,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u65 Z434 65)⟩,⟨Z941,(R u101 Z2000 101),Z3749,Z941⟩,⟨Z1187,Z2333,Z1187,Z1187⟩,⟨(R u26 Z1512 26),(R (R (R Z2618 u52 52) u59 59) u179 179),(R u26 Z1512 26),(R u26 Z1512 26)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u15 Z1565 15),(R u62 (R u50 Z2771 50) 62),(R u65 Z63 65)⟩,⟨(R (R Z559 u76 76) u79 79),Z1825,(R (R Z3260 u123 123) u125 125),(R (R Z559 u76 76) u79 79)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2046,(R (R Z3939 u12 12) u76 76),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1223,Z2390,Z1223,Z1223⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2832 u53 53),(R u65 Z128 65)⟩,⟨(R u15 Z731 15),(R u37 Z1906 37),Z3328,(R u15 Z731 15)⟩,⟨Z1076,(R u106 (R Z2165 u105 105) 106),Z4072,Z1076⟩,⟨Z1341,Z2425,Z1341,Z1341⟩⟩,⟨⟨(R u15 Z305 15),Z1656,Z2903,(R u15 Z305 15)⟩,⟨(R (R Z824 u76 76) u79 79),(R u37 Z1969 37),Z3639,(R (R Z824 u76 76) u79 79)⟩,⟨(R u21 Z1141 21),Z2254,(R u21 Z1141 21),(R u21 Z1141 21)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),Z2487,(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩⟩,⟨⟨(R u26 Z465 26),Z1774,(R u57 Z3117 57),(R u26 Z465 26)⟩,⟨Z946,Z2017,Z3825,Z946⟩,⟨Z1193,(R u62 Z2345 62),Z1193,Z1193⟩,⟨(R u62 (R u26 Z1518 26) 62),(R (R Z2641 u113 113) u123 123),(R u62 (R u26 Z1518 26) 62),(R u62 (R u26 Z1518 26) 62)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
