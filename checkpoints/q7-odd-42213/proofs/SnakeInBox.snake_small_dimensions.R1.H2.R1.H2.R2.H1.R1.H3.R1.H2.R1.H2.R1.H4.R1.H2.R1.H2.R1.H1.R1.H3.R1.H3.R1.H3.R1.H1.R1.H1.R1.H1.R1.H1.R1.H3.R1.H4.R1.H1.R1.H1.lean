import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2347554 : Store4 := (node (node (node (node (node (lf 155653) (lf 125358017388676) (lf 7047274597) (lf 3178845)) (node (lf 12013723795) (lf 6510223437) (lf 62129722695729) (lf 3539327)) (node (lf 6778363941) (lf 15101272279) (lf 9445872513900345000124) (lf 6778363941)) (node (lf 4093943829) (lf 140202699579599) (lf 3309861) (lf 4093943829))) (node (node (lf 13221601413) (lf 1477237857751449668) (lf 62129722662957) (lf 3375461)) (node (lf 1252047976952643590) (lf 1008921229322190992) (lf 2007267) (lf 131955757547606)) (node (lf 1368201) (lf 68725718605853) (lf 9445881521099734106334) (lf 1368201)) (node (lf 12550824091) (lf 123709890961617) (lf 3522869) (lf 12550824091))) (node (node (lf 13355901063) (lf 7315628109) (lf 139104127590573) (lf 3211631)) (node (lf 85837127663781805736280076) (lf 46734814781461) (lf 16443547861) (lf 85837127663781805736280076)) (node (lf 15906250925) (lf 123709890928845) (lf 1157564759124345056) (lf 15906250925)) (node (lf 138551150198940) (lf 13134568226422340206660) (lf 3178821) (lf 138551150198940))) (node (node (lf 11745222791) (lf 5302181903) (lf 140203907735783) (lf 3449251)) (node (lf 14966841487) (lf 1761367) (lf 17114833147) (lf 14966841487)) (node (lf 11745419407) (lf 69825498701903) (lf 3178761) (lf 11745419407)) (node (lf 175926021685280) (lf 13208364209916567371814) (lf 3359055) (lf 175926021685280)))) (node (node (node (lf 1204357) (lf 6912925767) (lf 15638257893) (lf 3318163)) (node (lf 1946329107) (lf 7584096337) (lf 13577312605488242360368) (lf 1753174)) (node (lf 15369347237) (lf 6376104027) (lf 2089087) (lf 15369347237)) (node (lf 169328817504276) (lf 9371954918371161194702) (lf 3309863) (lf 169328817504276))) (node (node (lf 7231862348606289805445) (lf 1477237857751433224) (lf 68726792429645) (lf 3506533)) (node (lf 1270046982634954770) (lf 5839167571) (lf 2023635) (lf 139653010145376)) (node (lf 1044931881714614408) (lf 68725987057741) (lf 9445881518900173848766) (lf 1044931881714614408)) (node (lf 8389107771) (lf 9445746397715736690848) (lf 3473719) (lf 8389107771))) (node (node (lf 9731907719) (lf 14027432077) (lf 1135039063399170220) (lf 3408241)) (node (lf 121506840682637) (lf 1531270608053633044) (lf 17114783975) (lf 121506840682637)) (node (lf 12684992653) (lf 123709890863261) (lf 3227907) (lf 12684992653)) (node (lf 8523341883) (lf 130307766132933) (lf 3375433) (lf 8523341883))) (node (node (lf 6493974569610265067656) (lf 14027448519) (lf 140203907735727) (lf 3391869)) (node (lf 999903581619536014) (lf 1540282755446358038) (lf 17114816699) (lf 999903581619536014)) (node (lf 16040452239) (lf 12913288357382577635406) (lf 3326229) (lf 16040452239)) (node (lf 5704884293) (lf 131407143526599) (lf 3424597) (lf 5704884293)))) (node (node (node (lf 1409359877) (lf 56630687883271) (lf 1908967) (lf 3473761)) (node (lf 5704425477) (lf 132506252353743) (lf 9445818464106941382832) (lf 1966192)) (node (lf 6912532487) (lf 16846135515) (lf 1720444884831944766) (lf 6912532487)) (node (lf 20804059158) (lf 53332555735073) (lf 3244331) (lf 20804059158))) (node (node (lf 2617434119) (lf 1695949) (lf 13429788191944442740780) (lf 3424615)) (node (lf 12550643867) (lf 12470404365078758055954) (lf 1859795) (lf 138554572243056)) (node (lf 1532077) (lf 68725718491165) (lf 141304359002337) (lf 1532077)) (node (lf 8389107757) (lf 194620404039779) (lf 3473723) (lf 8389107757))) (node (node (lf 112709673787525) (lf 15906480269) (lf 62129856897103) (lf 3506545)) (node (lf 8117414157133615939724) (lf 121510599237829) (lf 2105561) (lf 8117414157133615939724)) (node (lf 1433647) (lf 139103053717661) (lf 3318163) (lf 1433647)) (node (lf 8523341871) (lf 8707908163813707907236) (lf 3490121) (lf 8523341871))) (node (node (lf 7674638256168252850312) (lf 16040714439) (lf 131407143362735) (lf 3506557)) (node (lf 6509830173) (lf 9076798002144061571270) (lf 1711436586065690684) (lf 6509830173)) (node (lf 7583703057) (lf 123710025162959) (lf 3195163) (lf 7583703057)) (node (lf 6778560517) (lf 9076870068535266394310) (lf 3359063) (lf 6778560517)))) (node (node (node (lf 2483200005) (lf 127008023044231) (lf 1974505) (lf 3195235)) (node (lf 85771907383428) (lf 123709085556881) (lf 811091) (lf 125354795368476)) (node (lf 15503515783) (lf 53332555817045) (lf 141304358985919) (lf 15503515783)) (node (lf 12685107379) (lf 1585320401457250336) (lf 3391797) (lf 12685107379))) (node (node (lf 11208302727) (lf 6241787981) (lf 139104396091597) (lf 3228009)) (node (lf 33537051025429) (lf 14698602707) (lf 2007269) (lf 33537051025429)) (node (lf 3288703013) (lf 123709890977949) (lf 17249050865) (lf 3288703013)) (node (lf 139100906021021) (lf 57731139264549) (lf 3440961) (lf 139100906021021))) (node (node (lf 918828891648401540) (lf 6376005711) (lf 69826438291503) (lf 3424627)) (node (lf 14966841505) (lf 9003002018649834406036) (lf 8389615707) (lf 14966841505)) (node (lf 4228243495) (lf 53332690034775) (lf 3449251) (lf 4228243495)) (node (lf 4228358177) (lf 57731273252903) (lf 3244363) (lf 4228358177))) (node (node (lf 5570207763) (lf 1712209) (lf 62129856946257) (lf 3408255)) (node (lf 15100813469) (lf 9076798002144061472918) (lf 141304224768237) (lf 15100813469)) (node (lf 16174686381) (lf 17114603743) (lf 3178785) (lf 16174686381)) (node (lf 125908377247941) (lf 9076870068535266164902) (lf 3490135) (lf 125908377247941))))) (node (node (node (node (lf 155655) (lf 1630279) (lf 7584161895) (lf 3277149)) (node (lf 12013756563) (lf 7583965261) (lf 13577312605488510992464) (lf 1179664)) (node (lf 6778298373) (lf 15101272277) (lf 9445872513899808129212) (lf 6778298373)) (node (lf 20670021668) (lf 14967038159) (lf 3326245) (lf 20670021668))) (node (node (lf 11074183301) (lf 1477224662940811272) (lf 68727060930637) (lf 3391845)) (node (lf 14429642899) (lf 1080978823360118928) (lf 2007251) (lf 125359358771296)) (node (lf 1450149) (lf 53332555767885) (lf 9445881521099734106302) (lf 1450149)) (node (lf 1548349) (lf 9445746397716005191888) (lf 3359031) (lf 1548349))) (node (node (lf 13356032135) (lf 14027432133) (lf 130307497500845) (lf 3285391)) (node (lf 85837127663781805736230924) (lf 51132995510293) (lf 2089207) (lf 85837127663781805736230924)) (node (lf 12684992677) (lf 139103322218709) (lf 3162371) (lf 12684992677)) (node (lf 138551150084252) (lf 13134568226422340206628) (lf 3227973) (lf 138551150084252))) (node (node (lf 13892968591) (lf 7449862223) (lf 132507192058063) (lf 3187075)) (node (lf 855771900466610318) (lf 52232641470487) (lf 16980599003) (lf 855771900466610318)) (node (lf 16040452263) (lf 69825364451415) (lf 3211529) (lf 16040452263)) (node (lf 175926021586976) (lf 13208337187768711561254) (lf 3277139) (lf 175926021586976)))) (node (node (node (lf 1204359) (lf 5839052807) (lf 15638257893) (lf 3375457)) (node (lf 5704425491) (lf 6510223377) (lf 13577312604388730732592) (lf 1835104)) (node (lf 15369281669) (lf 6376087635) (lf 69827243663455) (lf 15369281669)) (node (lf 4228177943) (lf 1843297) (lf 3326247) (lf 4228177943))) (node (node (lf 1105927) (lf 647245) (lf 68726792429613) (lf 3539301)) (node (lf 1270064574820999186) (lf 6107603027) (lf 2056419) (lf 126459138850916)) (node (lf 385069) (lf 68725987057693) (lf 9408965512754617893054) (lf 385069)) (node (lf 499757) (lf 9445746396616225063072) (lf 3506487) (lf 499757))) (node (node (lf 9731907717) (lf 14832738501) (lf 1135037413527748780) (lf 3441009)) (node (lf 6936696433977169445004) (lf 1531274456545656852) (lf 17114783959) (lf 6936696433977169445004)) (node (lf 15906349229) (lf 139103322218653) (lf 3252619) (lf 15906349229)) (node (lf 516143) (lf 130307497435301) (lf 3408201) (lf 516143))) (node (node (lf 7674566190327676371080) (lf 14966989007) (lf 132507191861423) (lf 3416479)) (node (lf 999903581216882830) (lf 1540278906820018198) (lf 2072701) (lf 999903581216882830)) (node (lf 1450033) (lf 123710025195735) (lf 3211543) (lf 1450033)) (node (lf 6778626117) (lf 131407143526567) (lf 3473749) (lf 6778626117)))) (node (node (node (lf 2483101701) (lf 12027736550504854511622) (lf 16175145189) (lf 3490145)) (node (lf 10182981046450943836164) (lf 123709085573265) (lf 9445818463007429755056) (lf 2064508)) (node (lf 1324114368627269638) (lf 14967070875) (lf 1720444884026638398) (lf 1324114368627269638)) (node (lf 4228358203) (lf 1585320401457348688) (lf 3309867) (lf 4228358203))) (node (node (lf 4764917767) (lf 1794255) (lf 139104396091621) (lf 3457383)) (node (lf 14698127515) (lf 14430150867) (lf 1859763) (lf 139654083887216)) (node (lf 1532079) (lf 105181121531399715726917660) (lf 17249067249) (lf 1532079)) (node (lf 8389107741) (lf 15504023779) (lf 3350935) (lf 8389107741))) (node (node (lf 95118293082253) (lf 8707854109071898083468) (lf 69826572574799) (lf 3539313)) (node (lf 8117414157133615890572) (lf 119311307415701) (lf 1153056760913527000) (lf 8117414157133615890572)) (node (lf 3288719399) (lf 139103053652125) (lf 3326211) (lf 3288719399)) (node (lf 17114325179) (lf 9003056068993060733092) (lf 3539273) (lf 17114325179))) (node (node (lf 7674638256168252833928) (lf 13893165199) (lf 1080995317645164718) (lf 3539325)) (node (lf 6509830161) (lf 8191327264458147414166) (lf 1711436586065559612) (lf 6509830161)) (node (lf 11879702673) (lf 140202833862871) (lf 3293467) (lf 11879702673)) (node (lf 55531042086981) (lf 9076870068535266394278) (lf 3408215) (lf 55531042086981)))) (node (node (node (lf 4630683653) (lf 117661570228358) (lf 1941613) (lf 3228003)) (node (lf 1237015) (lf 132505178579089) (lf 203417839222866) (lf 126454307012636)) (node (lf 126455515504774) (lf 68725987057755) (lf 141304358887647) (lf 126455515504774)) (node (lf 12685107355) (lf 1585320401323032608) (lf 3424565) (lf 12685107355))) (node (node (lf 13355786375) (lf 7315529805) (lf 139104396091565) (lf 3178861)) (node (lf 51129505521685) (lf 14430134419) (lf 2007253) (lf 51129505521685)) (node (lf 7315267629) (lf 139103053766869) (lf 17249050849) (lf 7315267629)) (node (lf 139100905906333) (lf 59930162520133) (lf 3506497) (lf 139100905906333))) (node (node (lf 9731956871) (lf 7449747535) (lf 13503521126143398363182) (lf 3506547)) (node (lf 12819062935) (lf 9002984002601856041108) (lf 8389615675) (lf 12819062935)) (node (lf 7449468967) (lf 69825498701915) (lf 3514795) (lf 7449468967)) (node (lf 4228259873) (lf 61029808365607) (lf 3260747) (lf 4228259873))) (node (node (lf 10134659219) (lf 6510223439) (lf 62129856946225) (lf 3441023)) (node (lf 15100813457) (lf 9076798001593970114710) (lf 141304224768221) (lf 15100813457)) (node (lf 16174686353) (lf 140202699612375) (lf 3244321) (lf 16174686353)) (node (lf 117111747289221) (lf 9076870067985174806694) (lf 3539287) (lf 117111747289221))))) (node (node (node (node (lf 141838207991812) (lf 5839118407) (lf 7584161893) (lf 3211615)) (node (lf 7748434236364146507923) (lf 5436448785) (lf 13577312605488510992432) (lf 1277980)) (node (lf 1315106069726666756) (lf 123159866687700) (lf 9335178535360133824700) (lf 1315106069726666756)) (node (lf 20670021652) (lf 17114587351) (lf 3211559) (lf 20670021652))) (node (node (lf 13221666949) (lf 1477237857080344584) (lf 68727060930605) (lf 3424613)) (node (lf 14429642887) (lf 1080987069898670224) (lf 2056439) (lf 126458870415456)) (node (lf 1351817) (lf 68725987057749) (lf 9445881521099733975230) (lf 1351817)) (node (lf 499771) (lf 9445746397716005191840) (lf 3408183) (lf 499771))) (node (node (lf 1122313) (lf 14832771277) (lf 139104127393965) (lf 3342703)) (node (lf 88521223348365) (lf 1531274456545771588) (lf 2023655) (lf 88521223348365)) (node (lf 11611185293) (lf 123709890928797) (lf 3187075) (lf 11611185293)) (node (lf 1564735) (lf 13134550210374361710628) (lf 3342661) (lf 1564735))) (node (node (lf 927837190414786694) (lf 7449731087) (lf 132507192058031) (lf 3219847)) (node (lf 999887088542466190) (lf 52232641372183) (lf 16980598971) (lf 999887088542466190)) (node (lf 12819226767) (lf 69825364418639) (lf 3178773) (lf 12819226767)) (node (lf 175925887369248) (lf 13208364209916567142438) (lf 3375445) (lf 175925887369248)))) (node (node (node (lf 9798992004) (lf 6912794631) (lf 16175145191) (lf 3408225)) (node (lf 1946329093) (lf 7583965201) (lf 9445818464107210014928) (lf 1867876)) (node (lf 1368103) (lf 8255168603) (lf 1720444884832075870) (lf 1368103)) (node (lf 20804255782) (lf 53332690051105) (lf 3162411) (lf 20804255782))) (node (node (lf 2617319431) (lf 745551) (lf 13429734148748914294828) (lf 3359079)) (node (lf 1270064576834265106) (lf 5704933395) (lf 2056403) (lf 131956831289446)) (node (lf 163831125229612) (lf 68725718556749) (lf 17249067261) (lf 163831125229612)) (node (lf 499741) (lf 1859683) (lf 3522871) (lf 499741))) (node (node (lf 1155085) (lf 15906480325) (lf 1957999) (lf 3457393)) (node (lf 8117288054694580748428) (lf 119311307530437) (lf 16577781975) (lf 8117288054694580748428)) (node (lf 15906218125) (lf 139103053717709) (lf 3260675) (lf 15906218125)) (node (lf 1040447) (lf 9003074085041039229124) (lf 3424585) (lf 1040447))) (node (node (lf 7674638247921714299016) (lf 16040730831) (lf 140203773452495) (lf 3441021)) (node (lf 1318945) (lf 1540282755446259734) (lf 68727732019293) (lf 1318945)) (node (lf 7583703087) (lf 140202833862875) (lf 3277079) (lf 7583703087)) (node (lf 6778691653) (lf 127008828350631) (lf 3490133) (lf 6778691653)))) (node (node (node (lf 4630585349) (lf 127008023109831) (lf 16175145189) (lf 3514795)) (node (lf 117108525670547) (lf 132505178595473) (lf 1007715) (lf 2080894)) (node (lf 11745419399) (lf 9224371956933029675162) (lf 14093884496544365527102) (lf 11745419399)) (node (lf 11585104751533025091610) (lf 1585320401457348640) (lf 3326251) (lf 11585104751533025091610))) (node (node (lf 9597689991) (lf 14631420108) (lf 132507057823949) (lf 3539303)) (node (lf 14698111123) (lf 14698586323) (lf 9224480056518695862450) (lf 139654889193596)) (node (lf 12483674284) (lf 123709890978005) (lf 17249067233) (lf 12483674284)) (node (lf 8389107757) (lf 1876069) (lf 3375425) (lf 8389107757))) (node (node (lf 112710479126669) (lf 1695823) (lf 69826572574767) (lf 3359091)) (node (lf 12819112091) (lf 9003002018649834406084) (lf 2056315) (lf 12819112091)) (node (lf 4228259887) (lf 9298167940976811278492) (lf 3350935) (lf 4228259887)) (node (lf 17114325167) (lf 9003074085041038983332) (lf 3162443) (lf 17114325167))) (node (node (lf 1543675923) (lf 16040845519) (lf 1144046262788145326) (lf 3359103)) (node (lf 1297089471455658000) (lf 9076798002144061571222) (lf 14020088513050138345532) (lf 1297089471455658000)) (node (lf 16174686383) (lf 15101321431) (lf 3391773) (lf 16174686383)) (node (lf 55531042021381) (lf 8781695141208057757862) (lf 3424599) (lf 55531042021381)))) (node (node (node (lf 4630814725) (lf 126457663250566) (lf 68727060930661) (lf 3309923)) (node (lf 5838659603) (lf 132506252353681) (lf 2023669) (lf 131951865233436)) (node (lf 1368229) (lf 53332555816989) (lf 140204578824415) (lf 1368229)) (node (lf 12819325107) (lf 123710025179345) (lf 3473717) (lf 12819325107))) (node (node (lf 11208351879) (lf 6241755205) (lf 132507057627309) (lf 3309933)) (node (lf 51131384569877) (lf 1744981) (lf 16980549861) (lf 51131384569877)) (node (lf 7315234853) (lf 121510733455517) (lf 141304224686305) (lf 7315234853)) (node (lf 103916332482716) (lf 59930162520101) (lf 3522881) (lf 103916332482716))) (node (node (lf 11745239183) (lf 6375989319) (lf 13503584177088541343790) (lf 3539315)) (node (lf 14966546575) (lf 9003002017000365523092) (lf 8523833435) (lf 14966546575)) (node (lf 7449600047) (lf 53332690001999) (lf 3547567) (lf 7449600047)) (node (lf 4094042145) (lf 61029808136231) (lf 3293515) (lf 4094042145))) (node (node (lf 10403094675) (lf 7583965263) (lf 62129856913457) (lf 3473791)) (node (lf 123705863938193) (lf 123709622509781) (lf 9445872513900345131228) (lf 123705863938193)) (node (lf 12550824083) (lf 14967070935) (lf 3178789) (lf 12550824083)) (node (lf 125908377182341) (lf 1908841) (lf 3391835) (lf 125908377182341))))) (node (node (node (node (lf 1106053) (lf 6912860231) (lf 1621357445551800420) (lf 3293535)) (node (lf 1220629) (lf 62128917192781) (lf 13577312605488510795824) (lf 1736788)) (node (lf 11611185285) (lf 1794139) (lf 9445872510601273245884) (lf 11611185285)) (node (lf 20669825044) (lf 17114587343) (lf 3227943) (lf 20669825044))) (node (node (lf 13221798021) (lf 1477237857751449608) (lf 62129722466349) (lf 3457381)) (node (lf 1269787) (lf 1728595) (lf 2023651) (lf 131956428636256)) (node (lf 1908913) (lf 53332555767837) (lf 9445881521099197104318) (lf 1908913)) (node (lf 8389107771) (lf 9445746397716005126304) (lf 3424567) (lf 8389107771))) (node (node (lf 1188959098322862084) (lf 15906513101) (lf 1080994217999302828) (lf 3375473)) (node (lf 103914654638229) (lf 1531274456545771540) (lf 2023639) (lf 103914654638229)) (node (lf 15906218149) (lf 139103322218701) (lf 3195139) (lf 15906218149)) (node (lf 516155) (lf 13134568226422339960868) (lf 3211591) (lf 516155))) (node (node (lf 26940249612297) (lf 100949364644900102929432590) (lf 140203907735759) (lf 3375485)) (node (lf 999903581619568790) (lf 1540282755446358086) (lf 17114816731) (lf 999903581619568790)) (node (lf 16040583343) (lf 12913288357932669026382) (lf 3293461) (lf 16040583343)) (node (lf 1613893) (lf 128108608413863) (lf 3391829) (lf 1613893)))) (node (node (node (lf 1089541) (lf 56630687948871) (lf 16175145191) (lf 3440993)) (node (lf 5704491029) (lf 62128917192721) (lf 9445818464107210014896) (lf 1884262)) (node (lf 6912598055) (lf 104576584825608357357961242) (lf 1720444884832075838) (lf 6912598055)) (node (lf 20804255766) (lf 53332689952801) (lf 3195179) (lf 20804255766))) (node (node (lf 4764803079) (lf 181425459019852) (lf 13429788193594314162220) (lf 3408231)) (node (lf 10537361555) (lf 5839151123) (lf 2056371) (lf 139653412798566)) (node (lf 1433773) (lf 68725718556701) (lf 141304359002353) (lf 1433773)) (node (lf 1024061) (lf 6913040483) (lf 3359035) (lf 1024061))) (node (node (lf 86321394720901) (lf 13758931085) (lf 69826572574823) (lf 3482023)) (node (lf 8117414157133615939732) (lf 119311307530389) (lf 2023641) (lf 8117414157133615939732)) (node (lf 8707709976289488437388) (lf 121510330736797) (lf 3293443) (lf 8707709976289488437388)) (node (lf 8523341871) (lf 9003074085041039229092) (lf 3457353) (lf 8523341871))) (node (node (lf 7674638256168252850316) (lf 14966972615) (lf 140203773452463) (lf 3473789)) (node (lf 2214830097) (lf 122610110881991) (lf 1711436586065690716) (lf 2214830097)) (node (lf 7583703085) (lf 15101321435) (lf 3293463) (lf 7583703085)) (node (lf 5704818693) (lf 131407143297191) (lf 3539285) (lf 5704818693)))) (node (node (node (lf 2483134469) (lf 127007486173319) (lf 1908965) (lf 3539297)) (node (lf 117108525670533) (lf 132506252353741) (lf 1007699) (lf 123155772080156)) (node (lf 15503581351) (lf 1810525) (lf 141304358985967) (lf 15503581351)) (node (lf 12819341499) (lf 12986944728738600452128) (lf 3375413) (lf 12819341499))) (node (node (lf 10134560903) (lf 1679437) (lf 132507057823917) (lf 3211625)) (node (lf 1286173) (lf 14295916691) (lf 2072821) (lf 1286173)) (node (lf 1417261) (lf 139103322218715) (lf 141304358904033) (lf 1417261)) (node (lf 8389107741) (lf 59930430972003) (lf 3408193) (lf 8389107741))) (node (node (lf 112711552868493) (lf 5436465223) (lf 69826438291535) (lf 3391859)) (node (lf 12819112087) (lf 8117540287063797563540) (lf 8523849851) (lf 12819112087)) (node (lf 7449485359) (lf 1826911) (lf 3416479) (lf 7449485359)) (node (lf 139650796044462) (lf 1892455) (lf 3195211) (lf 139650796044462))) (node (node (lf 1812111379) (lf 16040714383) (lf 1974385) (lf 3383707)) (node (lf 10805813393) (lf 9076770979996205891734) (lf 1711436585126035516) (lf 10805813393)) (node (lf 11879686289) (lf 15101321423) (lf 3522845) (lf 11879686289)) (node (lf 11953940565911115702276) (lf 9076843046387410583718) (lf 3473751) (lf 11953940565911115702276)))) (node (node (node (lf 13221568645) (lf 7047012421) (lf 62129722662989) (lf 3342691)) (node (lf 5838659591) (lf 1080987069898670284) (lf 2056437) (lf 139648446742556)) (node (lf 1450151) (lf 68725718605909) (lf 140203773386943) (lf 1450151)) (node (lf 12819325083) (lf 141302345490593) (lf 3506485) (lf 12819325083))) (node (node (lf 13355835527) (lf 7315497029) (lf 139104127590605) (lf 3342701)) (node (lf 85835946946058649289785356) (lf 51132995624981) (lf 16980549845) (lf 85835946946058649289785356)) (node (lf 7315365933) (lf 139103053766813) (lf 17248952545) (lf 7315365933)) (node (lf 138551150198956) (lf 59930162274341) (lf 3547567) (lf 138551150198956))) (node (node (lf 13892722831) (lf 7449731143) (lf 13503584176538181550126) (lf 3252619)) (node (lf 14966513807) (lf 9003002018649834291348) (lf 8523833403) (lf 14966513807)) (node (lf 16040468655) (lf 69825498701911) (lf 3383707) (lf 16040468655)) (node (lf 175926021685296) (lf 13208364209916567371846) (lf 3342667) (lf 175926021685296))) (node (node (lf 12013707411) (lf 62128917192783) (lf 62129722695761) (lf 3506559)) (node (lf 1351717) (lf 14564384981) (lf 9445872513900345131196) (lf 1351717)) (node (lf 12483715218) (lf 17114587355) (lf 3227941) (lf 12483715218)) (node (lf 116561924366468) (lf 62129454243941) (lf 3440987) (lf 116561924366468))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9a35bc20905cd 0x144235cc20f06ba 0xaa417446bb89ae 0x50c0a280ca8d7b) (w 0x51624b85108197 0x192435fc66b0c45 0x141c24f85028d83 0x132c1c082f08a07)) (q (w 0x1b0e33b85f08a0f 0x19dc2d146c58b92 0x1b2633586688d8f 0x1b3627786cb8c1a) (w 0xf461e884a107a9 0x15141eac57d0209 0x143a367c0050a86 0x12b429046d1889e))) (q (q (w 0x16ac0c746d38952 0x8d236ac5f90ab6 0x3236bc37706de 0xb6401286d9812a) (w 0x128c16b46db85aa 0x12b416c42d785be 0x13f216fc4bf09fa 0x1b7e25f86dd89c2)) (q (w 0x19d2370c2a9058d 0x1b9633386e38cee 0xbce17984a905f1 0x120c27786c90c91) (w 0x12dc29686dc85f3 0x1b9e25284fc8dbb 0x15d2374c3af07bd 0x19dc2f246eb8cd6)))) (q (q (q (w 0x126a377c5f10ddb 0x16da32ac55f0caa 0x15d62ba86f18cd6 0x182a379c4e10a01) (w 0x1bde33a86f58cee 0x12dc26946f98732 0x1bf625d84d28df7 0x166a37fc52d09a5)) (q (w 0x184c1cc47018cc2 0x17da381c5bb0ab6 0xf12382c6330c9e 0x19ac2f347078932) (w 0x17c2385c60d0e13 0x18341cd46f58dea 0x168c0c6470d8aae 0x1c3638685e68e1f))) (q (q (w 0x184a388c6f505cd 0x1c562dd87138c2a 0x143238bc6f10b31 0x19842f4471989ae) (w 0x156c2cf81868e37 0x125c286471d8bda 0x157c387471f85ce 0x135c287470f8c16)) (q (w 0x1c8e38181e48e43 0x135c392c1cd0a21 0x1ca629886f28e4f 0x16d22b8c6650ae1) (w 0x15ac050472b8d8e 0x1cb633b86468ad7 0x10cc281472f8c5a 0x15462a8856e8e63))))) (q (q (q (q (w 0x8bc2c986090bb9 0x1fc006456f825a 0x984132871e8e67 0x4b42aa859484c3) (w 0x16560a282e684cb 0xb6238fc44f0a25 0x8d239ac351097e 0x1ce619e8737869e)) (q (w 0x140a39dc66b0b31 0x167a39ec3530872 0xb2239fc5ed0c2a 0x193c2f5471d8e3a) (w 0x1c3416547418c4e 0x1d0e30a85ec8e1b 0x1442316c6770c59 0xcfc11a474589ba))) (q (q (w 0x164e2c9812c8e8f 0x1a12396c72d0ce9 0x5e424947498696 0x1d360a282e88e97) (w 0x19b23a7c72b03c1 0x1ce436d47018e02 0x1d4e330866c8ea3 0xd523aac70109e5)) (q (w 0xb643a881fb0622 0x1b94278431185b6 0x63436386668eaf 0x1d6626b81cd09e6) (w 0x1d6e34a85330d21 0x7823aec1cd0319 0x1d3c0c6475f8b6a 0x1a323b0c1cd0e9f)))) (q (q (q (w 0x106c20e8763879e 0x28c188800c8ecb 0xd5c04382f50a56 0x7841cb8185038a) (w 0x15642db860d0b36 0x13dc334866d0aae 0x1a4419582890eca 0x1a5429685330d26)) (q (w 0x1a1407881ad0ec2 0x4341c58751023a 0xc4626284bb0566 0x7841cbc6f10cd1) (w 0x1d9e0d787588de3 0x38c13783130711 0x13ec16c431381d2 0x15743394389896a))) (q (q (w 0x1d563aa81828ed3 0x1a523b5c0f10ec1 0x1a523b6c35f0a56 0x1cca3b5c52d0ed6) (w 0xd5416a82d9004a 0x4341c584b50ed6 0x1db2399c0b70976 0x17c40c682e7038a)) (q (w 0x1d943ad476d8b46 0x13cc27b80ff09ae 0x157c2cb86670306 0x1dac349832b0eda) (w 0x80c39982a709a6 0x12ec2698043021a 0x3fc2cc81888e67 0x80430683cf0aae)))))) (q (q (q (q (q (w 0xd7c14480250732 0x1a4404382d501e2 0xe2427c84fb0d2a 0x134c0d6852d0a72) (w 0xe2625784ad0976 0x19b42ac859b0309 0xcac16c84f3010e 0x13541c4869306aa)) (q (w 0x8cc1378733095a 0x10c1c582e10436 0xd5625d81ad016e 0xd5434482150621) (w 0x134c1f683ef0086 0xd561f384c50976 0xd5411883110435 0x134c1f683ef0086))) (q (q (w 0xc4625d83e7098a 0xe6c04d80ed01d1 0x168c30682890322 0x14642af85570d22) (w 0x1a5433386690a66 0x4340d7875909e6 0xc5c1a8869309aa 0x1d4436d827304de)) (q (w 0x12ec2698043095a 0xc4434283e7098a 0x86c159875086ab 0x17e42ca43898086) (w 0x16ac2ac855b0cf6 0x7341af818d0b4e 0x3b40388682895f 0x16d40ef81e102e2)))) (q (q (q (w 0x6bc0c685a30abe 0x14ac3498691038a 0x12bc34a852d0a66 0x9bc3448121023e) (w 0xe241398269042a 0x80c188868506aa 0x12ec26983ef021a 0x17d2188c3e7098a)) (q (w 0xe2633d83558cc2 0x19842e644f985ce 0x12ba28cc60f09f7 0x1da42784595821a) (w 0x6343b286db8b5a 0x47424881af0d22 0x13840e28693023e 0x1a54290852909aa))) (q (q (w 0x165608684c50b2a 0x169a399c4e10a41 0x6342d3c67b0cc2 0x13442ca47518a22) (w 0x1d9632f85488b2b 0x11223b4c3cd0d19 0x51e1e683d3028e 0x8bc00287650bb1)) (q (w 0x1b3636683928ecb 0x1dae2ab866909e5 0x16523b6c6cb09e5 0x1a2410d826904de) (w 0x80c25d831105fe 0xfb41f783e70086 0x135c20e875a8623 0xb9a2cac4f309ee))))) (q (q (q (q (w 0x6bc2ca475b86be 0xb142f485590cda 0x1a4c346832503da 0x165615484b70972) (w 0x79c0f6841b0ed1 0x179433382c509de 0x135c17385f10abe 0x1da619282a906be)) (q (w 0x183434180f30735 0x11240a0855700da 0x9c16283cf0bce 0x79c0ff8021003e) (w 0x1a1c3498325028e 0x179c33585ca8edf 0xb143b9c2210ee3 0x1dbc34681ed080a))) (q (q (w 0x1a5429986910512 0xaa434983250ed2 0x165610186870b2a 0x165429684af0d29) (w 0x86c118827304d2 0x10c086820305c2 0x165618883ed07ce 0xcfe059833f0629)) (q (w 0x1da627180f10d0a 0xc9c18a80b30d09 0x1da4387839b062e 0x8d415c84e3039a) (w 0x8541888687021a 0x14b434a85950d12 0x1c3e29c86910512 0x7b4346843f0799)))) (q (q (q (w 0x10fc1e7476983ce 0x884202868d0edf 0x6342d1855f0b92 0x434101811d039a) (w 0x1da425b83ed07ce 0x1a1c1f683e70e1e 0x14b434a84b70622 0x1c3e29c86910512)) (q (w 0x1da60dc81bb0269 0x53a3a3c3530e8d 0x4d4006802302ee 0x34c06884e500fa) (w 0xa7c12382490a0a 0x1f63b48747054a 0x3a4072819f03ad 0x75e2aa8552833f))) (q (q (w 0x15040bf84e70969 0x1a52124c4490262 0x922152c5330ece 0x51c15c81ff0012) (w 0x4741e94147846a 0xe2c0a3824d0493 0x51c08e83ce828f 0x1a4c192810d054a)) (q (w 0xa9434841478d0e 0x155634684050aa7 0x1a4c192810d028e 0x12e42aa47678d0e) (w 0x7b4124868c8aab 0x15543b3424983ce 0x1a1c3498325021a 0x10740a3868c8aab))))))) (q (q (q (q (q (q (w 0x19a4162849709de 0x8842e585570bce 0xc9410186910492 0x43415286870d26) (w 0x51e3438693064a 0x188c16284990781 0x172c124c5570bce 0x7b43488221083a)) (q (w 0x51c25c868d054a 0xc9408682030aaa 0x154a0a3c6870d26 0x43426281470512) (w 0x1a2410a83ed07ce 0xc443438693064a 0xa962ca870f028f 0x16ac2a9c6150bf1))) (q (q (w 0x12ba2cac2e70aab 0x76435d44af8406 0x199c33d839509e6 0x17d42af85590c16) (w 0x135c15482e70be2 0x1a543498147064a 0x1a1c10185330a72 0x17d615283570622)) (q (w 0x9bc10d82e1028d 0x1a520a3c2a50086 0x168c0a3852d0eba 0xa241c9860b0abe) (w 0x1a441528357021a 0xf4c34641478bea 0xdf402a82348c47 0x3cc03e868300e6)))) (q (q (q (w 0x157c305839901da 0x45c08f81210b46 0x4341c581cd031a 0xa2413783570086) (w 0xc9c34285f50d22 0x1a4c2968695096e 0x1a1c1528147064a 0x12bc344407d8622)) (q (w 0x1a4c296869500fa 0x1a1c0868147064a 0x138c25a407d8622 0xc9c04782c6828f) (w 0x8d42228134854b 0x140c28084e309ca 0x134a257c7470ed2 0xe2c2fac4c5060a))) (q (q (w 0xc44170807d07ce 0xb141dd849a8e1f 0x1a3419284d709de 0x1c3c25b84b90d26) (w 0x17c42af86670bca 0xb9c2f985570cae 0x1a1c154820306be 0x7b431143bb8622)) (q (w 0x1a12311c2c503ce 0x6bc0d68693095e 0x1a4c19287588e1f 0x1d840788685095e) (w 0x12be08681170e1e 0x12ba387c4d709e5 0x1f41dd8689042a 0xeee18886870d2a))))) (q (q (q (q (w 0x1d62257c6cb0735 0x1a4c19281af021a 0x1a1c34a83bb096e 0xe1429043bb8622) (w 0x199c2794767893e 0x6342d1855f035e 0x134c1778529038a 0x125c15486890ece)) (q (w 0x188a2d1c325021a 0x13cc33685590bd2 0xc14177852109aa 0xfb41c5811d035e) (w 0x1a1c1dd85a3064a 0x131426983ef0622 0x6322f4c07d07ce 0xb9c2fc855b0b56))) (q (q (w 0x1d9c34445f9838a 0x168c08682030bf2 0x148c1ab83110d0e 0x13142f4849f0a42) (w 0xf9c1f7807d0776 0xe5438a81e08b47 0x1a2415485f88bd3 0x148429182ef06ae)) (q (w 0x80c25b84e109a6 0x168c34945f9821a 0x1a1c03e83bb0bf2 0xfbc1f384c50622) (w 0xc46388839480fb 0xb9a1ddc4b909a5 0x1bc427945a38552 0x188e38b81e08bf3)))) (q (q (q (w 0xa241cd46f1830a 0x9a421e82348e23 0xe5221ec491091e 0x50424647158eda) (w 0x127c26941418922 0x12ec17f84d28e2f 0x12340a0844a8ecf 0x112e27481348283)) (q (w 0x642246c39709e1 0x18542e845558aaa 0x1dd623d84f08ba3 0xb123bbc1ed0595) (w 0x1c6c336477983da 0x13cc24b82c68ef7 0x15642ad866d0bda 0x122acc59b0b3e))) (q (q (w 0x6122a4c54b0a92 0x12e41e6454b8ab2 0x156e05880e68ab3 0x16b22cdc23f09dd) (w 0x45c09a45ad8aba 0x16862ae85a08bdb 0x4b23bec2890441 0x12541e045918b22)) (q (w 0x17662ec822e8eff 0x13ca1cbc39709ed 0x179c33482c5092e 0x193c32646698aae) (w 0x882308c6110c9b 0x101428cc39b0a32 0x8823c0c28903da 0x1ac23c1c1ed080a)))))) (q (q (q (q (q (w 0x1aca358c52d0a66 0x1ac635886b50a72 0xdfc359c0b30629 0x1afc2e546b589ce) (w 0x122c2ae86528f0b 0x193c2e7455d8b7a 0x20e041817e8b9f 0xf3a3c3c7710591)) (q (w 0xc8c16247898882 0x15142a180048f17 0x155c2f382c68a87 0x179e36185968a8b) (w 0xbaa2aac55505d5 0xb1c2f2855f0be2 0x17c605982348abf 0x1d6a3c6c4e10a45))) (q (q (w 0xc5c16c478f8552 0x7f41e94791810e 0x135c0e685f88f27 0x1e5e029806e8f2b) (w 0x155e2ab85990309 0xe622ccc1af0e9d 0x86a3a7c2ed0dea 0x14e424847998ece)) (q (w 0x6dc047854a8f37 0x188e31181828f3b 0x13c23cfc2b305e9 0xe4a3d0c425036a) (w 0x66c0df47a38dea 0x6fe0b080648337 0x184c30a85bb03c9 0x4c40e146138736)))) (q (q (q (w 0x1b6c0c641c18382 0x185620e81c3835e 0x1a341e7841b0385 0x9bc29481c50c2a) (w 0x10f434886930436 0x135427384e10896 0x10e021810d093e 0x47402183790a41)) (q (w 0xf9c1f6811f022e 0x1f434583ef098a 0xc0438b85208087 0x1314021868b06e6) (w 0x1a5403e83ef07ce 0x39c13985f08087 0xb120e1c6d701d2 0xf9e0f684f70ef6))) (q (q (w 0x1e721f6c2b305b5 0x1f434543ef865e 0x10e02186950a6a 0xcbc370877b09e5) (w 0x123a2f8c1b7011e 0x1452248c491048e 0xf7a30ac3df092a 0x1b6e17586d78932)) (q (w 0x143238bc05d00e1 0xcbc163479d889e 0x1cb639684888f4b 0xfda3d3c6610cf5) (w 0x1ea626284090766 0x18923d5c7710451 0x1eb627887538ea6 0xdc417847af878e))))) (q (q (q (q (w 0xae41b582f08f63 0x1ed61bc85248f67 0x1ede1f2870505d5 0x15ba3dcc27108e9) (w 0xf8a3ddc45708b2 0x1b1411247bd8932 0x192e330864a8f7f 0x157e15482090abd)) (q (w 0xf7a3e0c6c10909 0x198431247c3892a 0x1d063a083c08c4b 0x19d23d3c7a70c61) (w 0x193c31946758dda 0x1bb614883a88c67 0x13c23e2c3490755 0x9e41d547c7883a))) (q (q (w 0x7b420e87ae8f93 0x189e32786268f5f 0xbaa2e6c64b0b99 0xbf43cf464b8f7a) (w 0x1e7e21984fe8c9f 0xfda350c2090d41 0x12ac29147cb8076 0x75e0eb80048f9b)) (q (w 0x16f23e7c3af07c1 0xa3424545bd8b7e 0x8241d783e28fa3 0x18c633086308fa7) (w 0x1e923eac34305b1 0x1d5c35d47a5811e 0x1494234844a8eaf 0x71429247d78a52)))) (q (q (q (w 0x14923ecc4d5031e 0x112e225813503a6 0x149e29384a50a51 0x1d9a01ec03d037d) (w 0x68404141bf898e 0x68625e876e8107 0x1e4a294c4bd0f11 0x10043e947678982)) (q (w 0x70e07c81c28edf 0x1eba130c36504c1 0x153c0024789880a 0x151e2a380048a9f) (w 0x4b2002c54d0009 0x163c096454d8b1a 0x16362d78194825b 0x8ba0cac5b10329))) (q (q (w 0x175c117458f8baa 0x16c62ed822e8b5f 0x8ba2eac5dd045d 0x1784133422f8bbe) (w 0xac62f182b084cf 0xc3a2ebc5fd061d 0x186c1d8430f8bfe 0x177630f83b08bb7)) (q (w 0xec22efc6190761 0x195c24d43b18c3a 0x178e32c849a8bc3 0x126a2fec65d0935) (w 0x19dc2c6449b8cb6 0x99e33b82668b1b 0x17822ebc66b0bad 0x19842f145e18cd6)))))))) (q (q (q (q (q (q (q (w 0x15de2df85768bc7 0x163a2a6c6630a99 0x19942a3458f8cc6 0x4b6332812c8a8f) (w 0x177a2d7c6650b5d 0x197c2bf45bf8cca 0x161e32f85868aff 0x18e22e1c65f0b85)) (q (w 0x197c2ed45df8cbe 0x1632180048bb7 0x159a2d8c6430b61 0x18242b945678c12) (w 0x17fe30486068ae7 0x17522a7c6090a9d 0x16cc2c145d58c12 0x162e2d9858a8b07))) (q (q (w 0x63a2b4c5b30ad1 0x181e34085b38b5a 0x111c304c14b0a01 0xb5c12684ad088f) (w 0xd0c16f84bf05b2 0x5c420e87d08c33 0xabc10585488c37 0x13f230ec2e905da)) (q (w 0xb541268447888e 0x18e636a86bc8c3f 0x1d92321c3510a05 0x8a232bc2ad0556) (w 0x138429246598512 0x19761ad87448cb7 0x197e13f8287045d 0x198622683570a41)))) (q (q (q (w 0x138c1be82b9067d 0x198e18c82c4867f 0xc64332c35b0729 0x19de265865a8cd7) (w 0xf7a332c31d0cc9 0x1a23a2c3af089e 0xe6a3c9c05b00a6 0x135c3e34287850e)) (q (w 0x1f4626d84f28f5f 0x5560aa81570a1d 0x1f4e2c7863b085d 0x1f423edc52f0e65) (w 0xcc1f147d1834e 0x97413183de87c7 0xf8e01883e28fbb 0x14423efc3af0781))) (q (q (w 0x13f23f0c1c909be 0x96c28647e38836 0x7823f2c3610732 0x1dfc27847e78392) (w 0x1fa6013800c8eff 0x1fae101835705e5 0x1ba3f6c4df0a1d 0x10b23f7c05f052a)) (q (w 0x1f9a31ec5d50c7a 0x1f842b741a7834e 0x1fc615582c48fcf 0xf023f9c6e30a21) (w 0x7442c947538ea6 0xfc40b181348feb 0x10ec25584e507ee 0x13fa3fbc5030a02))))) (q (q (q (q (w 0x11941fc44ff89ca 0x148425583f28ff3 0x1fee206853308c2 0x1f429084ab07e1) (w 0x14cc20687fb08c2 0x1ff62d686348ff7 0x17e23ebc1d50fad 0x7822fcc32b0366)) (q (w 0xd6c2ec448d891a 0xaac33147ff86c2 0xacc17f82d88cc7 0x200e29981be9003) (w 0xa7a402c6810a25 0x12c41fb429f84d2 0x135429142fb85f6 0xc9420e8248900f))) (q (q (w 0x202e363818e9013 0xe5c0f2480d8b6a 0xb2a1cbc1b1084a 0x1c2c163480f8e16) (w 0x59c239470b872a 0x19de33b87331023 0x502409c2bb0019 0xd3436f414188ce)) (q (w 0x17403748158872 0x11a40ea8522902f 0x206e02d80689033 0x2076261853309a5) (w 0x207e0f584290781 0x4a2410c24d0401 0x43c0c648238236 0x4440c848258396)))) (q (q (q (w 0x96c12b83de904f 0x1176320845c84b7 0xfca320c37b05e1 0x14241f888298086) (w 0x6bc278482b8986 0x20be138821c905b 0xbe2418c28b0731 0x19217cc44f09ae)) (q (w 0xdbc07380e502ca 0x12ec16d40658466 0x5961a182d681cf 0x144a419c43309f9) (w 0xe43e548358cfe 0x1f2e24b82e88073 0x6bc20e875309ed 0x135c3b586788ea7))) (q (q (w 0xcac0db86bb106f 0xbd4137821c836f 0x131c15d82f71073 0x114410383de9077) (w 0x1224308839a907b 0x12be25784f68c23 0xfca3dec7bd0d6d 0x20d203ec3f100fa)) (q (w 0x20d635b844f0aa6 0x156241fc3b3079d 0xbda420c4090766 0xecc03e48438566) (w 0x1f4a422c4c50812 0x9841334847827a 0x1b8c3618453040a 0x99e38283de84c3)))))) (q (q (q (q (q (w 0x130c32d484985da 0x1b0c31686da9097 0x21362e482268db7 0xb22427c3430a05) (w 0xffc1e148518e82 0x1b2c27b4853875e 0x1b2e19484230e22 0x12e4388c3b30969)) (q (w 0xb5401282d890ab 0x1b5242cc4bb10af 0x1dd4287485b839a 0x1cfc0c2477583be) (w 0x11a6234852690bb 0x217e293816901d1 0xe9a430c6c30eb5 0x218e29e829d853a))) (q (q (w 0x219626484610a41 0xbda433c08f0309 0xde42934869899a 0x119c1c3852690d7) (w 0x21be2bf810490db 0x1ed2438c5a10309 0x14ec26184e103aa 0x21ce14983a88f6b)) (q (w 0x9be17a826f05ed 0x21d626382ff05e9 0x21de32a85970309 0x134a425c52d1095) (w 0xc0c3ea4879898a 0x92c16d47d5896e 0x85428342db85b2 0x203640681e090f7)))) (q (q (q (w 0x11341ef487d835e 0x131420684d290ff 0x220e20488789103 0xbd2442c0fb0751) (w 0xbfc443c2f10082 0x134a444c4c70566 0x222e26383010a7e 0x1b061e086c10905)) (q (w 0x20aa446c0f90749 0xf24269488f8956 0x59616f81650952 0xb7e29088110a49) (w 0xd7c39348118986 0x20ce25e88329123 0x224e25284ad110d 0x13fa44ac2b705b1))) (q (q (w 0x53422444ff8866 0x22661d983d2912f 0xb223cfc4bd0f3d 0x179c0c2485d90ba) (w 0xb5425684fc9137 0x227625f8243048e 0x63a44fc1ad0de1 0xde444248a1839a)) (q (w 0x5c41468488910b 0x229615c88869147 0x144a402c5ad1009 0x15403946f98df2) (w 0x9b424740738536 0x3fc1e848a78926 0x22ae235848e9153 0xbc2456c0f103c1))))) (q (q (q (q (w 0x3c43af48af843a 0xdf417a475f835a 0x14bc27e48b18572 0x22ce25e84e10866) (w 0x1f8e1e083170fc5 0x22d61a184bf05a9 0x14dc11882910281 0xbd410c88128283)) (q (w 0x1d42409c4cd05e6 0x135c3b08759071a 0x57c23a48b7839a 0x11940ba848e9173) (w 0xfc245dc5030ed2 0xc0c37e48bd8992 0x20f6201883c8dfb 0x22fe045809103ad))) (q (q (w 0x4d2460c3250cd1 0x140427e814b032e 0x132c15c86409187 0x41c0bb81288c83) (w 0x21bc2c841078096 0x231609e84f690df 0x231e0b4827708e5 0x1cec0da88c50305)) (q (w 0xd7c3a648c58d92 0x1c1417648c9839a 0x1c52382c2090ede 0x1b238ac32b0366) (w 0x1e32062c071018a 0xac2465c4610992 0x169c28742b18b62 0x233e12681fe919b)))) (q (q (q (w 0xe6a468c4ad05e9 0xa2c1cd48d38656 0x1fe608b87f88517 0x23561f982710435) (w 0xa1a46bc4611055 0xd2c28042878646 0x236e1a8850091b3 0xeaa38bc1730e2d)) (q (w 0x13742f0426b84d6 0x95c24b875a91bb 0x79c42047e58fca 0x235e20688d691bf) (w 0x123a470c02703fd 0x225a471c44d02d6 0x12ec400489784a2 0x21d615988749003))) (q (q (w 0x1fea465c52f1195 0x131403e47fb8992 0x2276122889c80fb 0x215227fc4bd09fd) (w 0x103c3fc4855898a 0x1d161ff87448ff3 0x20ea30dc4050c35 0x3c42fc483b8016)) (q (w 0x19de26586768bf3 0x9821cbc16f072d 0x103c45d426186ca 0xfd425383f89177) (w 0xfe61af883487eb 0x8ba130c27d04c1 0x176a253c3190646 0x5740c985910f76))))))) (q (q (q (q (q (q (w 0x13bc35d850d027e 0x1b242f085d70cfe 0x1dc35e85f30aa6 0x1fd22ebc2a9013a) (w 0x13bc35d813f0326 0x17cc2a986c90cfe 0x13bc09f85908feb 0x64c0e886550cce)) (q (w 0x14442f0867891cb 0xb9c10485dd11ca 0x15242a781d70fea 0x2e405448e5813e) (w 0x10b422985d5061e 0x64c0e8854d0c76 0x13bc35d850d027e 0x1fd4364867f0ae6))) (q (q (w 0x1af42f9855306aa 0x7b415485d711ca 0x1952054c1e903de 0x82404e81d70bba) (w 0x1b0c17382e90416 0x13cc05482c68173 0x7bc05c86670bca 0x116a054c2a903da)) (q (w 0x99432285dd083a 0x64c0e8813f0936 0x13bc27982050412 0x19c417386bb0a1a) (w 0x17943a186c30dc6 0x2a615480a9058a 0xb1205cc103030d 0x14c439941938f56)))) (q (q (q (w 0xa7629b829c83a3 0x642187c24d0a05 0x1074257445b8d8e 0x8241ef449b8512) (w 0xd9a2ebc3af07bf 0xbaa1b3c5af0c0a 0x107c1e046058412 0x6423d5c49903d6)) (q (w 0x6423fac76f0ffa 0x166c16247fd813a 0x166e3648709065a 0x89a472c15b08bd) (w 0x239e10285a304b2 0x22da474c46f07e9 0x9ac1d248b7835e 0x23ae296873284d7))) (q (q (w 0xc941c986f50d79 0xa5c1a483a68deb 0x54c0ad848891db 0x63401880a091df) (w 0x1cb428948f1831e 0x19cc2de81de8e5b 0x128425882dc91e7 0xe6411c839491eb)) (q (w 0x131c29c86fa91ef 0x23e617f86888df7 0x1aae20884170d55 0x16262a785890225) (w 0x1ab247dc8f90d0d 0x1a8620c84110d42 0x23aa356c0130d9d 0xd9428948fd8986))))) (q (q (q (q (w 0x2406144872c91ff 0x1c2a481c2890911 0x1aba385c3590632 0x1d92357c4c3098a) (w 0x7cc03a803304ae 0xb9c35e83930036 0xd5438982c7058a 0x19e433d867f0e12)) (q (w 0x882482c35f0552 0x242613d8907840a 0xc3a466c8cd0319 0x52c069430f8496) (w 0x874179414b829a 0x64367414d9026 0xf1a485c183030a 0x22fc2ee43c78302))) (q (q (w 0x6f2486c2090416 0xfda097c12f0266 0x243e26681190432 0x24461ae83590bb1) (w 0x1d92433c1ad10cd 0xec10d491383d2 0x245e0ad8112922b 0x2a210dc21b07f5)) (q (w 0x1b42054c4d706be 0x10942b743fb89ae 0x246e10482209233 0x178248ec0ff079d) (w 0x274174491f855e 0xd7c42d82ec85d3 0x12fc15988569243 0x6ac13249238686)))) (q (q (q (w 0x51435b4925834a 0x15aa493c6c30dc6 0x8243de456b8a8e 0x84404f864a8f7b) (w 0x1b0c31687bc8c97 0x24a631683de8f7b 0x6140c780751215 0x1d743d087c70222)) (q (w 0x16842d684d7035e 0xfec33c86c90d02 0x1e14110492b839a 0x1dec3bc47858782) (w 0x1e72496c4ef0ef7 0x18c41ef44f989f2 0x1e7427c867b0932 0x1f1a27cc209089e))) (q (q (w 0xfc10e463191e6 0x23ce0f682c8807f 0x14361b084570a19 0x24be0f6831f0fe1) (w 0x24c61b183650bb1 0x13c23f6c1c90fd9 0x1e720d4c4db0352 0x4ec241479d89ae)) (q (w 0x8e424549338912 0x96412e8220926b 0x73c0e48592926f 0x1b463e186d08393) (w 0xaa42cd47c3889e 0x24e625182f48b37 0xf82335c66b0fa5 0x71c2b747d3892a)))))) (q (q (q (q (q (w 0x24f604f85489277 0x192a49fc1c70b21 0xa1c2b7464b8222 0xf82143c1cb03b2) (w 0x15b21f0c15902ba 0x1c1a002c8f1000a 0x1684433456d83da 0x23c604885488e0f)) (q (w 0x96613182590911 0xcca4a0c5310cb5 0x23ca2d8c5b10c06 0x24bc11746038552) (w 0x250e105892f83ae 0x122a4a2c1cd0a1d 0x166c117494782e2 0x25261b1836509ae))) (q (q (w 0x252e0f782050ec9 0x95e12b825f0905 0x144412f84dd045d 0x24bc2ee425f8a26) (w 0xecc45e451183ae 0x8142c7492f88c2 0x8f611e83330c02 0x1762218c2410861)) (q (w 0x120a4a6c32d063e 0x1c02c494f87ba 0x7a4105894a80b3 0x16c4120893492a3) (w 0xbaa184c2590612 0x12ac1e64935813a 0x132423781d092a7 0x255e04e818e92ab)))) (q (q (q (w 0x2ee05e80bb03c1 0x8d205ec1cb0b25 0x1bbc30249598672 0x2576462890a92b7) (w 0x1054084843707a1 0xc343ee836692bf 0x2064225430d892a 0x11a60ea84688fbb)) (q (w 0x1a3240cc1d50269 0x6bc27b49618ef2 0x2266205889892c7 0x60c485813903bd) (w 0x6940d585928273 0x230c1a3823492cb 0x74432d846f08da 0x259e29884e10992))) (q (q (w 0x25a604f820b05d5 0x3a21e2c3af0789 0x13240e98527118e 0x217a4b5c44b026a) (w 0x23c342485f83aa 0x25be0b8804692db 0x25aa4b8c44d0a4d 0x3e44b6496b90be)) (q (w 0x5d40bc813492e7 0x25de045890a92eb 0x14823b9c7730591 0x4040c1497984e2) (w 0x6324bec1ab12f7 0x117e22f88e50396 0x103c2308179091d 0x25fe45180f491cb))))) (q (q (q (q (w 0x1ff44ab81590225 0x1ff60f7891282b3 0x177446e49138592 0x14f414883a69303) (w 0x5560aa81de9307 0x25324c2c4550909 0xb1404580910a92 0x12f44a949878592)) (q (w 0x254e41984150866 0x262634986910d1a 0x245e0c689170a25 0x7b43fe81d71301) (w 0x23541fb498183de 0x1ee41f948d58822 0x1bce29686f29317 0x14a246cc53b11b1))) (q (q (w 0x11941f945298212 0xa2e079828a931b 0x260a4c7c1f30b61 0x216c35e498386ee) (w 0x1de24c9c35f1323 0x8824adc2a912b6 0x98c18687fd0476 0x13dc24a84d907be)) (q (w 0x1e4a11dc20909e6 0x814426430d8092 0x14f441943df84c2 0x1e4e22081348a7b) (w 0x13ca426c09d0ff9 0xc94054477b8ef6 0x1044237882a8153 0x8841ac884c932b)))) (q (q (q (w 0x82435b86b90c0a 0x194a426c2a912d2 0x11341f949978b7a 0x10743c249998a1e) (w 0x94467499b8512 0xc32012c3d3079e 0x83c3a7430d82ee 0x24623a7c35d04fe)) (q (w 0x1d0416248cf8846 0x24664cb81e28e83 0x16223f1c7e30589 0x1bbc4b4499d91de) (w 0x13ba377c2a90ef2 0x1d043a184950ce2 0x267e21481f3058a 0x1efe4b4820b0f7d))) (q (q (w 0x2686261853509a5 0xf3c121810b03fd 0x105c27e84ab0ab2 0x1f5c22549a38972) (w 0x18cc33f86148faf 0x115c17385f70aa6 0x1d0222bc20f06ca 0xeb43c249a583da)) (q (w 0x1e6c4c6820304f2 0x25d42f684650ff2 0x131420c81b90ed2 0x1b5636a8604934f) (w 0xaa430285e10be5 0x25a44c349a9875e 0x16ac1b287090aa6 0x7340c786390b4a))))))))) (q (q (q (q (q (q (q (q (w 0x26b6081871c9357 0x25341178549117e 0x168a4d7c31f065a 0xd9410287270712) (w 0x27404f89af0713 0x26ae15489aa9363 0x26c60f682a91361 0x14420aac1cf02a9)) (q (w 0xf0412b820b0116 0x189432682eb0592 0x19b433786c30e36 0x1f1c4d481030cce) (w 0xf9c19681ed0f12 0x250a288c2a9083a 0x1d0c32482eb04ae 0x188431486bf0d86))) (q (q (w 0x21441e0808b0122 0xf9c1968511092a 0x95e20e82a903da 0x17443c14511835e) (w 0x26bc314827d040a 0xaa40f683e70782 0x2612314c41d035e 0x26c43bd478982da)) (q (w 0x6bc154825710a3 0x1a4434a825789ae 0xfd24a1c53f0a6a 0x250c3494985889a) (w 0x26a623d882c9287 0x1eda4a1c9430d19 0x9f423c8987005a 0x13cc1618221044a)))) (q (q (q (w 0x1c2410481af105a 0x17dc2e785f30d92 0x1ff223cc2a90c0a 0x231c29547b7907a) (w 0x18142ed49b181d2 0xd8c2f085530bb2 0x16942d581e906ca 0xaa40c789ab0c72)) (q (w 0x261a4d5c1cd09ae 0x4443848633107a 0x15542f985f7092a 0xaa4104860508f2) (w 0x44431987b69367 0x15542fb849509b2 0x82430284791366 0x257223cc08b0552))) (q (q (w 0x8141b347b78e76 0x1b0c1b3c2eb0d7a 0x614196831f0b2e 0x11a4d9c2a90a96) (w 0x239c13185631146 0x252c3fe85470b46 0x19343a182c903de 0xd9a473c6c30b9e)) (q (w 0x72c43743678552 0x23140c781830fa2 0x17cc2d685a10d92 0x4e24a5c1af0bf6) (w 0x1ff24dac5bd0b42 0x19cc4c3870f063e 0x2741c489b50bde 0xaa40e689ab013e))))) (q (q (q (q (w 0x5bc12c4987835e 0x1b0c328890b0b46 0x174c2e485d10b42 0x8bc13e82050442) (w 0x167a12cc8bf0586 0x6142cb859d11ce 0xaa4196831f04b2 0x16844ae4259835e)) (q (w 0x22fa473c5fb0be6 0x17540c283b10c96 0x17842cd86330aa6 0xd941b1873b1292) (w 0x18e42d285a90b56 0xaa426b81cd031e 0xed44c343b1835e 0x22fc2ee85fc9293))) (q (q (w 0x734495809f136a 0x135c0d782a90116 0x1a042db877492bb 0x6144da873b0ce6) (w 0x6bc0e6809f013a 0x252434a477589ae 0x250e34985351286 0x22fc2e58909045d)) (q (w 0x1dec37788c109b2 0xaa4192899f03da 0xef427846ef8a96 0x1cec36485e10306) (w 0x267e2e587829293 0x26bc4a4827d040a 0x18a40f683e7092a 0x27c20e81af0552)))) (q (q (q (w 0x250e4a1868a8c53 0x1bbe19281af0ddd 0x15524d5c9430d1a 0x1efe10587bf005a) (w 0x244448486c50d79 0x24445f8549094e 0x219a362c3230116 0xa9615289af8e7e)) (q (w 0x9624d5c9ab0d25 0x108c4a749b7813a 0x192432f822f0322 0x8443db88bf0b4a) (w 0x1a024a7c08b064a 0x224401889b9936a 0x22c45b8993039a 0x26ee19281af0a96))) (q (q (w 0x1ea42d2810d0321 0xbac4b482030f6e 0x6460d783b51296 0xe4c24184231221) (w 0x1edc2a4860d0c92 0x6461448191013e 0xbac35e8359129d 0x152c04882a91296)) (q (w 0x1bd41ae8325035e 0x19cc0ed89b48deb 0x244421189630916 0x1834324839b0726) (w 0x1bd404f87b70a92 0x6bc2a580910116 0x64237ac289064a 0x211422681af076a)))))) (q (q (q (q (q (w 0x14cc34886f50d1e 0x152c34a808b0122 0x6bc4a183251376 0x6464d583b50552) (w 0x9943fe84a70589 0x6ac0d288250cba 0x26d42d687090cfe 0x27c2fd85f30aa6)) (q (w 0x24843c78457013a 0x1bd610482a9039a 0x6ac0ec874f0add 0x16840c78185038e) (w 0x15542fd810f0b5a 0x21323a7c2090c0a 0x17942f586c30b9e 0x6460c88692909b))) (q (q (w 0x1e8e14487a30d6d 0x82435b849504cd 0x113c1af826789f2 0x63c4a485a49243) (w 0x135c0d782a90762 0x21444c343b1839a 0xec426b81af0552 0x1e964d787a490a3)) (q (w 0x22422adc1d30ab5 0xeaa4a1c70f0dca 0x214434a4949852e 0x33c0a480cc90a3) (w 0x2cc42e87dd010e 0x8d40f6833909ce 0xde447681410d1a 0x173c483822e819f)))) (q (q (q (w 0x1efc13c85f7117e 0xc7c16183a706ce 0xe2c1548317065a 0x1a3c101892e8293) (w 0x21ba1b3c60505d6 0x13d40e381cb027a 0x1b240c787d90306 0x17ec2f985ad0b42)) (q (w 0x1424154814906ce 0x52604883b5035e 0x2394003801f1045 0x257c084843703fe) (w 0x217c2ad844b12ea 0xd9c0a4889a89eb 0xaf406784f50136 0x23b40d784c30832))) (q (q (w 0x64415487a50d0a 0x1a12067c85106f2 0x33c15487a501f2 0x95c4ae40cf8d26) (w 0x52634886950762 0x5241d882570ee9 0x14420a4c6910d2a 0x19cc11d42578c52)) (q (w 0x172c31782e70b42 0x4dc3db88e71216 0x26c04f896b04b2 0x6bc154820908f2) (w 0x256211dc08b0a12 0x4241e7814b0886 0x2654415844b08da 0x3e411d868f0766))))) (q (q (q (q (w 0x1a3420b84b906f2 0x644043808b04ae 0x1a1434884c30716 0x26da11dc2a90f4a) (w 0x1b0c0f689b312d2 0x21742a581850b2e 0x52428486910476 0x33c1c582a9035e)) (q (w 0xde444640cf8d26 0x8ee22785d68293 0x134a12bc6ef0d15 0x1a5420b84b90986) (w 0xaf412cc68d060a 0x95c34589bb05c2 0x33e34980cf0322 0x1c7a0c8c4c511a9))) (q (q (w 0x80c4c242578f4e 0xec64bf81e286cf 0x150c0b684550af2 0x1d744ab89690b12) (w 0x16f42d686c30c9a 0x17bc2f285eb035a 0x1c74164885d0206 0x110e0e681ed0552)) (q (w 0x89223cc7870cb1 0x6ac2e786cf0026 0x1c74164885d0bd6 0x1b8c2c2891689eb) (w 0x7bc2cb85470d8e 0x14460e6871d030e 0x78a016c02d044d 0x8ba2bcc0f302e2)))) (q (q (q (w 0xec2314c8bf0506 0x16f4326816d08aa 0x1d44340867d0b12 0x15242bd81cd0e4a) (w 0x169433c89168763 0x8e428584828d9f 0xb140d585e10862 0x4e4486863f045e)) (q (w 0x25a417588bf12a2 0x1b1c32685530b6a 0xaa40c785a90b56 0xd940e680cf09d6) (w 0x22c384873b06c6 0x8842e684828863 0x90411c850b0b9b 0x177411782c50bc2))) (q (q (w 0x27c17288bf0ffa 0xd8c1b282a90862 0x1732218c08b0e12 0x8bc16282410472) (w 0x1b5404f88bf0ffa 0x22c2188209089e 0xd8c1b281cd0552 0x7a42d844318e12)) (q (w 0x1c2421882c9058e 0xd9406784eb0552 0x18a427a443186c6 0x25a417287fd0442) (w 0x172c2f9818f12ae 0xd941b184310b4a 0x23ba218c1cd0552 0x245c2c4867d0c9a))))))) (q (q (q (q (q (q (w 0x151c2c281cd0eba 0x8a44b7848a8a17 0x142c2d485cf0c9a 0x8bc16282410472) (w 0x158445f87091302 0x142a120c0910a86 0x90413e82050b2a 0x18e404e809f0552)) (q (w 0x13743678091039a 0x2442a383b10b0a 0x20d431c809d013e 0xb12120c2a9039a) (w 0xd7415487fd0d8a 0xb21d8c08b06b2 0x82c2fb85550b9e 0x117c451402d92d2))) (q (q (w 0x213402385ad0c9a 0x15840c985ef0bd6 0x1ff436283b10c8a 0xaa401688bf0a86) (w 0x22c1ac835d0512 0x1ff43b941938122 0xec604f809d05ca 0x63c0c281d90731)) (q (w 0x1b0c2d685a10c16 0x4120ecc6bd0bf6 0x16560c281870356 0x219c164898f058d) (w 0xbaa2e6c73b0e12 0x219c16482c7047a 0x16ac39d87090aa6 0x8f6154818f0b4a)))) (q (q (q (w 0x1694324845f0905 0x7cc3a08249075e 0x129c32f822f083e 0x7d44d641f38c8a) (w 0x17ac326848a83eb 0x1644162842702de 0x1524253865f045e 0x109e048808b117e)) (q (w 0x16b43068287031d 0x17bc38481ab034a 0x109a143c2c910ba 0x6344da88ef034a) (w 0x19342f785ad0cbe 0x22fc25382c50bd6 0x71c0e584268c53 0x5cc09a44278c52))) (q (q (w 0xf74430462982ee 0xb1428989170bca 0x77a35ec2a9120a 0x16f435f842f078e) (w 0x1a0433c812b02a6 0x129c22b89170b12 0xaa43ae86bd0646 0x18fc0e680cf09d6)) (q (w 0x27c2a38585117e 0xf1e04580911326 0xb143c7832304bd 0x16b438485530d02) (w 0x10be15485a50b56 0xf1c32e86750cc5 0x27c45f81cd085e 0x1c0c2bc43c79326))))) (q (q (q (q (w 0x245a147c28f01e6 0x1b8c3c7851307ba 0x151c3ae85850d86 0x17bc2f281030b5a) (w 0x73415482c90e3a 0xf764c9809d013e 0xb2439d81ef0b29 0x8442aa45798e12)) (q (w 0x23c12042118222 0xf1e0f683c68483 0x114c47f85a70a15 0x73418c84a70cbe) (w 0x7b41ee455583ae 0x2f60e380bc8b2b 0x132423781d50f19 0xd8c0e6823c8ceb))) (q (q (w 0xd2c3b48728847b 0x1b160f3885c8d7b 0x13540d189b90e49 0x1b3e0e688330e62) (w 0x6e43b489751155 0x13fc4ba88a68373 0x6e620a84330372 0x8e40b880470451)) (q (w 0x8bc2b087790612 0x150c38485cf0c9a 0x1efc2d285a9117e 0x33c27582a91142) (w 0x244045836306ca 0xc26047843103da 0x13fe067853b0d15 0x22fc3fe81f3084d)))) (q (q (q (w 0xd740458193013e 0xaa427586b106b2 0x64e06784ff06be 0x64c35881ed050d) (w 0xd7c1ae84eb06b2 0x7ce15480cf09fe 0x161c0ac85790b49 0x8bc3a781d70afe)) (q (w 0x7bc0f4802d1222 0xd6435882870512 0x13fc1af835d09d6 0x64c0f982a9019e) (w 0xd740c982890762 0xaa427586b106b2 0xb606784ff06be 0x260421741939322))) (q (q (w 0x24841ef850b0b4a 0x11c45f82a90512 0x27c04e85430ac2 0x13fc016828f0326) (w 0x1ab20f9c091039a 0xf7442e84790356 0xa1e27f89210a22 0x142c2aa85450b49)) (q (w 0x7cc34843b183de 0x1a420f9c0cf0a72 0x2740678539050e 0x64c04f81f3005a) (w 0x226434642878552 0x3fc14381e703da 0xaa4490868f0a22 0x27c01684ff096e)))))) (q (q (q (q (q (w 0x14e43488193013a 0x1a52016c1f3019e 0xb6067802d0a5a 0x75c48484a70725) (w 0x1c2400985cf0c1a 0xb2438e84790bd6 0x76404e809f0552 0x98448940138512)) (q (w 0xe64306860b0e12 0x64e154870b0512 0x7663fc87690fed 0x1a44342868f098a) (w 0x181418b82030d42 0x1c242a982c505d6 0xb8445085a50b56 0x7ce04784b70552))) (q (q (w 0x19406681bb00b1 0x8d427180b30a02 0xd2c07c898310c6 0x8dc34586910d0a) (w 0x26c04f88bf045e 0x23c04384b703e6 0xb41b1836506ae 0x216a02cc35f019e)) (q (w 0x1643fe8969013e 0xd8c1b2808b0552 0xb1414185b080b3 0x6ee2f285c90442) (w 0x16242e886510f11 0x107c3ae823b0442 0x8bc363862d0506 0xb940f688bf0376)))) (q (q (q (w 0xaa41848431013e 0x23c04580cf09d6 0xd8c1b2835f0122 0x138c46c405980b2) (w 0x10e43468235134e 0x22ec20d814b0866 0x16c20ddc34b096e 0x185411c83db11ba)) (q (w 0x19fc3ae82c50442 0x16b438485cf0c66 0x17ec2f985f70aa6 0x1a3c10484570b46) (w 0x21c27582a90376 0x3e4348834b1306 0x1640e686850d16 0x6ee04780cf005a))) (q (q (w 0x6ec0f381ed1311 0x23c342834b09d6 0x6ee067802d0d16 0x9020f9c44f04cd) (w 0x1bd20ddc1bb00b2 0x134c262868f078e 0xaf434883050832 0xb406784b705c2)) (q (w 0x1660dd838b00b2 0x6e60dc87470d9d 0x131411cc41109a5 0xb8449083050d1e) (w 0xaf40dd80590716 0xb406784b70552 0x884142804680b3 0x172c2b0822f044a))))) (q (q (q (q (w 0x7d42e6854303ae 0xb940ddc7fd09ea 0xd8c11e809f013a 0x33c27582a906ca) (w 0xf6c3ae422580b2 0x16b433f85e10a2a 0x17ec2f9855309ba 0x82422b85a30376)) (q (w 0x6b43a487f68477 0x1ff4101885d0346 0x6ee34584eb0376 0x7bc0f681d70bb9) (w 0x8d211ec85d10ee 0xd2c07c873d1306 0x8f40d181ad0d0a 0x180211ec30709ba))) (q (q (w 0xb1c199801d0a86 0x1c2443381870592 0x168c2fd85f30b42 0x8f40dd822b040a) (w 0x13ac154868f098a 0x16401680cf096e 0x27404f84190d16 0x27411d81cd0c72)) (q (w 0x1a440e68639013e 0x33c02c84eb0552 0xd7c2ca401d844a 0x10642fa868e8377) (w 0x6ec37a8691096e 0x16401682e1057a 0x7600e838b019e 0x70c27181bd0a01)))) (q (q (q (w 0x59c02082350266 0xfcc0c882170f72 0x110421f811d0f52 0x79c18b884107a6) (w 0xaa417082c9058e 0xecc25b8411098a 0x1d743c48588840b 0x7fc2d6864d001e)) (q (w 0x6842f785eb0836 0xecc10283d3079e 0x3fc345868f0d1a 0x27c04e86ab0a22) (w 0x8940f986390886 0x33c25b82a9057a 0x11dc02c8509005a 0xec2007c01d039a))) (q (q (w 0x264c009809f013a 0x3c1af82891242 0x3e00e80590552 0x1afc2f084d50fc5) (w 0x1da428040138e12 0x1a2c35e896c803b 0x230a02cc68b0f6a 0x196c4b38955066e)) (q (w 0x1a3c345837909c2 0x85e25b86af0d2a 0x175c1ab844d11d5 0x4c2f9862f0b46) (w 0x12dc15483af03da 0x162009c2090986 0x6b43624059896e 0x1104084868507a2)))))))) (q (q (q (q (q (q (q (w 0xde422586bd082e 0x164345868d0f6a 0x85c34a84c30026 0x8e202cc4b70552) (w 0x12dc15e868f060a 0x3c02c86af0716 0x89617080cf005a 0x962115c00f0d29)) (q (w 0xe2c17082bd0026 0x894016800f00b2 0x7fa007c0cf0456 0x6840c88013800e) (w 0xb607f810d1132 0x8a202cc09f0421 0x9dc0cf40cf8502 0x1ea20cfc47104ea))) (q (q (w 0x58c0b381690626 0x9d432d416388ea 0x58a108c4e10a46 0x237c1624163833e) (w 0x8ae2718500844b 0xe4a11cc46f07e5 0x262c1fb423b8c1a 0x4d42f68238847b)) (q (w 0x10e424942398992 0x1f423281348483 0x98621d84ab09ca 0x4d2133c43b0269) (w 0x74c40c427783a6 0xf3c18788e08507 0x12dc3cf84ab0ab2 0xa1e20984330a72)))) (q (q (q (w 0x214a175c4730f19 0x13943c943078f82 0x10fc1a984fc8613 0x113c422868e8627) (w 0x58c4224333889a 0xd4e34780ed02c7 0x140a1d8c247088d 0xc263b485010612)) (q (w 0x6f2175c21105d5 0xec427e4197832e 0xec60b68964837b 0x1c8a1e3c34b0611) (w 0x155c2db43db81e6 0xf7e0e683dd83be 0x18c03081690435 0x18e17e892280c3))) (q (q (w 0x1eaa10dc4b91105 0x12dc46c4427880a 0xc4e25e8312885f 0x98217dc4cd05f5) (w 0x12f41844261881a 0xf1e25e83c68613 0x1820cfc46d033d 0x100c27c406182c2)) (q (w 0xe001815882c3 0xc1a0acc40303e5 0x103c0ec41f387fe 0xc1e20085d683b3) (w 0x1722186c0f70619 0x97c2d144319252 0x27436186e303ae 0x77c31c85b5013e))))) (q (q (q (q (w 0x1394133443b839a 0x99e3b485010a06 0x6e2220c1ff07a1 0x3a0dcc68d0a72) (w 0xff40074443880a 0xc141c58216888f 0x14b400784d30802 0xb8415e86950986)) (q (w 0x1d2a22bc447096e 0x10cc1bc87dd0742 0x85c20186911166 0x14b426982590716) (w 0x1a5434684c309c2 0x3c25b82e1057a 0x124a10bc44708ae 0x3a212cc9a302ea))) (q (q (w 0x1040b38717073a 0x6443d483f30072 0xecc262811700ba 0x6ec345405d81f6) (w 0x100c1a9819281f7 0x27c04e81b90d22 0xd7c4c986850136 0xb84346868b054a)) (q (w 0x85c07d85090552 0xd2c13340fb801e 0x219c2c4868502a2 0x1d744b481f5013a) (w 0x16b42d086c31142 0x10142f785e50d22 0x12dc15488f30802 0x68c36241938a76)))) (q (q (q (w 0xaf421982871082 0x1d7401681868377 0x8142f785ad0b42 0x1a3434783b30376) (w 0x12dc15482e1057a 0x1b82016c53b0a12 0x79c3a18953062e 0x68c0c2885d0b3e)) (q (w 0xaf43468691050e 0x64c01684030552 0x85c07d853b001e 0x3c4342402d888e) (w 0x1024236882a81f7 0x201441241938766 0x22020ddc1cd08b2 0x1a4434781f58a72))) (q (q (w 0xc1400784050802 0x12dc15e82e10d1a 0xa9609b8590840b 0xd4e25b84c30dfd) (w 0x1a3c34180f702c5 0x6e434883f9051e 0x7344c9809b013e 0xd4c34a808b06be)) (q (w 0x8141da8417060a 0x25b415482bd05c2 0x8d20dcc02d0d16 0x12ac258839d0d66) (w 0x26343cd80f91306 0x1314440811708ca 0x99c45d843902ea 0x101420086910d1e)))))) (q (q (q (q (q (w 0x12dc29d896d0696 0xb40dc800f07fa 0x9662198258840b 0xd5c4b282370875) (w 0x3a42a781c302e2 0x59c01580410d06 0x6441fb806100ba 0xecc10d811707e6)) (q (w 0x1a44201868f098a 0x54410b80f904b2 0xff4102868d078e 0xd2c007808b0122) (w 0xaf417081b90a76 0x992015c02d12da 0x8e2016c16f02da 0x1402020c975087a))) (q (q (w 0x228202ec4ab0942 0x14ec37e40618136 0x25415b87348373 0x138430486de8387) (w 0x1f941cc4205897e 0x96646d8684842f 0xade19d834d0469 0xd360f083b103c5)) (q (w 0x22e4094439d8392 0xec646188ca8743 0x1d9a0e4c16f0391 0x7921fcc3b30216) (w 0x8020e4c1e10392 0x4ac4b2443b8486 0x1c92095c39d0392 0x1354270869506be)))) (q (q (q (w 0xe76322845e8393 0x10f60d5816f07bd 0xac34384110371 0x179c3ad4447898a) (w 0xfd42c482030172 0x255c04f810d02b6 0x7341eb88a10eba 0x6b412c4457889a)) (q (w 0x1cec0c282598346 0x211434684570b4a 0x7240a28513089a 0x1a1c25f81cd06be) (w 0x11d20e4c4110056 0x98403e80ed033e 0x1404281805d03c6 0x16240d1815102a6))) (q (q (w 0x1761eb80b9030a 0x61c36780ff0741 0x1ea40c882710072 0x17434683b3108a) (w 0xd7c28484c505c2 0x10440158687097e 0x7344ab85a10b7a 0x434450809f0136)) (q (w 0x72434085ad0eba 0xd4407d83948073 0x19fc3898039062e 0xac343835f0392) (w 0x153a01cc4470d16 0x2e4464809f013a 0x16942d5873b0aa6 0x10f42c9868d08ae))))) (q (q (q (q (w 0x144c26f84550666 0x7341af8725028a 0x10144ce405d8822 0x3b40b1868d0172) (w 0x1a2c1eb82890732 0x255c04d809f0d22 0x193438988a10eba 0x19f433f85ad0b42)) (q (w 0x1424170805d0d02 0x1a440e6868b06be 0xe622380390a72 0x75423682b71185) (w 0x12fc1ab884b11fa 0x14b4270802b0d0e 0x67e25f825880bb 0x7625f83510039))) (q (q (w 0xc5c14483b10d21 0x1a1407883950732 0x167c3898675003a 0x13840158687097e) (w 0x14b4270819f030a 0x1a5402e802b0d0e 0xe6223868b0072 0x129425584d51331)) (q (w 0x75648a83f48393 0x1e620f1c1f90469 0x23d41348201000e 0x263421c84330f36) (w 0x86c30c425982ea 0x1d32130c53b0606 0x734450885b0b4e 0x45c12c433386be)))) (q (q (q (w 0x103426288bb03b2 0x14e41a8826708ca 0x7d413041d9896e 0x7212cc4b70606) (w 0x23f2130c4e10cea 0x15940494395870e 0x9fc2ea43a18a86 0x4ac47b83990cca)) (q (w 0xabc174427f81e2 0x4341b3875a85d3 0x1b8c3ae81450a26 0x7341af86c70d86) (w 0x8a4202868c86cf 0x3b400d801102c6 0x182c13f83990742 0x1d41b385b50b92))) (q (q (w 0x1044199809b013e 0xa2434a835f05c2 0xac34382590d16 0x58e01c8691010e) (w 0x1a140e683670ebd 0x1a2c0b1840d03b2 0x21c015868704b2 0x1a320b1c6950072)) (q (w 0x14b4130427f83c6 0x152404f861c84c3 0x71c0e5816f0b22 0x16f436181e103ca) (w 0x3c41cc86170c16 0x984342808d0112 0xa2402e84e1033e 0x21c12c868b0d22))))))) (q (q (q (q (q (q (w 0x1a1c0b1852d0072 0x4bc461419f8056 0x3c42f483170a02 0x7640e28685035a) (w 0x138425f819f1196 0x964345805d0a5a 0x1a1c0b18039010e 0x80445a40398056)) (q (w 0x58e00b810480bb 0x5fa0cfc4670729 0x1fe25a82dd00fe 0x13f442c882105a9) (w 0x129425484cf097e 0x76625682d482ff 0x172100c38708d1 0x1761a184bf10ae))) (q (q (w 0x96636d81c512e1 0x172130c07b0131 0x12b445a405d895a 0x6f444e805c86cf) (w 0x6e20dec343097e 0x5943ea41b9894a 0x5961818343097e 0x213c28083c906cd)) (q (w 0x14040dc8343097e 0x6e61818343097e 0x9da1b3c0ed0f91 0xe82100c86d0402) (w 0x125c0ac427785d2 0x764280415982c2 0x5bc05e4161897e 0x1ba20ecc1e503c2)))) (q (q (q (w 0x85a1cac451041e 0xe8210bc6e30d86 0x27449e43b18032 0x16bc0ad845c8793) (w 0x7da0adc3070ede 0x7de1138221002a 0x158c2a382af1269 0x8841138015008e)) (q (w 0x762157c2090c96 0x1a3a183c5d512ca 0x90c1e6440d8072 0xf641764447848e) (w 0x1ad21ecc6c308b6 0x62c1f24457856a 0x187222dc62d0db6 0x57c094445d8792))) (q (q (w 0x6b4078862288cb 0x5fe0bf84d288e7 0x40c09681a50305 0x25f408985890b0a) (w 0x6344ab818f013e 0x202223cc5ad0b42 0xbc225ac40503da 0xc841d044bd8946)) (q (w 0xc862a485d9129a 0x1b8c33989a90a1d 0x6141ef85970b42 0xc42c444cf89ae) (w 0x8fe11f842c89eb 0x19da216c32b0935 0x221c10e449b8a62 0x13fe0f687de89f3))))) (q (q (q (q (w 0x8d20e8c4cb03a1 0xdc4439450384d2 0x144624e86e68a17 0x144a24ec49d0979) (w 0x115a25ec36108a6 0x100c48d4457867a 0x109420e890a8a2b 0x132c1b989408a47)) (q (w 0xf4c00f81288a87 0x10241f843d38216 0x18c21f8c4c50766 0x5622a2c1cd09ae) (w 0x1fcc2da454986be 0x1b6c33082ec8aab 0x14fc44045598d86 0x15960d781de8ac3))) (q (q (w 0x8820e8c37303a1 0x1212dc25b040e 0x15ba002c08b0122 0x22c478425d84ba) (w 0x44410683e48af3 0x161e134821c87cb 0x8ea2c4c9191205 0x8ee1448325096a)) (q (w 0x193a2cac80f0725 0x26843dc45b186e6 0x12e420487a907e6 0x189427f45cd898a) (w 0x20840b045d18cda 0x2641d580c7109e 0x175e1a18619037a 0x175a2eec3350749)))) (q (q (q (w 0xc7c27942fd85fa 0x17a629681be8bcf 0x39a2fac83d0add 0xc941c945f785fe) (w 0x12ec1a282d48c03 0x18560da897a8c13 0x12d614484b5133d 0x22f21b5c36b110d)) (q (w 0x12ac27384e90082 0x14dc4328461081e 0xb143b885148083 0x12544d2440f8552) (w 0x13be2778515892e 0x52229bc73b10cd 0x1cec0c141498a6a 0xc0c0b286188c3b))) (q (q (w 0x1afc2b682c482cb 0x10d41e6456d8e12 0x6bc31146198826 0x18ac2d081828c63) (w 0x17da31cc41d10a6 0x8e15980270046 0xbca013c3430a79 0x1ec213ac27104ea)) (q (w 0x2522266c4cd042a 0x66c06943418682 0x3bc0f2419b819a 0x20ec2eb40ef8366) (w 0x14ec0df84190822 0x14fc1d1453d80c6 0x12e444c42918522 0x17de38386168baf)))))) (q (q (q (q (w 0xecc357882907e1 0x1c9c131850e87e3 0x22401886e30642 0x203419885b50032) (w 0x1e540f086310de2 0x6cc0e684d70ec2 0x6bc41b87268663 0x193e226886a8c97)) (q (w 0x90228ac5151259 0x28c00642418536 0x194640980a50537 0x982003c0070131) (w 0x14f40b282fd012a 0x18e180853b00c6 0xe9204cc5870751 0x128446b42fd86ea))) (q (q (w 0x1db41c943759102 0x130c3e6807c8a7b 0x13be2e884ee8cb7 0x8722e8c6070d75) (w 0x141a303c641114a 0x9a613682690da6 0x131c17f82b305e1 0x18b437186d08c83)) (q (w 0xf8c4134661889e 0x199624b894487c7 0x1f6a24dc3730935 0x19d623383810996) (w 0xe4a33bc1e90f15 0x243a33fc36104f6 0xac2350c3b30816 0x21a203cc30b00f2)))) (q (q (q (w 0x1ec00642198432 0x86203dc88910ea 0x2c0034219814a 0x2e27382de800f) (w 0x1cca158c52f1029 0x138429288c302ce 0x216403d88008617 0x1dfa297c2b305fe)) (q (w 0x120c32486bf0d92 0x228a355c41d080a 0x102c29446ad880a 0x93c0ff45298766) (w 0xd7c10b40218042 0x93e0788714842f 0x1460fd805104a5 0x1a220a3c2b9028d))) (q (q (w 0xf320fdc6870056 0x8e2129c4c103c6 0xfc21e6c4ab09d2 0x3f414e43f18812) (w 0x10262608710853b 0x14aa274c4cb0b61 0x16c626a849510fe 0x6c40ef813b09e1)) (w 0x6c625b81f48277 0xfac40b07f1 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1396277519539953683),(2,11437368682001280966662),(3,10470203527),(5,633902378211994207992644591822),(7,6980034645),(9,116561924366471),(14,9445872513898264248477),(16,14228693133),(17,118211795525765),(18,73753035317191154599231637),(19,9335178533710396661973),(21,16979255381),(22,224857711657009),(28,16980435031),(30,113260906021007),(31,126457663250575),(32,1148550411634614494),(33,127006949040254),(40,71334740884036637108084869),(44,56630687973383),(46,76473819383094722090934476),(48,20804984959),(49,9335133490567028859093),(50,68010157747887788702957702),(57,72845344589573134576918664),(60,28715161434176124608938005),(61,999917329071644804),(62,1071984270166999137),(63,5071211541165059928804789669363898),(65,1466523),(76,633894821650777292973083459718),(84,572025878663061589),(92,169331568836613),(93,1441203012210237461),(94,27112497196),(98,62870636581021727692275848),(101,6383316631413488566420),(103,12101532540046194278408),(115,972894631594852500),(119,1441220603456757777),(125,10469777441),(131,1044930232447017093),(149,1819630179841876000),(150,216057927548972),(151,12685009052),(156,96725429213913790684479494),(157,14020966716627682312237),(160,77078319244940828349309135),(162,1720444882952806462),(163,76473634987712128990503090),(164,1148541614803320989),(165,8744747577974843482260),(166,67103352950438941372235908),(170,14094753694022032130095),(172,572019281996005463),(173,7261414632850921361004237825884236),(176,77380587498748243787415740),(177,1315106069726666765),(178,9445872508401511735444),(191,633901773675261394486554198229),(200,1040455773099180166),(201,140203236565199),(202,15643388447749126447130),(203,105016045437084),(205,76170443977821177584451724),(207,140204713058511),(208,9335097462319832735908),(211,1441221708136013856),(212,208915598770235),(216,139104396042456),(219,4686035998008270110749),(220,9445872502354197782716),(221,69825901346863),(222,633901773527669425848832401617),(223,140753059373269),(224,16912982172),(225,1139529467276009619),(228,115461677083684206663426110),(232,1148557009174143191),(234,71939646596769812619509897),(235,224851335888900),(236,1819630178901917728),(241,1031444175731146949),(249,34156213174254881670037540),(250,127008962683013),(251,812186592599971418776158175302),(253,16980295892),(256,1153061708514320556),(258,9445881522747256512685),(264,9445881522749001294014),(267,124834577955048838641868832),(268,1040450275608510599),(269,140752992379096),(274,102767402570903684937064530),(277,9445872510600199495868),(279,224306412503116),(284,9408884439714182414508),(285,4612194980717128302677),(286,628947897750361596845895303334),(287,13429734148748914237484),(288,77380587593332631518183569),(292,126034501659974905484714052),(295,563017030140936221),(297,71335183677961896652873934),(299,13245334264205454065726),(300,68626588210671336022206808027711397910),(301,108210962388052657274740804),(302,28715308972093318854197292),(303,123324527485173324740878398),(304,85772041625732),(306,224854020571180),(307,77380587606848379209236637),(308,77380661294731738014687439),(309,9445746396616225054880),(311,9076770979996205965462),(314,1076479072627450006),(315,846779399838072838405339791364),(319,981901830581166180),(321,17114325164),(323,1139543212245549244),(325,193520556802065),(327,508960090515554321),(328,8892344075504718643407),(333,118207634522244),(334,77077913344508114605678737),(335,1080987069898653895),(338,217714912608302),(343,886468443387441870967610671120),(344,1148557009375371469),(347,139103053717710),(363,990910679573102740),(365,9002984002601856114836),(367,633902378359595187678180262094),(372,188022797295635),(373,633902378470275652120437309614),(377,999917878962077846),(380,314474553079800153585719410768),(381,70126220933327874010955926),(382,9445746396616225120416),(387,96718234938697844852637728),(388,9445872502353861918877),(389,77380661434359821083853020),(390,95118293082247),(391,1153060606586691772),(392,29319919527919614859722784),(393,9445872513899338244253),(400,309513120224685469469543284740),(408,69827377233949),(409,69825498636310),(415,139102919516317),(416,77380144799408472895103136),(422,1819630178901934112),(425,140204712984792),(426,3449175),(435,9445746396616224022561),(437,74357239927539943622721671),(442,1153061708514517208),(452,572025877991956559),(458,108203030288100962368938063),(459,563012082002665504),(462,15053939349308161441870),(464,3099179116718851145732),(472,3099219652963989602310),(477,1153056760108196056),(482,13134550211474074664996),(483,9445872502354197463197),(484,218258896773124),(486,1148555909259911340),(488,1062977070777794724),(489,73753035317191152183328901),(490,1747451633954234372),(492,15237483539476121313302),(493,3579091732649117876241),(494,34088887386132),(495,69823015288852),(496,13208337187768711503919),(497,13209264929842041470983),(498,1612349146718330887),(499,37782916814591228576940092),(502,9002984003701568995476),(503,8389304349),(504,1071983720276148326),(506,1071984270166769830),(509,14093884498193834369086),(516,75566940564456010818404530),(518,16979378263),(519,34155954847771458531885124),(531,1603343596529541197),(534,37783101282034712773394461),(535,1139548159779242141),(536,12138453053641413378135),(541,125358352932996),(542,69826572034068),(544,71335183677954199131553924),(545,62129185677397),(547,9003056068993060839629),(549,9445881518899099713708),(555,140202431127709),(557,124825649627337670324174911),(558,1788117074863382532),(559,13504412847116559106126),(562,8818588598565124472968),(564,1153061708514443439),(569,53330474991645),(572,15975339790525639671854),(582,4612235516959716245536),(584,9445818464106941358256),(589,77078356133924276428005582),(590,1103503968993730758),(595,1837521980522930254),(599,37782916796576829731733536),(602,4612194980717128228934),(606,14093884491595690663998),(614,8523409190731657134287),(615,4686036006802215632916),(628,1148541614467752086),(631,37782916828108075846828117),(634,3763342978061627965444),(636,609136020754362200886062203079),(637,3449161),(639,13134568226422474448981),(641,119860794851527),(643,9408812373322977894598),(645,77379554463065167384281233),(646,14093884496543895789647),(648,1153060609405583580),(650,37782916828106975731163218),(652,31435650392705809076748320),(657,93091900305311559143538694),(659,1153061708313116862),(660,139103724937389),(663,122060556394709),(667,27985092637),(670,37783433305411993916276796),(673,1148557008301646014),(674,4686036006804832878640),(675,216055242866692),(676,572019281996030039),(677,563000536660934676),(678,213858904293420),(679,222652312633348),(680,3318039),(681,3514711),(682,1445725307562344510),(683,27984887828),(684,68626588210679803741823939762308300822),(685,9408839379524223475862),(686,11843318661460032880688),(687,3800443658184345960468),(688,1099010815733539032),(690,175930249560112),(691,3318037),(692,3350805),(693,387322213545590788),(694,126034354072506568653963300),(695,3320765255823988736044),(696,3219739),(697,3318043),(698,2629917),(699,3547421),(700,218258762539014),(703,3252517),(705,3350821),(707,126457864577158),(708,34156213156237182008426528),(709,3350823),(710,15237560078127516311578),(711,213861052039244),(712,217707194990636),(713,222105241501740),(714,29319919527918515213860884),(716,68723637796896),(717,15385147574503235821645),(720,3547445),(721,1540282755446382662),(723,3137847),(726,3547447),(727,216060075294796),(728,7261734061884462672133291944763462),(729,29058646038),(734,3547457),(735,216060880781411),(737,3252549),(742,594281042772691999770734346406),(743,3481929),(744,572025878461530134),(746,222657145061452),(747,127008962543780),(748,217709342736460),(749,218259904036963),(750,77379554490088964776173728),(751,3252585),(752,229256362475602),(753,231455385731154),(755,14020088513048997437500),(756,1148557008771408085),(758,127006076666023),(760,563017029469773853),(762,7261382443689632329996143281160236),(763,23690125341),(764,563017030140674077),(766,237502699683922),(767,3318111),(768,12987070831177568526416),(769,1531279404482338836),(770,1540287703248683030),(771,631423777459952433327488295118),(772,8302007727800893079709),(776,279807698175895011507852148768),(777,3579082725449863135264),(778,169333180112941),(780,9003096601389707141316),(781,1657393389933207569),(782,27984887844),(783,348491185633614272747359012979740235178194),(785,34088887287840),(786,3449189),(787,3481957),(788,12483698833),(790,3383655),(792,68723637780512),(793,3481959),(796,4612194981816908087332),(798,33853944789827131569438764),(800,122060220833990),(801,9445872506201682968733),(805,69827377741916),(806,3481969),(807,1153061707440439407),(808,1040453574210543748),(810,227057339220050),(811,3136320334185749331972),(812,12101573076292473487368),(813,77380661366798129219223649),(814,1720444883154198590),(815,1837530776884428881),(816,124826276857169123924820030),(817,1531277205727518788),(818,210015244632147),(820,15385147558010427047996),(821,479138676634410564464328488649847199858720),(826,1148557009375387855),(827,1531277205324841037),(831,1585336894333091919),(848,127008962699399),(853,37783101322569309785456700),(854,1657386792662114321),(859,1540287703718486098),(860,12618036870511105556559),(863,3416421),(864,279807698323500494243930701892),(865,3383639),(867,3383607),(868,3416445),(869,4612194978516762591264),(870,37783433354953239219109968),(875,13208364209916567248966),(876,959353042293014660),(878,140204713017564),(881,3383679),(882,3137917),(884,13208364209916567396422),(885,3416349),(886,77380144799411771631329440),(888,34088887255060),(889,1148557009576755388),(891,3137889),(892,38387453493361538668937248),(893,1139543212446908631),(894,1153056760108163285),(896,3121461),(897,1445708813008764960),(898,3800484194429417340950),(900,3416405),(902,29319845709414273399390228),(903,1711437685778513980),(905,3514721),(908,1720444885033402462),(909,3449173),(911,14093884491596093440062),(912,1720444885033402430),(914,210015244730462),(915,210015244755038),(917,2629943),(918,314470926191642825358326612016),(919,3023207),(921,9445881522749001547998),(923,995415378712182941),(924,121510330744989),(925,3416373),(926,9445872508949925167261),(927,2793781),(929,3514709),(930,13208440776058035019846),(931,139103053660317),(933,9445818463007429755053),(936,572024229194088486),(937,37783101295547713229389892),(938,563017029805113380),(939,38388007008281438160666684),(940,572025878327296038),(942,20804788262),(944,69823015206944),(945,9003074085040837394532),(946,3320765255821304053764),(948,139100905914525),(949,1878069772278267964),(955,1531279404817883156),(956,1531279404817883218),(957,37783433323425292444385340),(958,12101573076292473503812),(960,34155881083315910609518624),(961,12101573074642400837702),(962,32644834507279763107266628),(966,9445881522749001547966),(968,9002984002601855197205),(971,62870636653085369849487502),(972,77380329298372757644959878),(973,9335137999664684073136),(974,14093884498193834369118),(976,1711436586065731629),(977,34155954870293305429254226),(978,68725181661213),(980,127008962560166),(982,1607853794636169276),(983,14020097521898996146236),(985,9076811514592278274246),(989,38387490413869084560539692),(990,15237479035876493942822),(993,945894393560867997995703517246),(994,77379554463061318959366301),(995,14020088513050473963580),(997,1540298698834763798),(999,13208364209916567396390),(1000,208915598639163),(1001,13208422760010325221414),(1003,9445881518900375175340),(1007,13134568226422474448964),(1008,210015244501051),(1011,945824576877196547209141010476),(1012,108312969494662),(1013,972895727079120967),(1014,210015244632123),(1015,8892262985418631422092),(1016,1531274456948449348),(1018,463926292795146262),(1021,1148550411634589793),(1022,3320796782121629925382),(1023,1783495277937418316),(1024,120960709206164),(1025,1148550411701641429),(1027,9445881518900173586555),(1029,27716468758),(1030,34088887255062),(1032,77380661420845722727334094),(1035,7674638264415596716172),(1037,6493974569610130817159),(1038,1148552061573202136),(1039,13134644787616005505101),(1042,20804591663),(1046,208915598884972),(1047,131407076188294),(1048,1585320401456857105),(1049,9445872513900143747292),(1052,609136020532996765652402487430),(1054,1612350795918622799),(1055,9003074085041173471396),(1056,129757876101316),(1057,9076770979996407218326),(1058,130857387728993),(1059,37480832969667857997201445),(1060,272378244514564324466885181462),(1061,140204712902846),(1066,1126026915805282482),(1067,9003002018649834406021),(1068,990910679573217413),(1075,20670226461),(1078,1153061708514320574),(1079,3689610048812018343940),(1080,29058629652),(1082,122060220833942),(1084,1153055660596584664),(1085,9408879927867479834831),(1086,68723637747734),(1090,9445881507353825247377),(1091,9076798002144061571207),(1092,122060220833927),(1093,1099010815800647895),(1095,1148555909662572775),(1096,1720444885033295959),(1097,1130525566757953671),(1098,9003002018649833898131),(1099,138554573168781),(1103,34087008182292),(1104,20804788246),(1105,1657386792662138897),(1108,1062977070777794597),(1110,1441205211233746973),(1111,609136020754362200886062203014),(1112,1108005919353659542),(1115,69827377766438),(1117,77380587593334832286630045),(1119,224855832305670),(1120,15385147560759206117436),(1122,229256563753005),(1123,131957436235919),(1126,572024230267830310),(1127,37783101318059662709833774),(1128,9261373532570816012438),(1129,12987070831176628568093),(1137,9445818463007428960305),(1140,9408884439712303276198),(1142,77380144799411770892746909),(1143,13577312602188096593959),(1145,1531279404348096532),(1146,1022438075987951764),(1148,14564368470),(1149,14563328084),(1150,140204713033950),(1152,314470926191642827008533577776),(1157,11363644742356122615814),(1160,1783478785128718412),(1166,9003074085041039228965),(1167,1878068121400172563),(1170,27448025134),(1171,15237582618667923464254),(1172,15237506058024618049623),(1173,69827377897575),(1176,1783495277803135052),(1177,13577312605488242360365),(1179,1477237858758156356),(1180,9076901588234093125782),(1181,3320765255824324280364),(1183,217707530534956),(1185,4686035998008136097852),(1186,210015244730478),(1187,13577312604388730732561),(1190,1783494178157273166),(1195,170430141284371),(1197,3800484193329906098198),(1200,1531349223806246994),(1201,208915598770268),(1202,27112480814),(1204,188022327492615),(1206,10469679125),(1209,123705863348245),(1210,16174760113),(1211,93090977841980144990986246),(1212,77380661420849020725223623),(1214,20670357549),(1226,140203236540591),(1227,3023169),(1229,309519165813126866775497556036),(1230,7464206540028528018035522840608772),(1232,1148552060969165016),(1239,22884818973),(1240,5172633493308612027649046307143830),(1242,15975330761884095889414)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2347554,get4 s2347554 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2347554 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdd21f8c3d707e1 0x14ec0dc43758a66 0xae615c836a8373 0x18621b5c3030c11) (w 0x14ec0b243f98972 0x9a61c0826882cb 0x15b2205c3b30b99 0x106c454456d83da)) (q (w 0x79c16189630c3a 0x66a2e6c1af0d92 0x1020a5c8970296 0x50c014404186f2) (w 0x914121819b01a6 0xd1418181488053 0x132c1b9888681a7 0xd1604a88948287))) (q (q (w 0xbf2304c4131115 0xc0429d834b01f2 0x8c444988ae85fb 0x1772118c4ad094a) (w 0x9a41d4436f86de 0x13e627c849c8753 0x16ce0e685b30c69 0x196a2eec4191115)) (q (w 0x149230cc53308c2 0x66a357c4e706fe 0x21041e780210212 0x861d984b90296) (w 0xb1c15582ad0ff9 0x12643bc46b18596 0x3ba359c81f065a 0x3e43e240ef82e2)))) (q (q (q (w 0x182625c86088d6b 0x85a27cc4a309f1 0x85e2da85bb0e26 0x1aee25c84131039) (w 0x10b607881b30859 0x3c40d9832b0c25 0x184e21b848e8367 0x1af630684970ed5)) (q (w 0x1b0c162821f0b45 0xe4c306860b0e12 0x81c28c421f8552 0x3cc418420784f6) (w 0x14660e5854c84f7 0xfa005c2330015 0x7c41e0403f84e6 0x1324273852484e7))) (q (q (w 0x255c0e5893e8993 0x16042bf85670126 0x18f2273c019020a 0x1ac22b3c56f02da) (w 0x25c36c45818cfe 0x18f626b87568b47 0x20b213bc01904ed 0x45c47446b18e02)) (q (w 0x107420285148d8b 0xd5c15382f08a2b 0x12d411d85150406 0xa6411a423b864a) (w 0x3f607e850b0756 0x4a225ac3511001 0x47c248450b8096 0x1ce442b46cf87ea))))) (q (q (q (q (w 0x118c10a83f48da3 0x12dc29d88788da7 0xacc17f82d48dab 0x223c29546d98976) (w 0x1b6e262846d070e 0x124236fc1af0309 0xe1c0e9823512ea 0x11843fd861906fe)) (q (w 0x124620886910a66 0x18a4034812103a9 0x384147868300ae 0x147c0e9828301b2) (w 0xdfc11a8357038a 0x25447a40d9870e 0x53c0c8800d0382 0x48409280490096))) (q (q (w 0x1a41218245048e 0x1a1202bc05700de 0x12c42168085012a 0x644346800d0966) (w 0x1be20887a9020e 0x1a343e3809b0f95 0x1024361867301c6 0x6642cb85a100b6)) (q (w 0x2540688185001a 0x2c404382cf012e 0x6bc27581350336 0xfac03f408581ee) (w 0x33403782d3059e 0xc3406f80dd0f32 0x214098817700ae 0x13ac17080f700aa)))) (q (q (q (w 0x104425d8879098a 0xf6a02bc34f06ae 0xecc129406f82e2 0x10b4257868d0836) (w 0x15c34280fb0656 0x11bc28e806f0d06 0xe1c11a80d90cb6 0x6bc170835706fe)) (q (w 0x15e20884910512 0x5bc00c845d0b21 0x6140c181cb038e 0x168436181e103ca) (w 0xe6430b860b0b7a 0x11e4273407f8512 0x16b40b781db02da 0x139c0f386aa810b))) (q (q (w 0xf341a7813705ba 0x149411a844d095a 0x15940e286db0cb6 0x6140c18087010a) (w 0xf5c2de85ad0b42 0x3c402b84c5035e 0x124414480fb08ae 0x25620886870976)) (q (w 0x2c604f820b05d9 0x1a341d9819304a5 0x6c0088659080a 0x11dc043814b0742) (w 0x94c346401b8d0e 0x135424387c70836 0x196c292844d0956 0x13142b281c50db6)))))) (q (q (q (q (q (w 0x1632068c289035e 0x15c409680ab09b6 0x5b40c681130b0a 0x16dc068816f03b6) (w 0x6142cb873b0d8e 0xc5c18d80b10036 0x194c33982e90726 0x2542e985fb0c2e)) (q (w 0x3b407880fb08ae 0x6bc27583d700fe 0x15c20884910512 0x108c2b3401b8d0e) (w 0x5bc27b87d1083a 0x1bc400c83c88157 0x2f40d78631101a 0xca41c689110baa))) (q (q (w 0xd740d7816f0156 0xc04940ab86b2 0x121a001c58b0ad2 0x1914117845f0846) (w 0x6140c180190006 0x16d42db86c70e76 0xf5c05b845701a2 0xd7402b8289035e)) (q (w 0x19cc055865306b2 0x124420886870036 0x6cc34240938d2a 0xa2433980ab0126) (w 0x24e34a801b0922 0x1b6c26482370469 0x7840ec81c50baa 0xd6404985bd012a)))) (q (q (q (w 0x6bc02b801b06ba 0x1a1c34a84910822 0x19341ce84868037 0x3c433780850006) (w 0xca421184af12c6 0x6140c180190b5a 0xa02bc1af0b42 0x175411781d901e2)) (q (w 0x16f41ae835900ae 0x6140c180190b5a 0x14f2001c1af0b42 0x14202bc31b09b2) (w 0x2bc006804b0052 0x52c0cd80cd061a 0x8d2014c34f00aa 0x15940e280290db6))) (q (q (w 0x3c407d808508ae 0x1bc341807f01da 0x13ac20883d70006 0x16f40c1868708ee) (w 0x16840c280870922 0x12441448695035e 0x3ec46940038d2a 0xc5419e80298d0a)) (q (w 0x145c15a88550106 0xfc40c982530a36 0x106c20e868d0766 0x1a1c34a84910822) (w 0x1aac13f40518036 0x1560f3844d08da 0x211434684050781 0xb9a02ac1e700aa))))) (q (q (q (q (w 0xfdc24382030156 0x3403e8119089a 0xb5c16a80970962 0x20b424a849700aa) (w 0x194c339828900a2 0xc2fd86170c56 0x1a142628345035e 0x1a1c25d83170656)) (q (w 0x134420886950922 0x14401484f708ae 0x6bc00186170ce6 0xa24284801b0d0e) (w 0x1684291863c8007 0x1a040d7809f013a 0xd7c0e688910ba2 0x9da001c0030d2a))) (q (q (w 0x22840c18185013e 0x19ec2d685a106aa 0x73444881b70d02 0x6bc248869506be) (w 0xdf439b83448037 0x1b4c3688651001a 0x17e408686850432 0x1a5426b81cd116e)) (q (w 0x1a2447d82b306ea 0x1a1c25d84110036 0xe447c401b88ee 0x1a1c00d86930362) (w 0x70c04b800c8037 0x2242b54029896a 0xc423986f10032 0x1a1407d8761101a)))) (q (q (q (w 0x1a2415982190052 0x8640144051839a 0x1a5402881ad0d0a 0x1a2447d82b30bd2) (w 0x194201cc6870072 0x1a143688051870a 0x1a1c159887b0976 0x1a0c0b5850a80ab)) (q (w 0x19cc2de80ef03ca 0x10c346841d12c6 0x14417881f50046 0x15419580f1070a) (w 0xacc0df85410a12 0x1a1c262868911f6 0xe434981af0716 0xc208801b0d22))) (q (q (w 0x6c34880390d26 0x11344a240038822 0x199c08686e307e6 0x6e26b870f0eb2) (w 0x77c05d80850305 0x8e2de85a103c2 0x1c9c2ed84231261 0x1a042fe87af09e2)) (q (w 0x12c400d80230ce6 0x133c26b83d7054e 0x2282011c1af039a 0xeb42d6865505c6) (w 0x6c32586730cce 0x8c16c83170e1e 0x734267808709ae 0xcd411a4023835e))))))) (q (q (q (q (q (q (w 0xacc266880105b6 0x133c04380230d12 0x1a4c34a81af039a 0x1bf429d85350d22) (w 0xc34583030ac2 0x104426286870976 0x19e40aa84788007 0xaa42f085fd0b6e)) (q (w 0x8e0e684d7035e 0xee41db86b10305 0x8e0d784d70046 0x17841b286790e4d) (w 0x177c00d85bf129a 0x1a3420383b30c6e 0x10434a84d70046 0xf5c348800f035e))) (q (q (w 0xc1548411098a 0xa011c68b0d12 0xe601186890886 0xc5c020c9730041) (w 0x131434683b30036 0x6bc27582bd0822 0x23c34280870d2a 0x73426740438006)) (q (w 0x6bc23b86950086 0x112c08480248087 0xc5c07c83790042 0xc27582bd0a96) (w 0x131425c8411035e 0x9629a83b3132a 0x10419c83490469 0xfbc3428025010e)))) (q (q (q (w 0xe4021868d0326 0x13ac00182bd0822 0x8e011868b08ee 0x8c012c1fb0d25) (w 0x87a011c003057a 0x1874082857f1222 0xc940d7854b0122 0x72c1ae88ce8073)) (q (w 0x16dc30685650726 0x108c240847f0072 0x3c26c8425083a 0xc9427987d109ee) (w 0x15e44884039835e 0xa2433b8969043e 0x19b4361871b001e 0x1a5424880390cce))) (q (q (w 0xc940d7854b1286 0x12007c0030552 0x1d740c380058062 0x7342d685a11142) (w 0x1a4c00786888063 0x8c00182bd03f6 0x144c2d388a0801f 0xbc417b83570136)) (q (w 0xfa42688023839a 0x144a01cc4b1098a 0x1b8c0f08041871a 0x8842e985c90b7a) (w 0xe41fa80438406 0xe60e681170822 0x137c15f85e10b6d 0x11ec2b783df03be))))) (q (q (q (q (w 0x5440e6803908a6 0x14b40d187690d2a 0xc5c25584fd0a0a 0xa2425b83190646) (w 0x10c1fb40398836 0x10e0d18769022e 0xab43c180331339 0x1934450875d0206)) (q (w 0x16b401885e109f6 0x1a0433c867b0cfa 0x10c28284d5128a 0x7b418b83d7039a) (w 0x10a028c4050512 0x1044262807d089a 0xeb401c4043839a 0x15601886808073))) (q (q (w 0x14426a83bd128a 0x1f4021844d0a0a 0x108436e86950072 0xb8420884c50836) (w 0x7b41448405096e 0xc9434983270d0a 0xe60078003062e 0x125432386e31289)) (q (w 0x2282021c6c10906 0x18ac10985ad0066 0xeb42e383c10f0a 0x1134229807d0b5e) (w 0x101414483d70086 0xbbc36287688067 0x13841a9830b0a02 0x12dc20884c50a5a)))) (q (q (q (w 0x7b401c80328087 0xc6419182e10822 0xc9c34280430d2a 0xc5c00183250d26) (w 0xcfc11a4033801e 0x10e408b86d30073 0x104429c88bb04ce 0x188a028c00f096e)) (q (w 0x68407180ff01da 0x3411a80a3015e 0x5a423883d3067e 0x1da408b815f02ce) (w 0x1be35083b30346 0x141407f80550391 0xecc0e6843f0342 0xb8423a81170072))) (q (q (w 0x4aa01cc1cd00de 0x16b42da86810082 0x1ea4086875d0d8e 0xe412a82150baa) (w 0xcc3468845089a 0x1a540e680510d22 0x1a4c34284b70086 0xc9419383230632)) (q (w 0xc5c00780030822 0x1ebc1d687628067 0x3b436485e10296 0x4743ae87610b4a) (w 0x133c04384d7021a 0xe60d781cd0d22 0xe7c0a6809b1019 0x11c401083d301da)))))) (q (q (q (q (q (w 0x1a8420583f302be 0x73436a84c50766 0x104418088790bba 0x228427a875c8043) (w 0x1514339816d0b5a 0xe4010868d0f8e 0x21c0458091057e 0xf5c2ee8691099e)) (q (w 0x1b5418b8003057a 0x6bc208800f0602 0x13d2010c1cd09ae 0x1d74045809102a6) (w 0x16b42ab81df1142 0x251434086790b7a 0x7341eb83f3089a 0x1ebc29f86908073))) (q (q (w 0x3b41ab86c9074a 0x1d743b087510b4a 0x12e43468039021a 0x135c0e680210942) (w 0x1a140d78317098a 0xc0436a869307de 0xcc3458411001e 0x52434a40218006)) (q (w 0xfbc34280210073 0x1a2c18086d50d26 0x3c00184110066 0x12643a94021862e) (w 0x10740f683e7080a 0xdd410d86910d1a 0x6bc01080030a6a 0x1d4a019c00f0602)))) (q (q (q (w 0xb040ef894508fa 0x1a342de86e30d22 0x199c33685610bc6 0x12841d683b30ce6) (w 0x135c0e6801b0e1e 0x131418080330d2a 0xc2a5800f0822 0x228200dc021035e)) (q (w 0x1c3c33985ad000a 0xce0d781cd116e 0x160c780050319 0x152c33980418b5a) (w 0x3c1708021035e 0x21044b040558006 0x1042f782c503ce 0x258c279841b092e))) (q (q (w 0x840d7854b00aa 0x156001800f05c2 0x107424b82250d19 0x19cc4b184f30836) (w 0x20fa037c1af0bde 0x106c20e868d0972 0x175c28a868c80fb 0x1c6c24b82c503ce)) (q (w 0x3fc03e89630cda 0x1a4403785a10306 0x1a5402a81c50c32 0xb840d7854b0066) (w 0x6c3458003001e 0xa03fc0210822 0x98c243408583da 0x1b341cd836903b6))))) (q (q (q (q (w 0x17fc04287f10cbe 0x72c4be80bd04ca 0x1934336871b038e 0x258c33887130cde) (w 0x16840c180ff00fa 0x71430c869100de 0x152c019869500aa 0xc00782e1035e)) (q (w 0x84208801b0d16 0x4dc437407d80fe 0x175c1e7824d0892 0x1f434684b90766) (w 0x1bc2d0818301fe 0x72c0e386190d22 0xcc34a8055038a 0x152c048801b0d16))) (q (q (w 0xb8420884eb035e 0x6e0108003001e 0xdec0a3819d1095 0x92c4204055896e) (w 0x15411a843f0dba 0x104426281930472 0x15629483b3001e 0x1be272817d10a9)) (q (w 0x17bc34086650589 0x17b41f9844d0062 0x79c3f482bb00de 0x10fc0d0884101fe) (w 0xc1708411098a 0x3c35083b30042 0x1a4c02a86950a52 0xd5c075407d8036)))) (q (q (q (w 0x51c28980830102 0x113401882350d02 0xfcc0b3816908e2 0xaec03785ed026a) (w 0x131407f810b001a 0x12dc17080030822 0x14a400786a10766 0xc602a8695039a)) (q (w 0xfca004c00903fd 0x1be2f6813508ca 0x10bc22688450d15 0x1a1424b8769128a) (w 0x1c2429b8681058a 0x4343ae85a50b5a 0x1bc09984e5047a 0x79c004800d003e))) (q (q (w 0x1a5403e80310bae 0xecc350852900aa 0x3c15e8411098a 0x6c34980210006) (w 0xc618086d48013 0x1a1407d85f70735 0xe0423688fc80ab 0xa2402a80430e8e)) (q (w 0xc434580210006 0x1044007801b0d26 0x1c2400287768087 0x1e0c2e985cb0b5a) (w 0x10430b40558512 0x1be0f683930b2a 0x1d7404d810d05f5 0xbc32b407d9142)))))))) (q (q (q (q (q (q (q (w 0x1de421381030cb2 0x1c2435f856d0b9e 0xd8403e85a50b52 0x154101806f06ae) (w 0xb840f684050512 0x1a340218695039a 0x8400184770012 0x6c34980310d16)) (q (w 0x1a0a004c411001e 0x16ac14a87130516 0x43408f875d0f36 0x1a4401086d308c6) (w 0x1a4c018868b0012 0x86208800f0036 0x227a021c74700a1 0x10c34280fb12da))) (q (q (w 0x1a2c00181cd0042 0x3c00d86930062 0xe00486910822 0xbbc1bd86cf0469) (w 0x1a5423087fb0cea 0x1a4429c81b10006 0x1a4c018868b0012 0xe00784110036)) (q (w 0x2607789970c35 0x3e1a181bd0755 0x63a00dc2950f35 0x14b41854021817a) (w 0x10e22986f88063 0x1bc2028c4270cad 0x106c48e4055834a 0x1be0d7848d0c62)))) (q (q (q (w 0x120c24581570b25 0x1b2432686150352 0x10742d285a90e76 0x12744bc84f880fb) (w 0x1eba03fc373093e 0x1d4a040c79d0dca 0xbd2041c3af07fe 0x21f2042c2bb0146)) (q (w 0x14ec2694089839a 0x734378408f896e 0x108408081f28127 0x71c28c409582de) (w 0x2be26387b28157 0x2ee34086350f85 0x134a066c81f02b5 0xb52068c4c71272))) (q (q (w 0xdb400540d983c6 0x1b62005c0030986 0x1cca06ec2b703c6 0x132c1c0850704e2) (w 0x1a401d858681bf 0x1a601f80530f2e 0x1f5a070c3710521 0x1642bc40e3870a)) (q (w 0x3be0d7854a81d7 0x40e119837b0c0d 0xf42083c53310d9 0x42e21a84930486) (w 0x1cb2086c4b702fd 0x18e2089c171051a 0xa7208bc1b50202 0x93a08cc36d0672))))) (q (q (q (q (w 0x3e4476411d892e 0x4860158692823f 0x1bca096c3730751 0x18cc3e94131896e) (w 0x1d7422785a9119a 0xcc0774133839a 0x10742774033864a 0x2ac1ea41358806)) (q (w 0x51e19281348157 0x1de4103820d00a1 0xf12028c1ed0f02 0x173446041498c4e) (w 0x52e19280ef035e 0x1b0c31686d705cd 0x5361ae8451041e 0x1cec05f80170311))) (q (q (w 0xbc0eb40178dd6 0x37606f80dc817f 0x1212018c4c30061 0x6ac0b78183027a) (w 0x121409f81de827b 0xa24300413f82de 0x54e13e8482829f 0xc0405782b90439)) (q (w 0x8c428140af898e 0x55625682f10746 0x2ba0abc3ef0241 0x24a057c0030466) (w 0xf842fa415f835a 0x5a60e688ac82cf 0x258c46083bf0c39 0x5b63648325035e)))) (q (q (q (w 0x158c49b827b008d 0x22c2bc85470bb2 0x19641918221005e 0x1a1a017c2890cc6) (w 0xde434a417d92da 0x10341ab869102b2 0x43420c81bd0746 0x1a241a1853b0606)) (q (w 0xc3c02e410d83f6 0x12fc1a181610a02 0x44e227811280bb 0x1384175812f0a01) (w 0x38e26580e2825f 0x7b420081490bd5 0x2a409041498eee 0x5863c884f282b3))) (q (q (w 0x13fa0bfc4d90bcd 0x4405f41918802 0x176a008c2290442 0x17641de832100b2) (w 0x60c416870f02fe 0x1cec364859b0bc2 0x24415481af09ae 0x19c11140bf8116)) (q (w 0x17643fe80f5050a 0xf241b182e50af6 0x77c45089690e4a 0x172c2f9867903c2) (w 0x22c05f85b70b4a 0x17c415481af0122 0x19e1c480a909ae 0xb24416813b047d)))))) (q (q (q (q (q (w 0x16dc339863b11e6 0x1cec2d0858f0e86 0x133c18f832d0b3e 0xe2403380ef030a) (w 0x19e15481af09ae 0x13f2054c28d128d 0x5840c240bf8c3e 0xfea09dc73b0d92)) (q (w 0x1b8c0d487a102ce 0x192432386c90c5a 0xbe424183290636 0xa2426b841d075e) (w 0x1a2a0b0c403089e 0x3cc345416781f6 0xdec1c082348327 0x66e20c86fa8333))) (q (q (w 0x2a0cec4b70d25 0x64c341400b8a6a 0x6861ff83948327 0xc2081c4cb0205) (w 0xc4084031896e 0x1fe265807e8353 0x266a00bc08d002d 0x12fc05f41b1880a)) (q (w 0x5562528154817f 0x256c0c884ed0bc1 0x18142f986bf075e 0x1dda0d9c1210552) (w 0x1c242b688c10302 0x4a20dbc1ed064a 0x4120dec1790212 0x1534050857d0002)))) (q (q (q (w 0x25940d281ab0aa2 0x63c0888185030e 0x16842d6818d000a 0x22407680988003) (w 0x221c068849d0136 0x128c0ce872706ae 0x131c00184191116 0x382044c3010a7e)) (q (w 0x7e41e840998602 0x11440a940a1886a 0x3860b9881681a3 0x37203dc09700f5) (w 0x20e442140978566 0x54e0fe83ec81bb 0x1b8c38f87eb0cc1 0xd5c12b8744830f))) (q (q (w 0x131c42188750406 0x3140648800831b 0x372036c07100da 0xec42140c98566) (w 0x19c0904037806e 0x12440d403b839a 0x73c22c872080cf 0x1c641f0825c81bb)) (q (w 0xebc3dd850f0dd2 0x4041e1419d89ae 0x6d421587ad0856 0xf1412d8846836b) (w 0x8d20c8c3af0322 0x1d2a0e0c347066e 0x22ba0e4c415086e 0x50e26583730286))))) (q (q (q (q (w 0x8d20e7c10b0469 0x8ba0e9c36f06ee 0xb0c017402d805a 0x6600c80aa805f) (w 0xbcc4d880690505 0xbc2034c3850996 0x149c2568893105e 0x1aa0eac4cb0a4a)) (q (w 0x3413c804f0096 0x113446380a50912 0x7140ed852b1362 0x75e1c280ed0996) (w 0x7ce14c82930469 0x10940ae84511275 0x5c405488a303be 0x57621c82348153))) (q (q (w 0x17c11a41f5867e 0x7060e0830a83ff 0x82e0e2864f08b5 0x1a2106c4370881) (w 0x13da034c4cb11a2 0x25340bf85d90846 0x84e1bf8234841f 0x1a3210ac2970469)) (q (w 0x70210cc6910476 0x126a0e0c3730a62 0x70210dc531025a 0x70626581d104ea) (w 0x1b24460823f09ed 0x6bc3aa41d1864a 0x75c05189b0843b 0x28e07684cb038a)))) (q (q (q (w 0x9b414181770f2d 0xb7c292852100be 0x124025800c80bf 0x12e19d82348093) (w 0x54a0bbc2550469 0x7fc03841538982 0x8d2038c0f700e6 0x5ec0398071052a)) (q (w 0x10e1b0804280e3 0x19e448081dd0aad 0x2492039c4bd08a6 0xb448083dd08aa) (w 0xc8c18c8073094e 0xe140184073871a 0x87e18b81ff8d2a 0x13ec017c713005d))) (q (q (w 0x16dc2dc85bb0e12 0x11542c442258122 0x15421e802d0ade 0x10c2ea812b044a) (w 0x10e14483230632 0x1f840d288710d01 0xba039c38d00e6 0x16a42d587090b9e)) (q (w 0x1cc00280910b4a 0x87c0e682e10086 0x7d436e402f8d22 0x5dc2b740438cea) (w 0x1ce0d181ab0e7a 0x1ca095c0f700e1 0x24c0d180738456 0x734133815100aa))))))) (q (q (q (q (q (q (w 0x5de395800480ab 0x1ca0d5c1cd03c2 0x99c0a881a3034a 0x1cc0d5805480e7) (w 0x8d4235801a80ab 0xcfc02a81930482 0x14e4133838b05c2 0x5d40218695096e)) (q (w 0x12dc00dc53904ce 0xc64191802f0832 0x6ac049402f862e 0x11ac22382348087) (w 0x156249848f0956 0x6e25b83fd0035 0xc039c4030d1d 0xc8c017801b0d22))) (q (q (w 0x134a00dc3170632 0xb8429c841911f6 0xbe263801b096e 0x63200dc01b0d0d) (w 0x7e434680a5039a 0x546001868f05fe 0xa7c341816b00d9 0x8c089872d007e)) (q (w 0x113c1448151039a 0xacc001838b0d1e 0xbfc263803706ae 0xa434881ff00db) (w 0x6c29786d905fe 0x1a4200dc317005e 0xc017801b00e6 0xbe19386848037)))) (q (q (q (w 0x1b74018837b02b9 0xbc34341138cea 0x4bc2228196805f 0xc4098852d0332) (w 0x12dc26380030dba 0xbe00d802e825f 0x322097c113025d 0x200442c8261000e)) (q (w 0xbc003c2b305fe 0xc5c00d8003098e 0x64c04986948037 0x10ec01f8127018a) (w 0x15040f18843037e 0xe141c1837d014a 0xc1c585a3006e 0xacc42c852f098e))) (q (q (w 0x200404386d905fe 0x20434c402f835e 0xe0c1be869f03c6 0xbc34d869d070a) (w 0x14bc1ab86d90006 0x1a4c18b832b035e 0xbc1928686805f 0xbe00d86930036)) (q (w 0x1a1c20c88030d29 0x19e2017c325005e 0x12ec1ab87250276 0x6bc159852f05fe) (w 0xc5c017868709ae 0x6e00d8693064a 0xc429683130331 0xbe34a868d09c2))))) (q (q (q (q (w 0x1e2638003000d 0x1ad201bc0af0429 0x14fc0578235052e 0x6a2040c3010132) (w 0xdcc1d1826902aa 0x61a04cc5350016 0x1860e686c700c2 0xbf4062c01b0d15)) (q (w 0x156c31480688193 0x782034c0f7070a 0x24ac34841278aaa 0x206001868f0102) (w 0x26201cc3010071 0xe204cc3010006 0xafc36f40398102 0x1a0433c85a10bc2))) (q (q (w 0x1a4c01c80c48103 0x1a1a01cc3170192 0x24c3544007800e 0xcbc0d68693025e) (w 0x25b418b869702ce 0xe8c14880368127 0xc0429a83730132 0x1842cb8866806f)) (q (w 0x1a5434786910d0a 0x1a4c047819b07fa 0xdc18084c70006 0x22204cc3170126) (w 0x182434c83af0102 0x1a7c26b80030d36 0x20618b8037065e 0x1a7c040892b0d39)))) (q (q (q (w 0xdc04c832f0d36 0x6c18b80070126 0x152003c0390006 0xf4200dc8330866) (w 0x161c0354037824a 0x5843464039807e 0x156271801a807f 0x9bc45882b701b1)) (q (w 0x37c15b406b8566 0x16d40b44081817e 0x38a049c1ad00c2 0x1f7a04cc3d10212) (w 0x189c30682810cd6 0x17ac384870d040e 0x1ddc0f684010202 0x1bdc33f40bf8292))) (q (q (w 0x5b405540c58a1a 0x183402088c50c3a 0x3bc04881af0c2e 0x12064c28b0083) (w 0x366077816d0b4a 0x160206fc2ff0d0d 0x43c00085ef0c2e 0x60e681330222)) (q (w 0x19344b2813d1215 0x16942d4854f0e76 0x44408780910116 0x7340998001000a) (w 0xc347844f05c2 0x1fb447782648203 0x1b8c326822f0f9e 0x17ac1b0835b0c5a)))))) (q (q (q (q (q (w 0xa243bb85950bca 0x97a092c1ed089e 0x22fc34080bb0ffe 0x1408885ad0af2) (w 0x107c09281cd0266 0xebc04a81258d82 0x1cc227810103da 0xc17082890d1e)) (q (w 0x37e00380df0d22 0x1a5406f83010d15 0x20f4412830681bf 0x18b416384990556) (w 0x182c2de85ad0e12 0xe6c0f486170c1a 0xc34780070e1a 0x17a080c6910512))) (q (q (w 0x14b40b38193070a 0x3b4263800309c2 0x4bc0778692825f 0x153a080c0070202) (w 0x714226834d07ca 0x1d1c0cc82110e66 0x131c346802f0626 0xc34784030a12)) (q (w 0x14429684e10d22 0x16f438486bf0c5a 0xe6c30b860d0c16 0xc3478403000e) (w 0x52a017c6910512 0xe6c346860d082e 0x1c0178693028e 0x1a4414480030d1e)))) (q (q (q (w 0x1094055821c805f 0x76c051848b09aa 0x52c2d28649000a 0x1a3420b8193070a) (w 0xbc0978693028e 0x4040be808b0122 0x1a4447d84030512 0xc00382e10d1e)) (q (w 0x1a2c06f830105fe 0x29403540518602 0x105c1dd40a38052 0x12dc26380a28157) (w 0x40ee89768147 0x122405186870736 0x191c3428111027e 0x4cc2da85970c16))) (q (q (w 0xed40e680610126 0x113c039805105c2 0x1a3c34886950512 0xb52000c0070006) (w 0xa41a8807b00da 0x1a440398051096a 0xa615984b70006 0x14401480930d09)) (q (w 0xc34880730d1e 0x1a1c0f681248053 0x1a341d780950052 0x113c03982e10002) (w 0x1a3c34886950512 0xfa000c0070006 0x42a086930156 0xc34786910d2a))))) (q (q (q (q (w 0x61c58051098e 0xa627082b30101 0x22c048802f12d9 0x2ac01486870202) (w 0x144263852d025e 0x782017c0010716 0x16f42ab861d0032 0xe5c1cd86170c1a)) (q (w 0x54c0064019835e 0xe14042888900f6 0xfe1c584c702ce 0x13cc32082030b61) (w 0x16840e28673070a 0x155c36f86f10c5e 0x6bc001868f098e 0x9bc444829a80db))) (q (q (w 0x39c16d81e30332 0xfc036808702a6 0x12e434984c70566 0xbc40278038807f) (w 0x75c05284ad001a 0x1404280690092 0x64c2d2864906ae 0x52c0a7896d01da)) (q (w 0x1a1c020854b0032 0xed420b81af007e 0xe2c263800705c2 0x100c02880010206) (w 0x1a4c14480030d1e 0x1b7a000c691005e 0x19cc07385a1010e 0xacc041896303ce)))) (q (q (q (w 0x1a3410c841d0d0e 0x1a4401786930002 0x131c00180070d1e 0x14b404b400180a2) (w 0x228404d806a805f 0x8c10180bb0b5a 0x1aa40e68403089e 0xc20b808f0d4a)) (q (w 0xe615984b7098e 0x80c04d85b30e89 0x131c0e68023031a 0x1a94354844f0566) (w 0xc01c80630d46 0x23c20b80628047 0x8c3534039898e 0xbc01440238072))) (q (q (w 0xc01181030a5a 0x1a0c1a580fc8047 0x191c43386ad0d0a 0x105c34680610b2e) (w 0x2bc047853b089e 0x1a2c34a80730d0e 0x8c26380030d1e 0x702011c0510002)) (q (w 0x1a2c10d854301ae 0xc25b86910046 0x1a52011c00100a2 0x1a4c001868f1256) (w 0x21f2017c6910053 0x4b40ea80ed038a 0x50c1b985350136 0x1a4c001868b09d2))))))))) (q (q (q (q (q (q (q (w 0x4011802f0566 0x8c014402f80a2 0x4d434640298d22 0x1a2c34385350156) (w 0x1a4426380030d1e 0x8c349802f0052 0x60008051000e 0x57a011c1ad02d1)) (q (w 0xa60be868501f6 0x7341ef817703bd 0xe603f881c805f 0x26d445080750dbd) (w 0x4ec33985a50b42 0x135c0e6870f0222 0x66c34981af116e 0x12e41da82b305fe))) (q (q (w 0x182434580030d1e 0x124c14a8746807f 0x10c0ba801b0326 0xa1c21981a30ed2) (w 0xa4349833f0a72 0x12e420982e10066 0xfc34386090d16 0x207c03c401b8d2a)) (q (w 0x18940a281850a1a 0x19b42f186790b42 0x1c3c0e6813b0ce6 0x66c34981af09ae) (w 0xaf415982ff0976 0x1a3c20083af05c2 0x33c0c840338006 0x189c038865d008a)))) (q (q (q (w 0x64c31686e30b9e 0x2fc2f285eb01da 0xe2c20084770eee 0x238c4a2403f83da) (w 0x60420d8497005e 0x15b412486810ef2 0x142d285ad0e12 0x734014833f007e)) (q (w 0x106417084eb0a72 0xcc34381ed0802 0x42014c0030d1e 0x1f9c11781a7071e) (w 0x37416586b3033a 0x18bc33c871b0c4a 0xaac15685b70b96 0x6d40db80c50cda))) (q (q (w 0x6bc26b870f0ef6 0x1a1c0f680290d26 0x1a3c20083af0066 0x1b8c04440118006) (w 0x1a4c0d7870f0cce 0x443458301011e 0x131c20c86950d1a 0x4600080070036)) (q (w 0xe200dc4191005 0xa629980030602 0x1d0c16581e70131 0x68c0be81850b3e) (w 0x44c14384330e8e 0x6c34385330cea 0x1abc0e7402f8832 0x14c0e281090fde))))) (q (q (q (q (w 0x25b400280e301ee 0x1a0c07785a502f6 0xbc34980c90296 0x1a1c29984c705c2) (w 0x1dda002c4190036 0x1d1c0be8685135e 0xbe34386750226 0x15e407181c70549)) (q (w 0x20941f180ef01b2 0x169420083af05c2 0x6bc0f686690c5e 0x14346802f0d26) (w 0x1a1c001868f0a66 0x106401440058036 0x1c00880050d16 0x15740f240018002))) (q (q (w 0x1e21484ae800b 0x1e8a008c7fd081d 0x6e14483930d7a 0xa607887030045) (w 0xa0404684dd0ec9 0xa40af8127042e 0xd7c07881ad0046 0xccc04f809d039a)) (q (w 0xa2421680188047 0x78200cc32b01e2 0x71405380c10aea 0x19c07480e5009a) (w 0xc74061402980b6 0x15fc0c48163015a 0x164404680b9002e 0x72c0e3816f0a9e)))) (q (q (q (w 0x79417480b10ae6 0x15dc36181d9115a 0x183430585bd0b42 0x3c414483990c2e) (w 0x4741884017835a 0xec2017c0f10656 0x17e2019c2e90162 0x17542b780bd09b6)) (q (w 0x25a404581388073 0x1cec2a985b5030a 0x63c2d285ab0d8e 0xfe09081af0552) (w 0xf244da8673041d 0x4840d7803f013e 0x46c00983d0807f 0x10540de8109086e))) (q (q (w 0x1b7c39f86028027 0x42c10640418242 0x1a442a486948087 0xc00086890d1e) (w 0x13ec15740458d16 0x5c4026c6c30c5a 0xe6c308860b0c1e 0x23f4018844d062e)) (q (w 0x5a027c4030512 0x1a44206804f06ae 0x3c402280010d12 0x1a2200bc68b0d0a) (w 0x6434940458002 0x1a2c3428691002e 0x660f98884802f 0x120a027c0030d1d)))))) (q (q (q (q (q (w 0x16d432381e106ce 0x106c22781cd0cc2 0x2ac26185110d2a 0x14ec1818343021a) (w 0x8240fd804f0806 0x1a240d68693009e 0x24ac02740518002 0x2400c868280a7)) (q (w 0x14d400580ab0d1a 0xc0c02986950986 0x240ab86868013 0x4344801700a2) (w 0x4a2004c6850d22 0x5e20b830902e6 0x661a880310d29 0x120c22682830f19))) (q (q (w 0x1564102841b0c8e 0x130c270852d0dba 0x100c2a482890d2a 0xaba018c3510412) (w 0x1ef427d818b051e 0x182c30786c30c5a 0x64a028c2890806 0x8d4123825101c2)) (q (w 0x1b740768457070e 0x1384296801d06a2 0xd5c02883990d2a 0xc414485490032) (w 0x1a2c0048689009e 0x9200cc6930002 0x6634880190002 0x3e02e80c7001d)))) (q (q (q (w 0xa8c1e58049002d 0x9ac1d5831306d6 0x45425284a90a22 0x6e41e380ab018e) (w 0x70c29d834b001e 0x1a4c0b285a30606 0x400c869303f6 0x1cbc068400f8012)) (q (w 0x76200bc4030342 0x170c0fb85d30b7a 0xd6436589110baa 0x1cc00781af06ba) (w 0x1a2402782090006 0x434582bd0512 0x20943e8856e8033 0x172c2d686c9118a))) (q (q (w 0x24442e181f70ba6 0x76104835d06b2 0x258c333804d0cd9 0xa2400e8423004b) (w 0x3c00c80f3071a 0xc03982bd009e 0x6600086890d16 0xb426d81c70919)) (q (w 0x6bc1ae8359000a 0x1074144800300e6 0x82400781b103d6 0x1a2c344804f075e) (w 0x92002c0190002 0x107414480f3071a 0xc0398019000a 0x4344868b009e))))) (q (q (q (q (w 0xcc0c24005801e 0x17242d086c30306 0x4140c140198ba6 0x11442cb86471266) (w 0x17142c78583029a 0x89c0fb80150b82 0x82405b80190efa 0x6c194828900ae)) (q (w 0xc03981af0d1e 0x1a2c3448005057a 0x56004800f0002 0x17541e4807d0041) (w 0x45c00b81f10bb2 0x541d7841d0362 0xca414480570412 0x1a3c03981af0036))) (q (q (w 0x1a2c34480050006 0x16348800f0002 0x1a3c49580d30d29 0x1400780090006) (w 0x3ac2af40058d22 0x7bc48882a90792 0xc9420787a303d2 0x1414486870552)) (q (w 0x4344868b001e 0xa041114015809e 0xd6448887fd008e 0x183435b86b90516) (w 0x158c15485cb0be6 0x23140e8401b8a8e 0x15e431f801b02da 0x6bc1548059117e)))) (q (q (q (w 0x1a4200dc0910116 0x143434015802a 0x76029800e800b 0x16dc13c80a9055d) (w 0x1b0c31685cf0c9a 0x165c2ce873b074e 0x1b7c18b832d063e 0x8620181af01de)) (q (w 0xb7c11a84ab088d 0xc5c4a683a704aa 0x173432488a2804b 0xa34008840f08a2) (w 0x22c15480590806 0x135405e806e8023 0x3d402f83970956 0x199a016c0b70d06))) (q (q (w 0x8b40bf803f0416 0x105c012802d0022 0xe2c00183b50972 0x2c26182090806) (w 0x15ec048808b0a9e 0xde429a80210af2 0xaa402c81af01f2 0x145400b894c8017)) (q (w 0x15e4005868d083a 0x3e41bc85350042 0x13c15480590d2a 0x3c00a8045000a) (w 0x16348801d0012 0x78c23386130401 0x2e02a88328013 0x23f418584670095))))))) (q (q (q (q (q (w 0x3e15884c30976 0x8d2008c39109e5 0xd041b781d30dda 0x78c1fc40158606) (w 0x3e400a4017846a 0xec40c1401d8a7e 0x106c1394021830a 0x68c4b286430a9e)) (q (w 0x1a341d784010042 0xd4413381750016 0x1420c86850976 0x1a4c0d780208017) (w 0x27c2cb86210016 0x6ec0118927013a 0x1a541af81cd0666 0x2e0008689009e))) (q (q (w 0x8e00285390d25 0x27404f85970041 0x6bc0e68333124e 0x1a24104835f005e) (w 0x2c01186950002 0x84a005c687009e 0x14cc158800f033e 0x10c4110400f800a)) (q (w 0x123c0f383ad089a 0x10dc13c83d1079e 0x5e410481c90212 0xe414080068047) (w 0x202a003c0f10656 0x18cc0ca402584b2 0x15bc0ad80bd09b6 0x61440f80770baa)))) (q (q (q (w 0x942cb86210042 0x1fd40878111000e 0x1a4c0d7850908ee 0x43448209001e) (w 0x2c02783af0a66 0x43c2cc4025800a 0x6bc07880070396 0x18b431380cc800f)) (q (w 0x1c01085970b3a 0xebc012809d013e 0x142423b80230d1a 0x3c34981af0976) (w 0x10640008689009e 0x4dc002800b0a66 0xcac014800c800f 0x1a1406a80db016a))) (q (q (w 0x1abc18a82a101f6 0xb34255846708ae 0x123c16881fd0012 0x10dc05083d1079e) (w 0x100434681c90212 0x11a42258179000e 0x130c1ab835906ba 0x1a4c0d784bb103a)) (q (w 0x1a24027838b001e 0x2c29984190002 0x24a42cb4007800a 0x48c2478183089a) (w 0x28421a83ad01fe 0x8c1008235002e 0x106429980010d12 0x247a006c0050976))))) (q (q (q (q (w 0x63c01081c5100e 0x44422685ad0b42 0x1c1442485fb0be6 0x130c002853305da) (w 0xebc00086890412 0x78400882ae802f 0x1adc0c5827b092e 0x1ef438985b70ce6)) (q (w 0x1cec2d086c30c5a 0x27c01085970b3e 0x343468017013a 0x1a1422b81af0032) (w 0x3c3498007005e 0x4344804f0412 0x41c11a400d8016 0x63c07f81c50142))) (q (q (w 0x17ec2cb85ad0306 0x1a2400282ed07b2 0x2401b40118002 0x13c40bd812b0836) (w 0x1adc13d84970d06 0x168436187130ce6 0x27c01085970b3e 0x10043468011013a)) (q (w 0xbc3428457001a 0x3c34981af000e 0x4344804f0412 0x1400585330832) (w 0x9c08640078d0e 0x3b434283310d26 0x129434a8015003a 0x14fc20c86fd1342)))) (q (q (q (w 0x1a2c18184bb000a 0x1e34380070002 0x1aec346801b0081 0x1a3c34a83050412) (w 0xaf400284770006 0x56409083250716 0x2600380010d12 0x4c021801f07a1)) (q (w 0x112c0bc8109086e 0x130c1bc811f08d2 0xec3d286950d0a 0x106429f82a9057a) (w 0xc00280090d16 0x434480070242 0xf401a81288017 0x46407280650196))) (q (q (w 0x8d422589750166 0x50447684690ab6 0x25cc4b683790986 0xec0208695010e) (w 0x26c20c853f0056 0x1a24005868d0366 0x4004868b0d1e 0x38003000a)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h28 h36 h44 h58 h59 h64 h76 h79 h92 h100 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u84 := (R (R (R Z3922 u12 12) u20 20) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u124 := (R (R (R Z3937 u12 12) u60 60) u76 76)
  have u91 := (R u124 (R u92 (R u84 Z1429 84) 92) 124)
  have u90 := (R u124 (R u92 (R u84 Z1435 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 Z1438 84) 92) 124)
  have u26 := (R (R (R Z3923 u12 12) u76 76) u90 90)
  have u27 := (R (R (R Z3924 u12 12) u76 76) u91 91)
  have u32 := (R (R (R Z3925 u12 12) u76 76) u96 96)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s2347554 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1761 u97 97) u100 100),(R u36 Z2650 36),Z3742⟩,⟨(R u65 Z446 65),(R u36 Z2022 36),Z2872,Z3886⟩,⟨(R u26 Z901 26),(R u124 Z2255 124),Z3207,(R u26 Z901 26)⟩,⟨(R u26 Z1305 26),Z2425,Z3495,(R u26 Z1305 26)⟩⟩,⟨⟨(R u65 Z68 65),(R (R u36 Z1839 36) u44 44),Z2766,Z3775⟩,⟨(R (R Z534 u12 12) u15 15),(R Z2059 u100 100),(R u121 Z2932 121),Z4129⟩,⟨(R u92 (R u84 Z1023 84) 92),Z2339,Z3258,(R u92 (R u84 Z1023 84) 92)⟩,⟨(R u85 Z1490 85),Z2472,Z3570,(R u85 Z1490 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u37 Z1913 37),Z2797,Z3820⟩,⟨Z695,Z2126,(R u121 Z2980 121),Z695⟩,⟨(R u85 Z1106 85),Z2366,(R Z3314 u96 96),(R u85 Z1106 85)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z2562 u58 58),Z3632,(R (R Z1549 u90 90) u96 96)⟩⟩,⟨⟨(R u79 Z343 79),(R u37 Z1971 37),Z2837,Z3861⟩,⟨(R u79 Z770 79),Z2170,(R u121 Z3132 121),(R u79 Z770 79)⟩,⟨(R u85 Z1167 85),Z2390,Z3351,(R u85 Z1167 85)⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z2616 u59 59),Z3680,(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u36 Z1773 36),(R u124 Z2675 124),Z3756⟩,⟨(R u26 Z465 26),(R u36 Z2028 36),(R Z2884 u64 64),(R (R Z3930 u12 12) u76 76)⟩,⟨(R u84 Z922 84),(R u37 Z2278 37),Z3211,(R u84 Z922 84)⟩,⟨(R (R (R u26 Z1314 26) u28 28) u58 58),Z2429,Z3505,(R (R (R u26 Z1314 26) u28 28) u58 58)⟩⟩,⟨⟨Z87,(R (R u36 Z1844 36) u44 44),Z2770,Z3782⟩,⟨(R (R Z639 u5 5) u15 15),(R u57 Z2067 57),(R u121 Z2937 121),Z4140⟩,⟨(R u84 Z1038 84),Z2343,Z3262,(R u84 Z1038 84)⟩,⟨(R u26 Z1507 26),Z2486,Z3577,(R u26 Z1507 26)⟩⟩,⟨⟨(R u84 Z173 84),(R u101 Z1935 101),(R Z2803 u117 117),Z3827⟩,⟨Z712,(R (R Z2141 u44 44) u58 58),(R u121 Z3036 121),Z712⟩,⟨(R u85 Z1110 85),Z2370,Z3321,(R u85 Z1110 85)⟩,⟨(R u32 Z1557 32),Z2579,Z3652,(R u32 Z1557 32)⟩⟩,⟨⟨Z400,(R u101 Z1985 101),Z2841,Z3874⟩,⟨(R u79 Z775 79),(R (R Z2193 u44 44) u59 59),(R u121 Z3144 121),(R u79 Z775 79)⟩,⟨(R u85 Z1171 85),(R Z2408 u15 15),Z3420,(R u85 Z1171 85)⟩,⟨(R u36 Z1723 36),Z2632,Z3710,(R u36 Z1723 36)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1785,(R u124 (R u84 Z2682 84) 124),Z3761⟩,⟨(R u26 Z479 26),Z2045,Z2910,(R (R Z3936 u12 12) u76 76)⟩,⟨(R u27 Z956 27),(R u101 Z2310 101),(R (R Z3234 u59 59) u64 64),(R u27 Z956 27)⟩,⟨(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),Z2450,Z3521,(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59)⟩⟩,⟨⟨(R u1 Z102 1),(R u101 Z1889 101),(R Z2778 u53 53),Z3787⟩,⟨(R u79 Z647 79),(R Z2086 u33 33),(R u121 Z2942 121),Z4163⟩,⟨(R u85 Z1062 85),Z2349,Z3293,(R u85 Z1062 85)⟩,⟨(R u32 Z1515 32),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3594,(R u32 Z1515 32)⟩⟩,⟨⟨Z286,(R u101 Z1941 101),Z2812,Z3831⟩,⟨Z721,Z2154,(R u124 (R u92 Z3097 92) 124),Z721⟩,⟨Z1129,Z2374,Z3326,Z1129⟩,⟨(R u27 Z1571 27),Z2590,Z3658,(R u27 Z1571 27)⟩⟩,⟨⟨Z404,(R u101 Z1996 101),Z2851,Z3878⟩,⟨(R u32 Z793 32),Z2217,(R (R Z3180 u58 58) u64 64),(R u32 Z793 32)⟩,⟨(R u32 Z1202 32),Z2413,Z3443,(R u32 Z1202 32)⟩,⟨(R u36 Z1728 36),Z2641,Z3716,(R u36 Z1728 36)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1811,(R u124 (R u84 Z2691 84) 124),Z3767⟩,⟨(R (R Z506 u76 76) u90 90),Z2052,(R u57 Z2926 57),Z3953⟩,⟨(R u84 Z972 84),Z2330,Z3241,(R u84 Z972 84)⟩,⟨(R u85 Z1478 85),(R (R Z2460 u44 44) u64 64),Z3564,(R u85 Z1478 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u37 Z1907 37),Z2793,Z3795⟩,⟨Z677,(R u121 Z2102 121),(R u124 (R u121 Z2974 121) 124),Z677⟩,⟨(R u21 Z1077 21),Z2359,(R u124 Z3301 124),(R u21 Z1077 21)⟩,⟨Z1536,Z2545,Z3616,Z1536⟩⟩,⟨⟨(R Z296 u69 69),(R u37 Z1960 37),Z2824,Z3837⟩,⟨(R u79 Z760 79),Z2166,(R u57 Z3111 57),(R u79 Z760 79)⟩,⟨(R u21 Z1140 21),Z2383,Z3333,(R u21 Z1140 21)⟩,⟨(R u32 Z1609 32),Z2604,Z3665,(R u32 Z1609 32)⟩⟩,⟨⟨(R u1 Z415 1),Z2011,Z2862,Z3882⟩,⟨(R u79 Z807 79),Z2221,Z3186,(R u79 Z807 79)⟩,⟨(R u84 Z1221 84),(R u79 Z2418 79),Z3469,(R u84 Z1221 84)⟩,⟨Z1755,Z2645,Z3722,Z1755⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1765,(R u36 Z2653 36),Z3746⟩,⟨(R u65 Z449 65),(R u36 Z2023 36),(R Z2880 u64 64),(R (R Z3895 u12 12) u76 76)⟩,⟨(R u26 Z903 26),(R u124 Z2261 124),Z3208,(R u26 Z903 26)⟩,⟨(R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58),(R u79 Z2426 79),Z3496,(R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z69 65),(R (R u36 Z1840 36) u44 44),Z2767,Z3776⟩,⟨(R u79 Z551 79),(R Z2060 u100 100),(R u121 Z2933 121),Z4133⟩,⟨(R u92 (R u84 Z1026 84) 92),Z2340,Z3259,(R u92 (R u84 Z1026 84) 92)⟩,⟨Z1500,Z2482,Z3572,Z1500⟩⟩,⟨⟨(R u65 Z130 65),(R u101 Z1932 101),Z2798,Z3823⟩,⟨Z697,Z2135,(R u124 (R u121 Z3026 121) 124),Z697⟩,⟨(R u85 Z1107 85),Z2367,Z3317,(R u85 Z1107 85)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z2563 u58 58),Z3635,(R (R Z1552 u90 90) u96 96)⟩⟩,⟨⟨(R u79 Z346 79),(R u37 Z1972 37),Z2838,Z3866⟩,⟨(R u79 Z771 79),Z2183,(R u121 Z3137 121),(R u79 Z771 79)⟩,⟨(R u85 Z1168 85),Z2394,Z3352,(R u85 Z1168 85)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2618 u59 59),Z3703,(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u36 Z1774 36),(R u84 Z2677 84),Z3758⟩,⟨(R u26 Z469 26),(R u36 Z2029 36),(R Z2885 u64 64),(R (R Z3931 u12 12) u76 76)⟩,⟨(R u84 Z925 84),(R u37 Z2287 37),Z3225,(R u84 Z925 84)⟩,⟨(R u27 Z1358 27),Z2435,Z3506,(R u27 Z1358 27)⟩⟩,⟨⟨Z88,(R u37 Z1873 37),Z2771,Z3783⟩,⟨(R (R Z640 u5 5) u15 15),(R u57 Z2070 57),(R u121 Z2939 121),Z4141⟩,⟨(R u21 Z1044 21),Z2345,Z3263,(R u21 Z1044 21)⟩,⟨(R u32 (R u26 Z1511 26) 32),Z2487,Z3578,(R u32 (R u26 Z1511 26) 32)⟩⟩,⟨⟨(R u84 Z179 84),(R u101 Z1936 101),(R Z2804 u117 117),Z3828⟩,⟨Z718,(R (R Z2143 u44 44) u58 58),(R u121 Z3037 121),Z718⟩,⟨(R u85 Z1111 85),Z2371,Z3322,(R u85 Z1111 85)⟩,⟨(R u32 (R u27 Z1558 27) 32),Z2586,Z3653,(R u32 (R u27 Z1558 27) 32)⟩⟩,⟨⟨Z401,(R u101 Z1986 101),Z2842,Z3875⟩,⟨(R u79 Z776 79),(R (R Z2194 u44 44) u59 59),Z3158,(R u79 Z776 79)⟩,⟨Z1182,Z2409,Z3424,Z1182⟩,⟨(R u36 Z1724 36),Z2633,Z3712,(R u36 Z1724 36)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1791 u33 33),(R u124 Z2684 124),Z3762⟩,⟨(R Z481 u12 12),Z2046,Z2911,(R (R Z3938 u12 12) u76 76)⟩,⟨(R (R Z959 u17 17) u20 20),(R u101 Z2317 101),(R (R Z3236 u59 59) u64 64),(R (R Z959 u17 17) u20 20)⟩,⟨(R u21 Z1449 21),(R (R Z2456 u44 44) u64 64),Z3524,(R u21 Z1449 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u101 Z1895 101),Z2790,Z3789⟩,⟨(R u79 Z648 79),(R u121 Z2093 121),(R u121 Z2943 121),Z4164⟩,⟨(R u85 Z1066 85),Z2353,(R u124 Z3295 124),(R u85 Z1066 85)⟩,⟨(R u32 Z1516 32),(R u121 Z2516 121),Z3613,(R u32 Z1516 32)⟩⟩,⟨⟨Z287,Z1957,Z2814,Z3832⟩,⟨Z723,Z2158,(R u124 Z3099 124),Z723⟩,⟨(R u21 Z1130 21),Z2375,Z3327,(R u21 Z1130 21)⟩,⟨(R u79 Z1595 79),Z2591,Z3660,(R u79 Z1595 79)⟩⟩,⟨⟨Z405,(R u101 Z1997 101),(R Z2855 u117 117),Z3879⟩,⟨(R u32 Z797 32),Z2218,(R (R Z3181 u58 58) u64 64),(R u32 Z797 32)⟩,⟨(R u84 Z1214 84),Z2414,Z3447,(R u84 Z1214 84)⟩,⟨Z1729,Z2642,Z3718,Z1729⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1813 u97 97) u100 100),Z2753,Z3769⟩,⟨Z512,Z2053,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59),Z3954⟩,⟨(R (R Z988 u81 81) u91 91),Z2332,Z3245,(R (R Z988 u81 81) u91 91)⟩,⟨(R u85 Z1481 85),(R (R Z2461 u44 44) u64 64),Z3566,(R u85 Z1481 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u37 Z1908 37),Z2794,Z3810⟩,⟨Z684,(R u121 Z2106 121),(R u124 (R u121 Z2975 121) 124),Z684⟩,⟨(R u21 Z1080 21),Z2361,(R u124 Z3302 124),(R u21 Z1080 21)⟩,⟨Z1546,Z2547,Z3618,Z1546⟩⟩,⟨⟨(R u79 Z331 79),(R u37 Z1961 37),(R Z2829 u53 53),Z3840⟩,⟨(R u79 Z762 79),Z2167,(R u57 Z3112 57),(R u79 Z762 79)⟩,⟨(R u21 Z1142 21),Z2385,Z3337,(R u21 Z1142 21)⟩,⟨(R u32 Z1614 32),Z2607,Z3666,(R u32 Z1614 32)⟩⟩,⟨⟨(R u65 Z434 65),(R u36 Z2016 36),Z2863,Z3883⟩,⟨(R u79 Z812 79),Z2222,Z3187,(R u79 Z812 79)⟩,⟨(R u84 Z1227 84),Z2420,Z3471,(R u84 Z1227 84)⟩,⟨Z1756,Z2646,Z3724,Z1756⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u36 Z1770 36),(R u36 Z2659 36),Z3752⟩,⟨Z455,(R u36 Z2024 36),(R Z2881 u64 64),(R (R Z3918 u12 12) u76 76)⟩,⟨(R (R Z906 u17 17) u20 20),(R (R Z2271 u76 76) u100 100),Z3209,(R (R Z906 u17 17) u20 20)⟩,⟨(R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58),(R u79 Z2427 79),Z3500,(R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z70 65),(R (R u36 Z1842 36) u44 44),Z2768,Z3778⟩,⟨(R u79 Z556 79),(R Z2062 u100 100),(R u121 Z2935 121),Z4134⟩,⟨(R u92 (R u84 Z1029 84) 92),Z2341,Z3260,(R u92 (R u84 Z1029 84) 92)⟩,⟨(R u32 (R u26 Z1501 26) 32),Z2484,Z3574,(R u32 (R u26 Z1501 26) 32)⟩⟩,⟨⟨Z141,(R u101 Z1933 101),Z2799,Z3825⟩,⟨Z708,(R (R Z2138 u44 44) u58 58),(R u124 (R u121 Z3027 121) 124),Z708⟩,⟨(R u85 Z1108 85),Z2368,Z3318,(R u85 Z1108 85)⟩,⟨Z1553,(R Z2565 u58 58),Z3641,Z1553⟩⟩,⟨⟨(R Z349 u69 69),(R u37 Z1974 37),Z2839,Z3868⟩,⟨(R u79 Z772 79),Z2188,(R u121 Z3138 121),(R u79 Z772 79)⟩,⟨(R u85 Z1169 85),Z2399,Z3412,(R u85 Z1169 85)⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z2619 u59 59),Z3707,(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u36 Z1775 36),(R u124 Z2678 124),Z3759⟩,⟨(R u26 Z476 26),(R u36 Z2030 36),Z2906,(R (R Z3932 u12 12) u76 76)⟩,⟨Z936,(R u37 Z2290 37),(R (R Z3232 u59 59) u64 64),Z936⟩,⟨(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),Z2439,Z3517,(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59)⟩⟩,⟨⟨(R u1 Z91 1),(R u37 Z1879 37),(R Z2776 u53 53),Z3784⟩,⟨(R (R Z644 u5 5) u15 15),(R u57 Z2074 57),(R u121 Z2940 121),Z4150⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2346,(R u124 Z3291 124),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u32 (R u26 Z1512 26) 32),Z2488,Z3579,(R u32 (R u26 Z1512 26) 32)⟩⟩,⟨⟨Z247,(R u101 Z1937 101),Z2806,Z3829⟩,⟨Z719,Z2145,(R u121 Z3039 121),Z719⟩,⟨(R u85 Z1112 85),Z2372,Z3323,(R u85 Z1112 85)⟩,⟨(R u32 (R u27 Z1560 27) 32),Z2588,Z3654,(R u32 (R u27 Z1560 27) 32)⟩⟩,⟨⟨Z402,(R u101 Z1987 101),Z2849,Z3876⟩,⟨Z777,(R (R Z2195 u44 44) u59 59),Z3166,Z777⟩,⟨(R u32 Z1191 32),Z2411,Z3427,(R u32 Z1191 32)⟩,⟨(R u36 Z1726 36),Z2636,Z3713,(R u36 Z1726 36)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1808,(R u84 Z2686 84),Z3763⟩,⟨Z492,Z2047,(R u57 Z2923 57),(R (R Z3939 u12 12) u76 76)⟩,⟨(R u84 Z968 84),Z2325,(R Z3237 u59 59),(R u84 Z968 84)⟩,⟨(R Z1470 u25 25),(R (R Z2458 u44 44) u64 64),Z3525,(R Z1470 u25 25)⟩⟩,⟨⟨(R u65 Z115 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2791,Z3792⟩,⟨(R u79 Z657 79),(R u121 Z2096 121),(R u121 Z2945 121),Z4167⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2356,(R u124 Z3296 124),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u26 Z1518 26),Z2541,Z3614,(R u26 Z1518 26)⟩⟩,⟨⟨Z288,Z1958,Z2815,Z3833⟩,⟨(R u79 Z753 79),Z2164,Z3105,(R u79 Z753 79)⟩,⟨(R u21 Z1131 21),Z2379,Z3328,(R u21 Z1131 21)⟩,⟨(R u79 Z1599 79),Z2593,Z3661,(R u79 Z1599 79)⟩⟩,⟨⟨(R u1 Z408 1),(R u101 Z1998 101),(R Z2856 u117 117),Z3880⟩,⟨(R (R Z799 u12 12) u15 15),Z2219,(R Z3183 u58 58),(R (R Z799 u12 12) u15 15)⟩,⟨(R u84 Z1215 84),(R u79 Z2415 79),Z3452,(R u84 Z1215 84)⟩,⟨Z1732,Z2643,Z3719,Z1732⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1814 u97 97) u100 100),Z2764,Z3773⟩,⟨(R u27 Z528 27),Z2057,(R u121 Z2930 121),Z3957⟩,⟨(R u92 (R u84 Z1017 84) 92),Z2333,Z3251,(R u92 (R u84 Z1017 84) 92)⟩,⟨(R u85 Z1484 85),Z2466,Z3568,(R u85 Z1484 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u37 Z1910 37),Z2795,Z3816⟩,⟨Z690,Z2117,(R u121 Z2977 121),Z690⟩,⟨(R u21 Z1083 21),Z2362,Z3304,(R u21 Z1083 21)⟩,⟨(R (R Z1547 u90 90) u96 96),Z2548,Z3619,(R (R Z1547 u90 90) u96 96)⟩⟩,⟨⟨(R u79 Z334 79),(R u37 Z1969 37),(R Z2830 u53 53),Z3841⟩,⟨(R u79 Z765 79),Z2168,(R u57 Z3117 57),(R u79 Z765 79)⟩,⟨(R u21 Z1144 21),Z2387,Z3339,(R u21 Z1144 21)⟩,⟨(R u32 Z1620 32),Z2613,Z3668,(R u32 Z1620 32)⟩⟩,⟨⟨(R u65 Z437 65),(R u36 Z2017 36),Z2866,Z3884⟩,⟨Z818,Z2250,Z3205,Z818⟩,⟨(R u121 Z1280 121),(R u79 Z2421 79),Z3488,(R u121 Z1280 121)⟩,⟨Z1758,Z2647,Z3735,Z1758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u36 Z1771 36),(R (R Z2669 u20 20) u60 60),Z3755⟩,⟨Z459,Z2025,(R Z2883 u64 64),(R (R Z3929 u12 12) u76 76)⟩,⟨(R u84 Z921 84),Z2276,Z3210,(R u84 Z921 84)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R u79 Z2428 79),Z3501,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z71 65),(R (R u36 Z1843 36) u44 44),Z2769,Z3780⟩,⟨Z618,Z2064,(R u121 Z2936 121),Z4137⟩,⟨(R u92 (R u84 Z1033 84) 92),Z2342,Z3261,(R u92 (R u84 Z1033 84) 92)⟩,⟨(R u32 Z1504 32),Z2485,Z3575,(R u32 Z1504 32)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),(R u101 Z1934 101),(R Z2802 u117 117),Z3826⟩,⟨Z709,(R (R Z2140 u44 44) u58 58),(R u124 (R u121 Z3028 121) 124),Z709⟩,⟨(R u85 Z1109 85),Z2369,Z3319,(R u85 Z1109 85)⟩,⟨(R u32 (R u27 Z1554 27) 32),(R Z2567 u58 58),Z3644,(R u32 (R u27 Z1554 27) 32)⟩⟩,⟨⟨Z370,Z1983,Z2840,Z3873⟩,⟨(R u79 Z773 79),(R (R Z2191 u44 44) u59 59),(R u121 Z3143 121),(R u79 Z773 79)⟩,⟨(R u85 Z1170 85),(R Z2406 u15 15),Z3418,(R u85 Z1170 85)⟩,⟨Z1712,Z2630,Z3708,Z1712⟩⟩⟩,⟨⟨⟨Z35,Z1782,(R u84 Z2680 84),Z3760⟩,⟨(R u26 Z478 26),Z2031,Z2907,(R (R Z3933 u12 12) u76 76)⟩,⟨(R u27 Z954 27),Z2299,(R (R Z3233 u59 59) u64 64),(R u27 Z954 27)⟩,⟨(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),Z2444,Z3519,(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59)⟩⟩,⟨⟨(R u1 Z92 1),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2777 u53 53),Z3786⟩,⟨(R u79 Z645 79),(R u57 Z2080 57),(R u121 Z2941 121),Z4153⟩,⟨(R u85 Z1060 85),Z2348,Z3292,(R u85 Z1060 85)⟩,⟨(R u32 (R u26 Z1513 26) 32),(R u57 Z2490 57),Z3589,(R u32 (R u26 Z1513 26) 32)⟩⟩,⟨⟨Z284,(R u101 Z1938 101),Z2811,Z3830⟩,⟨Z720,Z2147,(R u124 (R u92 Z3088 92) 124),Z720⟩,⟨Z1128,Z2373,Z3325,Z1128⟩,⟨(R u32 Z1562 32),Z2589,Z3656,(R u32 Z1562 32)⟩⟩,⟨⟨Z403,(R u101 Z1995 101),Z2850,Z3877⟩,⟨(R u32 Z791 32),Z2201,(R (R Z3179 u58 58) u64 64),(R u32 Z791 32)⟩,⟨(R u32 Z1197 32),(R u79 Z2412 79),Z3428,(R u32 Z1197 32)⟩,⟨(R u36 Z1727 36),Z2639,Z3715,(R u36 Z1727 36)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1810,(R u124 (R u84 Z2688 84) 124),Z3764⟩,⟨Z503,Z2051,(R u57 Z2924 57),Z3952⟩,⟨(R u84 Z969 84),Z2329,Z3239,(R u84 Z969 84)⟩,⟨(R u85 Z1475 85),(R Z2459 u64 64),Z3563,(R u85 Z1475 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1905,Z2792,Z3794⟩,⟨Z671,(R u121 Z2100 121),(R u124 (R u121 Z2973 121) 124),Z671⟩,⟨Z1076,Z2358,Z3298,Z1076⟩,⟨(R u26 Z1519 26),Z2542,Z3615,(R u26 Z1519 26)⟩⟩,⟨⟨Z289,(R u37 Z1959 37),Z2823,Z3835⟩,⟨(R u79 Z756 79),Z2165,(R u57 Z3106 57),(R u79 Z756 79)⟩,⟨(R u21 Z1133 21),Z2382,Z3331,(R u21 Z1133 21)⟩,⟨(R (R Z1601 u91 91) u96 96),Z2594,Z3663,(R (R Z1601 u91 91) u96 96)⟩⟩,⟨⟨(R u1 Z411 1),(R u101 Z2000 101),Z2859,Z3881⟩,⟨(R u79 Z805 79),Z2220,(R (R Z3184 u58 58) u64 64),(R u79 Z805 79)⟩,⟨(R u84 Z1220 84),(R u79 Z2417 79),Z3458,(R u84 Z1220 84)⟩,⟨(R Z1737 u33 33),Z2644,Z3721,(R Z1737 u33 33)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u36 Z1821 36),Z2765,Z3774⟩,⟨(R u27 Z532 27),(R Z2058 u100 100),(R u121 Z2931 121),Z3960⟩,⟨(R u92 (R u84 Z1020 84) 92),Z2335,Z3257,(R u92 (R u84 Z1020 84) 92)⟩,⟨(R u85 Z1487 85),Z2471,Z3569,(R u85 Z1487 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u37 Z1911 37),Z2796,Z3817⟩,⟨Z692,Z2124,(R u121 Z2978 121),Z692⟩,⟨(R u21 Z1085 21),Z2365,(R u124 Z3307 124),(R u21 Z1085 21)⟩,⟨(R (R Z1548 u90 90) u96 96),Z2560,Z3620,(R (R Z1548 u90 90) u96 96)⟩⟩,⟨⟨(R u79 Z335 79),(R u37 Z1970 37),(R Z2832 u53 53),Z3854⟩,⟨(R u79 Z768 79),Z2169,(R u57 Z3118 57),(R u79 Z768 79)⟩,⟨(R u85 Z1159 85),Z2388,Z3341,(R u85 Z1159 85)⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z2615 u59 59),Z3670,(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z2019,Z2871,Z3885⟩,⟨Z883,(R u124 Z2252 124),Z3206,Z883⟩,⟨(R (R (R Z1282 u81 81) u90 90) u91 91),(R u79 Z2424 79),Z3491,(R (R (R Z1282 u81 81) u90 90) u91 91)⟩,⟨(R (R Z1760 u97 97) u100 100),Z2648,Z3737,(R (R Z1760 u97 97) u100 100)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
