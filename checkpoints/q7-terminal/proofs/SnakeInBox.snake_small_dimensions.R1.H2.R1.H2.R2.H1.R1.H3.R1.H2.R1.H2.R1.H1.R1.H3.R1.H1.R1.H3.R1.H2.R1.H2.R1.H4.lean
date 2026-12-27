import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012456
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 18 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 18) +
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
      rcases Bool.eq_false_or_eq_true (adjacent 18 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 18, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 18, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 18 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit012456
namespace Q7.Orbit012456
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
    (ports : Ports p a b c d e len = [0, 18, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit012456
namespace Cert012456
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
end Cert012456
namespace Replay
def Sat (f : Nat → Bool) (m : Nat) := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def merge (x y k : Nat) := (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
theorem correct {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) : Sat f (merge x y k) := by
  obtain ⟨i,h,e⟩ := a
  obtain ⟨j,g,d⟩ := b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [merge,Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [merge,Nat.testBit_or,Nat.testBit_xor,u,h],e⟩
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^7130-1)/3)).log2 / 2
def combine (x y : Nat) := merge x y (pivot x y)
theorem sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) : Sat f (combine x y) :=
  correct a b _
theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i,a,_⟩ := h
  simp at a
end Replay
namespace Replay
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def put : Nat → Store → Nat → Nat → Store
 | 0,_,_,x => .tip x
 | n+1,.tip v,i,x => if i%2 = 0 then .fork (put n (.tip v) (i/2) x) (.tip v) else .fork (.tip v) (put n (.tip v) (i/2) x)
 | n+1,.fork a b,i,x => if i%2 = 0 then .fork (put n a (i/2) x) b else .fork a (put n b (i/2) x)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
theorem insert {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i : Nat) {x : Nat} (a : Sat f x) :
    Good f (put n s i x) := by
  induction n generalizing s i with
  | zero => intro; exact a
  | succ n ih =>
    cases s with
    | tip v =>
      have t := ih h (i/2)
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact t (k/2) | exact h 0
    | fork l r =>
      have L : Good f l := by
        intro j
        simpa [get] using h (2*j)
      have R : Good f r := by
        intro j
        have e := h (2*j+1)
        simpa [get,show (2*j+1)%2=1 by omega, show (2*j+1)/2=j by omega] using e
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact ih L (i/2) (k/2) | exact ih R (i/2) (k/2) | exact L (k/2) | exact R (k/2)
def run : Nat → Store → Nat → Nat → Store
 | 0,s,_,_ => s
 | n+1,s,i,code => run n (put 15 s i (combine (get s (code%32768)) (get s ((code/32768)%32768)))) (i+1) (code/1073741824)
theorem safe {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i code : Nat) :
    Good f (run n s i code) := by
  induction n generalizing s i code with
  | zero => exact h
  | succ n ih => exact ih (insert 15 h i (sound (h _) (h _))) _ _
end Replay
namespace Replay
def Claims (f : Nat → Bool) : Store → Prop
 | .tip n => Sat f n
 | .fork a b => Claims f a ∧ Claims f b
theorem init {s : Store} {f : Nat → Bool} (h : Claims f s) : Good f s := by
  induction s with
  | tip m => exact fun _ => h
  | fork a b left right =>
    rw [Claims] at h
    intro i
    rw [get]
    split
    · exact left h.1 _
    · exact right h.2 _
theorem finish {s : Store} {f : Nat → Bool} (h : Good f s) {i : Nat} (e : get s i = 0) : False := by
  have v := h i
  rw [e] at v
  exact refute v
end Replay
namespace Replay
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| readBits n (v/8192)
def val (a : Nat) := readBits 7128 (a/32768)
def fits (s : Store) (a : List Nat) := a.all fun n => get s (n%32768) == val n
def carry (s : Store) : List Nat → Store
 | [] => s
 | n::a => put 15 (carry s a) (n%32768) (val n)
theorem splice {f : Nat → Bool} {s : Store} (h : Good f s) {idx code n : Nat} {a : List Nat}
    (ok : fits (run n s idx code) a = true) : Good f (carry s a) := by
  have r := safe n h idx code
  unfold fits at ok
  induction a with
  | nil => exact h
  | cons b t ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨p,q⟩ := ok
    apply insert 15 (ih q)
    rw [←eq_of_beq p]
    exact r _
end Replay
namespace Replay.Compact
def word (i c : Nat) : Nat :=
  if c%4 = 0 then i-1 + 32768*((c/4)%32768)
  else if c%4 = 1 then (c/4)%32768 + 32768*(i-1)
  else (c/4)%1073741824
def tailCode (c : Nat) := if c%4 < 2 then c/131072 else c/4294967296
def unpack : Nat → Nat → Nat → Nat
 | 0,_,_ => 0
 | n+1,i,c => word i c + 1073741824 * unpack n (i+1) (tailCode c)
theorem sound {s : Store} {f : Nat → Bool} (h : Good f s) (n i c : Nat) :
    Good f (run n s i (unpack n i c)) := safe n h i _
def pack (i a b t : Nat) : Nat :=
  if a=i-1 then 4*b+131072*t else if b=i-1 then 1+4*a+131072*t
  else 2+4*(a+32768*b)+4294967296*t
theorem round (i a b t : Nat) (ha : a < 32768) (hb : b < 32768) :
    word i (pack i a b t) = a+32768*b ∧ tailCode (pack i a b t) = t := by
  unfold pack
  split
  · unfold word tailCode
    constructor <;> (repeat' split) <;> omega
  · split <;> unfold word tailCode <;> constructor <;> (repeat' split) <;> omega
end Replay.Compact
namespace Cert012456
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
def trieLLLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9866092675) (leaf 58638879653990817760051331)) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (leaf 37934560485379)))))
def trieLLLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 7231862348606289805445) (leaf 1122313)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245))))))
def RootsLLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLLR
def trieLLLLLL : Replay.Store := .fork trieLLLLLLL trieLLLLLLR
def RootsLLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLL
def trieLLLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (leaf 22541666230281))) (.fork (.fork (leaf 40133852274697) (leaf 40134926082057)) (.fork (leaf 79790579942186610048679940) (leaf 79791760605864921497911300)))) (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 79791760605869320014209030)) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110511187370117) (leaf 110512261111941)))))
def trieLLLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (.fork (leaf 6198790635083801870468) (leaf 7379454313395251101828)) (.fork (leaf 7379454317793297612932) (leaf 7379454317793767399558)))) (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 24740957888517) (.fork (leaf 42333143932933) (leaf 42334217805837))))))
def RootsLLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLRR
def trieLLLLLR : Replay.Store := .fork trieLLLLLRL trieLLLLLRR
def RootsLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLR
def trieLLLLL : Replay.Store := .fork trieLLLLLL trieLLLLLR
def RootsLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLL
def trieLLLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901))) (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (leaf 112710479126669)))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 95118293049477)) (.fork (leaf 112710479093893) (leaf 112711552835717))) (.fork (.fork (leaf 112711552966797) (leaf 6346382602072256233604)) (.fork (leaf 7526974222789667537028) (leaf 7527046280383705464964)))))
def trieLLLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7527046286980976582794) (leaf 7527046286980775231620)) (.fork (leaf 1171471) (leaf 25840603766799))) (.fork (.fork (leaf 43432789811215) (leaf 81604190059559036492267526)) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)))) (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (.fork (leaf 113811198828687) (leaf 6420178585566483398790)) (.fork (leaf 7600770206283894702214) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))))))
def RootsLLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRLR
def trieLLLLRL : Replay.Store := .fork trieLLLLRLL trieLLLLRLR
def RootsLLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRL
def trieLLLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 9346855575561)) (.fork (leaf 26939175854093) (leaf 44531361898509))) (.fork (.fork (leaf 18143082831881) (leaf 26939175854089)) (.fork (leaf 44531361898505) (leaf 44533509398543)))) (.fork (.fork (.fork (leaf 26939175837705) (leaf 44531361882121)) (.fork (leaf 44533509398541) (leaf 26940249612297))) (.fork (.fork (leaf 44533509398537) (leaf 44533509529617)) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904)))))
def trieLLLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (.fork (leaf 79724190736521) (leaf 88520417992845)) (.fork (leaf 97316511015053) (leaf 114908697059469)))) (.fork (.fork (.fork (leaf 114908697059465) (leaf 97317584773263)) (.fork (leaf 114910844559503) (leaf 97316510998665))) (.fork (.fork (leaf 114908697043081) (leaf 114910844559501)) (.fork (leaf 114910844559497) (.fork (leaf 114910844690577) (leaf 6493974569610265067656))))))
def RootsLLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRRR
def trieLLLLRR : Replay.Store := .fork trieLLLLRRL trieLLLLRRR
def RootsLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRR
def trieLLLLR : Replay.Store := .fork trieLLLLRL trieLLLLRR
def RootsLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLR
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def RootsLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLL
def trieLLLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 12645793161219) (leaf 14844816416771)))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039090167811)) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179))) (.fork (.fork (leaf 85222151577731) (leaf 98416291111043)) (.fork (leaf 116008477155459) (leaf 85222285795459)))))
def trieLLLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 98416425328771) (leaf 116008611373187)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 15944596496403) (leaf 29138736029715)))) (.fork (.fork (.fork (leaf 46730922074131) (leaf 29139004465171)) (.fork (leaf 46731190509587) (leaf 46732801122323))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))))
def RootsLLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLLR
def trieLLLRLL : Replay.Store := .fork trieLLLRLLL trieLLLRLLR
def RootsLLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLL
def trieLLLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46731190509573) (leaf 46732801187861))) (.fork (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371656237074)))) (.fork (.fork (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657363) (leaf 99516071190675))) (.fork (.fork (leaf 117108257235091) (leaf 99516339626131)) (.fork (leaf 117108525670547) (leaf 117110136283283)))))
def trieLLLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 99516339626117))) (.fork (.fork (leaf 117108525670533) (leaf 117110136283269)) (.fork (leaf 7822230220957885309074) (leaf 7822230220957885309060)))) (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140563)) (.fork (leaf 30238247673875) (leaf 47830433718291))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 47832447000599) (.fork (leaf 47830836371475) (leaf 47832447049751))))))
def RootsLLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLRR
def trieLLLRLR : Replay.Store := .fork trieLLLRLRL trieLLLRLRR
def RootsLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLR
def trieLLLRL : Replay.Store := .fork trieLLLRLL trieLLLRLR
def RootsLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRL
def trieLLLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 84022336846697872777953286) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942))) (.fork (.fork (leaf 87421443301523) (leaf 100615582834835)) (.fork (leaf 118207768879251) (leaf 100615985504407)))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118208171532435))) (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 6715326495144419672198) (leaf 7895918115861830975622)))))
def trieLLLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7896026202252887867526) (leaf 7896026205551489900678)) (.fork (leaf 7896026205551422750854) (leaf 1253401))) (.fork (.fork (leaf 18143619768341) (leaf 13745439023113)) (.fork (leaf 31337759301653) (leaf 18143619768329)))) (.fork (.fork (.fork (leaf 31338296188951) (leaf 48930482233367)) (.fork (leaf 31337759301641) (leaf 48932092846103))) (.fork (.fork (leaf 18143619751945) (leaf 31338296188949)) (.fork (leaf 31337759285257) (.fork (leaf 48932092846101) (leaf 31338296188937))))))
def RootsLLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRLR
def trieLLLRRL : Replay.Store := .fork trieLLLRRLL trieLLLRRLR
def RootsLLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRL
def trieLLLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 48932092911641) (leaf 48932092846089)) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (.fork (leaf 101715094462613) (leaf 88520954929289)) (.fork (leaf 101715631349911) (leaf 119307817394327))) (.fork (.fork (leaf 101715094462601) (leaf 119307280507017)) (.fork (leaf 119309428007063) (.fork (leaf 101715631349909) (leaf 119307817394325))))))
def RootsLLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRRL
def trieLLLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101715094446217) (leaf 119309428007061)) (.fork (leaf 101715631349897) (leaf 119307817394313))) (.fork (.fork (leaf 119309428072601) (leaf 119309428007049)) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)))) (.fork (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))) (.fork (.fork (leaf 1269787) (leaf 17044376608787)) (.fork (leaf 32437673631771) (.fork (leaf 50029859676187) (leaf 32437539397651))))))
def RootsLLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRRR
def trieLLLRRR : Replay.Store := .fork trieLLLRRRL trieLLLRRRR
def RootsLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRR
def trieLLLRR : Replay.Store := .fork trieLLLRRL trieLLLRRR
def RootsLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRR
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def RootsLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def RootsLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLL
def trieLLRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 50029725442067) (leaf 50031738724379)) (.fork (leaf 32437673615379) (leaf 50029859659795))) (.fork (.fork (leaf 50031738740763) (leaf 85232590831888008332066826)) (.fork (leaf 85232590957988797898440714) (leaf 85232590957989897410068490)))) (.fork (.fork (.fork (leaf 87421711769747) (leaf 102815008792731)) (.fork (leaf 120407194837147) (leaf 102814874558611))) (.fork (.fork (leaf 120407060603027) (leaf 120409073885339)) (.fork (leaf 102815008776339) (leaf 120407194820755)))))
def trieLLRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 120409073901723) (leaf 120409073868947)) (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562))) (.fork (.fork (leaf 8043618172539944263818) (leaf 8043618171440365453450)) (.fork (leaf 8043618172539877081226) (leaf 1286173)))) (.fork (.fork (.fork (leaf 18143888236565) (leaf 51129505521691)) (.fork (leaf 15944730714125) (leaf 51129237069845))) (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 33537319477269) (.fork (leaf 51129505521685) (leaf 33537319477261))))))
def RootsLLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLLR
def trieLLRLLL : Replay.Store := .fork trieLLRLLLL trieLLRLLLR
def RootsLLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLL
def trieLLRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 51129505521677) (leaf 51131384602653)) (.fork (leaf 51129237020685) (leaf 51131384569877))) (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127537679366701088780)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)))) (.fork (.fork (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)) (.fork (leaf 88521223397517) (leaf 103914654638235))) (.fork (.fork (leaf 121506840682651) (leaf 103914386186389)) (.fork (leaf 103914386186381) (leaf 121506572230797)))))
def trieLLRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121508719730843) (leaf 88521223348365)) (.fork (leaf 103914654638221) (leaf 121506840682637))) (.fork (.fork (leaf 121508719763613) (leaf 103914386137229)) (.fork (leaf 121506572181645) (leaf 121508719730837)))) (.fork (.fork (.fork (leaf 121508719730829) (leaf 6936696433977169445004)) (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732))) (.fork (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316)) (.fork (leaf 8117414157133615890572) (.fork (leaf 1302559) (leaf 18144022454295))))))
def RootsLLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLRR
def trieLLRLLR : Replay.Store := .fork trieLLRLLRL trieLLRLLRR
def RootsLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLR
def trieLLRLL : Replay.Store := .fork trieLLRLLL trieLLRLLR
def RootsLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLL
def trieLLRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 18144022454287) (leaf 52229017165851)) (.fork (leaf 18144022421519) (leaf 34636831121431))) (.fork (.fork (leaf 34636831121423) (leaf 52229017165839)) (.fork (leaf 52231030448159) (leaf 17044242358287)))) (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (.fork (leaf 52231030431771) (leaf 34636696838159)) (.fork (leaf 52228882882575) (leaf 52231030431767)))))
def trieLLRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52231030431759) (leaf 86440483642843358226989070)) (.fork (leaf 86441664234464075638292494) (leaf 86441664369572614550798358))) (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615255) (leaf 88521357615247)))) (.fork (.fork (.fork (leaf 105014166282395) (leaf 122606352326811)) (.fork (leaf 105014166282391) (leaf 122606352326807))) (.fork (.fork (leaf 122606352326799) (leaf 122608365609119)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))))))
def RootsLLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRLR
def trieLLRLRL : Replay.Store := .fork trieLLRLRLL trieLLRLRLR
def RootsLLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRL
def trieLLRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (leaf 105014031999119))) (.fork (.fork (leaf 122606218043535) (leaf 122608365592727)) (.fork (leaf 122608365592719) (leaf 7010483411371519295630)))) (.fork (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 18144022470681) (leaf 18144022470673)))))
def trieLLRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35736342749213) (leaf 53328528793629)) (.fork (leaf 18144022437905) (leaf 35736342749209))) (.fork (.fork (leaf 53328528793625) (leaf 35736342749201)) (.fork (leaf 53328528793617) (leaf 53330676293663)))) (.fork (.fork (.fork (leaf 18143888220177) (leaf 35736342732825)) (.fork (leaf 53328528777241) (leaf 35736342732817))) (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657))))))
def RootsLLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRRR
def trieLLRLRR : Replay.Store := .fork trieLLRLRRL trieLLRLRRR
def RootsLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRR
def trieLLRLR : Replay.Store := .fork trieLLRLRL trieLLRLRR
def RootsLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLR
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def RootsLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRL
def trieLLRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53330676293649) (leaf 87045020344130017658339344)) (.fork (leaf 87046200935750735069642768) (leaf 88521357631641))) (.fork (.fork (leaf 88521357631633) (leaf 106113677910173)) (.fork (leaf 123705863954589) (leaf 88521357598865)))) (.fork (.fork (.fork (leaf 106113677910169) (leaf 123705863954585)) (.fork (leaf 106113677910161) (leaf 123705863954577))) (.fork (.fork (leaf 123708011454623) (leaf 88521223381137)) (.fork (leaf 106113677893785) (leaf 123705863938201)))))
def trieLLRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 123705863938193)) (.fork (leaf 123708011454621) (leaf 106113677861009))) (.fork (.fork (leaf 123705863905425) (leaf 123708011454617)) (.fork (leaf 123708011454609) (leaf 7084274890716363292816)))) (.fork (.fork (.fork (leaf 8264866511433774596240) (leaf 8265006124671624773784)) (.fork (leaf 8265006124671624773776) (leaf 8265006124671624741008))) (.fork (.fork (leaf 8265006124671490523280) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 55528357437477) (leaf 29139809902597))))))
def RootsLLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLLR
def trieLLRRLL : Replay.Store := .fork trieLLRRLLL trieLLRRLLR
def RootsLLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLL
def trieLLRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (.fork (leaf 55528357404677) (leaf 55528894275589)) (.fork (leaf 88253503491431971867082756) (leaf 88255274378863047984037892)))) (.fork (.fork (.fork (leaf 88255274414891845003001860) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (leaf 99517413499013)))))
def trieLLRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (leaf 6641602578041397330052))) (.fork (.fork (leaf 8412526040113757855906) (leaf 8412490009117514285188)) (.fork (leaf 8412526037914533249156) (leaf 8412526040113556504708)))) (.fork (.fork (.fork (leaf 38) (leaf 166)) (.fork (leaf 3154452519) (leaf 3691323431))) (.fork (.fork (leaf 3691372583) (leaf 6912598055)) (.fork (leaf 6912663591) (.fork (leaf 727939572700659322220980748294) (leaf 11745435815))))))
def RootsLLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLRR
def trieLLRRLR : Replay.Store := .fork trieLLRRLRL trieLLRRLRR
def RootsLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLR
def trieLLRRL : Replay.Store := .fork trieLLRRLL trieLLRRLR
def RootsLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRL
def trieLLRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 12282306727) (leaf 15503532199)) (.fork (leaf 12282355879) (leaf 15503581351))) (.fork (.fork (leaf 15503646887) (leaf 69519950026402713170100358)) (.fork (leaf 1384489) (leaf 26940786663461)))) (.fork (.fork (.fork (leaf 31338833174565) (leaf 22542605918217)) (.fork (leaf 57727112241189) (leaf 31339370061863))) (.fork (.fork (leaf 26940786663433) (leaf 57727649128487)) (.fork (leaf 31338833174537) (leaf 57728185999399)))))
def trieLLRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57727112241161) (leaf 89464347826477860678565896)) (.fork (leaf 97318121824421) (leaf 101716168335525))) (.fork (.fork (leaf 92919941079177) (leaf 128104447402149)) (.fork (leaf 101716705222823) (leaf 97318121824393)))) (.fork (.fork (.fork (leaf 128104984289447) (leaf 101716168335497)) (.fork (leaf 128105521160359) (leaf 128104447402121))) (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 58827831877675))))))
def RootsLLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRLR
def trieLLRRRL : Replay.Store := .fork trieLLRRRLL trieLLRRRLR
def RootsLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRL
def trieLLRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90067113590792198824411146) (leaf 90068884478223274941366282)) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 129205167038635) (leaf 129205167055019)))) (.fork (.fork (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314)) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042))) (.fork (.fork (leaf 1417261) (leaf 26941055131685)) (.fork (leaf 26941055131661) (.fork (leaf 59926672416811) (leaf 24741897609229))))))
def RootsLLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRRL
def trieLLRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 59926403964965) (leaf 59926403964941)) (.fork (leaf 33538393350181) (leaf 26941055082509))) (.fork (.fork (leaf 59926672416805) (leaf 59926672416781)) (.fork (leaf 59926403915789) (leaf 90671650296583557193433100)))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 97318390292645)) (.fork (leaf 103915728511147) (.fork (leaf 97318390292621) (leaf 130304007577771))))))
def RootsLLRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRRR
def trieLLRRRR : Replay.Store := .fork trieLLRRRRL trieLLRRRRR
def RootsLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRR
def trieLLRRR : Replay.Store := .fork trieLLRRRL trieLLRRRR
def RootsLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRR
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def RootsLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def RootsLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def RootsLL (f : Nat → Bool) : Prop := Replay.Claims f trieLL
def trieLRLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103915460059301) (leaf 95119232770189)) (.fork (leaf 130303739125925) (leaf 103915460059277))) (.fork (.fork (leaf 130304812884139) (leaf 130303739125901)) (.fork (leaf 103915728511141) (leaf 97318390243469)))) (.fork (.fork (.fork (leaf 130304007577765) (leaf 103915728511117)) (.fork (leaf 130304812916909) (leaf 130304007577741))) (.fork (.fork (leaf 103915460010125) (leaf 130304812884133)) (.fork (leaf 130303739076749) (leaf 130304812884109)))))
def trieLRLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540))) (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (leaf 26941189349415)))) (.fork (.fork (.fork (leaf 34637904994343) (leaf 26941189316623)) (.fork (leaf 61026184060967) (leaf 34637770743847))) (.fork (.fork (leaf 25841409253391) (leaf 61026049810471)) (.fork (leaf 34637770711055) (.fork (leaf 61027123585063) (leaf 61026049777679))))))
def RootsLRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLLR
def trieLRLLLL : Replay.Store := .fork trieLRLLLLL trieLRLLLLR
def RootsLRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLL
def trieLRLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 97318524510375)) (.fork (leaf 105015240155303) (leaf 97318524477583))) (.fork (.fork (leaf 131403519221927) (leaf 105015105904807)) (.fork (leaf 96218744414351) (leaf 131403384971431)))) (.fork (.fork (.fork (leaf 105015105872015) (leaf 131404458746023)) (.fork (leaf 131403384938639) (leaf 8781505959783715651726))) (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 62125695688749)))))
def trieLRLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35737416622097) (leaf 62126769446959)) (.fork (leaf 62125695688721) (leaf 35737416605737))) (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (leaf 62126769446957)))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 35737416572945)) (.fork (leaf 62126769446953) (leaf 62125695639569))) (.fork (.fork (leaf 62126769446929) (leaf 91880723694654925561987088)) (.fork (leaf 91882494582086001678942224) (.fork (leaf 91882494649641645491159056) (leaf 106114751783085))))))
def RootsLRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLRR
def trieLRLLLR : Replay.Store := .fork trieLRLLLRL trieLRLLLRR
def RootsLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLR
def trieLRLLL : Replay.Store := .fork trieLRLLLL trieLRLLLR
def RootsLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLL
def trieLRLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751783057) (leaf 132504104607919))) (.fork (.fork (leaf 132503030849681) (leaf 106114751766697)) (.fork (leaf 97318390276241) (leaf 132503030833321)))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (leaf 106114751733905))) (.fork (.fork (leaf 132504104607913) (leaf 132503030800529)) (.fork (leaf 132504104607889) (leaf 7084346957107568115856)))))
def trieLRLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855301943827497320616) (leaf 8855234388183685070992)) (.fork (leaf 8855301943827497320592) (leaf 8855301943827497287824))) (.fork (.fork (leaf 8855301943827363070096) (leaf 1466419)) (.fork (leaf 63225610018867) (leaf 63225878454323)))) (.fork (.fork (.fork (leaf 63225475784723) (leaf 63225878470707)) (.fork (leaf 63225878437907) (leaf 92484965266054652776169490))) (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 133602810945683) (.fork (leaf 133603213631667) (leaf 133602945163411))))))
def RootsLRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRLR
def trieLRLLRL : Replay.Store := .fork trieLRLLRLL trieLRLLRLR
def RootsLRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRL
def trieLRLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133603213598867) (leaf 6863008549520194945170)) (.fork (leaf 1482805) (leaf 33538930286643))) (.fork (.fork (leaf 31339638579237) (leaf 31339638579221)) (.fork (leaf 33538661834789) (leaf 29140480991253)))) (.fork (.fork (.fork (leaf 33538930286629) (leaf 33538930286613)) (.fork (leaf 64325524332597) (leaf 31339638464533))) (.fork (.fork (leaf 33538661720085) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))))
def trieLRLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (leaf 103916265447603))) (.fork (.fork (leaf 101716973740197) (leaf 103915996995749)) (.fork (leaf 99517816152213) (leaf 103916265447589)))) (.fork (.fork (.fork (leaf 103916265447573) (leaf 134702859493557)) (.fork (leaf 101716973625493) (leaf 134702591025317))) (.fork (.fork (leaf 134702591025301) (leaf 134702859460757)) (.fork (leaf 6936804533563976614036) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))))))
def RootsLRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRRR
def trieLRLLRR : Replay.Store := .fork trieLRLLRRL trieLRLLRRR
def RootsLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRR
def trieLRLLR : Replay.Store := .fork trieLRLLRL trieLRLLRR
def RootsLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLR
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def RootsLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLL
def trieLRLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (leaf 1499191))) (.fork (.fork (leaf 31339772796967) (leaf 34638441930791)) (.fork (leaf 31339772698647) (leaf 65424767508519)))) (.fork (.fork (.fork (leaf 34638307680295) (leaf 30239992635415)) (.fork (leaf 34638307581975) (leaf 65425170161703))) (.fork (.fork (leaf 65424633159703) (leaf 93696104730989123407855638)) (.fork (leaf 101717107957927) (leaf 105015777091751)))))
def trieLRLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101717107859607) (leaf 135802102669479)) (.fork (leaf 105015642841255) (leaf 100617327796375))) (.fork (.fork (leaf 105015642742935) (leaf 135802505322663)) (.fork (leaf 135801968320663) (leaf 9076653869361651925142)))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 31339772813337) (leaf 66524279136309))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 66524279136281) (.fork (leaf 35737953542185) (leaf 35737953542169))))))
def RootsLRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLLR
def trieLRLRLL : Replay.Store := .fork trieLRLRLLL trieLRLRLLR
def RootsLRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLL
def trieLRLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (leaf 66524279119897))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (leaf 66524279021593)))) (.fork (.fork (.fork (leaf 94298575369917379513745432) (leaf 94300641405253634983526424)) (.fork (leaf 94300641436780481776779288) (leaf 106115288719541))) (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 106115288719513) (leaf 136902151184567)))))
def trieLRLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136901614297241) (leaf 106115288703145)) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (leaf 106115288604825)))) (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 136901614182553) (leaf 7084382990303170461848))) (.fork (.fork (leaf 9150449853405433594024) (leaf 9150449853405433594008)) (.fork (leaf 9150418326558640242840) (.fork (leaf 9150449853405433495704) (leaf 9150449853405299277976))))))
def RootsLRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLRR
def trieLRLRLR : Replay.Store := .fork trieLRLRLRL trieLRLRLRR
def RootsLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLR
def trieLRLRL : Replay.Store := .fork trieLRLRLL trieLRLRLR
def RootsLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRL
def trieLRLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 34638710399019)) (.fork (leaf 33539064487963) (leaf 33539064422427))) (.fork (.fork (leaf 34638576115755) (leaf 34638576115739)) (.fork (leaf 34638576050203) (leaf 67624193450011)))) (.fork (.fork (.fork (leaf 32439015923739) (leaf 67623924883483)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554)))))
def trieLRLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105016045559979) (leaf 105016045559963)) (.fork (leaf 103916399583387) (leaf 105015911211163))) (.fork (.fork (leaf 102816351084699) (leaf 138001260044443)) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)))) (.fork (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882))) (.fork (.fork (leaf 1548349) (leaf 35738222026805)) (.fork (leaf 35738222026797) (.fork (leaf 35738222026781) (leaf 68723839311931))))))
def RootsLRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRLR
def trieLRLRRL : Replay.Store := .fork trieLRLRRLL trieLRLRRLR
def RootsLRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRL
def trieLRLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 33539064504365) (leaf 33539064504349)) (.fork (leaf 68723570860085) (leaf 33539064438813))) (.fork (.fork (leaf 68723570860077) (leaf 68723570860061)) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570810909) (.fork (leaf 68723570745373) (leaf 95509714830349899919687724))))))
def RootsLRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRRL
def trieLRLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 95509714830349899919622172) (leaf 106115557187765)) (.fork (leaf 106115557187757) (leaf 106115557187741))) (.fork (.fork (leaf 139101174472891) (leaf 103916399665325)) (.fork (leaf 103916399665309) (leaf 139100906021045)))) (.fork (.fork (.fork (leaf 103916399599773) (leaf 139100906021037)) (.fork (leaf 139100906021021) (leaf 106115557138605))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))))
def RootsLRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRRR
def trieLRLRRR : Replay.Store := .fork trieLRLRRRL trieLRLRRRR
def RootsLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRR
def trieLRLRR : Replay.Store := .fork trieLRLRRL trieLRLRRR
def RootsLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRR
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def RootsLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def RootsLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRL
def trieLRRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 139100905971885)) (.fork (leaf 139100905971869) (leaf 139100905906333))) (.fork (.fork (leaf 7084401006900703232156) (leaf 9298023808194401697964)) (.fork (leaf 9298023808194401697948) (leaf 9298023808194401632412)))) (.fork (.fork (.fork (leaf 9298010295745849426076) (leaf 9298023808193998979228)) (.fork (leaf 1564735) (leaf 35738356244535))) (.fork (.fork (leaf 35738356244527) (leaf 35738356244511)) (.fork (leaf 69823350956091) (leaf 35738356211743)))))
def trieLRRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 34638576148511) (leaf 69823216705591)) (.fork (leaf 34638576082975) (leaf 69823216705583)))) (.fork (.fork (.fork (leaf 69823216705567) (leaf 69823216672799)) (.fork (leaf 69823216607263) (leaf 96111964126363120197550110))) (.fork (.fork (leaf 96114251527134608856891438) (leaf 96114251527134608588390430)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691405495) (leaf 106115691405487))))))
def RootsLRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLLR
def trieLRRLLL : Replay.Store := .fork trieLRRLLLL trieLRRLLLR
def RootsLRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLL
def trieLRRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106115691405471) (leaf 140200686117051)) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (leaf 105015911309471)))) (.fork (.fork (.fork (leaf 140200551866551) (leaf 105015911243935)) (.fork (leaf 140200551866543) (leaf 140200551866527))) (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 7084410014100092207262) (leaf 9371810785588751548590)))))
def trieLRRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9371810785588751548574) (leaf 9371810785588751483038)) (.fork (leaf 9371810785588483047582) (leaf 9371806279240076607646))) (.fork (.fork (leaf 1581121) (leaf 35738356260921)) (.fork (leaf 35738356260913) (leaf 35738356228145)))) (.fork (.fork (.fork (leaf 35738356228129) (leaf 70922862583865)) (.fork (leaf 35738356162593) (leaf 70922862583857))) (.fork (.fork (leaf 70922862583841) (leaf 70922862567473)) (.fork (leaf 35737953509409) (.fork (leaf 70922862534705) (leaf 70922862534689))))))
def RootsLRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLRR
def trieLRRLLR : Replay.Store := .fork trieLRRLLRL trieLRRLLRR
def RootsLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLR
def trieLRRLL : Replay.Store := .fork trieLRRLLL trieLRRLLR
def RootsLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLL
def trieLRRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70922862469153) (leaf 96716463925156082222497824)) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696))) (.fork (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)) (.fork (leaf 96718788228420168508112928) (leaf 106115691421881)))) (.fork (.fork (.fork (leaf 106115691421873) (leaf 106115691421857)) (.fork (leaf 141300197744829) (leaf 106115691389105))) (.fork (.fork (leaf 106115691389089) (leaf 141300197744825)) (.fork (leaf 106115691323553) (leaf 141300197744817)))))
def trieLRRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141300197744801) (leaf 106115557171377)) (.fork (leaf 106115557171361) (leaf 141300197728441))) (.fork (.fork (leaf 106115557105825) (leaf 141300197728433)) (.fork (leaf 141300197728417) (leaf 106115288670369)))) (.fork (.fork (.fork (leaf 141300197695665) (leaf 141300197695649)) (.fork (leaf 7121298999747529801888) (leaf 9445602264933595545776))) (.fork (.fork (leaf 9445602264933595545760) (leaf 9445602264933595480224)) (.fork (leaf 9445602264933327044768) (.fork (leaf 9445602263833815416992) (leaf 1613893))))))
def RootsLRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRLR
def trieLRRLRL : Replay.Store := .fork trieLRRLRLL trieLRRLRLR
def RootsLRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRL
def trieLRRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (.fork (leaf 55530236715013) (leaf 55531042086981)) (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)))) (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941))))))
def RootsLRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRRL
def trieLRRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 8412670172896167502018))) (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 8412670172895966150788) (leaf 1630279)))) (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630687899719)) (.fork (leaf 56630687948871) (leaf 98531217785703672605851654))) (.fork (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 127008023060679))))))
def RootsLRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRRR
def trieLRRLRR : Replay.Store := .fork trieLRRLRRL trieLRRLRRR
def RootsLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRR
def trieLRRLR : Replay.Store := .fork trieLRRLRL trieLRRLRR
def RootsLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLR
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def RootsLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRL
def trieLRRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 127008023109831) (leaf 7896134315035445444742)) (.fork (leaf 8486430125394151096454) (leaf 8486466154191170060422))) (.fork (.fork (leaf 8486466157489704943750) (leaf 1646665)) (.fork (leaf 44535120453701) (leaf 57729259987013)))) (.fork (.fork (.fork (leaf 40136939708425) (leaf 48933703852103)) (.fork (leaf 57729796874311) (leaf 44535120453641))) (.fork (.fork (leaf 57730333745223) (leaf 48933166964745)) (.fork (leaf 57729259986953) (leaf 48933703852101)))))
def trieLRRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57729796874309) (leaf 44535120437257)) (.fork (leaf 57729259970569) (leaf 57729796874249))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)))) (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 114912455614661) (leaf 128106595147973))) (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107132035271) (.fork (leaf 114912455614601) (leaf 128107668906183))))))
def RootsLRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLLR
def trieLRRRLL : Replay.Store := .fork trieLRRRLLL trieLRRRLLR
def RootsLRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLL
def trieLRRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 119311039013061) (leaf 128107132035269))) (.fork (.fork (leaf 114912455598217) (leaf 128107668906181)) (.fork (leaf 119310502109321) (leaf 128106595131529)))) (.fork (.fork (.fork (leaf 128107668971721) (leaf 128107132035209)) (.fork (leaf 128107668906121) (leaf 8560262142083443769540))) (.fork (.fork (leaf 7969930299079227113608) (leaf 8560226109437932765320)) (.fork (leaf 8560262138234951729288) (leaf 8560262142083443769480)))))
def trieLRRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (leaf 5302231115))) (.fork (.fork (leaf 6107537483) (leaf 7181279307)) (.fork (leaf 6107553867) (leaf 7181295691)))) (.fork (.fork (.fork (leaf 7181393995) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (leaf 14698520779))) (.fork (.fork (leaf 15772262603) (leaf 14698537163)) (.fork (leaf 15772278987) (.fork (leaf 15772377291) (leaf 70730204155725631133859978))))))
def RootsLRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLRR
def trieLRRRLR : Replay.Store := .fork trieLRRRLRL trieLRRRLRR
def RootsLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLR
def trieLRRRL : Replay.Store := .fork trieLRRRLL trieLRRRLR
def RootsLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRL
def trieLRRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 51132727140427) (leaf 59928820162635))) (.fork (.fork (leaf 44535388921869) (leaf 51132458688581)) (.fork (leaf 59928551710789) (leaf 42336231399437)))) (.fork (.fork (.fork (leaf 59929625469003) (leaf 59928551710733)) (.fork (leaf 100344827939109294114897932) (leaf 114912724082885))) (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 114912724082829) (leaf 121509793849541)))))
def trieLRRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (leaf 121509793849485))) (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 1695823) (leaf 44535523139655)))) (.fork (.fork (.fork (leaf 52232238784587) (leaf 61028331806795)) (.fork (leaf 44535523139599) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 61029271330891) (.fork (leaf 52232104534031) (leaf 61028197556239))))))
def RootsLRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRLR
def trieLRRRRL : Replay.Store := .fork trieLRRRRLL trieLRRRRLR
def RootsLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRL
def trieLRRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 114912858300615)) (.fork (leaf 122609573945547) (leaf 131405666967755))) (.fork (.fork (leaf 114912858300559) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559)))) (.fork (.fork (.fork (leaf 131406606491851) (leaf 122609439694991)) (.fork (leaf 131405532717199) (leaf 8781650092566125265038))) (.fork (.fork (leaf 1712209) (leaf 53331750412361)) (.fork (leaf 62127843434569) (.fork (leaf 44535523123217) (leaf 62128917192783))))))
def RootsLRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRRL
def trieLRRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53331750412305) (leaf 62127843434513)) (.fork (leaf 53331750395977) (leaf 62127843418185))) (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 53331750395921) (leaf 62127843418129)))) (.fork (.fork (.fork (leaf 62128917192777) (leaf 53331750363153)) (.fork (leaf 62127843385361) (leaf 62128917192721))) (.fork (.fork (leaf 101553310987325458780586000) (leaf 101553901283135817486237712)) (.fork (leaf 101553901350691461298487312) (.fork (leaf 123709085573321) (leaf 132505178595529))))))
def RootsLRRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRRR
def trieLRRRRR : Replay.Store := .fork trieLRRRRRL trieLRRRRRR
def RootsLRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRR
def trieLRRRR : Replay.Store := .fork trieLRRRRL trieLRRRRR
def RootsLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRR
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def RootsLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def RootsLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def RootsLR (f : Nat → Bool) : Prop := Replay.Claims f trieLR
def trieL : Replay.Store := .fork trieLL trieLR
def RootsL (f : Nat → Bool) : Prop := Replay.Claims f trieL
def trieRLLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114912858284177) (leaf 132506252353743)) (.fork (leaf 123709085573265) (leaf 132505178595473))) (.fork (.fork (leaf 123709085556937) (leaf 132505178579145)) (.fork (leaf 114912724066449) (leaf 132506252353741)))) (.fork (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)))))
def trieRLLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855378520966094717072) (leaf 8855446076609906966672)) (.fork (leaf 8855446076609906933904) (leaf 8855446076609772716176))) (.fork (.fork (leaf 1728595) (leaf 63227757764691)) (.fork (leaf 63228026200147) (leaf 63227623530515)))) (.fork (.fork (.fork (leaf 63228026216531) (leaf 63227757748243)) (.fork (leaf 102157552558725185994768402) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (.fork (leaf 133605092909203) (leaf 133605361344659))))))
def RootsRLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLLR
def trieRLLLLL : Replay.Store := .fork trieRLLLLLL trieRLLLLLR
def RootsRLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLL
def trieRLLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 51132995625029) (leaf 51132995624981))) (.fork (.fork (leaf 46734814781461) (leaf 51133264076869)) (.fork (leaf 51133264076821) (leaf 48933972254741)))) (.fork (.fork (.fork (leaf 64327672045637) (leaf 51132995510293)) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)))))
def trieRLLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121510599237843) (leaf 119311307530437)) (.fork (leaf 121510330785989) (leaf 117112149942421))) (.fork (.fork (leaf 121510599237829) (leaf 134705007239381)) (.fork (leaf 121510599237781) (leaf 134704738771141)))) (.fork (.fork (.fork (leaf 119311307415701) (leaf 134704738771093)) (.fork (leaf 134705007206597) (leaf 121510330671253))) (.fork (.fork (leaf 134705007206549) (leaf 134704470204565)) (.fork (leaf 9003002018649834406084) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))))))
def RootsRLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLRR
def trieRLLLLR : Replay.Store := .fork trieRLLLLRL trieRLLLLRR
def RootsRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLR
def trieRLLLL : Replay.Store := .fork trieRLLLLL trieRLLLLR
def RootsRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLL
def trieRLLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (leaf 1761367))) (.fork (.fork (leaf 52232775721031) (leaf 52232775720983)) (.fork (leaf 52232641470535) (leaf 47834326425623)))) (.fork (.fork (.fork (leaf 52232641372183) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))) (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 103367511432038389123694614) (leaf 122610110882003)))))
def trieRLLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122610110881991) (leaf 135804653084887)) (.fork (leaf 122610110881943) (leaf 135804250415303))) (.fork (.fork (leaf 119311441649815) (leaf 135804250415255)) (.fork (leaf 122609976631447) (leaf 118211661586583)))) (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 9076798002144061571270) (leaf 8191327264458147414166))) (.fork (.fork (leaf 9076798002144061571222) (leaf 9076770979996205891734)) (.fork (leaf 9076798002144061472918) (.fork (leaf 9076798001593970114710) (leaf 1777753))))))
def RootsRLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRLR
def trieRLLLRL : Replay.Store := .fork trieRLLLRLL trieRLLLRLR
def RootsRLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRL
def trieRLLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332287348821) (leaf 48934106603593)) (.fork (leaf 66526426882133) (leaf 48934106603545))) (.fork (.fork (leaf 53332287348809) (leaf 66526963769431)) (.fork (leaf 53332287348761) (leaf 66526426882121)))) (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 53332287332425) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 48933972287513) (leaf 66526426865689)))))
def trieRLLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584074776)) (.fork (leaf 123709622509781) (leaf 119311441764553)))) (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 123709622509769) (leaf 136904298930391))) (.fork (.fork (leaf 123709622509721) (leaf 136903762043081)) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 123709622493385))))))
def RootsRLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRRR
def trieRLLLRR : Replay.Store := .fork trieRLLLRRL trieRLLLRRR
def RootsRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRR
def trieRLLLR : Replay.Store := .fork trieRLLLRL trieRLLLRR
def RootsRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLR
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def RootsRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLL
def trieRLLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (leaf 136904298930329)))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 9150593986187843240136)) (.fork (leaf 8265118743802991411352) (leaf 9150593986187843240088))) (.fork (.fork (leaf 9150562459341049888920) (leaf 9150593986187843141784)) (.fork (leaf 9150593986187708924056) (leaf 1794139)))))
def trieRLLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52233044189259) (leaf 51133398278219)) (.fork (leaf 51133398212635) (leaf 67626341195851))) (.fork (.fork (leaf 52232909840411) (leaf 104576584825608357357961242)) (.fork (leaf 122610379350219) (leaf 121510733439179)))) (.fork (.fork (.fork (leaf 138003542139083) (leaf 121510733373595)) (.fork (leaf 122610245066955) (leaf 138003676356811))) (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 138003407790235) (.fork (leaf 9224371956933029675162) (leaf 1810525))))))
def RootsRLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLLR
def trieRLLRLL : Replay.Store := .fork trieRLLRLLL trieRLLRLLR
def RootsRLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLL
def trieRLLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332555817045) (leaf 68725987057755)) (.fork (leaf 53332555816989) (leaf 68725718605909))) (.fork (.fork (leaf 51133398294557) (leaf 68725718605853)) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718556701) (leaf 68725718491165)))))
def trieRLLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726917660)) (.fork (leaf 123709890978005) (leaf 139103322218715))) (.fork (.fork (leaf 123709890977949) (leaf 139103053766869)) (.fork (leaf 121510733455517) (leaf 139103053766813)))) (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 123709890928797) (leaf 139103322218701))) (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661))))))
def RootsRLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLRR
def trieRLLRLR : Replay.Store := .fork trieRLLRLRL trieRLLRLRR
def RootsRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLR
def trieRLLRL : Replay.Store := .fork trieRLLRLL trieRLLRLR
def RootsRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRL
def trieRLLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139103053652125) (leaf 9298167940976811344076)) (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028))) (.fork (.fork (leaf 9298167940976811278492) (leaf 9298154428528259072156)) (.fork (leaf 1826911) (leaf 53332690034775)))) (.fork (.fork (.fork (leaf 69825498701915) (leaf 53332690034719)) (.fork (leaf 53332690001999) (leaf 69825498701911))) (.fork (.fork (leaf 53332690001951) (leaf 69825498701903)) (.fork (leaf 53332689936415) (leaf 69825498701855)))))
def trieRLLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69825364451415) (leaf 52232909938719)) (.fork (leaf 69825364451359) (leaf 69825364418639))) (.fork (.fork (leaf 52232641437727) (leaf 69825364418591)) (.fork (leaf 69825364353055) (leaf 105784551419033653416149022)))) (.fork (.fork (.fork (leaf 105785658228184424664121374) (leaf 105785658223678075989245982)) (.fork (leaf 123710025195735) (leaf 140202833862875))) (.fork (.fork (leaf 123710025195679) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863))))))
def RootsRLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRLR
def trieRLLRRL : Replay.Store := .fork trieRLLRRLL trieRLLRRLR
def RootsRLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRL
def trieRLLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 140202699612375) (leaf 122610245099679))) (.fork (.fork (leaf 140202699612319) (leaf 140202699579599)) (.fork (leaf 122609976598687) (leaf 140202699579551)))) (.fork (.fork (.fork (leaf 140202699514015) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (leaf 9371954918371161194654))) (.fork (.fork (leaf 9371954918371161129118) (leaf 9371950412022486253726)) (.fork (leaf 1843297) (.fork (leaf 53332690051153) (leaf 70925010329693))))))
def RootsRLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRRL
def trieRLLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332690051105) (leaf 53332690018385)) (.fork (leaf 70925010329681) (leaf 53332689952801))) (.fork (.fork (leaf 70925010329633) (leaf 70925010313305)) (.fork (leaf 70925010313297) (leaf 70925010313249)))) (.fork (.fork (.fork (leaf 70925010214945) (leaf 106390194929471084095537232)) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 123710025212121) (leaf 123710025212113))))))
def RootsRLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRRR
def trieRLLRRR : Replay.Store := .fork trieRLLRRRL trieRLLRRRR
def RootsRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRR
def trieRLLRR : Replay.Store := .fork trieRLLRRL trieRLLRRR
def RootsRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRR
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def RootsRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def RootsRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLL
def trieRLRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141302345490653) (leaf 123710025212065)) (.fork (leaf 123710025179345) (leaf 141302345490649))) (.fork (.fork (leaf 123710025179297) (leaf 141302345490641)) (.fork (leaf 123710025113761) (leaf 141302345490593)))) (.fork (.fork (.fork (leaf 123709890961617) (leaf 141302345474265)) (.fork (leaf 123709890961569) (leaf 141302345474257))) (.fork (.fork (leaf 123709890896033) (leaf 141302345474209)) (.fork (leaf 141302345441489) (leaf 123709622460577)))))
def trieRLRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141302345441441) (leaf 141302345375905)) (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392))) (.fork (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)))) (.fork (.fork (.fork (leaf 1859683) (leaf 63228831637603)) (.fork (leaf 63229100073059) (leaf 63229100089443))) (.fork (.fork (leaf 106993846205060452603936802) (leaf 133606166798563)) (.fork (leaf 133606435234019) (.fork (leaf 133606435250403) (leaf 8634112179769926238370))))))
def RootsRLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLLR
def trieRLRLLL : Replay.Store := .fork trieRLRLLLL trieRLRLLLR
def RootsRLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLL
def trieRLRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 57731139264581)) (.fork (leaf 57731139264549) (leaf 59930162520133))) (.fork (.fork (leaf 59930162520101) (leaf 55531981545509)) (.fork (leaf 59930430971973) (leaf 59930430971941)))) (.fork (.fork (.fork (leaf 57731139018789) (leaf 59930162274341)) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612))) (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)))))
def trieRLRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 128108474425541)) (.fork (leaf 128108474425509) (leaf 130307497681093))) (.fork (.fork (leaf 130307497681061) (leaf 125909316706469)) (.fork (leaf 130307766132933) (leaf 130307766132901)))) (.fork (.fork (.fork (leaf 128108474179749) (leaf 134706081079493)) (.fork (leaf 130307497435301) (leaf 9003074085041039229124))) (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))))))
def RootsRLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLRR
def trieRLRLLR : Replay.Store := .fork trieRLRLLRL trieRLRLLRR
def RootsRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLR
def trieRLRLL : Replay.Store := .fork trieRLRLLL trieRLRLLR
def RootsRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLL
def trieRLRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 57731273482279)) (.fork (leaf 61029942616103) (leaf 65427989127207))) (.fork (.fork (leaf 57731273252903) (leaf 61029808365607)) (.fork (leaf 56631493189671) (leaf 65428391780391)))) (.fork (.fork (.fork (leaf 61029808136231) (leaf 108203214782563847118798918)) (.fork (leaf 128108608643239) (leaf 131407277777063))) (.fork (.fork (leaf 135805324288167) (leaf 128108608413863)) (.fork (leaf 131407143526567) (leaf 127008828350631)))))
def trieRLRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407143297191) (leaf 135805189808295)) (.fork (leaf 9076870068535266394310) (leaf 1908841))) (.fork (.fork (leaf 62129454243941) (leaf 66527500755045)) (.fork (leaf 57731273498697) (leaf 66528037642343)))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 66527500755017)) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (.fork (leaf 62129454227497) (leaf 66527500738633)) (.fork (leaf 66527500738601) (.fork (leaf 66528037642313) (leaf 66528037642281))))))
def RootsRLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRLR
def trieRLRLRL : Replay.Store := .fork trieRLRLRLL trieRLRLRLR
def RootsRLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRL
def trieRLRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66527500509225) (leaf 108807456308923179341512744)) (.fork (leaf 108807751456828358694338600) (leaf 132506789404901))) (.fork (.fork (leaf 136904835916005) (leaf 128108608659657)) (.fork (leaf 136905372803303) (leaf 132506789404873)))) (.fork (.fork (.fork (leaf 136904835915977) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))))))
def RootsRLRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRRL
def trieRLRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 9150666052579048063176) (leaf 9150666052579048063144))) (.fork (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904)) (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040)))) (.fork (.fork (.fork (leaf 1925227) (leaf 61030211084363)) (.fork (leaf 59930565173323) (leaf 67627280851019))) (.fork (.fork (leaf 59930564976683) (leaf 61030076801099)) (.fork (leaf 67627415068747) (.fork (leaf 61030076604459) (leaf 58830516477995))))))
def RootsRLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRRR
def trieRLRLRR : Replay.Store := .fork trieRLRLRRL trieRLRLRRR
def RootsRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRR
def trieRLRLR : Replay.Store := .fork trieRLRLRL trieRLRLRR
def RootsRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLR
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def RootsRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRL
def trieRLRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 130307900334283) (leaf 138004616011979))) (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 131407411765419) (leaf 129207851638955)))) (.fork (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712165) (leaf 68727060930667))) (.fork (.fork (leaf 62129722712109) (leaf 68726792478821)) (.fork (leaf 59930565189677) (leaf 68726792478765)))))
def trieRLRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (leaf 68727060930637))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429645) (leaf 68726792429613)))) (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 110016382146554406048989228) (leaf 110016824881924623630434348))) (.fork (.fork (leaf 132507057873125) (leaf 139104396091627)) (.fork (leaf 132507057873069) (.fork (leaf 139104127639781) (leaf 130307900350637))))))
def RootsRLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLLR
def trieRLRRLL : Replay.Store := .fork trieRLRRLLL trieRLRRLLR
def RootsRLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLL
def trieRLRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104127639725) (leaf 139104396091621)) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 139104127590605)))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 9298240007368016167116))) (.fork (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356)) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)))))
def trieRLRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 62129856929895) (leaf 69826572574827))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 69826572574799) (leaf 69826572574767)))) (.fork (.fork (.fork (leaf 69826438324327) (leaf 69826438324271)) (.fork (leaf 69826438291535) (leaf 69826438094895))) (.fork (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670)) (.fork (leaf 110620845065368920025317422) (.fork (leaf 110621361574202983892762670) (leaf 132507192090855))))))
def RootsRLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLRR
def trieRLRRLR : Replay.Store := .fork trieRLRRLRL trieRLRRLRR
def RootsRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLR
def trieRLRRL : Replay.Store := .fork trieRLRRLL trieRLRRLR
def RootsRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRL
def trieRLRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (leaf 132507192058063))) (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (leaf 140203773485287)))) (.fork (.fork (.fork (leaf 140203773485231) (leaf 140203773452495)) (.fork (leaf 140203773255855) (leaf 9372026984762366017742))) (.fork (.fork (leaf 9372026984762366017710) (leaf 8855513644349823500462)) (.fork (leaf 9372026984762365821102) (leaf 9372022478413690945710)))))
def trieRLRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 70926084202605) (leaf 62129856946257))) (.fork (.fork (leaf 62129856946225) (leaf 62129856913489)) (.fork (leaf 62129856913457) (leaf 62129856716849)))) (.fork (.fork (.fork (leaf 62129722695761) (leaf 62129722695729)) (.fork (leaf 70926084186193) (leaf 62129722499121))) (.fork (.fork (leaf 70926084153425) (leaf 62129454063665)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))))))
def RootsRLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRLR
def trieRLRRRL : Replay.Store := .fork trieRLRRRLL trieRLRRRLR
def RootsRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRL
def trieRLRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 132507192107241))) (.fork (.fork (leaf 141303419363565) (leaf 132507192107217)) (.fork (leaf 132507192107185) (leaf 141303419363561)))) (.fork (.fork (.fork (leaf 132507192074449) (leaf 132507192074417)) (.fork (leaf 141303419363537) (leaf 141303419363505))) (.fork (.fork (leaf 132507191877809) (leaf 141303419347177)) (.fork (leaf 132507057856721) (.fork (leaf 132507057856689) (leaf 141303419347153))))))
def RootsRLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRRL
def trieRLRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141303419347121) (leaf 132507057660081)) (.fork (leaf 141303419314353) (leaf 132506789224625))) (.fork (.fork (leaf 141303419117745) (leaf 9445818464107210014928)) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088)))) (.fork (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (.fork (leaf 7852679251) (leaf 7852679219))))))
def RootsRLRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRRR
def trieRLRRRR : Replay.Store := .fork trieRLRRRRL trieRLRRRRR
def RootsRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRR
def trieRLRRR : Replay.Store := .fork trieRLRRRL trieRLRRRR
def RootsRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRR
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def RootsRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def RootsRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def RootsRL (f : Nat → Bool) : Prop := Replay.Claims f trieRL
def trieRRLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718330451)))) (.fork (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515)))))
def trieRRLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747)))) (.fork (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415269))))))
def RootsRRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLLR
def trieRRLLLL : Replay.Store := .fork trieRRLLLLL trieRRLLLLR
def RootsRRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLL
def trieRRLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571733) (leaf 64329148571701))) (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661)))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 139104933028053)))))
def trieRRLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298276040562678857908) (leaf 2023543)) (.fork (leaf 69827109511283) (leaf 66528440377447))) (.fork (.fork (leaf 66528440377431) (leaf 66528440377399)) (.fork (leaf 69826975260775) (leaf 69826975260759)))) (.fork (.fork (.fork (leaf 69826975260727) (leaf 65428660215895)) (.fork (leaf 65428660084791) (leaf 140204444672243))) (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (.fork (leaf 140204310421735) (leaf 140204310421719))))))
def RootsRRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLRR
def trieRRLLLR : Replay.Store := .fork trieRRLLLRL trieRRLLLRR
def RootsRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLR
def trieRRLLL : Replay.Store := .fork trieRRLLLL trieRRLLLR
def RootsRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLL
def trieRRLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140204310421687) (leaf 135805995376855)) (.fork (leaf 135805995245751) (leaf 2039929))) (.fork (.fork (leaf 70926621139001) (leaf 66528440295513)) (.fork (leaf 66528440295481) (leaf 70926621024313)))) (.fork (.fork (.fork (leaf 70926620893241) (leaf 66527500640313)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))
def trieRRLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141303956299961) (leaf 136905775456473)) (.fork (leaf 136905775456441) (leaf 136905775325369))) (.fork (.fork (leaf 141303956283625) (leaf 141303956283609)) (.fork (leaf 141303956283577) (leaf 136905641238745)))) (.fork (.fork (.fork (leaf 136905641238713) (leaf 136905641107641)) (.fork (leaf 141303956185305) (leaf 141303956185273))) (.fork (.fork (leaf 141303956054201) (leaf 136904835801273)) (.fork (leaf 9445854497302812360920) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))))))
def RootsRRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRLR
def trieRRLLRL : Replay.Store := .fork trieRRLLRLL trieRRLLRLR
def RootsRRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRL
def trieRRLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 2056315))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (leaf 68727732068411)))) (.fork (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 67627683504187))) (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229419) (leaf 139105067229403)))))
def trieRRLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 9372081034554964132026) (leaf 2072701)))) (.fork (.fork (.fork (leaf 70926889607261) (leaf 68727732019293)) (.fork (leaf 68727732019261) (leaf 70926889492573))) (.fork (.fork (leaf 70926889361469) (leaf 68727329366109)) (.fork (leaf 68726792364093) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))))))
def RootsRRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRRR
def trieRRLLRR : Replay.Store := .fork trieRRLLRRL trieRRLLRRR
def RootsRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRR
def trieRRLLR : Replay.Store := .fork trieRRLLRL trieRRLLRR
def RootsRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLR
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def RootsRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLL
def trieRRLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 141304224768237) (leaf 141304224768221)) (.fork (leaf 139105067180253) (leaf 139105067049149)))) (.fork (.fork (.fork (leaf 141304224719085) (leaf 141304224719069)) (.fork (leaf 141304224719037) (leaf 141304224653533))) (.fork (.fork (leaf 141304224653501) (leaf 141304224522429)) (.fork (leaf 139104664527069) (leaf 139104664527037)))))
def trieRRLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104664395965) (leaf 139104127525053)) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196))) (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884)))) (.fork (.fork (.fork (leaf 2089087) (leaf 69827243663455)) (.fork (leaf 69826975227967) (leaf 69826438225983))) (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))))))
def RootsRRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLLR
def trieRRLRLL : Replay.Store := .fork trieRRLRLLL trieRRLRLLR
def RootsRRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLL
def trieRRLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 115457101795695841518534718) (leaf 141304358985967)) (.fork (leaf 141304358985951) (leaf 141304358985919))) (.fork (.fork (leaf 141304358953199) (leaf 141304358953183)) (.fork (leaf 141304358953151) (leaf 141304358887647)))) (.fork (.fork (.fork (leaf 141304358887615) (leaf 141304358756543)) (.fork (leaf 140204578824415) (leaf 140204578824383))) (.fork (.fork (leaf 140204578693311) (leaf 140204310388959)) (.fork (leaf 140204310388927) (leaf 140204310257855)))))
def trieRRLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203773386943) (leaf 9445881521099734106334)) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))) (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 9408965512754617893054) (leaf 2105473)))) (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (leaf 70927023841345))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (.fork (leaf 70927023743073) (leaf 70927023743041))))))
def RootsRRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLRR
def trieRRLRLR : Replay.Store := .fork trieRRLRLRL trieRRLRLRR
def RootsRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLR
def trieRRLRL : Replay.Store := .fork trieRRLRLL trieRRLRLR
def RootsRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRL
def trieRRLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (leaf 70926621089889)))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (leaf 141304359002361))) (.fork (.fork (leaf 141304359002353) (leaf 141304359002337)) (.fork (leaf 141304359002305) (leaf 141304358969585)))))
def trieRRLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304358969569) (leaf 141304358969537)) (.fork (leaf 141304358904033) (leaf 141304358904001))) (.fork (.fork (leaf 141304358772929) (leaf 141304224751857)) (.fork (leaf 141304224751841) (leaf 141304224751809)))) (.fork (.fork (.fork (leaf 141304224686305) (leaf 141304224686273)) (.fork (leaf 141304224555201) (leaf 141303956250849))) (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 9482770506747171700960) (leaf 9482770506747171700928))))))
def RootsRRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRLR
def trieRRLRRL : Replay.Store := .fork trieRRLRRLL trieRRLRRLR
def RootsRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRL
def trieRRLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944)) (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400))) (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3219847)))) (.fork (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (leaf 3285391))) (.fork (.fork (leaf 3293443) (leaf 3318163)) (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3375365))))))
def RootsRRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRRL
def trieRRLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3391749) (leaf 3416479)) (.fork (leaf 3424517) (leaf 3449251))) (.fork (.fork (leaf 3457285) (leaf 3482023)) (.fork (leaf 3490053) (leaf 3514795)))) (.fork (.fork (.fork (leaf 3522821) (leaf 3547567)) (.fork (leaf 3383707) (leaf 3178761))) (.fork (.fork (leaf 3211529) (leaf 3227913)) (.fork (leaf 3293449) (.fork (leaf 3178765) (leaf 3195149))))))
def RootsRRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRRR
def trieRRLRRR : Replay.Store := .fork trieRRLRRRL trieRRLRRRR
def RootsRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRR
def trieRRLRR : Replay.Store := .fork trieRRLRRL trieRRLRRR
def RootsRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRR
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def RootsRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def RootsRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRL
def trieRRRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3244301) (leaf 3326221)) (.fork (leaf 3162383) (leaf 3211535))) (.fork (.fork (leaf 3244303) (leaf 3293455)) (.fork (leaf 3326223) (leaf 3375377)))) (.fork (.fork (.fork (leaf 3408145) (leaf 3440913)) (.fork (leaf 3457297) (leaf 3490065))) (.fork (.fork (leaf 3522833) (leaf 3358995)) (.fork (leaf 3178773) (leaf 3195157)))))
def trieRRRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3162391) (leaf 3211543)) (.fork (leaf 3227927) (leaf 3277079))) (.fork (.fork (leaf 3293463) (leaf 3326231)) (.fork (leaf 3375385) (leaf 3408153)))) (.fork (.fork (.fork (leaf 3424537) (leaf 3473689)) (.fork (leaf 3490073) (leaf 3522841))) (.fork (.fork (leaf 3162395) (leaf 3195163)) (.fork (leaf 3244315) (.fork (leaf 3277083) (leaf 3293467))))))
def RootsRRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLLR
def trieRRRLLL : Replay.Store := .fork trieRRRLLLL trieRRRLLLR
def RootsRRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLL
def trieRRRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3326235) (leaf 3375389)) (.fork (leaf 3391773) (leaf 3440925))) (.fork (.fork (leaf 3473693) (leaf 3490077)) (.fork (leaf 3522845) (leaf 3359007)))) (.fork (.fork (.fork (leaf 3408159) (leaf 3440927)) (.fork (leaf 3473695) (leaf 3490079))) (.fork (.fork (leaf 3522847) (leaf 3178785)) (.fork (leaf 3244321) (leaf 3178789)))))
def trieRRRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3195173) (leaf 3309861)) (.fork (leaf 3162407) (leaf 3211559))) (.fork (.fork (leaf 3227943) (leaf 3260711)) (.fork (leaf 3309863) (leaf 3326247)))) (.fork (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3162411) (leaf 3195179))) (.fork (.fork (leaf 3244331) (leaf 3260715)) (.fork (leaf 3309867) (.fork (leaf 3326251) (leaf 3375405))))))
def RootsRRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLRR
def trieRRRLLR : Replay.Store := .fork trieRRRLLRL trieRRRLLRR
def RootsRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLR
def trieRRRLL : Replay.Store := .fork trieRRRLLL trieRRRLLR
def RootsRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLL
def trieRRRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (leaf 3506477))) (.fork (.fork (leaf 3522861) (leaf 3359023)) (.fork (leaf 3457327) (leaf 3522863)))) (.fork (.fork (.fork (leaf 3178801) (leaf 3211569)) (.fork (leaf 3244337) (leaf 3309873))) (.fork (.fork (leaf 3326257) (leaf 3195187)) (.fork (leaf 3277107) (leaf 3309875)))))
def trieRRRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375413) (leaf 3391797)) (.fork (leaf 3424565) (leaf 3473717))) (.fork (.fork (leaf 3506485) (leaf 3522869)) (.fork (leaf 3359031) (leaf 3408183)))) (.fork (.fork (.fork (leaf 3506487) (leaf 3522871)) (.fork (leaf 3178809) (leaf 3211577))) (.fork (.fork (leaf 3277113) (leaf 3309881)) (.fork (leaf 3359035) (.fork (leaf 3391803) (leaf 3440955))))))
def RootsRRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRLR
def trieRRRLRL : Replay.Store := .fork trieRRRLRLL trieRRRLRLR
def RootsRRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRL
def trieRRRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3473723) (leaf 3506491)) (.fork (leaf 3522875) (leaf 3244349))) (.fork (.fork (leaf 3211583) (leaf 3244351)) (.fork (leaf 3350935) (leaf 3375425)))) (.fork (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (leaf 3506497))) (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3178821) (.fork (leaf 3195205) (leaf 3293509))))))
def RootsRRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRRL
def trieRRRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3342661) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3227975))) (.fork (.fork (leaf 3260743) (leaf 3293511)) (.fork (leaf 3342663) (leaf 3375433)))) (.fork (.fork (.fork (leaf 3408201) (leaf 3424585)) (.fork (leaf 3457353) (leaf 3490121))) (.fork (.fork (leaf 3539273) (leaf 3162443)) (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3260747))))))
def RootsRRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRRR
def trieRRRLRR : Replay.Store := .fork trieRRRLRRL trieRRRLRRR
def RootsRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRR
def trieRRRLR : Replay.Store := .fork trieRRRLRL trieRRRLRR
def RootsRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLR
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def RootsRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRL
def trieRRRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3293515) (leaf 3342667)) (.fork (leaf 3391821) (leaf 3457357))) (.fork (.fork (leaf 3457359) (leaf 3539279)) (.fork (leaf 3178833) (leaf 3211601)))) (.fork (.fork (.fork (leaf 3244369) (leaf 3342673)) (.fork (leaf 3277139) (leaf 3342675))) (.fork (.fork (leaf 3375445) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3473749)))))
def trieRRRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3490133) (leaf 3539285)) (.fork (leaf 3359063) (leaf 3408215))) (.fork (.fork (leaf 3424599) (leaf 3473751)) (.fork (leaf 3490135) (leaf 3539287)))) (.fork (.fork (.fork (leaf 3178841) (leaf 3359067)) (.fork (leaf 3391835) (leaf 3440987))) (.fork (.fork (leaf 3490139) (leaf 3539291)) (.fork (leaf 3178845) (.fork (leaf 3244381) (leaf 3277149))))))
def RootsRRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLLR
def trieRRRRLL : Replay.Store := .fork trieRRRRLLL trieRRRRLLR
def RootsRRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLL
def trieRRRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3162463) (leaf 3211615)) (.fork (leaf 3244383) (leaf 3277151))) (.fork (.fork (leaf 3318163) (leaf 3375457)) (.fork (leaf 3408225) (leaf 3440993)))) (.fork (.fork (.fork (leaf 3473761) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3539297))) (.fork (.fork (leaf 3195235) (leaf 3228003)) (.fork (leaf 3309923) (leaf 3342691)))))
def trieRRRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375461) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381))) (.fork (.fork (leaf 3506533) (leaf 3539301)) (.fork (leaf 3359079) (leaf 3408231)))) (.fork (.fork (.fork (leaf 3424615) (leaf 3506535)) (.fork (leaf 3539303) (leaf 3178857))) (.fork (.fork (leaf 3359083) (leaf 3391851)) (.fork (leaf 3441003) (.fork (leaf 3178861) (leaf 3162479))))))
def RootsRRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLRR
def trieRRRRLR : Replay.Store := .fork trieRRRRLRL trieRRRRLRR
def RootsRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLR
def trieRRRRL : Replay.Store := .fork trieRRRRLL trieRRRRLR
def RootsRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRL
def trieRRRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3260783) (leaf 3285391))) (.fork (.fork (leaf 3309935) (leaf 3342703)) (.fork (leaf 3375473) (leaf 3408241)))) (.fork (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3506545))) (.fork (.fork (leaf 3539313) (leaf 3359091)) (.fork (leaf 3391859) (leaf 3424627)))))
def trieRRRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3473779) (leaf 3506547)) (.fork (leaf 3539315) (leaf 3252619))) (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251)))) (.fork (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021))))))
def RootsRRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRLR
def trieRRRRRL : Replay.Store := .fork trieRRRRRLL trieRRRRRLR
def RootsRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRL
def trieRRRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (leaf 3506559)))) (.fork (.fork (.fork (leaf 3539327) (leaf 7)) (.fork (leaf 135) (leaf 11))) (.fork (.fork (leaf 139) (leaf 1179664)) (.fork (leaf 1245208) (.fork (leaf 1277980) (leaf 1294366))))))
def RootsRRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRRL
def trieRRRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35) (leaf 163)) (.fork (leaf 1409068) (leaf 1474612))) (.fork (.fork (leaf 1523770) (leaf 1572928)) (.fork (leaf 67) (leaf 195)))) (.fork (.fork (.fork (leaf 1638472) (leaf 1736788)) (.fork (leaf 1753174) (leaf 1835104))) (.fork (.fork (leaf 1867876) (leaf 1966192)) (.fork (leaf 2031736) (.fork (leaf 2064508) (leaf 2080894))))))
def RootsRRRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRRR
def trieRRRRRR : Replay.Store := .fork trieRRRRRRL trieRRRRRRR
def RootsRRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRR
def trieRRRRR : Replay.Store := .fork trieRRRRRL trieRRRRRR
def RootsRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRR
def trieRRRR : Replay.Store := .fork trieRRRRL trieRRRRR
def RootsRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRR
def trieRRR : Replay.Store := .fork trieRRRL trieRRRR
def RootsRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRR
def trieRR : Replay.Store := .fork trieRRL trieRRR
def RootsRR (f : Nat → Bool) : Prop := Replay.Claims f trieRR
def trieR : Replay.Store := .fork trieRL trieRR
def RootsR (f : Nat → Bool) : Prop := Replay.Claims f trieR
def trie : Replay.Store := .fork trieL trieR
def Roots (f : Nat → Bool) : Prop := Replay.Claims f trie
end Cert012456
namespace Cert012456
open Q7.Orbit012456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 18, 36, 56]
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
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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
end Cert012456
namespace Q7.Orbit012456
open Cert012456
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
end Q7.Orbit012456
namespace Q7.Orbit012456
open Cert012456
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
end Q7.Orbit012456
namespace Q7.Orbit012456
open Cert012456
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 18 36 56 = [0, 1, 2, 4, 5, 6] := by decide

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
end Q7.Orbit012456
namespace Cert012456
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLL {f : Assignment} (m : Model f) : RootsLLLLLL f :=
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 8] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩, ⟨⟨(m.upC 0 1 [1, 8] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩, ⟨(m.sepC 1 (by decide)), (m.upC 1 0 [0, 3, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)), (m.upC 1 0 [0, 3, 17] (by decide))⟩, ⟨(m.upC 1 0 [0, 3, 33] (by decide)), (m.upC 1 0 [0, 5, 9] (by decide))⟩⟩, ⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)), (m.upC 1 0 [0, 5, 33] (by decide))⟩, ⟨(m.upC 1 0 [0, 9, 17] (by decide)), (m.upC 1 0 [0, 9, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)), (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 5] (by decide)), (m.upC 1 1 [0, 3, 9] (by decide))⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)), (m.upC 1 1 [0, 3, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 5, 9] (by decide)), (m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩, ⟨(m.upC 1 1 [0, 9, 33] (by decide)), (m.upC 1 1 [0, 17, 33] (by decide))⟩⟩, ⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)), (m.sepC 3 (by decide))⟩, ⟨(m.upC 3 0 [1, 7, 11] (by decide)), ⟨(m.upC 3 0 [1, 7, 19] (by decide)), (m.upC 3 0 [1, 7, 35] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLR {f : Assignment} (m : Model f) : RootsLLLLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)), (m.upC 3 0 [1, 11, 35] (by decide))⟩, ⟨(m.upC 3 0 [1, 19, 35] (by decide)), (m.upC 3 0 [7, 11, 19] (by decide))⟩⟩, ⟨⟨(m.upC 3 0 [7, 11, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩, ⟨(m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)), (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)), (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [1, 7, 11] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)), (m.upC 3 1 [1, 11, 19] (by decide))⟩, ⟨(m.upC 3 1 [1, 11, 35] (by decide)), (m.upC 3 1 [1, 19, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.upC 3 1 [7, 11, 35] (by decide))⟩, ⟨(m.upC 3 1 [7, 19, 35] (by decide)), (m.upC 3 1 [11, 19, 35] (by decide))⟩⟩, ⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)), (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩, ⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 5 (by decide)), (m.upC 5 0 [7, 1, 13] (by decide))⟩, ⟨(m.upC 5 0 [7, 1, 21] (by decide)), (m.upC 5 0 [7, 13, 21] (by decide))⟩⟩, ⟨⟨(m.upC 5 0 [7, 13, 37] (by decide)), (m.upC 5 0 [7, 21, 37] (by decide))⟩, ⟨(m.upC 5 0 [1, 13, 21] (by decide)), ⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLL {f : Assignment} (m : Model f) : RootsLLLLL f :=
  ⟨linkRootsLLLLLL m, linkRootsLLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRL {f : Assignment} (m : Model f) : RootsLLLLRL f :=
  ⟨⟨⟨⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))⟩, ⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)), (m.upC 5 1 [7, 1, 13] (by decide))⟩⟩, ⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)), (m.upC 5 1 [7, 1, 37] (by decide))⟩, ⟨(m.upC 5 1 [7, 13, 21] (by decide)), (m.upC 5 1 [7, 13, 37] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)), (m.upC 5 1 [1, 13, 21] (by decide))⟩, ⟨(m.upC 5 1 [1, 13, 37] (by decide)), (m.upC 5 1 [1, 21, 37] (by decide))⟩⟩, ⟨⟨(m.upC 5 1 [13, 21, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))⟩, ⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)), (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩, ⟨(m.sepC 6 (by decide)), (m.upC 6 0 [7, 14, 22] (by decide))⟩⟩, ⟨⟨(m.upC 6 0 [7, 14, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))⟩, ⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)), (m.upC 6 1 [7, 14, 22] (by decide))⟩, ⟨(m.upC 6 1 [7, 14, 38] (by decide)), (m.upC 6 1 [7, 22, 38] (by decide))⟩⟩, ⟨⟨(m.upC 6 1 [14, 22, 38] (by decide)), (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))⟩, ⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)), ⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)), (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRR {f : Assignment} (m : Model f) : RootsLLLLRR f :=
  ⟨⟨⟨⟨⟨(m.sepC 7 (by decide)), (m.upC 7 0 [6, 5, 3] (by decide))⟩, ⟨(m.upC 7 0 [6, 5, 23] (by decide)), (m.upC 7 0 [6, 5, 39] (by decide))⟩⟩, ⟨⟨(m.upC 7 0 [6, 3, 15] (by decide)), (m.upC 7 0 [6, 3, 23] (by decide))⟩, ⟨(m.upC 7 0 [6, 3, 39] (by decide)), (m.upC 7 0 [6, 23, 39] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 7 0 [5, 3, 23] (by decide)), (m.upC 7 0 [5, 3, 39] (by decide))⟩, ⟨(m.upC 7 0 [5, 23, 39] (by decide)), (m.upC 7 0 [3, 15, 23] (by decide))⟩⟩, ⟨⟨(m.upC 7 0 [3, 23, 39] (by decide)), (m.upC 7 0 [15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)), (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩, ⟨⟨(m.upC 7 1 [6, 5, 3] (by decide)), (m.upC 7 1 [6, 5, 15] (by decide))⟩, ⟨(m.upC 7 1 [6, 5, 23] (by decide)), (m.upC 7 1 [6, 5, 39] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 7 1 [6, 3, 39] (by decide)), (m.upC 7 1 [6, 15, 23] (by decide))⟩, ⟨(m.upC 7 1 [6, 23, 39] (by decide)), (m.upC 7 1 [5, 3, 23] (by decide))⟩⟩, ⟨⟨(m.upC 7 1 [5, 3, 39] (by decide)), (m.upC 7 1 [5, 23, 39] (by decide))⟩, ⟨(m.upC 7 1 [3, 23, 39] (by decide)), ⟨(m.upC 7 1 [15, 23, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : RootsLLLLR f :=
  ⟨linkRootsLLLLRL m, linkRootsLLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : RootsLLLL f :=
  ⟨linkRootsLLLLL m, linkRootsLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLL {f : Assignment} (m : Model f) : RootsLLLRLL f :=
  ⟨⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩, ⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), (m.sepC 8 (by decide))⟩, ⟨(m.upC 8 0 [9, 10, 0] (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)), (m.upC 8 0 [10, 0, 24] (by decide))⟩, ⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)), (m.upC 8 1 [9, 10, 0] (by decide))⟩⟩, ⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [9, 0, 24] (by decide))⟩, ⟨(m.upC 8 1 [9, 0, 40] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 8 1 [10, 0, 24] (by decide)), (m.upC 8 1 [10, 0, 40] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 24] (by decide)), (m.upC 8 1 [12, 0, 40] (by decide))⟩⟩, ⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)), (m.sepC 9 (by decide))⟩, ⟨(m.upC 9 0 [8, 11, 13] (by decide)), (m.upC 9 0 [8, 11, 25] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)), (m.upC 9 0 [8, 13, 25] (by decide))⟩, ⟨(m.upC 9 0 [8, 13, 41] (by decide)), (m.upC 9 0 [8, 25, 41] (by decide))⟩⟩, ⟨⟨(m.upC 9 0 [11, 13, 1] (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩, ⟨(m.upC 9 0 [11, 13, 41] (by decide)), ⟨(m.upC 9 0 [11, 1, 25] (by decide)), (m.upC 9 0 [11, 1, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLR {f : Assignment} (m : Model f) : RootsLLLRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)), (m.upC 9 0 [13, 1, 25] (by decide))⟩, ⟨(m.upC 9 0 [13, 1, 41] (by decide)), (m.upC 9 0 [13, 25, 41] (by decide))⟩⟩, ⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))⟩, ⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)), (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩, ⟨(m.upC 9 1 [8, 11, 13] (by decide)), (m.upC 9 1 [8, 11, 25] (by decide))⟩⟩, ⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)), (m.upC 9 1 [8, 13, 25] (by decide))⟩, ⟨(m.upC 9 1 [8, 13, 41] (by decide)), (m.upC 9 1 [8, 25, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 9 1 [11, 13, 1] (by decide)), (m.upC 9 1 [11, 1, 25] (by decide))⟩, ⟨(m.upC 9 1 [11, 1, 41] (by decide)), (m.upC 9 1 [13, 1, 25] (by decide))⟩⟩, ⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)), (m.upC 9 1 [1, 25, 41] (by decide))⟩, ⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)), (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 8, 14] (by decide))⟩, ⟨(m.upC 10 0 [11, 8, 26] (by decide)), (m.upC 10 0 [11, 8, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩, ⟨(m.upC 10 0 [11, 26, 42] (by decide)), ⟨(m.upC 10 0 [8, 14, 42] (by decide)), (m.upC 10 0 [14, 26, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : RootsLLLRL f :=
  ⟨linkRootsLLLRLL m, linkRootsLLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRL {f : Assignment} (m : Model f) : RootsLLLRRL f :=
  ⟨⟨⟨⟨⟨(m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩, ⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)), (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)), (m.upC 10 1 [11, 8, 26] (by decide))⟩, ⟨(m.upC 10 1 [11, 8, 42] (by decide)), (m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)), (m.upC 10 1 [11, 26, 42] (by decide))⟩, ⟨(m.upC 10 1 [8, 14, 26] (by decide)), (m.upC 10 1 [8, 14, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)), (m.upC 10 1 [14, 26, 42] (by decide))⟩, ⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)), (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)), (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))⟩, ⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)), (m.sepC 11 (by decide))⟩⟩, ⟨⟨(m.upC 11 0 [10, 9, 15] (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩, ⟨(m.upC 11 0 [10, 9, 27] (by decide)), (m.upC 11 0 [10, 15, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 11 0 [10, 15, 27] (by decide)), (m.upC 11 0 [10, 15, 43] (by decide))⟩, ⟨(m.upC 11 0 [10, 3, 27] (by decide)), (m.upC 11 0 [10, 27, 43] (by decide))⟩⟩, ⟨⟨(m.upC 11 0 [9, 15, 3] (by decide)), (m.upC 11 0 [9, 15, 27] (by decide))⟩, ⟨(m.upC 11 0 [9, 3, 27] (by decide)), ⟨(m.upC 11 0 [9, 27, 43] (by decide)), (m.upC 11 0 [15, 3, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRR {f : Assignment} (m : Model f) : RootsLLLRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 11 0 [15, 27, 43] (by decide)), (m.upC 11 0 [3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [10, 9, 27] (by decide)), (m.upC 11 1 [10, 15, 3] (by decide))⟩, ⟨(m.upC 11 1 [10, 15, 27] (by decide)), (m.upC 11 1 [10, 15, 43] (by decide))⟩⟩, ⟨⟨(m.upC 11 1 [10, 3, 27] (by decide)), (m.upC 11 1 [10, 3, 43] (by decide))⟩, ⟨(m.upC 11 1 [10, 27, 43] (by decide)), ⟨(m.upC 11 1 [9, 15, 27] (by decide)), (m.upC 11 1 [9, 15, 43] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 11 1 [9, 3, 27] (by decide)), (m.upC 11 1 [9, 27, 43] (by decide))⟩, ⟨(m.upC 11 1 [15, 3, 27] (by decide)), (m.upC 11 1 [15, 3, 43] (by decide))⟩⟩, ⟨⟨(m.upC 11 1 [15, 27, 43] (by decide)), (m.upC 11 1 [3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩, ⟨⟨(m.sepC 12 (by decide)), (m.upC 12 0 [13, 14, 8] (by decide))⟩, ⟨(m.upC 12 0 [13, 14, 28] (by decide)), ⟨(m.upC 12 0 [13, 14, 44] (by decide)), (m.upC 12 0 [13, 8, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : RootsLLLRR f :=
  ⟨linkRootsLLLRRL m, linkRootsLLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : RootsLLLR f :=
  ⟨linkRootsLLLRL m, linkRootsLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : RootsLLL f :=
  ⟨linkRootsLLLL m, linkRootsLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLL {f : Assignment} (m : Model f) : RootsLLRLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 12 0 [13, 8, 44] (by decide)), (m.upC 12 0 [13, 28, 44] (by decide))⟩, ⟨(m.upC 12 0 [14, 8, 28] (by decide)), (m.upC 12 0 [14, 8, 44] (by decide))⟩⟩, ⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩, ⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)), (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [13, 14, 8] (by decide)), (m.upC 12 1 [13, 14, 28] (by decide))⟩, ⟨(m.upC 12 1 [13, 14, 44] (by decide)), (m.upC 12 1 [13, 8, 28] (by decide))⟩⟩, ⟨⟨(m.upC 12 1 [13, 8, 44] (by decide)), (m.upC 12 1 [13, 28, 44] (by decide))⟩, ⟨(m.upC 12 1 [14, 8, 28] (by decide)), (m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)), (m.upC 12 1 [8, 28, 44] (by decide))⟩, ⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩, ⟨⟨(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide)), (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩, ⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 13 0 [12, 15, 9] (by decide)), (m.upC 13 0 [12, 15, 45] (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 5] (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩⟩, ⟨⟨(m.upC 13 0 [12, 5, 45] (by decide)), (m.upC 13 0 [12, 29, 45] (by decide))⟩, ⟨(m.upC 13 0 [15, 9, 29] (by decide)), ⟨(m.upC 13 0 [15, 9, 45] (by decide)), (m.upC 13 0 [15, 5, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLR {f : Assignment} (m : Model f) : RootsLLRLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 13 0 [15, 5, 45] (by decide)), (m.upC 13 0 [15, 29, 45] (by decide))⟩, ⟨(m.upC 13 0 [9, 5, 45] (by decide)), (m.upC 13 0 [9, 29, 45] (by decide))⟩⟩, ⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)), (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))⟩, ⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)), (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 15, 5] (by decide)), (m.upC 13 1 [12, 15, 29] (by decide))⟩⟩, ⟨⟨(m.upC 13 1 [12, 15, 45] (by decide)), (m.upC 13 1 [12, 9, 29] (by decide))⟩, ⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.upC 13 1 [15, 9, 5] (by decide))⟩, ⟨(m.upC 13 1 [15, 5, 29] (by decide)), (m.upC 13 1 [15, 5, 45] (by decide))⟩⟩, ⟨⟨(m.upC 13 1 [15, 29, 45] (by decide)), (m.upC 13 1 [9, 5, 29] (by decide))⟩, ⟨(m.upC 13 1 [9, 5, 45] (by decide)), (m.upC 13 1 [9, 29, 45] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [5, 29, 45] (by decide)), (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩, ⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)), (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩, ⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)), (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩, ⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), ⟨(m.sepC 14 (by decide)), (m.upC 14 0 [15, 12, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : RootsLLRLL f :=
  ⟨linkRootsLLRLLL m, linkRootsLLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRL {f : Assignment} (m : Model f) : RootsLLRLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 14 0 [15, 12, 6] (by decide)), (m.upC 14 0 [15, 12, 46] (by decide))⟩, ⟨(m.upC 14 0 [15, 10, 6] (by decide)), (m.upC 14 0 [15, 10, 30] (by decide))⟩⟩, ⟨⟨(m.upC 14 0 [15, 6, 30] (by decide)), (m.upC 14 0 [15, 6, 46] (by decide))⟩, ⟨(m.upC 14 0 [15, 30, 46] (by decide)), (m.upC 14 0 [12, 10, 6] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 14 0 [12, 10, 30] (by decide)), (m.upC 14 0 [12, 10, 46] (by decide))⟩, ⟨(m.upC 14 0 [12, 6, 30] (by decide)), (m.upC 14 0 [12, 6, 46] (by decide))⟩⟩, ⟨⟨(m.upC 14 0 [12, 30, 46] (by decide)), (m.upC 14 0 [10, 6, 30] (by decide))⟩, ⟨(m.upC 14 0 [10, 6, 46] (by decide)), (m.upC 14 0 [10, 30, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 14 0 [6, 30, 46] (by decide)), (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩, ⟨(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide)), (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩, ⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩, ⟨(m.upC 14 1 [15, 12, 10] (by decide)), (m.upC 14 1 [15, 12, 6] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 14 1 [15, 12, 30] (by decide)), (m.upC 14 1 [15, 12, 46] (by decide))⟩, ⟨(m.upC 14 1 [15, 10, 30] (by decide)), (m.upC 14 1 [15, 10, 46] (by decide))⟩⟩, ⟨⟨(m.upC 14 1 [15, 6, 46] (by decide)), (m.upC 14 1 [15, 30, 46] (by decide))⟩, ⟨(m.upC 14 1 [12, 10, 6] (by decide)), ⟨(m.upC 14 1 [12, 10, 30] (by decide)), (m.upC 14 1 [12, 10, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRR {f : Assignment} (m : Model f) : RootsLLRLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 14 1 [12, 6, 30] (by decide)), (m.upC 14 1 [12, 6, 46] (by decide))⟩, ⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.upC 14 1 [10, 6, 30] (by decide))⟩⟩, ⟨⟨(m.upC 14 1 [10, 6, 46] (by decide)), (m.upC 14 1 [10, 30, 46] (by decide))⟩, ⟨(m.upC 14 1 [6, 30, 46] (by decide)), (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)), (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩, ⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)), (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩, ⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)), (m.sepC 15 (by decide))⟩, ⟨(m.upC 15 0 [14, 13, 11] (by decide)), (m.upC 15 0 [14, 13, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)), (m.upC 15 0 [14, 13, 47] (by decide))⟩, ⟨(m.upC 15 0 [14, 11, 7] (by decide)), (m.upC 15 0 [14, 11, 31] (by decide))⟩⟩, ⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)), (m.upC 15 0 [14, 7, 31] (by decide))⟩, ⟨(m.upC 15 0 [14, 7, 47] (by decide)), (m.upC 15 0 [14, 31, 47] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩, ⟨(m.upC 15 0 [13, 11, 47] (by decide)), (m.upC 15 0 [13, 7, 31] (by decide))⟩⟩, ⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)), (m.upC 15 0 [13, 31, 47] (by decide))⟩, ⟨(m.upC 15 0 [11, 7, 31] (by decide)), ⟨(m.upC 15 0 [11, 7, 47] (by decide)), (m.upC 15 0 [11, 31, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : RootsLLRLR f :=
  ⟨linkRootsLLRLRL m, linkRootsLLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : RootsLLRL f :=
  ⟨linkRootsLLRLL m, linkRootsLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLL {f : Assignment} (m : Model f) : RootsLLRRLL f :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)), (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))⟩, ⟨(m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)), (m.upC 15 1 [14, 13, 11] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)), (m.upC 15 1 [14, 13, 31] (by decide))⟩, ⟨(m.upC 15 1 [14, 13, 47] (by decide)), (m.upC 15 1 [14, 11, 7] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [14, 11, 31] (by decide)), (m.upC 15 1 [14, 11, 47] (by decide))⟩, ⟨(m.upC 15 1 [14, 7, 31] (by decide)), (m.upC 15 1 [14, 7, 47] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)), (m.upC 15 1 [13, 11, 7] (by decide))⟩, ⟨(m.upC 15 1 [13, 11, 31] (by decide)), (m.upC 15 1 [13, 11, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 1 [13, 7, 31] (by decide)), (m.upC 15 1 [13, 7, 47] (by decide))⟩, ⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)), (m.upC 15 1 [11, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)), (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩, ⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)), (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))⟩⟩, ⟨⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)), (m.sepC 17 (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 25] (by decide)), ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLR {f : Assignment} (m : Model f) : RootsLLRRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.upC 17 0 [19, 1, 49] (by decide))⟩, ⟨(m.upC 17 0 [21, 25, 1] (by decide)), (m.upC 17 0 [21, 25, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)), (m.upC 17 0 [25, 1, 49] (by decide))⟩, ⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)), (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.upC 17 1 [19, 21, 25] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 1] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 1, 49] (by decide)), (m.upC 17 1 [21, 25, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)), (m.upC 17 1 [21, 1, 49] (by decide))⟩, ⟨(m.upC 17 1 [25, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩, ⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩, ⟨⟨⟨(m.pinC 18 0 (by decide)), (m.pinC 18 1 (by decide))⟩, ⟨(m.upC 18 0 [19, 22] (by decide)), (m.upC 18 0 [19, 26] (by decide))⟩⟩, ⟨⟨(m.upC 18 0 [22, 26] (by decide)), (m.upC 18 0 [22, 50] (by decide))⟩, ⟨(m.upC 18 0 [26, 50] (by decide)), ⟨(m.lowC 18 0 [19, 16, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : RootsLLRRL f :=
  ⟨linkRootsLLRRLL m, linkRootsLLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRL {f : Assignment} (m : Model f) : RootsLLRRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [19, 26] (by decide)), (m.upC 18 1 [19, 50] (by decide))⟩, ⟨(m.upC 18 1 [22, 26] (by decide)), (m.upC 18 1 [22, 50] (by decide))⟩⟩, ⟨⟨(m.upC 18 1 [26, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 26, 2, 50] (by decide))⟩, ⟨(m.sepC 19 (by decide)), (m.upC 19 0 [18, 17, 23] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 19 0 [18, 17, 27] (by decide)), (m.upC 19 0 [18, 17, 3] (by decide))⟩, ⟨(m.upC 19 0 [18, 17, 51] (by decide)), (m.upC 19 0 [18, 23, 27] (by decide))⟩⟩, ⟨⟨(m.upC 19 0 [18, 23, 3] (by decide)), (m.upC 19 0 [18, 23, 51] (by decide))⟩, ⟨(m.upC 19 0 [18, 27, 3] (by decide)), (m.upC 19 0 [18, 27, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 19 0 [18, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩, ⟨(m.upC 19 1 [18, 17, 23] (by decide)), (m.upC 19 1 [18, 17, 27] (by decide))⟩⟩, ⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)), (m.upC 19 1 [18, 17, 51] (by decide))⟩, ⟨(m.upC 19 1 [18, 23, 27] (by decide)), (m.upC 19 1 [18, 23, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 19 1 [18, 23, 51] (by decide)), (m.upC 19 1 [18, 27, 3] (by decide))⟩, ⟨(m.upC 19 1 [18, 27, 51] (by decide)), (m.upC 19 1 [18, 3, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.sepC 20 (by decide))⟩, ⟨(m.upC 20 0 [21, 22, 28] (by decide)), ⟨(m.upC 20 0 [21, 22, 52] (by decide)), (m.upC 20 0 [21, 28, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRR {f : Assignment} (m : Model f) : RootsLLRRRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 20 0 [21, 22, 16, 28, 4] (by decide)), (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩, ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩, ⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)), (m.upC 20 1 [21, 22, 52] (by decide))⟩, ⟨(m.upC 20 1 [21, 28, 52] (by decide)), (m.upC 20 1 [22, 28, 52] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)), (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩, ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩, ⟨⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 23, 17] (by decide))⟩, ⟨(m.upC 21 0 [20, 23, 5] (by decide)), ⟨(m.upC 21 0 [20, 23, 53] (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.upC 21 0 [20, 5, 53] (by decide))⟩, ⟨(m.upC 21 0 [23, 17, 29] (by decide)), (m.upC 21 0 [23, 17, 5] (by decide))⟩⟩, ⟨⟨(m.upC 21 0 [23, 17, 53] (by decide)), (m.upC 21 0 [23, 5, 53] (by decide))⟩, ⟨(m.upC 21 0 [17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [20, 23, 17] (by decide))⟩, ⟨(m.upC 21 1 [20, 23, 29] (by decide)), ⟨(m.upC 21 1 [20, 23, 5] (by decide)), (m.upC 21 1 [20, 23, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : RootsLLRRR f :=
  ⟨linkRootsLLRRRL m, linkRootsLLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : RootsLLRR f :=
  ⟨linkRootsLLRRL m, linkRootsLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : RootsLLR f :=
  ⟨linkRootsLLRL m, linkRootsLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLL {f : Assignment} (m : Model f) : RootsLL f :=
  ⟨linkRootsLLL m, linkRootsLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLL {f : Assignment} (m : Model f) : RootsLRLLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)), (m.upC 21 1 [20, 17, 5] (by decide))⟩, ⟨(m.upC 21 1 [20, 17, 53] (by decide)), (m.upC 21 1 [20, 29, 5] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)), (m.upC 21 1 [20, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [23, 17, 29] (by decide)), (m.upC 21 1 [23, 17, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [23, 17, 53] (by decide)), (m.upC 21 1 [23, 29, 5] (by decide))⟩, ⟨(m.upC 21 1 [23, 29, 53] (by decide)), (m.upC 21 1 [23, 5, 53] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)), (m.upC 21 1 [17, 29, 53] (by decide))⟩, ⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩, ⟨(m.sepC 22 (by decide)), (m.upC 22 0 [23, 20, 18] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 22 0 [23, 18, 30] (by decide)), (m.upC 22 0 [23, 18, 6] (by decide))⟩, ⟨(m.upC 22 0 [23, 18, 54] (by decide)), (m.upC 22 0 [20, 18, 30] (by decide))⟩⟩, ⟨⟨(m.upC 22 0 [20, 18, 6] (by decide)), (m.upC 22 0 [20, 18, 54] (by decide))⟩, ⟨(m.upC 22 0 [18, 30, 6] (by decide)), ⟨(m.upC 22 0 [18, 30, 54] (by decide)), (m.upC 22 0 [18, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLR {f : Assignment} (m : Model f) : RootsLRLLLR f :=
  ⟨⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.upC 22 1 [23, 20, 18] (by decide))⟩, ⟨(m.upC 22 1 [23, 18, 30] (by decide)), (m.upC 22 1 [23, 18, 6] (by decide))⟩⟩, ⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)), (m.upC 22 1 [20, 18, 30] (by decide))⟩, ⟨(m.upC 22 1 [20, 18, 6] (by decide)), (m.upC 22 1 [20, 18, 54] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [18, 30, 6] (by decide)), (m.upC 22 1 [18, 30, 54] (by decide))⟩, ⟨(m.upC 22 1 [18, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩, ⟨⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩, ⟨(m.upC 23 0 [22, 21, 7] (by decide)), (m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)), (m.upC 23 0 [22, 31, 55] (by decide))⟩, ⟨(m.upC 23 0 [22, 7, 55] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩⟩, ⟨⟨(m.upC 23 0 [21, 19, 7] (by decide)), (m.upC 23 0 [21, 19, 55] (by decide))⟩, ⟨(m.upC 23 0 [21, 31, 7] (by decide)), (m.upC 23 0 [21, 31, 55] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)), (m.upC 23 0 [19, 31, 7] (by decide))⟩, ⟨(m.upC 23 0 [19, 31, 55] (by decide)), (m.upC 23 0 [19, 7, 55] (by decide))⟩⟩, ⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)), (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))⟩, ⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)), ⟨(m.lowC 23 0 [22, 19, 31, 7, 55] (by decide)), (m.upC 23 1 [22, 21, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLL {f : Assignment} (m : Model f) : RootsLRLLL f :=
  ⟨linkRootsLRLLLL m, linkRootsLRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRL {f : Assignment} (m : Model f) : RootsLRLLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)), (m.upC 23 1 [22, 21, 55] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 7] (by decide)), (m.upC 23 1 [22, 31, 55] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)), (m.upC 23 1 [21, 19, 31] (by decide))⟩, ⟨(m.upC 23 1 [21, 19, 7] (by decide)), (m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [21, 7, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [19, 7, 55] (by decide))⟩, ⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)), (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))⟩, ⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)), (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))⟩⟩, ⟨⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)), (m.sepC 24 (by decide))⟩, ⟨(m.upC 24 0 [25, 26, 56] (by decide)), (m.upC 24 0 [25, 28, 56] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)), (m.upC 24 0 [26, 28, 56] (by decide))⟩, ⟨(m.upC 24 0 [28, 8, 56] (by decide)), (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))⟩⟩, ⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)), (m.upC 24 1 [25, 28, 56] (by decide))⟩, ⟨(m.upC 24 1 [25, 8, 56] (by decide)), ⟨(m.upC 24 1 [26, 28, 56] (by decide)), (m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRR {f : Assignment} (m : Model f) : RootsLRLLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)), (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))⟩, ⟨(m.sepC 25 (by decide)), (m.upC 25 0 [24, 27, 29] (by decide))⟩⟩, ⟨⟨(m.upC 25 0 [24, 27, 17] (by decide)), (m.upC 25 0 [24, 27, 9] (by decide))⟩, ⟨(m.upC 25 0 [24, 29, 17] (by decide)), (m.upC 25 0 [24, 17, 9] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 25 0 [27, 29, 17] (by decide)), (m.upC 25 0 [27, 29, 9] (by decide))⟩, ⟨(m.upC 25 0 [27, 29, 57] (by decide)), (m.upC 25 0 [27, 17, 9] (by decide))⟩⟩, ⟨⟨(m.upC 25 0 [29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.upC 25 1 [24, 27, 29] (by decide))⟩⟩, ⟨⟨(m.upC 25 1 [24, 27, 17] (by decide)), (m.upC 25 1 [24, 29, 17] (by decide))⟩, ⟨(m.upC 25 1 [24, 17, 9] (by decide)), (m.upC 25 1 [27, 29, 17] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 25 1 [27, 29, 9] (by decide)), (m.upC 25 1 [27, 29, 57] (by decide))⟩, ⟨(m.upC 25 1 [27, 17, 9] (by decide)), (m.upC 25 1 [27, 17, 57] (by decide))⟩⟩, ⟨⟨(m.upC 25 1 [27, 9, 57] (by decide)), (m.upC 25 1 [29, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : RootsLRLLR f :=
  ⟨linkRootsLRLLRL m, linkRootsLRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : RootsLRLL f :=
  ⟨linkRootsLRLLL m, linkRootsLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLL {f : Assignment} (m : Model f) : RootsLRLRLL f :=
  ⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩⟩, ⟨⟨(m.upC 26 0 [27, 24, 18] (by decide)), (m.upC 26 0 [27, 30, 18] (by decide))⟩, ⟨(m.upC 26 0 [27, 18, 10] (by decide)), (m.upC 26 0 [27, 18, 58] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 26 0 [24, 30, 18] (by decide)), (m.upC 26 0 [24, 18, 10] (by decide))⟩, ⟨(m.upC 26 0 [30, 18, 10] (by decide)), (m.upC 26 0 [30, 18, 58] (by decide))⟩⟩, ⟨⟨(m.upC 26 0 [18, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩, ⟨(m.upC 26 1 [27, 24, 18] (by decide)), (m.upC 26 1 [27, 30, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 26 1 [27, 18, 10] (by decide)), (m.upC 26 1 [27, 18, 58] (by decide))⟩, ⟨(m.upC 26 1 [24, 30, 18] (by decide)), (m.upC 26 1 [24, 18, 10] (by decide))⟩⟩, ⟨⟨(m.upC 26 1 [30, 18, 10] (by decide)), (m.upC 26 1 [30, 18, 58] (by decide))⟩, ⟨(m.upC 26 1 [18, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 27 (by decide)), (m.upC 27 0 [26, 25, 31] (by decide))⟩, ⟨(m.upC 27 0 [26, 25, 11] (by decide)), (m.upC 27 0 [26, 25, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [26, 31, 59] (by decide))⟩, ⟨(m.upC 27 0 [26, 11, 59] (by decide)), ⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLR {f : Assignment} (m : Model f) : RootsLRLRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [25, 31, 59] (by decide)), (m.upC 27 0 [25, 19, 11] (by decide))⟩, ⟨(m.upC 27 0 [25, 19, 59] (by decide)), (m.upC 27 0 [25, 11, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [31, 19, 59] (by decide))⟩, ⟨(m.upC 27 0 [31, 11, 59] (by decide)), (m.upC 27 0 [19, 11, 59] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide)), (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))⟩, ⟨(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)), (m.upC 27 1 [26, 25, 59] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩, ⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)), (m.upC 27 1 [25, 19, 59] (by decide))⟩, ⟨(m.upC 27 1 [25, 11, 59] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩, ⟨(m.upC 27 1 [19, 11, 59] (by decide)), (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))⟩⟩, ⟨⟨(m.lowC 27 1 [26, 25, 31, 19, 59] (by decide)), (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))⟩, ⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), ⟨(m.lowC 27 1 [26, 31, 19, 11, 59] (by decide)), (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : RootsLRLRL f :=
  ⟨linkRootsLRLRLL m, linkRootsLRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRL {f : Assignment} (m : Model f) : RootsLRLRRL f :=
  ⟨⟨⟨⟨⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 30, 20] (by decide))⟩, ⟨(m.upC 28 0 [29, 24, 12] (by decide)), (m.upC 28 0 [29, 20, 12] (by decide))⟩⟩, ⟨⟨(m.upC 28 0 [30, 24, 20] (by decide)), (m.upC 28 0 [30, 24, 12] (by decide))⟩, ⟨(m.upC 28 0 [30, 20, 12] (by decide)), (m.upC 28 0 [30, 12, 60] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 28 0 [24, 20, 12] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩, ⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)), (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩, ⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)), (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩, ⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)), (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 28 1 [29, 30, 20] (by decide)), (m.upC 28 1 [29, 30, 12] (by decide))⟩, ⟨(m.upC 28 1 [29, 20, 12] (by decide)), (m.upC 28 1 [30, 20, 12] (by decide))⟩⟩, ⟨⟨(m.upC 28 1 [24, 20, 12] (by decide)), (m.upC 28 1 [20, 12, 60] (by decide))⟩, ⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)), (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)), (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩, ⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)), (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩, ⟨⟨(m.sepC 29 (by decide)), (m.upC 29 0 [28, 31, 25] (by decide))⟩, ⟨(m.upC 29 0 [28, 31, 21] (by decide)), ⟨(m.upC 29 0 [28, 31, 13] (by decide)), (m.upC 29 0 [28, 31, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRR {f : Assignment} (m : Model f) : RootsLRLRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [28, 25, 21] (by decide)), (m.upC 29 0 [28, 25, 13] (by decide))⟩, ⟨(m.upC 29 0 [28, 25, 61] (by decide)), (m.upC 29 0 [28, 21, 13] (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)), (m.upC 29 0 [28, 13, 61] (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩, ⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.upC 29 0 [31, 13, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [25, 21, 13] (by decide)), (m.upC 29 0 [25, 21, 61] (by decide))⟩, ⟨(m.upC 29 0 [25, 13, 61] (by decide)), ⟨(m.upC 29 0 [21, 13, 61] (by decide)), (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 29 0 [28, 31, 21, 13, 61] (by decide)), (m.upC 29 1 [28, 31, 25] (by decide))⟩, ⟨(m.upC 29 1 [28, 31, 21] (by decide)), (m.upC 29 1 [28, 31, 13] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [28, 31, 61] (by decide)), (m.upC 29 1 [28, 25, 21] (by decide))⟩, ⟨(m.upC 29 1 [28, 25, 13] (by decide)), (m.upC 29 1 [28, 25, 61] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [28, 21, 13] (by decide)), (m.upC 29 1 [28, 21, 61] (by decide))⟩, ⟨(m.upC 29 1 [28, 13, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 13] (by decide)), ⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : RootsLRLRR f :=
  ⟨linkRootsLRLRRL m, linkRootsLRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : RootsLRLR f :=
  ⟨linkRootsLRLRL m, linkRootsLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : RootsLRL f :=
  ⟨linkRootsLRLL m, linkRootsLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLL {f : Assignment} (m : Model f) : RootsLRRLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 29 1 [25, 21, 13] (by decide)), (m.upC 29 1 [25, 21, 61] (by decide))⟩, ⟨(m.upC 29 1 [25, 13, 61] (by decide)), (m.upC 29 1 [21, 13, 61] (by decide))⟩⟩, ⟨⟨(m.lowC 29 1 [28, 31, 25, 21, 13] (by decide)), (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))⟩, ⟨(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide)), (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩, ⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 28, 26] (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)), (m.upC 30 0 [31, 28, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 28, 62] (by decide)), (m.upC 30 0 [31, 26, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 22, 62] (by decide)), (m.upC 30 0 [31, 14, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [28, 26, 14] (by decide)), (m.upC 30 0 [28, 26, 62] (by decide))⟩, ⟨(m.upC 30 0 [28, 22, 14] (by decide)), (m.upC 30 0 [28, 22, 62] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)), (m.upC 30 0 [26, 14, 62] (by decide))⟩, ⟨(m.upC 30 0 [22, 14, 62] (by decide)), (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))⟩⟩, ⟨⟨(m.lowC 30 0 [31, 28, 26, 22, 62] (by decide)), (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))⟩, ⟨(m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)), ⟨(m.upC 30 1 [31, 28, 26] (by decide)), (m.upC 30 1 [31, 28, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLR {f : Assignment} (m : Model f) : RootsLRRLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [31, 28, 14] (by decide)), (m.upC 30 1 [31, 28, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)), (m.upC 30 1 [31, 22, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.upC 30 1 [28, 26, 14] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)), (m.upC 30 1 [28, 22, 14] (by decide))⟩, ⟨(m.upC 30 1 [28, 22, 62] (by decide)), (m.upC 30 1 [28, 14, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)), (m.upC 30 1 [22, 14, 62] (by decide))⟩, ⟨(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide)), (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)), (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩, ⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩⟩, ⟨⟨(m.sepC 31 (by decide)), (m.upC 31 0 [30, 29, 27] (by decide))⟩, ⟨(m.upC 31 0 [30, 29, 23] (by decide)), (m.upC 31 0 [30, 27, 23] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [30, 27, 15] (by decide)), (m.upC 31 0 [30, 27, 63] (by decide))⟩, ⟨(m.upC 31 0 [30, 23, 15] (by decide)), (m.upC 31 0 [30, 23, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 0 [30, 15, 63] (by decide)), (m.upC 31 0 [29, 23, 63] (by decide))⟩, ⟨(m.upC 31 0 [27, 23, 15] (by decide)), ⟨(m.upC 31 0 [27, 23, 63] (by decide)), (m.upC 31 0 [27, 15, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : RootsLRRLL f :=
  ⟨linkRootsLRRLLL m, linkRootsLRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRL {f : Assignment} (m : Model f) : RootsLRRLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 31 0 [23, 15, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩, ⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩, ⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)), (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩, ⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29, 27] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [30, 29, 23] (by decide)), (m.upC 31 1 [30, 29, 15] (by decide))⟩, ⟨(m.upC 31 1 [30, 29, 63] (by decide)), (m.upC 31 1 [30, 27, 23] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [30, 27, 15] (by decide)), (m.upC 31 1 [30, 27, 63] (by decide))⟩, ⟨(m.upC 31 1 [30, 23, 15] (by decide)), (m.upC 31 1 [30, 23, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 1 [30, 15, 63] (by decide)), (m.upC 31 1 [29, 27, 23] (by decide))⟩, ⟨(m.upC 31 1 [29, 27, 15] (by decide)), (m.upC 31 1 [29, 27, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [29, 23, 15] (by decide)), (m.upC 31 1 [29, 23, 63] (by decide))⟩, ⟨(m.upC 31 1 [29, 15, 63] (by decide)), (m.upC 31 1 [27, 23, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [27, 23, 63] (by decide)), (m.upC 31 1 [27, 15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩⟩, ⟨⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)), (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)), ⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)), (m.sepC 33 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRR {f : Assignment} (m : Model f) : RootsLRRLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 33 0 [35, 37, 41] (by decide)), (m.upC 33 0 [35, 37, 49] (by decide))⟩, ⟨(m.upC 33 0 [35, 41, 49] (by decide)), (m.upC 33 0 [35, 41, 1] (by decide))⟩⟩, ⟨⟨(m.upC 33 0 [35, 49, 1] (by decide)), (m.upC 33 0 [37, 41, 49] (by decide))⟩, ⟨(m.upC 33 0 [41, 49, 1] (by decide)), (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)), (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))⟩, ⟨(m.upC 33 1 [35, 37, 41] (by decide)), (m.upC 33 1 [35, 37, 49] (by decide))⟩⟩, ⟨⟨(m.upC 33 1 [35, 37, 1] (by decide)), (m.upC 33 1 [35, 41, 49] (by decide))⟩, ⟨(m.upC 33 1 [35, 41, 1] (by decide)), ⟨(m.upC 33 1 [35, 49, 1] (by decide)), (m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)), (m.upC 33 1 [37, 49, 1] (by decide))⟩, ⟨(m.upC 33 1 [41, 49, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩⟩, ⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩, ⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), (m.sepC 34 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩, ⟨(m.upC 34 0 [38, 42, 50] (by decide)), (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))⟩⟩, ⟨⟨(m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)), (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))⟩, ⟨(m.upC 34 1 [35, 38, 42] (by decide)), ⟨(m.upC 34 1 [35, 38, 50] (by decide)), (m.upC 34 1 [35, 42, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : RootsLRRLR f :=
  ⟨linkRootsLRRLRL m, linkRootsLRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : RootsLRRL f :=
  ⟨linkRootsLRRLL m, linkRootsLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLL {f : Assignment} (m : Model f) : RootsLRRRLL f :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [38, 42, 50] (by decide)), (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))⟩, ⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))⟩⟩, ⟨⟨(m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩, ⟨(m.upC 35 0 [34, 33, 39] (by decide)), (m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)), (m.upC 35 0 [34, 39, 43] (by decide))⟩, ⟨(m.upC 35 0 [34, 39, 51] (by decide)), (m.upC 35 0 [34, 39, 3] (by decide))⟩⟩, ⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)), (m.upC 35 0 [34, 43, 3] (by decide))⟩, ⟨(m.upC 35 0 [34, 51, 3] (by decide)), (m.upC 35 0 [33, 39, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 35 0 [33, 39, 51] (by decide)), (m.upC 35 0 [33, 39, 3] (by decide))⟩, ⟨(m.upC 35 0 [33, 51, 3] (by decide)), (m.upC 35 0 [39, 51, 3] (by decide))⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.upC 35 1 [34, 33, 39] (by decide)), (m.upC 35 1 [34, 33, 51] (by decide))⟩⟩, ⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)), (m.upC 35 1 [34, 39, 43] (by decide))⟩, ⟨(m.upC 35 1 [34, 39, 51] (by decide)), ⟨(m.upC 35 1 [34, 39, 3] (by decide)), (m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLR {f : Assignment} (m : Model f) : RootsLRRRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)), (m.upC 35 1 [34, 51, 3] (by decide))⟩, ⟨(m.upC 35 1 [33, 39, 43] (by decide)), (m.upC 35 1 [33, 39, 51] (by decide))⟩⟩, ⟨⟨(m.upC 35 1 [33, 39, 3] (by decide)), (m.upC 35 1 [33, 43, 51] (by decide))⟩, ⟨(m.upC 35 1 [33, 43, 3] (by decide)), (m.upC 35 1 [33, 51, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 35 1 [39, 43, 51] (by decide)), (m.upC 35 1 [39, 51, 3] (by decide))⟩, ⟨(m.upC 35 1 [43, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.pinC 36 0 (by decide))⟩, ⟨(m.pinC 36 1 (by decide)), (m.upC 36 0 [37, 38] (by decide))⟩⟩, ⟨⟨(m.upC 36 0 [37, 44] (by decide)), (m.upC 36 0 [37, 52] (by decide))⟩, ⟨(m.upC 36 0 [38, 44] (by decide)), (m.upC 36 0 [38, 52] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 36 0 [44, 52] (by decide)), (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩, ⟨(m.upC 36 1 [37, 38] (by decide)), (m.upC 36 1 [37, 44] (by decide))⟩⟩, ⟨⟨(m.upC 36 1 [37, 52] (by decide)), (m.upC 36 1 [38, 44] (by decide))⟩, ⟨(m.upC 36 1 [38, 52] (by decide)), ⟨(m.upC 36 1 [44, 52] (by decide)), (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : RootsLRRRL f :=
  ⟨linkRootsLRRRLL m, linkRootsLRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRL {f : Assignment} (m : Model f) : RootsLRRRRL f :=
  ⟨⟨⟨⟨⟨(m.sepC 37 (by decide)), (m.upC 37 0 [36, 39, 33] (by decide))⟩, ⟨(m.upC 37 0 [36, 39, 45] (by decide)), (m.upC 37 0 [36, 39, 53] (by decide))⟩⟩, ⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)), (m.upC 37 0 [36, 33, 45] (by decide))⟩, ⟨(m.upC 37 0 [36, 33, 53] (by decide)), (m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)), (m.upC 37 0 [36, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.upC 37 1 [36, 39, 33] (by decide))⟩⟩, ⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)), (m.upC 37 1 [36, 39, 53] (by decide))⟩, ⟨(m.upC 37 1 [36, 39, 5] (by decide)), (m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)), (m.upC 37 1 [36, 33, 5] (by decide))⟩, ⟨(m.upC 37 1 [36, 45, 53] (by decide)), (m.upC 37 1 [36, 45, 5] (by decide))⟩⟩, ⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)), (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩, ⟨(m.sepC 38 (by decide)), (m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 38 0 [39, 36, 46] (by decide)), (m.upC 38 0 [39, 36, 54] (by decide))⟩, ⟨(m.upC 38 0 [39, 36, 6] (by decide)), (m.upC 38 0 [36, 34, 46] (by decide))⟩⟩, ⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)), (m.upC 38 0 [36, 34, 6] (by decide))⟩, ⟨(m.upC 38 0 [36, 46, 54] (by decide)), ⟨(m.upC 38 0 [36, 46, 6] (by decide)), (m.upC 38 0 [36, 54, 6] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRR {f : Assignment} (m : Model f) : RootsLRRRRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.upC 38 1 [39, 36, 34] (by decide))⟩, ⟨(m.upC 38 1 [39, 36, 46] (by decide)), (m.upC 38 1 [39, 36, 54] (by decide))⟩⟩, ⟨⟨(m.upC 38 1 [39, 36, 6] (by decide)), (m.upC 38 1 [36, 34, 46] (by decide))⟩, ⟨(m.upC 38 1 [36, 34, 54] (by decide)), (m.upC 38 1 [36, 34, 6] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 38 1 [36, 46, 54] (by decide)), (m.upC 38 1 [36, 46, 6] (by decide))⟩, ⟨(m.upC 38 1 [36, 54, 6] (by decide)), (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))⟩⟩, ⟨⟨(m.sepC 39 (by decide)), (m.upC 39 0 [38, 35, 47] (by decide))⟩, ⟨(m.upC 39 0 [38, 35, 55] (by decide)), ⟨(m.upC 39 0 [38, 35, 7] (by decide)), (m.upC 39 0 [38, 47, 55] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 39 0 [38, 47, 7] (by decide)), (m.upC 39 0 [38, 55, 7] (by decide))⟩, ⟨(m.upC 39 0 [37, 35, 47] (by decide)), (m.upC 39 0 [37, 35, 55] (by decide))⟩⟩, ⟨⟨(m.upC 39 0 [37, 35, 7] (by decide)), (m.upC 39 0 [37, 47, 55] (by decide))⟩, ⟨(m.upC 39 0 [37, 47, 7] (by decide)), (m.upC 39 0 [37, 55, 7] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)), (m.upC 39 0 [35, 47, 7] (by decide))⟩, ⟨(m.upC 39 0 [35, 55, 7] (by decide)), (m.upC 39 0 [47, 55, 7] (by decide))⟩⟩, ⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)), (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩, ⟨(m.lowC 39 0 [38, 37, 47, 55, 7] (by decide)), ⟨(m.upC 39 1 [38, 35, 47] (by decide)), (m.upC 39 1 [38, 35, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : RootsLRRRR f :=
  ⟨linkRootsLRRRRL m, linkRootsLRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : RootsLRRR f :=
  ⟨linkRootsLRRRL m, linkRootsLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRR {f : Assignment} (m : Model f) : RootsLRR f :=
  ⟨linkRootsLRRL m, linkRootsLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLR {f : Assignment} (m : Model f) : RootsLR f :=
  ⟨linkRootsLRL m, linkRootsLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsL {f : Assignment} (m : Model f) : RootsL f :=
  ⟨linkRootsLL m, linkRootsLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLL {f : Assignment} (m : Model f) : RootsRLLLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 39 1 [38, 35, 7] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩, ⟨(m.upC 39 1 [38, 47, 7] (by decide)), (m.upC 39 1 [38, 55, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)), (m.upC 39 1 [37, 35, 55] (by decide))⟩, ⟨(m.upC 39 1 [37, 35, 7] (by decide)), (m.upC 39 1 [37, 47, 55] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)), (m.upC 39 1 [37, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [35, 47, 55] (by decide)), (m.upC 39 1 [35, 47, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)), (m.upC 39 1 [47, 55, 7] (by decide))⟩, ⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)), (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)), (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))⟩, ⟨(m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)), (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))⟩⟩, ⟨⟨(m.sepC 40 (by decide)), (m.upC 40 0 [41, 42, 56] (by decide))⟩, ⟨(m.upC 40 0 [41, 44, 56] (by decide)), (m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 40 0 [42, 44, 56] (by decide)), (m.upC 40 0 [42, 56, 8] (by decide))⟩, ⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)), (m.upC 40 1 [41, 42, 56] (by decide))⟩⟩, ⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)), (m.upC 40 1 [41, 56, 8] (by decide))⟩, ⟨(m.upC 40 1 [42, 44, 56] (by decide)), ⟨(m.upC 40 1 [42, 56, 8] (by decide)), (m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLR {f : Assignment} (m : Model f) : RootsRLLLLR f :=
  ⟨⟨⟨⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)), (m.sepC 41 (by decide))⟩, ⟨(m.upC 41 0 [40, 45, 33] (by decide)), (m.upC 41 0 [40, 45, 9] (by decide))⟩⟩, ⟨⟨(m.upC 41 0 [40, 33, 9] (by decide)), (m.upC 41 0 [43, 45, 33] (by decide))⟩, ⟨(m.upC 41 0 [43, 45, 9] (by decide)), (m.upC 41 0 [43, 33, 9] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 41 0 [45, 33, 57] (by decide)), (m.upC 41 0 [45, 33, 9] (by decide))⟩, ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩, ⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 41 1 [40, 43, 45] (by decide)), (m.upC 41 1 [40, 43, 33] (by decide))⟩, ⟨(m.upC 41 1 [40, 45, 33] (by decide)), (m.upC 41 1 [40, 33, 9] (by decide))⟩⟩, ⟨⟨(m.upC 41 1 [43, 45, 33] (by decide)), (m.upC 41 1 [43, 45, 57] (by decide))⟩, ⟨(m.upC 41 1 [43, 45, 9] (by decide)), (m.upC 41 1 [43, 33, 57] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 41 1 [43, 33, 9] (by decide)), (m.upC 41 1 [43, 57, 9] (by decide))⟩, ⟨(m.upC 41 1 [45, 33, 57] (by decide)), (m.upC 41 1 [45, 33, 9] (by decide))⟩⟩, ⟨⟨(m.upC 41 1 [45, 57, 9] (by decide)), (m.upC 41 1 [33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLL {f : Assignment} (m : Model f) : RootsRLLLL f :=
  ⟨linkRootsRLLLLL m, linkRootsRLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRL {f : Assignment} (m : Model f) : RootsRLLLRL f :=
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), (m.sepC 42 (by decide))⟩⟩, ⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)), (m.upC 42 0 [43, 46, 10] (by decide))⟩, ⟨(m.upC 42 0 [40, 46, 34] (by decide)), (m.upC 42 0 [40, 34, 10] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)), (m.upC 42 1 [43, 40, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)), (m.upC 42 1 [43, 46, 58] (by decide))⟩, ⟨(m.upC 42 1 [43, 46, 10] (by decide)), (m.upC 42 1 [43, 34, 58] (by decide))⟩⟩, ⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)), (m.upC 42 1 [43, 58, 10] (by decide))⟩, ⟨(m.upC 42 1 [40, 46, 10] (by decide)), (m.upC 42 1 [40, 34, 10] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)), (m.upC 42 1 [34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), ⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRR {f : Assignment} (m : Model f) : RootsRLLLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [42, 41, 47] (by decide)), (m.upC 43 0 [42, 41, 35] (by decide))⟩, ⟨(m.upC 43 0 [42, 41, 59] (by decide)), (m.upC 43 0 [42, 41, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [42, 47, 35] (by decide)), (m.upC 43 0 [42, 47, 59] (by decide))⟩, ⟨(m.upC 43 0 [42, 47, 11] (by decide)), (m.upC 43 0 [42, 35, 59] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [42, 35, 11] (by decide)), (m.upC 43 0 [42, 59, 11] (by decide))⟩, ⟨(m.upC 43 0 [41, 47, 35] (by decide)), (m.upC 43 0 [41, 47, 59] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)), (m.upC 43 0 [41, 35, 59] (by decide))⟩, ⟨(m.upC 43 0 [41, 35, 11] (by decide)), (m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)), (m.upC 43 0 [47, 35, 11] (by decide))⟩, ⟨(m.upC 43 0 [47, 59, 11] (by decide)), (m.upC 43 0 [35, 59, 11] (by decide))⟩⟩, ⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)), (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 41, 47] (by decide)), (m.upC 43 1 [42, 41, 35] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)), (m.upC 43 1 [42, 41, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 47, 35] (by decide)), (m.upC 43 1 [42, 47, 59] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)), (m.upC 43 1 [42, 35, 59] (by decide))⟩, ⟨(m.upC 43 1 [42, 35, 11] (by decide)), ⟨(m.upC 43 1 [42, 59, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : RootsRLLLR f :=
  ⟨linkRootsRLLLRL m, linkRootsRLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : RootsRLLL f :=
  ⟨linkRootsRLLLL m, linkRootsRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLL {f : Assignment} (m : Model f) : RootsRLLRLL f :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩, ⟨(m.upC 43 1 [41, 35, 59] (by decide)), (m.upC 43 1 [41, 35, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)), (m.upC 43 1 [47, 35, 59] (by decide))⟩, ⟨(m.upC 43 1 [47, 35, 11] (by decide)), (m.upC 43 1 [47, 59, 11] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩, ⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩⟩, ⟨⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)), (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩, ⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)), (m.sepC 44 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)), (m.upC 44 0 [45, 40, 36] (by decide))⟩, ⟨(m.upC 44 0 [45, 36, 12] (by decide)), (m.upC 44 0 [46, 36, 60] (by decide))⟩⟩, ⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)), (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [45, 46, 36] (by decide)), (m.upC 44 1 [45, 40, 36] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 44 1 [45, 36, 60] (by decide)), (m.upC 44 1 [45, 36, 12] (by decide))⟩, ⟨(m.upC 44 1 [46, 40, 36] (by decide)), (m.upC 44 1 [46, 36, 60] (by decide))⟩⟩, ⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)), (m.upC 44 1 [40, 36, 12] (by decide))⟩, ⟨(m.upC 44 1 [36, 60, 12] (by decide)), ⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLR {f : Assignment} (m : Model f) : RootsRLLRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 45 0 [44, 47, 41] (by decide)), (m.upC 45 0 [44, 47, 61] (by decide))⟩, ⟨(m.upC 45 0 [44, 47, 13] (by decide)), (m.upC 45 0 [44, 41, 61] (by decide))⟩⟩, ⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)), (m.upC 45 0 [44, 61, 13] (by decide))⟩, ⟨(m.upC 45 0 [47, 41, 37] (by decide)), (m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)), (m.upC 45 0 [47, 37, 61] (by decide))⟩, ⟨(m.upC 45 0 [47, 37, 13] (by decide)), (m.upC 45 0 [47, 61, 13] (by decide))⟩⟩, ⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩, ⟨(m.upC 45 0 [41, 61, 13] (by decide)), (m.upC 45 0 [37, 61, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)), (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))⟩, ⟨(m.upC 45 1 [44, 47, 41] (by decide)), (m.upC 45 1 [44, 47, 61] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [44, 47, 13] (by decide)), (m.upC 45 1 [44, 41, 61] (by decide))⟩, ⟨(m.upC 45 1 [44, 41, 13] (by decide)), (m.upC 45 1 [44, 61, 13] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)), (m.upC 45 1 [47, 41, 61] (by decide))⟩, ⟨(m.upC 45 1 [47, 41, 13] (by decide)), (m.upC 45 1 [47, 37, 61] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [47, 37, 13] (by decide)), (m.upC 45 1 [47, 61, 13] (by decide))⟩, ⟨(m.upC 45 1 [41, 37, 61] (by decide)), ⟨(m.upC 45 1 [41, 37, 13] (by decide)), (m.upC 45 1 [41, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : RootsRLLRL f :=
  ⟨linkRootsRLLRLL m, linkRootsRLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRL {f : Assignment} (m : Model f) : RootsRLLRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)), (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩, ⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)), (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩, ⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)), (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩, ⟨(m.sepC 46 (by decide)), (m.upC 46 0 [47, 44, 42] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)), (m.upC 46 0 [47, 44, 14] (by decide))⟩, ⟨(m.upC 46 0 [47, 42, 38] (by decide)), (m.upC 46 0 [47, 42, 62] (by decide))⟩⟩, ⟨⟨(m.upC 46 0 [47, 42, 14] (by decide)), (m.upC 46 0 [47, 38, 62] (by decide))⟩, ⟨(m.upC 46 0 [47, 38, 14] (by decide)), (m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 46 0 [44, 42, 62] (by decide)), (m.upC 46 0 [44, 42, 14] (by decide))⟩, ⟨(m.upC 46 0 [44, 62, 14] (by decide)), (m.upC 46 0 [42, 38, 62] (by decide))⟩⟩, ⟨⟨(m.upC 46 0 [42, 38, 14] (by decide)), (m.upC 46 0 [42, 62, 14] (by decide))⟩, ⟨(m.upC 46 0 [38, 62, 14] (by decide)), (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)), (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩, ⟨(m.upC 46 1 [47, 44, 42] (by decide)), (m.upC 46 1 [47, 44, 62] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)), (m.upC 46 1 [47, 42, 38] (by decide))⟩, ⟨(m.upC 46 1 [47, 42, 62] (by decide)), ⟨(m.upC 46 1 [47, 42, 14] (by decide)), (m.upC 46 1 [47, 38, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRR {f : Assignment} (m : Model f) : RootsRLLRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 46 1 [47, 38, 14] (by decide)), (m.upC 46 1 [47, 62, 14] (by decide))⟩, ⟨(m.upC 46 1 [44, 42, 62] (by decide)), (m.upC 46 1 [44, 42, 14] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)), (m.upC 46 1 [42, 38, 62] (by decide))⟩, ⟨(m.upC 46 1 [42, 38, 14] (by decide)), (m.upC 46 1 [42, 62, 14] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 46 1 [38, 62, 14] (by decide)), (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩, ⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)), (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))⟩⟩, ⟨⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)), (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩, ⟨(m.sepC 47 (by decide)), ⟨(m.upC 47 0 [46, 45, 39] (by decide)), (m.upC 47 0 [46, 45, 63] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 47 0 [46, 45, 15] (by decide)), (m.upC 47 0 [46, 43, 39] (by decide))⟩, ⟨(m.upC 47 0 [46, 39, 63] (by decide)), (m.upC 47 0 [46, 39, 15] (by decide))⟩⟩, ⟨⟨(m.upC 47 0 [46, 63, 15] (by decide)), (m.upC 47 0 [45, 43, 63] (by decide))⟩, ⟨(m.upC 47 0 [45, 39, 63] (by decide)), (m.upC 47 0 [45, 63, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 47 0 [39, 63, 15] (by decide)), (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩, ⟨(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)), (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩, ⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)), ⟨(m.upC 47 1 [46, 45, 43] (by decide)), (m.upC 47 1 [46, 45, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : RootsRLLRR f :=
  ⟨linkRootsRLLRRL m, linkRootsRLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : RootsRLLR f :=
  ⟨linkRootsRLLRL m, linkRootsRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : RootsRLL f :=
  ⟨linkRootsRLLL m, linkRootsRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLL {f : Assignment} (m : Model f) : RootsRLRLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 47 1 [46, 45, 63] (by decide)), (m.upC 47 1 [46, 45, 15] (by decide))⟩, ⟨(m.upC 47 1 [46, 43, 39] (by decide)), (m.upC 47 1 [46, 43, 63] (by decide))⟩⟩, ⟨⟨(m.upC 47 1 [46, 43, 15] (by decide)), (m.upC 47 1 [46, 39, 63] (by decide))⟩, ⟨(m.upC 47 1 [46, 39, 15] (by decide)), (m.upC 47 1 [46, 63, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 47 1 [45, 43, 39] (by decide)), (m.upC 47 1 [45, 43, 63] (by decide))⟩, ⟨(m.upC 47 1 [45, 43, 15] (by decide)), (m.upC 47 1 [45, 39, 63] (by decide))⟩⟩, ⟨⟨(m.upC 47 1 [45, 39, 15] (by decide)), (m.upC 47 1 [45, 63, 15] (by decide))⟩, ⟨(m.upC 47 1 [43, 39, 63] (by decide)), (m.upC 47 1 [43, 39, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 47 1 [43, 63, 15] (by decide)), (m.upC 47 1 [39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)), (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 48 (by decide)), (m.upC 48 0 [49, 50, 56] (by decide))⟩, ⟨(m.upC 48 0 [49, 52, 56] (by decide)), (m.upC 48 0 [50, 52, 56] (by decide))⟩⟩, ⟨⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)), (m.upC 48 1 [49, 50, 56] (by decide))⟩, ⟨(m.upC 48 1 [49, 52, 56] (by decide)), ⟨(m.upC 48 1 [50, 52, 56] (by decide)), (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLR {f : Assignment} (m : Model f) : RootsRLRLLR f :=
  ⟨⟨⟨⟨⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 51, 33] (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 17] (by decide)), (m.upC 49 0 [48, 53, 33] (by decide))⟩⟩, ⟨⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 33, 17] (by decide))⟩, ⟨(m.upC 49 0 [51, 53, 33] (by decide)), (m.upC 49 0 [51, 53, 17] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 49 0 [51, 33, 17] (by decide)), (m.upC 49 0 [53, 33, 17] (by decide))⟩, ⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)), (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩, ⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)), (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩, ⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 17] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩⟩, ⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 33, 17] (by decide))⟩, ⟨(m.upC 49 1 [51, 53, 33] (by decide)), (m.upC 49 1 [51, 53, 17] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [51, 33, 17] (by decide)), (m.upC 49 1 [53, 57, 33] (by decide))⟩, ⟨(m.upC 49 1 [53, 33, 17] (by decide)), (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩, ⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)), (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩, ⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)), ⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)), (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : RootsRLRLL f :=
  ⟨linkRootsRLRLLL m, linkRootsRLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRL {f : Assignment} (m : Model f) : RootsRLRLRL f :=
  ⟨⟨⟨⟨⟨(m.sepC 50 (by decide)), (m.upC 50 0 [51, 48, 18] (by decide))⟩, ⟨(m.upC 50 0 [51, 54, 18] (by decide)), (m.upC 50 0 [51, 58, 18] (by decide))⟩⟩, ⟨⟨(m.upC 50 0 [51, 34, 18] (by decide)), (m.upC 50 0 [48, 54, 18] (by decide))⟩, ⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.upC 50 0 [54, 58, 18] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)), (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [51, 54, 18] (by decide))⟩⟩, ⟨⟨(m.upC 50 1 [51, 58, 18] (by decide)), (m.upC 50 1 [51, 34, 18] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 34, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)), (m.upC 50 1 [58, 34, 18] (by decide))⟩, ⟨(m.lowC 50 1 [51, 48, 54, 58, 34] (by decide)), (m.sepC 51 (by decide))⟩⟩, ⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)), (m.upC 51 0 [50, 49, 59] (by decide))⟩, ⟨(m.upC 51 0 [50, 49, 35] (by decide)), (m.upC 51 0 [50, 55, 59] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [50, 55, 35] (by decide)), (m.upC 51 0 [50, 59, 35] (by decide))⟩, ⟨(m.upC 51 0 [49, 55, 59] (by decide)), (m.upC 51 0 [49, 55, 35] (by decide))⟩⟩, ⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)), (m.upC 51 0 [49, 59, 35] (by decide))⟩, ⟨(m.upC 51 0 [49, 59, 19] (by decide)), ⟨(m.upC 51 0 [55, 59, 35] (by decide)), (m.upC 51 0 [55, 59, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRR {f : Assignment} (m : Model f) : RootsRLRLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩, ⟨(m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)), (m.upC 51 1 [50, 49, 55] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)), (m.upC 51 1 [50, 49, 35] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 59] (by decide)), (m.upC 51 1 [50, 55, 35] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [50, 59, 35] (by decide)), (m.upC 51 1 [49, 55, 59] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 35] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)), (m.upC 51 1 [49, 59, 19] (by decide))⟩, ⟨(m.upC 51 1 [49, 35, 19] (by decide)), ⟨(m.upC 51 1 [55, 59, 35] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)), (m.upC 51 1 [59, 35, 19] (by decide))⟩, ⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩, ⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩, ⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)), (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 54, 36] (by decide))⟩, ⟨(m.upC 52 0 [53, 48, 36] (by decide)), (m.upC 52 0 [53, 60, 36] (by decide))⟩⟩, ⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)), (m.upC 52 0 [54, 48, 36] (by decide))⟩, ⟨(m.upC 52 0 [54, 60, 36] (by decide)), ⟨(m.upC 52 0 [54, 36, 20] (by decide)), (m.upC 52 0 [48, 36, 20] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : RootsRLRLR f :=
  ⟨linkRootsRLRLRL m, linkRootsRLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : RootsRLRL f :=
  ⟨linkRootsRLRLL m, linkRootsRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLL {f : Assignment} (m : Model f) : RootsRLRRLL f :=
  ⟨⟨⟨⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)), (m.upC 52 1 [53, 54, 36] (by decide))⟩, ⟨(m.upC 52 1 [53, 48, 36] (by decide)), (m.upC 52 1 [53, 60, 36] (by decide))⟩⟩, ⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)), (m.upC 52 1 [54, 48, 36] (by decide))⟩, ⟨(m.upC 52 1 [54, 36, 20] (by decide)), (m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)), (m.sepC 53 (by decide))⟩, ⟨(m.upC 53 0 [52, 55, 49] (by decide)), (m.upC 53 0 [52, 55, 61] (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)), (m.upC 53 0 [52, 49, 61] (by decide))⟩, ⟨(m.upC 53 0 [52, 49, 21] (by decide)), (m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)), (m.upC 53 0 [55, 49, 37] (by decide))⟩, ⟨(m.upC 53 0 [55, 49, 21] (by decide)), (m.upC 53 0 [55, 61, 37] (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)), (m.upC 53 0 [55, 37, 21] (by decide))⟩, ⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 61, 21] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩, ⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))⟩⟩, ⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)), (m.upC 53 1 [52, 55, 61] (by decide))⟩, ⟨(m.upC 53 1 [52, 55, 21] (by decide)), ⟨(m.upC 53 1 [52, 49, 61] (by decide)), (m.upC 53 1 [52, 49, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLR {f : Assignment} (m : Model f) : RootsRLRRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩, ⟨(m.upC 53 1 [55, 49, 37] (by decide)), (m.upC 53 1 [55, 49, 21] (by decide))⟩⟩, ⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩, ⟨(m.upC 53 1 [55, 37, 21] (by decide)), (m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)), (m.upC 53 1 [49, 37, 21] (by decide))⟩, ⟨(m.upC 53 1 [61, 37, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩, ⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩, ⟨(m.upC 54 0 [55, 52, 50] (by decide)), (m.upC 54 0 [55, 52, 62] (by decide))⟩⟩, ⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)), (m.upC 54 0 [55, 50, 38] (by decide))⟩, ⟨(m.upC 54 0 [55, 62, 38] (by decide)), (m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 54 0 [52, 50, 62] (by decide)), (m.upC 54 0 [52, 62, 22] (by decide))⟩, ⟨(m.upC 54 0 [50, 62, 38] (by decide)), (m.upC 54 0 [62, 38, 22] (by decide))⟩⟩, ⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))⟩, ⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)), ⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)), (m.upC 54 1 [55, 52, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : RootsRLRRL f :=
  ⟨linkRootsRLRRLL m, linkRootsRLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRL {f : Assignment} (m : Model f) : RootsRLRRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)), (m.upC 54 1 [55, 52, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩⟩, ⟨⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.upC 54 1 [52, 50, 62] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)), (m.upC 54 1 [50, 62, 38] (by decide))⟩, ⟨(m.upC 54 1 [62, 38, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩, ⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩, ⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 55 (by decide)), (m.upC 55 0 [54, 53, 51] (by decide))⟩, ⟨(m.upC 55 0 [54, 53, 63] (by decide)), (m.upC 55 0 [54, 53, 39] (by decide))⟩⟩, ⟨⟨(m.upC 55 0 [54, 53, 23] (by decide)), (m.upC 55 0 [54, 51, 39] (by decide))⟩, ⟨(m.upC 55 0 [54, 51, 23] (by decide)), (m.upC 55 0 [54, 39, 23] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 55 0 [53, 51, 39] (by decide)), (m.upC 55 0 [53, 51, 23] (by decide))⟩, ⟨(m.upC 55 0 [53, 63, 39] (by decide)), (m.upC 55 0 [53, 39, 23] (by decide))⟩⟩, ⟨⟨(m.upC 55 0 [51, 63, 39] (by decide)), (m.upC 55 0 [51, 39, 23] (by decide))⟩, ⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)), ⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRR {f : Assignment} (m : Model f) : RootsRLRRRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [54, 53, 63] (by decide)), (m.upC 55 1 [54, 53, 39] (by decide))⟩, ⟨(m.upC 55 1 [54, 53, 23] (by decide)), (m.upC 55 1 [54, 51, 63] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [54, 51, 23] (by decide))⟩, ⟨(m.upC 55 1 [54, 63, 39] (by decide)), (m.upC 55 1 [54, 63, 23] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [54, 39, 23] (by decide)), (m.upC 55 1 [53, 51, 63] (by decide))⟩, ⟨(m.upC 55 1 [53, 51, 39] (by decide)), ⟨(m.upC 55 1 [53, 51, 23] (by decide)), (m.upC 55 1 [53, 63, 39] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 55 1 [53, 63, 23] (by decide)), (m.upC 55 1 [53, 39, 23] (by decide))⟩, ⟨(m.upC 55 1 [51, 63, 23] (by decide)), (m.upC 55 1 [51, 39, 23] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [63, 39, 23] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.pinC 56 0 (by decide))⟩⟩, ⟨⟨(m.pinC 56 1 (by decide)), (m.upC 56 0 [57, 58] (by decide))⟩, ⟨(m.upC 56 0 [57, 60] (by decide)), ⟨(m.upC 56 0 [57, 40] (by decide)), (m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : RootsRLRRR f :=
  ⟨linkRootsRLRRRL m, linkRootsRLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : RootsRLRR f :=
  ⟨linkRootsRLRRL m, linkRootsRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : RootsRLR f :=
  ⟨linkRootsRLRL m, linkRootsRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRL {f : Assignment} (m : Model f) : RootsRL f :=
  ⟨linkRootsRLL m, linkRootsRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLL {f : Assignment} (m : Model f) : RootsRRLLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)), (m.upC 56 0 [58, 48] (by decide))⟩, ⟨(m.upC 56 0 [58, 40] (by decide)), (m.upC 56 0 [58, 24] (by decide))⟩⟩, ⟨⟨(m.upC 56 0 [60, 48] (by decide)), (m.upC 56 0 [60, 40] (by decide))⟩, ⟨(m.upC 56 0 [60, 24] (by decide)), (m.upC 56 0 [48, 40] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)), (m.upC 56 0 [40, 24] (by decide))⟩, ⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)), (m.upC 56 1 [57, 58] (by decide))⟩⟩, ⟨⟨(m.upC 56 1 [57, 60] (by decide)), (m.upC 56 1 [57, 48] (by decide))⟩, ⟨(m.upC 56 1 [57, 40] (by decide)), (m.upC 56 1 [57, 24] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)), (m.upC 56 1 [58, 48] (by decide))⟩, ⟨(m.upC 56 1 [58, 40] (by decide)), (m.upC 56 1 [58, 24] (by decide))⟩⟩, ⟨⟨(m.upC 56 1 [60, 48] (by decide)), (m.upC 56 1 [60, 40] (by decide))⟩, ⟨(m.upC 56 1 [60, 24] (by decide)), (m.upC 56 1 [48, 40] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)), (m.upC 56 1 [40, 24] (by decide))⟩, ⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)), (m.sepC 57 (by decide))⟩⟩, ⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)), (m.upC 57 0 [56, 59, 49] (by decide))⟩, ⟨(m.upC 57 0 [56, 59, 41] (by decide)), ⟨(m.upC 57 0 [56, 59, 25] (by decide)), (m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLR {f : Assignment} (m : Model f) : RootsRRLLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)), (m.upC 57 0 [56, 61, 25] (by decide))⟩, ⟨(m.upC 57 0 [56, 49, 41] (by decide)), (m.upC 57 0 [56, 49, 25] (by decide))⟩⟩, ⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)), (m.upC 57 1 [56, 59, 61] (by decide))⟩, ⟨(m.upC 57 1 [56, 59, 49] (by decide)), (m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)), (m.upC 57 1 [56, 61, 49] (by decide))⟩, ⟨(m.upC 57 1 [56, 61, 41] (by decide)), (m.upC 57 1 [56, 61, 25] (by decide))⟩⟩, ⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)), (m.upC 57 1 [56, 49, 25] (by decide))⟩, ⟨(m.upC 57 1 [56, 41, 25] (by decide)), (m.upC 57 1 [59, 61, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)), (m.sepC 58 (by decide))⟩, ⟨(m.upC 58 0 [59, 56, 62] (by decide)), (m.upC 58 0 [59, 56, 50] (by decide))⟩⟩, ⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)), (m.upC 58 0 [59, 56, 26] (by decide))⟩, ⟨(m.upC 58 0 [56, 62, 50] (by decide)), (m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)), (m.upC 58 0 [56, 50, 42] (by decide))⟩, ⟨(m.upC 58 0 [56, 42, 26] (by decide)), (m.upC 58 1 [59, 56, 62] (by decide))⟩⟩, ⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)), (m.upC 58 1 [59, 56, 42] (by decide))⟩, ⟨(m.upC 58 1 [59, 56, 26] (by decide)), ⟨(m.upC 58 1 [56, 62, 50] (by decide)), (m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLL {f : Assignment} (m : Model f) : RootsRRLLL f :=
  ⟨linkRootsRRLLLL m, linkRootsRRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRL {f : Assignment} (m : Model f) : RootsRRLLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)), (m.upC 58 1 [56, 50, 42] (by decide))⟩, ⟨(m.upC 58 1 [56, 42, 26] (by decide)), (m.sepC 59 (by decide))⟩⟩, ⟨⟨(m.upC 59 0 [58, 63, 27] (by decide)), (m.upC 59 0 [58, 51, 43] (by decide))⟩, ⟨(m.upC 59 0 [58, 51, 27] (by decide)), (m.upC 59 0 [63, 51, 27] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 59 0 [63, 43, 27] (by decide)), (m.upC 59 0 [51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩, ⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 59 1 [58, 63, 27] (by decide)), (m.upC 59 1 [58, 51, 43] (by decide))⟩, ⟨(m.upC 59 1 [58, 51, 27] (by decide)), (m.upC 59 1 [58, 43, 27] (by decide))⟩⟩, ⟨⟨(m.upC 59 1 [57, 63, 51] (by decide)), (m.upC 59 1 [57, 63, 43] (by decide))⟩, ⟨(m.upC 59 1 [57, 63, 27] (by decide)), (m.upC 59 1 [57, 51, 43] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 59 1 [57, 51, 27] (by decide)), (m.upC 59 1 [57, 43, 27] (by decide))⟩, ⟨(m.upC 59 1 [63, 51, 43] (by decide)), (m.upC 59 1 [63, 51, 27] (by decide))⟩⟩, ⟨⟨(m.upC 59 1 [63, 43, 27] (by decide)), (m.upC 59 1 [51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRR {f : Assignment} (m : Model f) : RootsRRLLRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), (m.sepC 60 (by decide))⟩⟩, ⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)), (m.upC 60 0 [61, 56, 52] (by decide))⟩, ⟨(m.upC 60 0 [61, 56, 44] (by decide)), (m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)), (m.upC 60 0 [62, 56, 44] (by decide))⟩, ⟨(m.upC 60 0 [62, 56, 28] (by decide)), (m.upC 60 0 [56, 52, 28] (by decide))⟩⟩, ⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)), (m.upC 60 1 [61, 62, 56] (by decide))⟩, ⟨(m.upC 60 1 [61, 56, 52] (by decide)), (m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)), (m.upC 60 1 [62, 56, 52] (by decide))⟩, ⟨(m.upC 60 1 [62, 56, 44] (by decide)), (m.upC 60 1 [62, 56, 28] (by decide))⟩⟩, ⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)), (m.upC 60 1 [56, 44, 28] (by decide))⟩, ⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 61 0 [60, 63, 45] (by decide)), (m.upC 61 0 [60, 53, 45] (by decide))⟩, ⟨(m.upC 61 0 [60, 53, 29] (by decide)), (m.upC 61 0 [63, 53, 45] (by decide))⟩⟩, ⟨⟨(m.upC 61 0 [63, 45, 29] (by decide)), (m.upC 61 0 [57, 53, 45] (by decide))⟩, ⟨(m.upC 61 0 [53, 45, 29] (by decide)), ⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)), (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : RootsRRLLR f :=
  ⟨linkRootsRRLLRL m, linkRootsRRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : RootsRRLL f :=
  ⟨linkRootsRRLLL m, linkRootsRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLL {f : Assignment} (m : Model f) : RootsRRLRLL f :=
  ⟨⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)), (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩, ⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)), (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩, ⟨⟨(m.upC 61 1 [60, 63, 53] (by decide)), (m.upC 61 1 [60, 63, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 45] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 61 1 [63, 57, 53] (by decide)), (m.upC 61 1 [63, 57, 45] (by decide))⟩, ⟨(m.upC 61 1 [63, 57, 29] (by decide)), (m.upC 61 1 [63, 53, 45] (by decide))⟩⟩, ⟨⟨(m.upC 61 1 [63, 53, 29] (by decide)), (m.upC 61 1 [63, 45, 29] (by decide))⟩, ⟨(m.upC 61 1 [57, 53, 45] (by decide)), (m.upC 61 1 [57, 53, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 61 1 [57, 45, 29] (by decide)), (m.upC 61 1 [53, 45, 29] (by decide))⟩, ⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)), (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩, ⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)), (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩, ⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 62 (by decide)), (m.upC 62 0 [60, 54, 46] (by decide))⟩, ⟨(m.upC 62 0 [58, 54, 30] (by decide)), (m.upC 62 0 [54, 46, 30] (by decide))⟩⟩, ⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)), (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩, ⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)), ⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLR {f : Assignment} (m : Model f) : RootsRRLRLR f :=
  ⟨⟨⟨⟨⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)), (m.upC 62 1 [63, 60, 54] (by decide))⟩, ⟨(m.upC 62 1 [63, 60, 46] (by decide)), (m.upC 62 1 [63, 60, 30] (by decide))⟩⟩, ⟨⟨(m.upC 62 1 [63, 58, 54] (by decide)), (m.upC 62 1 [63, 58, 46] (by decide))⟩, ⟨(m.upC 62 1 [63, 58, 30] (by decide)), (m.upC 62 1 [63, 54, 46] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [63, 54, 30] (by decide)), (m.upC 62 1 [63, 46, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 62 1 [60, 54, 30] (by decide))⟩⟩, ⟨⟨(m.upC 62 1 [60, 46, 30] (by decide)), (m.upC 62 1 [58, 54, 46] (by decide))⟩, ⟨(m.upC 62 1 [58, 54, 30] (by decide)), (m.upC 62 1 [58, 46, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 62 1 [54, 46, 30] (by decide)), (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩, ⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)), (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩, ⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩, ⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)), (m.sepC 63 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)), (m.upC 63 0 [62, 61, 55] (by decide))⟩, ⟨(m.upC 63 0 [62, 61, 47] (by decide)), (m.upC 63 0 [62, 61, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)), (m.upC 63 0 [62, 59, 47] (by decide))⟩, ⟨(m.upC 63 0 [62, 59, 31] (by decide)), ⟨(m.upC 63 0 [62, 55, 47] (by decide)), (m.upC 63 0 [62, 55, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : RootsRRLRL f :=
  ⟨linkRootsRRLRLL m, linkRootsRRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRL {f : Assignment} (m : Model f) : RootsRRLRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)), (m.upC 63 0 [61, 59, 55] (by decide))⟩, ⟨(m.upC 63 0 [61, 59, 47] (by decide)), (m.upC 63 0 [61, 59, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)), (m.upC 63 0 [61, 55, 31] (by decide))⟩, ⟨(m.upC 63 0 [61, 47, 31] (by decide)), (m.upC 63 0 [59, 55, 47] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 63 0 [59, 55, 31] (by decide)), (m.upC 63 0 [59, 47, 31] (by decide))⟩, ⟨(m.upC 63 0 [55, 47, 31] (by decide)), (m.upC 63 1 [62, 61, 59] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)), (m.upC 63 1 [62, 61, 47] (by decide))⟩, ⟨(m.upC 63 1 [62, 61, 31] (by decide)), (m.upC 63 1 [62, 59, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 63 1 [62, 59, 47] (by decide)), (m.upC 63 1 [62, 59, 31] (by decide))⟩, ⟨(m.upC 63 1 [62, 55, 47] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [62, 47, 31] (by decide)), (m.upC 63 1 [61, 59, 55] (by decide))⟩, ⟨(m.upC 63 1 [61, 59, 47] (by decide)), (m.upC 63 1 [61, 59, 31] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [61, 55, 47] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩, ⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [59, 55, 47] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [59, 55, 31] (by decide)), (m.upC 63 1 [59, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [55, 47, 31] (by decide)), ⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)), (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRR {f : Assignment} (m : Model f) : RootsRRLRRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)), (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩, ⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)), (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩⟩, ⟨⟨(m.bitC 0 0 (by decide)), (m.conC 0 (by decide))⟩, ⟨(m.bitC 0 1 (by decide)), (m.conC 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 0 2 (by decide)), (m.conC 2 (by decide))⟩, ⟨(m.bitC 0 3 (by decide)), (m.conC 3 (by decide))⟩⟩, ⟨⟨(m.bitC 0 4 (by decide)), (m.conC 4 (by decide))⟩, ⟨(m.bitC 0 5 (by decide)), ⟨(m.conC 5 (by decide)), (m.bitC 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 1 1 (by decide)), (m.conC 7 (by decide))⟩, ⟨(m.bitC 1 2 (by decide)), (m.conC 8 (by decide))⟩⟩, ⟨⟨(m.bitC 1 3 (by decide)), (m.conC 9 (by decide))⟩, ⟨(m.bitC 1 4 (by decide)), (m.conC 10 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 1 5 (by decide)), (m.conC 11 (by decide))⟩, ⟨(m.conC 6 (by decide)), (m.bitC 3 0 (by decide))⟩⟩, ⟨⟨(m.bitC 3 1 (by decide)), (m.bitC 3 2 (by decide))⟩, ⟨(m.bitC 3 4 (by decide)), ⟨(m.bitC 5 0 (by decide)), (m.bitC 5 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : RootsRRLRR f :=
  ⟨linkRootsRRLRRL m, linkRootsRRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : RootsRRLR f :=
  ⟨linkRootsRRLRL m, linkRootsRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : RootsRRL f :=
  ⟨linkRootsRRLL m, linkRootsRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLL {f : Assignment} (m : Model f) : RootsRRRLLL f :=
  ⟨⟨⟨⟨⟨(m.bitC 5 2 (by decide)), (m.bitC 5 5 (by decide))⟩, ⟨(m.bitC 6 0 (by decide)), (m.bitC 6 1 (by decide))⟩⟩, ⟨⟨(m.bitC 6 2 (by decide)), (m.bitC 6 4 (by decide))⟩, ⟨(m.bitC 6 5 (by decide)), (m.bitC 7 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 7 1 (by decide)), (m.bitC 7 2 (by decide))⟩, ⟨(m.bitC 7 3 (by decide)), (m.bitC 7 4 (by decide))⟩⟩, ⟨⟨(m.bitC 7 5 (by decide)), (m.bitC 8 0 (by decide))⟩, ⟨(m.bitC 9 0 (by decide)), (m.bitC 9 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 10 0 (by decide)), (m.bitC 10 1 (by decide))⟩, ⟨(m.bitC 10 2 (by decide)), (m.bitC 10 3 (by decide))⟩⟩, ⟨⟨(m.bitC 10 4 (by decide)), (m.bitC 10 5 (by decide))⟩, ⟨(m.bitC 11 0 (by decide)), (m.bitC 11 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 11 2 (by decide)), (m.bitC 11 3 (by decide))⟩, ⟨(m.bitC 11 4 (by decide)), (m.bitC 11 5 (by decide))⟩⟩, ⟨⟨(m.bitC 12 0 (by decide)), (m.bitC 12 1 (by decide))⟩, ⟨(m.bitC 12 2 (by decide)), ⟨(m.bitC 12 3 (by decide)), (m.bitC 12 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLR {f : Assignment} (m : Model f) : RootsRRRLLR f :=
  ⟨⟨⟨⟨⟨(m.bitC 12 5 (by decide)), (m.bitC 13 0 (by decide))⟩, ⟨(m.bitC 13 1 (by decide)), (m.bitC 13 2 (by decide))⟩⟩, ⟨⟨(m.bitC 13 3 (by decide)), (m.bitC 13 4 (by decide))⟩, ⟨(m.bitC 13 5 (by decide)), (m.bitC 14 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 14 1 (by decide)), (m.bitC 14 2 (by decide))⟩, ⟨(m.bitC 14 3 (by decide)), (m.bitC 14 4 (by decide))⟩⟩, ⟨⟨(m.bitC 14 5 (by decide)), (m.bitC 15 0 (by decide))⟩, ⟨(m.bitC 15 2 (by decide)), (m.bitC 17 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 17 1 (by decide)), (m.bitC 17 4 (by decide))⟩, ⟨(m.bitC 18 0 (by decide)), (m.bitC 18 1 (by decide))⟩⟩, ⟨⟨(m.bitC 18 2 (by decide)), (m.bitC 18 3 (by decide))⟩, ⟨(m.bitC 18 4 (by decide)), (m.bitC 18 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 19 1 (by decide)), (m.bitC 19 2 (by decide))⟩, ⟨(m.bitC 20 0 (by decide)), (m.bitC 20 1 (by decide))⟩⟩, ⟨⟨(m.bitC 20 2 (by decide)), (m.bitC 20 3 (by decide))⟩, ⟨(m.bitC 20 4 (by decide)), ⟨(m.bitC 20 5 (by decide)), (m.bitC 21 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : RootsRRRLL f :=
  ⟨linkRootsRRRLLL m, linkRootsRRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRL {f : Assignment} (m : Model f) : RootsRRRLRL f :=
  ⟨⟨⟨⟨⟨(m.bitC 21 1 (by decide)), (m.bitC 21 2 (by decide))⟩, ⟨(m.bitC 21 3 (by decide)), (m.bitC 21 4 (by decide))⟩⟩, ⟨⟨(m.bitC 21 5 (by decide)), (m.bitC 22 0 (by decide))⟩, ⟨(m.bitC 22 3 (by decide)), (m.bitC 22 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 23 0 (by decide)), (m.bitC 23 1 (by decide))⟩, ⟨(m.bitC 23 2 (by decide)), (m.bitC 23 4 (by decide))⟩⟩, ⟨⟨(m.bitC 23 5 (by decide)), (m.bitC 24 1 (by decide))⟩, ⟨(m.bitC 24 3 (by decide)), (m.bitC 24 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 25 0 (by decide)), (m.bitC 25 1 (by decide))⟩, ⟨(m.bitC 25 2 (by decide)), (m.bitC 25 3 (by decide))⟩⟩, ⟨⟨(m.bitC 25 4 (by decide)), (m.bitC 25 5 (by decide))⟩, ⟨(m.bitC 26 0 (by decide)), (m.bitC 26 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 26 4 (by decide)), (m.bitC 26 5 (by decide))⟩, ⟨(m.bitC 27 0 (by decide)), (m.bitC 27 1 (by decide))⟩⟩, ⟨⟨(m.bitC 27 3 (by decide)), (m.bitC 27 4 (by decide))⟩, ⟨(m.bitC 28 0 (by decide)), ⟨(m.bitC 28 1 (by decide)), (m.bitC 28 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRR {f : Assignment} (m : Model f) : RootsRRRLRR f :=
  ⟨⟨⟨⟨⟨(m.bitC 28 3 (by decide)), (m.bitC 28 4 (by decide))⟩, ⟨(m.bitC 28 5 (by decide)), (m.bitC 29 2 (by decide))⟩⟩, ⟨⟨(m.bitC 30 1 (by decide)), (m.bitC 30 2 (by decide))⟩, ⟨(m.conC 5 (by decide)), (m.bitC 31 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 31 1 (by decide)), (m.bitC 31 2 (by decide))⟩, ⟨(m.bitC 31 3 (by decide)), (m.bitC 31 4 (by decide))⟩⟩, ⟨⟨(m.bitC 31 5 (by decide)), (m.conC 11 (by decide))⟩, ⟨(m.bitC 33 0 (by decide)), ⟨(m.bitC 33 1 (by decide)), (m.bitC 33 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 33 5 (by decide)), (m.bitC 34 0 (by decide))⟩, ⟨(m.bitC 34 1 (by decide)), (m.bitC 34 2 (by decide))⟩⟩, ⟨⟨(m.bitC 34 3 (by decide)), (m.bitC 34 4 (by decide))⟩, ⟨(m.bitC 34 5 (by decide)), (m.bitC 35 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 35 1 (by decide)), (m.bitC 35 2 (by decide))⟩, ⟨(m.bitC 35 3 (by decide)), (m.bitC 35 4 (by decide))⟩⟩, ⟨⟨(m.bitC 35 5 (by decide)), (m.bitC 36 0 (by decide))⟩, ⟨(m.bitC 36 1 (by decide)), ⟨(m.bitC 36 2 (by decide)), (m.bitC 36 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : RootsRRRLR f :=
  ⟨linkRootsRRRLRL m, linkRootsRRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : RootsRRRL f :=
  ⟨linkRootsRRRLL m, linkRootsRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLL {f : Assignment} (m : Model f) : RootsRRRRLL f :=
  ⟨⟨⟨⟨⟨(m.bitC 36 4 (by decide)), (m.bitC 36 5 (by decide))⟩, ⟨(m.bitC 37 1 (by decide)), (m.bitC 37 3 (by decide))⟩⟩, ⟨⟨(m.bitC 38 3 (by decide)), (m.bitC 38 5 (by decide))⟩, ⟨(m.bitC 39 0 (by decide)), (m.bitC 39 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 39 2 (by decide)), (m.bitC 39 5 (by decide))⟩, ⟨(m.bitC 40 3 (by decide)), (m.bitC 40 5 (by decide))⟩⟩, ⟨⟨(m.bitC 41 0 (by decide)), (m.bitC 41 1 (by decide))⟩, ⟨(m.bitC 41 2 (by decide)), (m.bitC 41 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 41 4 (by decide)), (m.bitC 41 5 (by decide))⟩, ⟨(m.bitC 42 0 (by decide)), (m.bitC 42 1 (by decide))⟩⟩, ⟨⟨(m.bitC 42 2 (by decide)), (m.bitC 42 3 (by decide))⟩, ⟨(m.bitC 42 4 (by decide)), (m.bitC 42 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 43 0 (by decide)), (m.bitC 44 0 (by decide))⟩, ⟨(m.bitC 44 1 (by decide)), (m.bitC 44 2 (by decide))⟩⟩, ⟨⟨(m.bitC 44 4 (by decide)), (m.bitC 44 5 (by decide))⟩, ⟨(m.bitC 45 0 (by decide)), ⟨(m.bitC 45 2 (by decide)), (m.bitC 45 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLR {f : Assignment} (m : Model f) : RootsRRRRLR f :=
  ⟨⟨⟨⟨⟨(m.bitC 46 0 (by decide)), (m.bitC 46 1 (by decide))⟩, ⟨(m.bitC 46 2 (by decide)), (m.bitC 46 3 (by decide))⟩⟩, ⟨⟨(m.conC 4 (by decide)), (m.bitC 47 0 (by decide))⟩, ⟨(m.bitC 47 1 (by decide)), (m.bitC 47 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 47 3 (by decide)), (m.bitC 47 4 (by decide))⟩, ⟨(m.conC 10 (by decide)), (m.bitC 47 5 (by decide))⟩⟩, ⟨⟨(m.bitC 48 1 (by decide)), (m.bitC 48 2 (by decide))⟩, ⟨(m.bitC 48 4 (by decide)), (m.bitC 48 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 49 0 (by decide)), (m.bitC 49 1 (by decide))⟩, ⟨(m.bitC 49 2 (by decide)), (m.bitC 49 3 (by decide))⟩⟩, ⟨⟨(m.bitC 49 4 (by decide)), (m.bitC 49 5 (by decide))⟩, ⟨(m.bitC 50 0 (by decide)), (m.bitC 50 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 50 2 (by decide)), (m.bitC 50 4 (by decide))⟩, ⟨(m.bitC 50 5 (by decide)), (m.bitC 51 0 (by decide))⟩⟩, ⟨⟨(m.bitC 52 0 (by decide)), (m.bitC 52 1 (by decide))⟩, ⟨(m.bitC 52 2 (by decide)), ⟨(m.bitC 53 0 (by decide)), (m.bitC 54 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : RootsRRRRL f :=
  ⟨linkRootsRRRRLL m, linkRootsRRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRL {f : Assignment} (m : Model f) : RootsRRRRRL f :=
  ⟨⟨⟨⟨⟨(m.bitC 54 1 (by decide)), (m.bitC 54 2 (by decide))⟩, ⟨(m.bitC 54 3 (by decide)), (m.conC 3 (by decide))⟩⟩, ⟨⟨(m.bitC 54 4 (by decide)), (m.bitC 54 5 (by decide))⟩, ⟨(m.bitC 55 0 (by decide)), (m.bitC 55 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 55 2 (by decide)), (m.bitC 55 3 (by decide))⟩, ⟨(m.conC 9 (by decide)), (m.bitC 55 4 (by decide))⟩⟩, ⟨⟨(m.bitC 55 5 (by decide)), (m.bitC 56 0 (by decide))⟩, ⟨(m.bitC 56 1 (by decide)), (m.bitC 56 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 56 3 (by decide)), (m.bitC 56 4 (by decide))⟩, ⟨(m.bitC 56 5 (by decide)), (m.conC 2 (by decide))⟩⟩, ⟨⟨(m.bitC 59 0 (by decide)), (m.bitC 59 1 (by decide))⟩, ⟨(m.bitC 59 2 (by decide)), (m.conC 8 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 59 3 (by decide)), (m.bitC 59 4 (by decide))⟩, ⟨(m.bitC 59 5 (by decide)), (m.conC 0 (by decide))⟩⟩, ⟨⟨(m.conC 1 (by decide)), (m.bitC 61 0 (by decide))⟩, ⟨(m.bitC 61 1 (by decide)), ⟨(m.conC 7 (by decide)), (m.bitC 61 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRR {f : Assignment} (m : Model f) : RootsRRRRRR f :=
  ⟨⟨⟨⟨⟨(m.bitC 61 3 (by decide)), (m.bitC 61 4 (by decide))⟩, ⟨(m.bitC 61 5 (by decide)), (m.bitC 62 0 (by decide))⟩⟩, ⟨⟨(m.conC 6 (by decide)), (m.bitC 62 1 (by decide))⟩, ⟨(m.bitC 62 2 (by decide)), (m.bitC 62 4 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 62 5 (by decide)), (m.unitC 2 0 (by decide))⟩, ⟨(m.unitC 2 1 (by decide)), (m.unitC 4 0 (by decide))⟩⟩, ⟨⟨(m.unitC 4 1 (by decide)), (m.unitC 7 0 (by decide))⟩, ⟨(m.unitC 11 0 (by decide)), ⟨(m.unitC 13 0 (by decide)), (m.unitC 14 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.unitC 16 0 (by decide)), (m.unitC 16 1 (by decide))⟩, ⟨(m.unitC 21 0 (by decide)), (m.unitC 25 0 (by decide))⟩⟩, ⟨⟨(m.unitC 28 0 (by decide)), (m.unitC 31 0 (by decide))⟩, ⟨(m.unitC 32 0 (by decide)), (m.unitC 32 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.unitC 35 0 (by decide)), (m.unitC 41 0 (by decide))⟩, ⟨(m.unitC 42 0 (by decide)), (m.unitC 47 0 (by decide))⟩⟩, ⟨⟨(m.unitC 49 0 (by decide)), (m.unitC 55 0 (by decide))⟩, ⟨(m.unitC 59 0 (by decide)), ⟨(m.unitC 61 0 (by decide)), (m.unitC 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : RootsRRRRR f :=
  ⟨linkRootsRRRRRL m, linkRootsRRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : RootsRRRR f :=
  ⟨linkRootsRRRRL m, linkRootsRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRR {f : Assignment} (m : Model f) : RootsRRR f :=
  ⟨linkRootsRRRL m, linkRootsRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRR {f : Assignment} (m : Model f) : RootsRR f :=
  ⟨linkRootsRRL m, linkRootsRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsR {f : Assignment} (m : Model f) : RootsR f :=
  ⟨linkRootsRL m, linkRootsRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRoots {f : Assignment} (m : Model f) : Roots f :=
  ⟨linkRootsL m, linkRootsR m⟩
end Cert012456
namespace Q7.Orbit012456
open Cert012456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 18, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit012456
namespace Packed012456
open Replay
def s0 := Cert012456.trie
theorem start {f : Nat → Bool} (c : Cert012456.Roots f) : Good f s0 := init c
end Packed012456
namespace Packed012456
open Replay
def a0 : List Nat := [39464374273,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,332092513292301,340888606314510,393665164447759,340889143185424,393665701318673,464034445496338,46981746707,49129230356,62014132245,49129426966,62014328855,62014591000,107763146592282,125355332636699,90169885888540,230908448903197,107763145674782,230912744001567,230908447985696,389272487235617,406864673280034,371679226531875,512417789546532,406866820894757,512419937161254,406864672362535,512422084644904,512417788629033,389274098044970,420060960624683,389274097127468,525614076891181,420060423622702,384874976874543,525613539889200,420060422705201,525617834987570,525613538971699,406868431835188,420063108370485,406868430917686,543208410681399,402469310664760,420062570451001,55572860986,58794086459,63089053756,58794151997,63089119294,63089512511,169343313154113,239714204815426,459650896138307,486040249208900,521224621297733,486039175204934,521223547293767,450852653797448,521227842523209,486039173369930,521223545458763,178142092431436,244112790097997,459651433074766,490438295785551,525622667874384,459651431239761,490437758652498,525622130741331,455251237245012,525626425970773,525622128906326,490441517404247,552014168559704,486042931925081,490440978436186,226525972762715,512434434576476,525629111111773,543221297156190,512434433658975,525628574109792,235322064867425,525630184984674,521231599505507,525629647851620,525629646016613,31947657318,33021399143,31409672296,31408623721,33021464682,31947067499,31946543212,31945494637,33020809326,33020285039,33019236464,26577834097,26576785522,22281818227,3664450022650534889795930886260,66311590005,67385331830,65774129271,65773604984,65772556409,67385397370,66311000187,66310475900,66309427325,67384742014,67384217727,67383169152,60941766785,60940718210,56645750915,302267762492004626020765828,274910391472261,266113224183942,266113223659655,266113222611080,274909317206153,274909316681866,274909315633291,257312835670156,257312834621581,257308539654286,556419732115599,547622564827280,547622564302993,547622563254418,556418657849491,556418657325204,556418656276629,538822176313494,538822175264919,538817880297624,279308438048921,266113760596122,279307900129435,560817778692252,547623101763741,547623101239454,547623100190879,560817241297056,560817240772769,560817239724194,279309511921827,274910926442660,279308972953765,560818852565158,556420268658855,556420268134568,560818315169961,560818314645674,560818313597099,3723878398533908750322635641005,295011697808224143180173494,398064284766396,25962752079892577304330685226324158,305892473645230301950415041,468440545136839,3723985993964926170235758448841,2416735833167861125340178550987,25962752079897299832967334202347724,454574999821002989960433870,468433028944084,3723878398533656513549465063638,130083280804198016664320581103066182614669075943654,3763492480381300689685440237799,16950504684325989337030410764894259761806741738,111413072108,102286266605,3773396000105323967916475683054,36750057930947762262258,113023029491,102285611252,113558720758,99063206135,111950074104,102285480185,111412809980,696981374102783361978077160749058582122750,101212262656,3733781917667420008022474756353,236619865813851644096680911161841193221,32470161148251430588679,295005647095979992025796872,1938453072505124126963317885607733932200202,250568889313218673551303019961871634702,297431763849446150641553679,3723878398533872666546276143376,3723878398533872686337485443345,30506576413988409151515739703447828,2416739461273719718727813075221,101210689814,3733781910583005487027845075223,3723878398533872666546276143384,112486027545,101211738394,3733781915305948501027127824667,3477198968457203996,110875087133,3763492480381300689674971222302,32470107067667943395616,30506011840789485334709264214954274,249913119525528898899851203316619186469,30506893262560675186628516106244392,111412285738,3773395996563080669823899799851,696982703574168056091517517974264265314606,3458977827935523119,4110115687248704104596461588784,4179440331810156906986159477041,309521907741522755330183474,3763492480381354750475570647347,2466237714718169757560147808564,2468265072334999862,3098725050708693303,114097164600,2416686261009979831326678323515,295012731510465797989470524,20528215269236653302680787537269056,4107722697297137986,25962752096817538851023880478265667,295005647204097169408266564,30506893365324092436534248543588683,567352831906127,39195906387,24795162540335207420244,29517817253581004345685,29517817271173190390102,324003336069786156507730263,30107896891158669955416,30108185147923100733785,3711348761659150683,336089347386791491111817564,26861305980577678692701,31584104822205959606622,31584104822205691007327,32173968282603196322144,32174472690159777059169,26566410312165588341090,33649960036470056161635,33650104151658132017508,4143711926126645606,3351060798986621288,4215751927441756522,4215778315720823148,4215778316257694062,129756600832367,402469848453488,411265941475697,398071264022898,402469310534003,27452034198080779260276,391706724319651455163306357,31289353326164871090550,33650536567599693697399,33650680691583862575480,3855534333513404794,4143764709665116540,4143782301851160958,4143782303461773696,4215848693592887682,191337842971011,472847183614340,481643276636549,468448598135174,481643813507463,481642737668488,32174977212080062009737,52243088967314674127243,508035851194764,516831944216973,516832481087886,4215875087778288016,20771713134087215073809799312282003,2047375332365407694500056957029581749096853,4486062474086584726,2436561010782828160068721873308,2069153403604909313644324564816465576989086,295012731618618168333963679,899405343494564,27747505066844585657975389919941029,19797870205724148533510801257304490,101211410859,111411237292,102284431789,609134273761712,19798018802064361204413032713818547,37635699906033354150325,20203696715578226576055978371223992,138856394134090651218749632961140965422449468805565,2466271571725911845520245133758,3773381483992414502928971338178,3050424501049752422387882791363,2466271564641623431916009689540,3763492480381030438512956445127,459410703171527897864081865,3763492480381300654490598871498,1181545458683631829659652092835108796928464,2416744296976998177242364416465,547623098323410,218002235469401622465695805461166821843,4060598090105047969224826229204,275160580959274943604685319674409390550,251482546378110312668205527,113023685080,2416686261453242209024809800153,36750256177291491480026,309522645467146318597034463,102821302752,696982703330798930958641585321491863441891,696982703574227489305465317472948042207719,3723878398533872666537954480616,4630230433353634281,295010370129103360006689259,3733781915305984529824146788844,309521907705489559727772142,110339330543,110874169840,2386957563523451315283724341745,2535609509748563508814213517810,890609250472436,115168023029,101209379318,114632462839,309517775202462680950510072,2535609512109710710468713058810,37783526058004213338620,28558900489821458225909292165796349,114095854078,112486945279]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 142360311094052292804236171384241390554814911318381784872053905824243479645404097103053540416751037113412868729683470117414865368292008466222223261217604060328818476557268696132985999621704270437128655511133358273638809349789509053539474991118021772843065724885981154577631270853568890757658624099621634117638788569944962563641530300862908315468750774565952584927051726950783703361280519480984049208874955017685044056630924325348581618855659928273800326055073688679146615730292772277925229473761078472566173256020048433291146615505112785385889528521650745251188556998609898841609116447678060871557231949717681035329484467740895818870215576081265668581889992631968381120628703399158408157579237418777358143191502795456164232339096054978241058434847606405428011380468978482157451230441286566109694913324167104392741340675336745893177387999052804690493014462940975280420927845960554759406577756241802085047747062316002956708002552238611409299507069497763815963601298544975450888616651754023166504674230664557097869432106553018305540541117197613354383684727935570566481852278473706580657089225570145091413658571532014496536083518375772044012320193953030018227305295617130677898899505064783131250506394074797010714075208605555753664184038121200255474474987303054184593399643183470245663720529398610830049407684380662771710919645360107569720754545576878290005001446209615434483384939328080553034876136178377653991224727076730919271674152771880508472873100821018393908947664092786597567724425903411460452509171138222190288660172897081264584426913903987298963261882794688578736839785379395950315882461129143294676681281224928837000398671499188538957618399964983136448764856536271794040198823351538849202229731703754291150876925411419554421655952594226889323212686979474161418641486269213809172073479456579759058127655678841906606080676098362362009912825691922245034633740836652811048341862928077465741922011635284454128234739003866070703529513471811398273286451832864982992074471525508692746131117087641667129297256738785446036082122563479460603806819302171009720152124028013211310180386018959313619438806925929397487401919364452240576646293134647955587500462728634595481850467240205686695115851768824186265747667705156970582226498833434442209495738612099872681137641885554443489226363531496691441512018339688756125126752309866432092017208956534297934728006259758144025818207004783059107704981543107798062365798315711833017709009010181188471183806872338706423154188608685110721341529524494848263655178479308383883465694066615008726765144297649019253017134437890756663958065455731304143830423442759729746246101136563414477941859906789898916517037144557597136812067684157109004919173941193214999461315632714592538618762034734454003228525771015354868437731003904625918957166161558333369084871029345999139326699924997433368386714011208500154559654781238437907015974035438232240136032577172026878100511493174274590233575180802960060091542244981790966509184176383698481752991313431538534409912959872883936207589269185391705479684608439244950402504037703579849803290327466284003032949765240235492428947645982203653840560454175423551518418902498067603733641004492295954328366339423307291114820663003266674847870913409663727165997098080971196929801385461711746358492843849867873923354757100568549352915516783200293192141301028834627226144975380231390739561573737473078056010368998396414433749735755294781484271402253404151456618092114657622198633207149507066650466665362689814831111732245343616408691089356180359270022607716318953935712086524468749707471522535240115191177409160321205443411478599192355110220583520375272786535348679766120795649037682337417663786575467391206505382898942142356846686099271730734349991452149056366467119832387710676356821217917424955197946727062636034085308178001172521830821690145249676423238520093500342269569403417517968512574543823716611802258814639759983141086703699338828476084647264249912360000861434394057005492075736047309937635973252550923781102064424140730155914312539778638213769745850706121538290750396157179779457712540985079929145553777249231225086489601377083597888686734408508766413753359294737041581221050001890153477991707178958850)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3733781919438559667069225144833,115169595907,3773381491076774974126438879748,101211869701,3535711512562530955135843832326,261155133526665655663464967,95841587721,2535592583753909079911220318730,113021456907,102284038668,3783299521305122734864689205773,111949287950,2047375332365407694500056957029581750145551,275167477691614204853775309866681635351,3486301506421700763510507573784,30992789678531565876407676505526809,3621230587740164634,301051014243997462827766299,27585552831790244359244673040814626,3621230590160048675,28640030164507824100883262134850094,36750112053307322602032,295011697808224134318658097,308312834257920928134238771,30506001942105612290022095569293876,3763488853161065929439659823671,301051014243997454774669880,110876398137,82955899450,113022505532,3909566521305731648,3441099793833660993,3909566521306518082,94768894531,309522350517476503427224132,3333000191993844294,4558164037853516359,20528274693979708235415442967007818,86177911371,115169989196,91546620493,111948763726,101211345487,2900667845796958800,111946928721,111947715162,116243075675,4288379048182891887775764714076,680641835962463888170527536750125757370974,413470488450011326327755361,538817878430306,2139414284149948771611616121446,309522645665377284733538919,538809288495720,152736556182827011896477696010168569419336030360169,114634429034,3367343204000553657863777161836,101210296941,2139419128709628192471013134961,30506001937269466253670415752499826,393664624464500,372358007887384040822149751,411048357058066173695496825,3477168178373071482,3477168178370843259,4630195248981480060,94767059582,115170382464,3723869932510838033847187837570,116241896067,4053699299419361924,3733781915305984538622387294853,309521760131528172884660870,2386991418316611182935186608776,4120019207563023184390914052745,30505942512520507894589773817057931,547622561387148,305894982708713084797325968,30505942512520507606339600282030737,388074043542374220093330072,36601799413621196591771,295009779743183624014008988,102285087389,3377255188124370147898277368478,85080734143383198393100473984323556002,309521021829358072054551205,116241765030,308309292032646041167401640,20771713123204816301605542233117354,85075865770813903167380887598541705901,4110115690790947402684741456559,111409926832,305885979526554850129711793,24989127021736596126433122361938611,2535602258555117275268959965876,3763492480381246631094869955253,3763488851832684163550658040502,3723874771756413820453822173882,2535602259293131199588933604027,301054408372735064688071357,80427462354874916752865515037598028483,116242682564,301054408678979835053249222,113020539591,19797543371422103634332423969346264,20528274693979708235415436524557018,301058836167914263832040155,229719520333741153487622876,308313424553731295431004894,2228553230422868340097043960554,115168154347,3763492480381408725489834431214,2535602259293131225977212670703,2466273990020489103136084234992,3733733552221550857218802979569,696978715159736631650144885105955707687666,295010370147111160102130419,35569466286038946714358,3050430546416612128104173409016,4323598591941186297,18256347678913287934654244387066620,1125508632103991030462686182256869025419969172814435073,37783417958417406104323,4159633288820155353187686028036,2505862676308218940559023149831,2466248598445738116050577986313,4125695326173926156,3367302095947641991225313727245,15659842680596105442085650321675029,18256308055159443653868521228505880,3723878398533872664338930373401,3260977809439724314,658865094681134689894542967947734140195613,455778612383807453159625502,309521760131561166825886496,1911591006289756746950906516257,2505891698054629703074910245670,16949922185389086792063238585050590917808755506,25962752096817538833002884093711155,558584391504692,3763492480381354750471275680565,305894982168248144163705654,696981374102783336584288512231770889917240,76513317689,538817876071226,4630261234711532347,3050435380791725033106872865596,3050432971794649077610860647229,118977832947393811047577944239087686468,85080409288097755299539031581388313414,551988664079176,3387186512698874105117072888649,305886717450398385488663371,170161874024146978508079233787874284372,34399838300349620723728113476440920,4630248025539613529,3367340786149004507199608329050,2047364698541441415170712255066095569474395,205376111140952779020607747143664014177,2466237714718043650172706362211,35274390528624593081188,85080409565408419409273415886410093413,3723878398533872664343494792038,3723869935315049426208776000360,3773395996563116707419159270249,696981374102783342633197795423546388779882,298640689741153570307314540,272040188053505202720510833,261158970233148043407823730,464033369690995,3405119387944751988,32470161110855148245877,3367343204000643734258934485879,3367308140872104142332653867897,2466237714718043645774659851130,3525793482629348993020049101691,305894982708768070848746364,3763492480380868238557358756734,301058098532389076026004352,459410703171492704633394049,3773395991840173693419876520834,2228553227175755047148752343940,2505885651211994240328923124618,261159413819881673613480844,213350911158652800849216742856032129941,631625224633317973171051116414000811086743,4630248007016649624,3377240671420984715371491234714,4485992089236018075,301058098586432271553434525,29517763210385475900318,36749247195020614603681,4120019211105230444888230466490,4630230441943569339,3763492480381300654496773182396,2525669720921750189614031705021,250569863037253999955964889059223016382,268414002115584923433702335,94768239552,696962762638974782829834699979537490383810,3783299521305050677263940293571,168167706273830821572112055185643934666,508976661703661302822212556,80757600544266084901756893431337685036722810917844,696982703330798930958641621352485758178261,85080734143377154207030551772196115416,277818063068330149456789276096889230299,3733767402735228284338795320285,3377240671421092814961251062753,276875892503018377040204771,2069121502376488532259658396730630276256740,189425375231147869802389764286326641642,2900654636356604908,23762162853617411593198,3723878398533908695342758237167,308313424697861878548534256,309522645521213707139388402,11419370060542790226490306469691637875339203583]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1666029487553628614743942098173093368822442008198094253620666752459949647410411797388835766069213442212104416958770945579390323988586219380632485914924628522265076713303759265469424786203096386376852514920767966858082220024312102765207400933220722490064322591844857242260988739435337407911413586942853398162472260658758899848615403895320025992948016591127853511781938360912500525037203735068085244706063110522766860203965722942482403285886705191302515412085610441038517571117131722336669168075649634205675547210028672926156384902428163434778796798682335313169991000027538366982739955577257081833998525403394933083112710127120284292311943821264689532180298786590929852383954919232561204715470278500444494958106126903845421255080021708864629506229870745636874338779098007696374321844963124325389380635198273629592992487660748495590698238795168726135724134785249157687909041508415066670175229140823430330912477947595937591432902110804762175316380906537223507605113401274882295193799115590489075022150741949434453743068511217958318206055142376802263618572433147740788839867514229520716102095156891601807198181825628400885022517474243846670805617600871258604585343445424830979640830354442681335788116320546269022070902108972171966218671937637029043689893400455856671094577194841001093095441373560731931089223472392815808014191577330167698238874673634908707849586827422555832191957207788369734486063719810765045809453330564392033338592560485799000684869862489537142229875662094324589214038135883967870500264463545947297351360860267381274826451929494266973701840096589767661353258528928895134184438223856650346708622828997656538119598620721200563606904441060052620675446454839553660681542418846974930111598162695174615293177411756783143329459000797396467666298805491816525250942537250528502356375315435404182825342221928973109136476707988256387276876360731416172816784944804047252592935367146047085767684373868940553634146893834273764059106207379764802036680228677666282288136213440914443741595279366902370897436411882411667485709042118231148509066827559440376065049599736483810403307190060165465044779892289571827292107150258919594413531980722758415336755848115866927354660875554091467142699065692477802319590762819853502374636333280387311393814915250554544344230573814461563571464496170860501284907653718700812320530949922967936652896346591344189919103289549190640811330110385448476502469235844067256582192229826256568464099927862998602810920634041376502994461067601805348617274557703754861425567572908371287857051536253972982987530739362500885007398530347776502081622337884939557356871085868078321244529459914360320383204018973303009232266131424787816999653173969188955494924152762993183959096545961428877234795444871740797365174681938735228323052314079195487860682799287383313194266493860176839876768387396960517740573150154302425299251785001902653961901350609696962191623314445561636834828341370609018789693275531206895794954010547224196289695165342981457967530026600235110350350099370051986672073008152775186593723376546127635533812141544822451913329366856465664782356559796260124482001531164870028343448854321968104026383884189693618992280292944996179541434941960475282137158073163173892063941153189162476255309846331392676759662845003028030566204977151990737126808868053546681251464631288594766552889156515348626811189853622344349421197905756912850024077371836801378472318034836691457175941540392592098179336350332857348626302335523172783109298007911221387957778797043311301178617436114413209320333168326838261999351188512900303412052824966405359184709163581724446491490592141369174135953149679524817732070582289287479341)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2535607095586705494855033197574,2525689062996543793000385188963,309521317409670403855225956,275160580959274943605189786606227821671,277154422952952317414545497196648338536,696981374102832885625458265680313627579497,85080734133502650473727616095751115883,27666474501114692461457323891496051,308310029451983044836529270,83086567383553278262497110602514601083,9817686608908242480069699531576448,20528274693987530789730627412202628,295011108088938316237149318,20528235079903912113953252200715402,309518217924320462598313100,170161711527160271948743985524848071823,3909592909584798864,37340479921228655137939,4125765703511381140,85080409446555291025315261403993478294,3050430545678742395942117086361,2525689064472805861817576264861,30506011840789780536692823466742942,32470161148255189767328,3783433712218764044866279117985,37783490024808610927779,4594166460012500132,272041219575793519569081510,25963078914196836047053282165560488,2535607091159018465829089350828,4486128434318415022,30830500685096632955806379701867696,295011108088938300935804086,4594096082678387895,16771407327461332594134554514840299200068687035,16771407327461332594122464813922295139292386495,33798488866542829999308,83681005232346111800123117391014577413055357555939,3723878398533872664338930373860,10385831803406527768505412305589482,1125510093828619434598272782495048907614670982602462482,2387020436816935488611519829268,5885456414713423216697465503668065537616142544430636635425,5885456414713423216696800889670153736570924485298722084147,257530865419563517665383744,291385068013400438760281409,199393368086580535796344335724540630340,2047223800130499298846135365848633000629574,18256278336130116406695217073165649,10304702164991478401066422056654164,204710522983212065327464229747009885525,8519565311665265257324064585170917663999628642,11374420037250576941008572374976487254672643429,8519565311665265277163746210812503277039359338,3367337155829698741366789117291,37635573774458804376941,162184477164676966329528653120705009007,4594096082678388080,1393966072005891313583303992896390014178678,251480184870609704674923895,37635663831053085709688,20771713134087215055784415351215483,4594166460012500348,11374757671803687619100892523074828361549125093,2900667843649476070,37340551996411657491946,51227354412164047312639877577007931010981367107035451123078643,421300393906041267204338232656728641405511234626038434713551115775]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 208142719020952554625759713951703507308383162727970827530777863498504589311361499440862634562788602319597359423534759412365935884393323294283862070840955675223158191377672524437342417553091823628093900148202196669440122089637264633482052594944286336663969054060128454320303411640393674499922408483836852686430690382957280228146706098879721770403238657685455633272463390350965677130890790394087809282616882037274849134429708559841274292872534921339624217933692182516250845335077972298528442980217117558490660558159582182875005096665370024678335655376256152795410477915913243715380636832833338899808934204225660573198758428280323738182086771125040350813759095052647774136210978750847928776012459877259256937236970786170222633835286831619460734318945100374918910609328401652510666258634403986615375886550469651074185163953808470818474413367060429056259017283130379915574382688337957153875444373029363337376589319800162537186429866923677518295653429312894819147114630686532314347933234958405091861749104112864577562977084730944805999040005273725880396157927984382251973958702116959023396567371259846869582156032980059777106673714804771611048755049130172922760810829678898156214772348429338840692438915729820964214746763084216285266541385519842071544046042602059385406933989818890968495351523593837365637275479218623626483767189275219529253342129520549442504677244021761441306312176368066300396521173959837312234282536937038350809547865768268518926851946286980604605168697841039559050965845100462685258008207192698821556153285819428638391727761753369688512367973829824565889532093992313167218705353116919957846553780571614349588947255012317395677202961397135080446629454029619453249141280574257327728299013897545989419113294045672240580114974475706349043759519973439032673051003443165283673485894819472507081590145706946576854916975135785208994964135610328410676684110001635197226128142968417469988299259170589333970844438222106667645117740751610619401109379301526052499316756522196857569584905265883177961524130747662216556929401799137659285191943299275127905275604009446138462462291437286771824584403033658289119745212981430130134327715212509672577977380625168567076977866547111201476047848253854903145973918052268528099221103210448773628949516610720255654937512274382467774526678223940819813734908067578686160460806726685165028894261389261720960740624295885398886626640551986799682387542965515450538214882941502073606540486954667493703092079261331054813137537420413080640271552249898334155574943485737771672444983773794191096173531626954039808447743877862749357520507886055284701877967794455743698257694030687521311976112700426737860333760579004740991506279840325461738132650841599004415102679623459253045812047676913488022510019051020000055783683911268673225969989840127000388325409653940050997713524129717768044229154398204295185582144188584900057263508129777063298813040389814176126854791538465059194203048233797790798656533302454042976983063890141018329517)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3050424500902124420003460683318,35274444571820121527879,58490900147502390790198005455852803658,170161143768255052534732516515558233778,3367345621852282965716307154611,170161873984538946456008863840242538165,3723869934872273547238477403831,93182014847413144921163486931193732866695278466765,3477198972749027022,102822352592,696982703330798934589699265315005591983826,305892768649057682793666260,3367308141019678125708655859413,114096772829,5174360963117194696409208404110017364249679583,6204251408000324397798831262993094042811544574174115501825,864220971407107,6204251407998584770893291881602576378952472715819616147253,3729330174547203894,50825227534339022842177358432168977319920352420549851291162465,225993748123297664182642430146966591341,4269801720039970671,4558164054496515952,20771653705711036570010122649638772,23041728506159402222755218484402037,170161387157184811581522937942889994102,4486062439458412407,124239058510516860380880824730073782410013984823162,3477132993998296955,23041728497696921485452814261458812,305894982114204948635260888,4209277832177764939280869234650,1875130786903619841716957401295592968343304574315535275459295590467712162017875967]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 6437130854402284245577160110053717557277665896621041512517720204862269872921374669685425613217935789035701402394310582806712896573354195907074432620756510661748671657531425019965641686709034978815063551831828211115845783040816743251131661331747539736413159034106217012916540055213068245647064791174735210711965352278172568730376179346719356939110467436451744211900788736654163872696133472138002231126635930760623158305377417564515457809628750526198763327905993210736099387140312756532359327202523782550764395859133912552259052530243311040683060902171487699603038550619194868133331381775120721525490053445856773878920394730593749801456807049091504958094207397773301199218374642678205311395595535962609253258156108432915356121674759499402144489797170343758125571564448957587580330710833345676401139890452774281297351036263258028822287126852299119080800045410311352093418720892748083363142744254207836928552481149848283701721518320269279698503827757006728888670195842845952287136158735543092648343531345446701969619842762206343668203816538177563211589822443372156385372257655484049182561375239436789365997938331355595934495967346916716036355070118243002059444016374309696663786863150066610566274282046404765135830676405840705763181949506217497240855699211053792006822888968008272724377790045216093783125673953860384952532639366283550716020998294909701167817726552882754206134420290418382303002899468511914250604971164653893343012702440023825710197587081546342799873523654216512326415042784989335983332760435721000550409587299348394752049281830270267116440191366791153673922617765816993244116757952361039032327682301555451312285826233568095351948088454752922063810693767117163261659549491633299589988570702259186929306496879801024083471369708831482334096882115228887497467749468098655167760678448873396054326243846238680108952739740006997716021952802867440438423237396099922833899668717473352230539334694513221322300023690229487634906113878426537457923392967492446627209415535923916606437301219446910527552381307937158798262510980644949942271128668384733775892015367602974787201762841128563300924797540728283861180244854284869293364534510829393413767253392651097974932505378620645921622907931763219848663019589052455772211510331629853152477144185640447992998730225258822009904057027436297729310700418641149412152897061350348976428902904104845465503473034237129569979818239789822586590968424079940759626685367473996409933770797941441187514065127748480946391405758302667924189255985457493569382035881305282491621065691083495680892782212261123872188447914767362338618037423109440555157557141130898615044862266919225635664938580754627407112572850305779795020594069343071333847925427118403646282855326571120600652436120841544372460844560926719594422103943371279522058805665267484524659559235582523797925453550027474373652600622306770182746490267849259847433955333150421935797762900639441352201951126287534063666348656)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [20771653708129330787032541903132683,500954137036009880975372828121846432438307,22717170354137377278219939782105218,186110175648617515027247286822346823814,4053664119340865705,27666325922917665504982516741216430,696978715322035523773821349377396588550337,115706861762,3050424506805154581182138685635,3050424501049752422387882268868,23041728497696921431400822639990981,84415795329816962539971963397509618070,757354908202952224595295656073770673923573875884267945,3603101826064488874,2535609513438380744113234319790,35274372424054317783471,35274372443847674567088,4053593748449204661,115707779510,82218789905788782762706350968488053650607573998011,1377623212498373719080254356883194757388738,4100168644276659283843026131396,28558900489821458297999880411322821,5397422866262004092265109251983708565042502086,85080409446566175637804836508893452743,4594223630059444681,4288379048182891878979671693770,421299992220591011485236829234532398539278336621009719819196275147,27747218134252147841485,3387150244924393752633693903311,308311653612226236653705680,19797890041791246993900453969009107,160190229839751598514042918786382633431,25962910554358576839112192779360729,30506972598331164416485735612029405,2079954478262363281442927647198,3723877190198438995841274091999,261155133526670056931203552,3733781919438559667073520114145,4107742508908583396,3724019856431787386989279189479,29856974738307892383735692444309992,3477168185889266153,231610794682349818037769685699527343448030095610132338689444458125773098555897,696978715322273208257674775554433288542719]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 9122954041855290304833918729453681371792282863599331580438825073635920917298371520676281843993927441508804142646861477719778630552693245484196392147204626340867821426015238593065484569527543677094058318937041853450705266372688153138691749908145510419452485501185213484151404296480907258388515060438512721002190217640513335804983287461845337958394452720497958888788526289561840487739877918249361850449683585886592579555631756719480688993246171797612775309545860045817121255976772391930031652399304988972858991750286481935512610047502994237621016085879038673169715012402406856043753919634621897935935624767079344194133368621909477525640062036036545399239869699913987832269564719258613939321419983862288548272141155370657880649258588459919257588602237366777249419033202486930421461169540987752811182564442952486735685454234622516904258257698915746397237916726308602667597881131321360733195697816523302226861451875763731199465067660378494498436355915567126914332519260639981833959724071720450382406233823914393342208859774000494978743883649492220055351844157467495874055229831996171534383685720550066111432702891952697309152646712732535680595901087843499104795063756845606156415588780021672783687384482262759150428217027688330533437938085559889412886912493734747281270163478274190295470210765171955738965486737267831441359156340793747246305929115927556971938160176124192199464808564785665076053557228961400053503090063214851794355150631732622645237580355009488651274928029732000962271722393835098309122591225463072184963091830748721628942119488071470033214449275210962776770018665950950151424488284018790558745254021708417092887295753281185185817867924253050189768106334330426288807909807346849002786841266395387350228876923832803299582877198503435762367826403176928329383121171087612166442018144464406077677371441968517333028248014593894676794839549432557204003805260715277727340290639759739327285216494871135199429983356398358326356929107397829300258323139267410887499969750897441638670897879122282617503494196601157090159984609147563874792516493198403635018831247960681787961585932326342070357928594537580065572158806226002202572201495331251986611829062384947961402902177040769302641279647566806588694181899116148609836991682391656882130883115460305729860183944557903580684181431105062447088464665468907283148660265205026804315126941617296536782972968249119339242873112638484612179826213921178812090294346647046380148289379290999265809773496854602149589336987416498272656332035050844287400309292005050960638517822188502699210505623970975173589860015228458968786570327404960367169376897512032988086429623840639703944768746128813440097225737317432073283162305404735044800485584789145633795693044455422346821894345363600465913712764866115973318433391724563132091846006273417888912295051675369245911017232423050259775798946719356808080975043057632468851461733523210276230413100863448569237578582712379887917661540486408070404004704547991583836475133)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3773392363734387113647961414304,696981374102783347463882910898697907346083,658863766020897815031130392129531162434346,658863765777508899787310347042164147002155,1039985999877741791892963601987719406656303,10928590305379361220164624452521489271962311590,14273571376848674254494366700456365537994120109,733405280872342854670599199619337377522549918442298367]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 9184205447980165336253102000482503806407468899234714429482047422018242207670903915243426636160204558416764269601618494559162968733400052335458254644701463670467843434962230615161979646844860072199300301534191657270823132449842066813623680502703864242014797808891630694930157841404946609344898114193952042589778175083645738191201041883975419961516517978198123852042866055651678626792724870998242361323456835003694918159580461543417158449396605089363258968997480347907496919539573767353123640305609972162993986587058144230227023518951597443959395556151888608986686145652700112678941248915474525306044152666987702750073539215285362549511999621703082554874627468553238707422046056539662885565179514253584250225050778831141011426197643984413874757786778236868898966375522377392317636657995941712710978672574757886887239186510144376453521138684925650532546650570714121079699521399564010812740021403562712760936143741999388204158659574672476403572362297103869026128892007359007217128519140118106541286833954248028647556065790047115547368289701604107003627338564836790921700903029204183762830579379550599475074189981165237842478378693147495257928077133513437534345758868594850992160317516023579854654717589785934721091993475914738110290347811484753558198574726903106527686354216421720100402113353525126916867187800947341257152911241001051232158887168122505156161585653132800001751039372339770644013648813353450420687058449097020557298632351136701106435042573163424156428305932401377579881912307105561858171707408113224962767543095585639771244474966038817139159820138627011386038879492099615269053284115118249781753764661549777551946105093862393270517454996069960726999359942215271868261200691784577156210272857916095497576497595756521387756305543725063402631654266943833913197024076668299833103187979734903544278197341338569206712804182980275334529303486015488246654437081789240154077596475690799849959548541440997703853629830589559805270301064267421797342583206088153818195505568870486288429791215209938781001480553265717384214106145890273554783228005451172194599966118934017326498322496542016746155700153762040977130909445688714987690957044215052400669520946544083844727161109268824258295993329797660288796497950536599962262052864538256087260735170444386683093704079930688242316350963220170556678375626056356566223045445254829156072416400793360301754997913354552547839680086712037087306573583129422298336902984528486320701328072588047465631405857710304895595703844897709455099988579365500646484000792598327777592305919125740222400930871231643971219604012624524579877176352757320067936027707740923949214188563917863027807502906515296142121381626130813808403889334503802007787239566344532661855590369268685819412785754123384831190768372127980762125538765762609768)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3050428136091370625695794994198,77831608506921116541696118548624475104792832285732,85080409446555289696609179166680161317,696981374021653717518251031100181190548553,2535609509748563508813944888394,126951659389628234818737558537022479435,4594166460012502092,85080734133502651802055275002784914510,5709649635920062280552764076766525960737659988,1334056433761148598218149854928441644522674,120903798879048162997312694,85080409327713050205361769213288127673,2535609513880561791650951240893,2535609513438380735317409569985,11374757678449827597987995187293903152835632387,265995560126508718927519097,11374757676455985554751913081921034207328378298,169497097697633707674127224990917893566,11374757676455985594521949016410447140518534596,295012731618618159744032199,19797969284462345950088678071246280,766340949771435596580784974284620584898341473725881812,15543241093600097225668739019850938419856751427879506419634871826297336958756712193496,51227354433116865446748268216958638260002576971085715750919650,28162535929707207347087712266825983594067404197679949310165288360394792447]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 41653927874099565548744368837654906083579984768477989709149296255986885263414513272748053510951657329842259905668193717378938825012735089460604722815698569538471838775925911328357118440823448709681151148461704606528432797177799912399803608966503748260259722532880703871663089450993619992484136484657053313536003131517519185523790479854160125493083845415671162245510822841837625578743420802487482532374641614263763816683995642649575096099848532940709236040764631452767744245217737048378710190957683245113657284412400636574585499813818179114975251621468260763791130979191345726284077391145351916462054003635270207828230466074658292370335021756566918473960368793841284153533381001536703707767240378689662666416077185869737112409340012587457546972732819302693441991878705849392906522514522182518901987128627944431839455639430710599334821967062672411603845924196398106978917618015795767435407399361264116432434390699725534426143111549415463774269514475778348159584618717964148633734662208154085616269457911575896927949637494361215829672590595330788334355729895686142518357368175857523356716895121348690289821943429964853316449153995767398835585541347568062993343511104598427881736990410532222028709217701794706006961694564014612353902240837099383875859722659854726949937985929562289551730596868361696209072794655178623324665132539065573357231893521144439835760342392523927255350584184981952488503753547004424617022157795267599397241831344926545205238409939605116510751083072337953739855080237857561157292027547275574298955140512175400518613639318159834563548237851582352352881011286640423582001229458739420913620004983303959774365371639886114212866384689166146400605874787038832088091427254329704073648310970606873998527388831089638869412961949189379026177615115556306718366253831419917005872216587162536587292934497550061923789637033134630722382425911112820565156275736975167254707326532427156851068802831842579854022368105817788997001439563125380456353122449254663619341615936614282400977297651212601015978458313138221658979183560661711876558271990397887806786903942946340620048809902688261762624966771985857129722933361025386001074890650143544079325053326868062709852973204443878140389298665914345658668689476607233017819224054490845603707252144988991909527068749129147274126273551708618339489152866328348583087822040217427713692924822860449381674433120962735460548976412920292855176276158147024550452501312206898076652944881564368920370966441503213915208107377280817637306872574735613521962983614755028177290439908559925701459340280464526988280276701375822744086396733197049822467389928584972693529559995349759494897714157683170567984074203937159409732537639775687431904426695013397640132843415892592253848582355460876438930905454885223773210809904056879878322961571900115521185903880307589367751005913081895198717)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [24340010744287881665600222415855173,763347065094763337291902790006779676083360222006845134,2535607095586705459666366144208,19473341764272217500552294321594071,2535609513881156660471224082142,305891440393341992135466726,231612341010530832865175507754870647060679151585072222033839303925773217144831]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 416349633445807270941702625683337761153919247505582530290987640054964312312192030816279899686881414338340533948128281795380202741792640588532222943510097986900132280977989714781770798193581844820539689865065742818180729974778966555646656910291232093923714672489966576945676771037520567593900038311448803094320297938725779046873099742275733149127688825063316176625354996396437776881755035891437755927562391789061207576342200415685641025451573451181490661689148296915994494926921349546918614723874570274615450193335133552583957041316116781075902348798228985041105133664924472252550491775975386681876784289305218101938389618568471431720677319103060727312085996391971147681678375712921473011077274978349520264394873456809709955098181932089745288982422484034387737816764221029678895820084362175913076738866377799014126027472993158680931345971014784574946594076201675852066315548466120744433905027342951364887637183606715527491625352706205406671544136308791375000538768924971815470219597043005983711523560870196931733706971794260686850869350564106909244169189410588671215177048408101075713625642805583965532615909942843585135140352618855845584295734130105586928973385520091023009189776575771870578420826158846483293925620678677651594564613897161078331775007550455040807931854789577605279723595112641964724912390082204420115016878838518885694858973925608848820421369576305172268022197476514378959180099787787812933377898817403103099640821550699361519625138911836014540922125056492671179485965095584379444233940639058272168874706060472240740916886337557361780356509392266819775856191331421325091497199109337283754478657196386831821232336038173061984840769314620079865282322924513165370669766058658921908242009550363470327695834628124706432733742455402698415105687326005821585428053142265318817952075672199717295417739493800902257937883948115748951359838854572251904335633094557433458795730442465435564713111009482169226207388096991125605866848647830708001965510739484739776333844227041069663131393595877464188163427031603989754115116519708303036893741594429378111954204004588736247259098318212145909669637651331453941595327637322524917429195873479694935086270774697662135666029119889085700696786198572644830255453546427028772049953561435027291853524435371648924777908150185086780865469009029037090602864345489529123087912425823498529429332670400154363250833017200090341750943585167857492846234125935290159334294924666927628773969912877201076923600137188300750902729501360348789050628954406746594628629008159747031522973646587106519394361113006002110690652474598839011449095234104820891274454571594232891311300334465359683698524626346021929862276913372042143850864826519252473392111337722446191788859151336767001603989802098425473082473178570106092863128876151914103542412510013749077349741633512)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [35274444560822589333512,3723878398533872664346716020861,309520579431803472500269183,169497097677846010301360746454853230738,3260969004756770965,2416681425749423072238327734427,37635663806857926156468,37635807867068273139893,20771713134083672740419935598289152,1393966071762383533127007692584784856621316,93182014782075602696765477295749255981172920262961,28272990831202523395643008119694970370144997472317084923264698357191123277,261158970827684766871888208,2228553225847193157073919123794,4697656361980558242276180109971883356403158394423474846240258127387671963656594308073565109482378757808169316,5517630535910651772382718169798828264805483869811661250934,28272990831202523395654980741108012385329999606450492074643917850635248022,261154690570570116933525912,252570844993723508733944868938359677339,16772022499487229543104469770582475816322146718,10142403239017879329867730445279649,20771713135295107641551540827726245,16771837385879624552580341709830894660703003046,1529994602086104729265390968916284338381228,419648862546069120230441587213652491036412899394742974181007991220,15543241085455704929097050823159156451238493730784856771675835469618401582552311308749,3437763481979703462419150249545684813787969527688100589240585466782162,149555675350133316065521379372937683417,573444380124600236901774493218389147289669444984017999349627860345418511669725964958768044590170033201663]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2932819678466004388262173282465280374692526272633996690029973517909253374988975623629986131537761714767449445269736633520990406239056283579199667790233196347789204229046132132810357333162199803518034407490584904006431074427565224353375030062915555981320509607826659080746709540538990345899027621430874580049387069492285351953347400921985166305111007839197559894588199711569327605767815652015020432171357945283097824848072821575342363871617171249133375715302003820093801702122918523987515658921911393598691225013174322891587946300048066693327250903411348983385188485014755400430200575681238550007375095535033938668604128320113265604032950675709048192888625494664585319803725448181209101651824518236826228418690394483651532125493537432194053367439542659827181427181055683483495717851170165623711997894883617954843533545305096087486419858814747915231648195046914028687897980845737729176879611289530602542712625303922830293922173170059694217673548883048480101281575277181516927282077788982215090270608513145273852915628154893153499657225330944639675291372211021609964603917406183957372911689684654328586564995499178397908735355840468712655327974452115757421779880441543527502370736186601057874812833390555568714740430702460509297104986628614318684328736071986566478681398409979073509736881249930391172855020366240893643839655719121318951514357790888002102970475723808134382453610982849074172500695361332455694489805471959800649909084355687466132324921079247469520198849071567963047271422602062333599398267630523503219514757387067360313254929679026511772200476705665952179938881171634837204386779290455045723048352077023426051057784670486477404529697571453936842635105313386132915883535827284763612802709323756013292204736317276044024913261912987748308028845015270680556108819982818594794037619724030012399315974183605004282319783693114715466718759635232445454688450051379954055094106343855904310610108846382331651175931040513362460217740607936004688424199795154880718194918208568510224544152702165342363618974689922396076126123298868181515658286389286833278087285908050507720525679820430370481578223482038605948415395642261665100041387076032821282804150207182812102310808680214883478467399469511916109427030900257778723447660024220799277074194599540595095229681138431154273259097278785600380590730315181151165886356954257134816771495429006064330579058134697401756236914565863553283602595735009592226001471661352915287237551062044523108426917875897247071907074513776760982693999875611794922085028014514452413854408013962623233125289431632065152949515303674792366051824760570808176061464695596312775195747022240196850182187414114989231176762166744379589033932054889392504888295105693839862832388160315289636855726549689699793836446762461689930568760647558823104043397624031203661474954313683179352672748787790478805326907273320075261)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [275160580959274943604685319674408870415,75532365945244764035914372013411474915917999522103336475992604,1897368294466232289690327232836185292318052806875200644524210712476354454886162984,51428270728506546939852306854349668968543477278691306624623265,6277865079894995139247287683825153336544992971304830935745,4053593748449206978,20771713129248412454085742837113540,2525686645587860659281306329799,2525686645587860679074663113416,3693384937730351817,1393966071437825365387176421834016080831206,308311358410295443220341537,27585225991437814761618774327337763,170161873994446093104884662605880501032,4594166460012503865,35569538438201992586150,37635880019229707379644,3333000207026234306,2535609513290770745133011084227,295011697790203145453446086,20771713126829232270789476226212811,3763492480381300689676313404364,20771713134085296324112199046669264,51226667791268203153130080552986415657370284092928899312034772,4594197233455866837,20771713134087657903736380098126807,309522645683371894986712035,2594233920774251492,696981371668616879535610481117577068815340,4120019209924458653791001519085,51428270728506546939852247038521931371386321269418672587121647,20771713129248412345909183505015794,11419370059213399892184681947863272733923812348,8544987155879992859042773750676804672680625638913755035102092495738669281941490163578114092671999]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 124812394356820094255719047984931386392715686603284551628231555783255184948453015661833059910921135202047427604338041557328078226657618899401908155390994152537527179980638811000121406276359508027443202020532182858460657371307928335385967709972441355694626443917647592814686411820582204269622229613229484986039116629576781401155580428285883614853079131736689799335661820255114935739072707199802535214728124177417125408743989224648821455683584080889652523397342170128630326109581451326601032368595324393225529455296631017917525936535080094150105273682179693197421142403286802116654760120921102101221303300679618411053726587281977387375431511014220284293121343942267740020323857953132329088152027042298279639810231452092872314563932733187333288013215808794585654508009770589496038309663756035677956384046079124623678435077484184411163585804944048555674120134410394459822989669542194530267531188569950810880981967739274772259735206850122508452675315906467392538904635081104213149469047268783507237754020491663193637063404947022564312986738310114767252547493924663561385550858929522879770024587408322828191478067598596811207340679032223920996483127084937755214715815457720751603133720273091147752116583271609253521421237915493876862366403522334992834899453587202444963227555936193446334744435032292321997096864777495119405451261112174140735480028907674824113256504914405448909566972315386500713896356718012196875845969999873292074465120692490288227903887160519038287290025289337797940326372958605215411829870200775804902977310970016122806727861364529835061028326391796043790807719164523896873021543627893354753688598338588600039977876528508734544202353996363941467570496335849702725777396569487434185127250467599902811376791860706250083222807263752692501788710325869404234878548742155391437523790555248495450625488580315676413412229432830740149566627799238832548770447598682348168001308660310115100115979773677443096529093090898734534982883117727552744977633479511469987434762827497641905092858716333174576181410963035987363138569245063664440312641656519138465306556028791973172636741520862815526643056138363726741761640765356750201647392590327393880131674102202574926051159440632075115343318730354316701073730987831977382789837469398685369281920562109876461249132239924571764864587208880807424342668884863073972056303195077982763182004776475274660542713084176758766681111030891238121348061817688960720639707276632681631284406109524350898873056552688306777846164560947134601403593036422525609515739025648622094074274444117258654931747111424216204986532655387448569503566394998168526902876394199652600550426224930030369393407676840814276938052086985002970061448276180880718644015554296957976750370829470131551354997898208092184664801361350546858315878558157962692869043763844919286934137102414583198919118419831968970258507362680460594249024144206175978804687746421462964958545844384)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [295011108016880720856884238,295010370147117771401077865,2535609512847940792173610345580,250569863037253999955964889059222496466,3773381483992360453135567299829,51428270728506546939852304195893677398711731471077186063934790,309520136169443359844509008,4594166460012504401,51428270728506546939852308848191662645917286634401897045140873,1897368296895957057970681104642889611562369262381595431371424532143699373237052841,1125515574058346063087565289968479732386460150674498992,3333061792829810097,6277865079894995139247287602764854073019141612483558122942,1897368296564417108894681572548821493280427728346172897654201453744678736795379193,421294969926138634550513902427472300870139445531841813364341155327]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 269698501463843522357446209729596416992464634526391681415649000799061280394289687180877351592243250651056474532462351406115853302764651074132420576983320451706904232494904502178755975061669520600496119064233490737045366280797232777006300756141867399048058445066472460021770354181790355668984626628791159349582293871105339787408256072135686320893188795180656179157395406738893587580929211595129701229742469520146445011617557168738079054932262713303095940823296779950325734706999541456041981190921808464318254224390916249914167945904274978232443720107010068475127842003451508876871143275815493107561105068934261886958224188170062613269400443853145250367852714623454106693857799965111121676568691791177632491599441435717938655666809518225046818844503583488317491112307708927328456298580554387043138378867422222319604019410511996764303387997346852740327286718463532669879598756184926209698897478292928971264287793718410429777510566826748817196844599437511259485934643730931736044369356808371344739217331320259366417360766546813504555506834155560539004860679374045498869575589770622565800673256677385389305359555540909986059952647419784308390878802895830569185281460976267988617241066276728270707081984324908187483463069183109834434742660980735031502670143218966932436047073785027200267550365720269990770333994416543999246039125686058977017699733518055565766736441800504882309744140649557605523434481632887327236762232070913355981422541039542893077359098134881349232523150768875370399310875244659396971038480144552576961813320776777683676830927622015675568518919071623216749591402264538609007062351712119975292758000866705298519720773893879214574442212925105833765497635110740067905482246830321438928708764109974200979838616221289666664861226451236012754463956278466325269296333138815228594373563778130828029251161789406296176241234602162963180055715754402697509016909332530145237417827868631807230427040179394069667255022272759739784115744719732742241485196577098626016490395466601398554934059517218814318203259715099713613688457256995066861237824310371726810531353493047650214679091240575371762564344934264631111534973488875615142094411150961768652324313616438946982431799308513407398807457795377810892173008814836498921034232863044529665035810933924738495799189405014603557587874954408763624625187701787031393887593823907896144662201835086353824358351499573444242024395914055868673788611296713302131595552902685696647230725518177168893771717660275752861206194150460845241668987824101516420215942891186129548792925846639699160535274147421623502480009578019642710274821968372204896531065955131531496438271260311825453355056927199061104214320070064156082384022900898351992281485298132646895066703437677477068880355014979370893421264895594296375959880741171966236413400286899149579903472441988953194009431855976295305444)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [6277865079163396843243682499819564444101960772652062582320,37635699906023689299512,3387244546008696476932430702199,6277865072220862521832580435518326838533888566148740261766,3451292826275394037224151422769116696070312783762836622502057986598860,28883300214535773545686455465158610,275160580959274942571667651546674276308,3367337157157936372267916503008,3525801946881099906468215400418,3644784443315543669867396900840,8042910785271527951138697206226613798312846347565571549165,1897368297227267842562090015212200282032882326509421049685698953097618736349554687]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 553663564224087549885425584268139515221011991218020760546878151761135112440302727286782516775649832211126151615704920083908966835315051595596471744233532077715802924541248824362560849215862404225746412686860451360674183283185476621040233040624596707207575811621180304174712224362061835626991080643009062865880895663349336461953116912163703613231816984341553589191057457692384288650392338654688070650391595522277032528914037670310225368916730013722186830307162730030090453715179377735011033092289333156806248076819330631619132578161338670436958574095793787995584264408821495814679449791509989189081153004459519843676373507191744908705065001928325654245434393176887871039058836967872479897884496938594468935976620490409316971783488002914926582074808674387257785672117883899430714820669541461484307899228217911588360988665078164643619095393879120883902086492541950041885752823358020802848341761459205401821807973723751716169175484416973534539644416349519006753503998136432566657842165936846033302174051783633954340748044165165476154786621225249592920386941562664525030751495390977823755342126392381923359584639639604847897011166002388686411294897045042421342670536667330557280543402410918529438957737665854662068440493224988655250109209739973764907799493533993048989537695588927722586084465992944956169885849748859378546118126539254431334697058811733107724813287018619042430989816139197196588540843225940138765373634490679432896322041559012527611521229714713325733607567792939649934390563235460315652099111757885654709720077987143829586134999150151838663713611815694215410509640704283367075191626779497588949382840217765098757310017226916592141103150642369340412809845815888314486225358493494088115837985019645043752794862057479090445907569472340125296135897212127441423138072685218069912665714537370695617287484887313758850977694526164643951446191534622630046767806740687122841475979980607314068035657473543045578923354387967729615189810144903996922239892683599297838292921120351460457869603981151846289386695868308775479957252696264125162178883577662060109515980585155521198726014368549680492409584982881707990777003534548850511028778980901838265398227568085078194689103606288108537415806424199874527997195201698007881991808053192778440062797590879742370428813019142302723425123449041512798067113020205664038784122851554852810515431693757470141514336931159018512187544107610320864747451761268858091788333168427450275116791903522078219095266588454572688213912099465871357556390694509030264610638864345225358144912789815683078457669737858406104998249657061700008659233654591032095504885679489671258622197592224027005095194617366931097623171663515909666290294209643543274923793458959130267288212081716212511465183458903929192067382277229204215676301659517514324506127153282537685563450996499090356133210598227252887748)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3763488852275532122107911186490,309521760077484973330573402,766340951198835757052582818568720917007887591690578077,45720201157195144135992881919312147255671183087293840885209207271955736740,3723874771756359777260442232998,26505739321147592126867873604865463197382476892064622119819112868800735413,19797929666752393258261807511513274,51628402302366569274320164738271330354300128448269944821229763,673538883778155733933437276586771028418638167701104942,295012141214655439283824950,295012731618552189046368580,26713858069393739000138,41967579004537288991093751526395426985440304273482931533748756523844905304,696981374021653712680776631060791145671002,327693661153726,51226986598269193394595758188814083284762289491149421160540657,3723878398533872701730917689842,310731571052305466444655092,16950417572040057576764418966409451353522678263,3621195402294602233,4100212171066924089264503106043,49017299560060889994542113256699334012926406942245277031868927]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 10095312028607919368599047470544001482569194162365853145804986967221953540568178841902528721169011692855724219725528086317970531395879120475757820845836321077731349228675673674896845520026188907536636224879010822786563915289349926321690773748023275911754226666095902074927344117841042612137696820261543917444537289057930598450707625597123981675828472130733484856055570498116027647096557643026539841998903687304282112218978445061195959005125642631459191649752992822037729362201361641098477016273800161221856575943876537589358782465142675613076356358850596302014346914652146705437507796264505558307286653149197565718745586667781540502102989455617544038989976160094509957536407566523790711354365766072617617226020077105212873533931157957021288619366353048959753360598373384899595743341704752993881561657112282420942889069873829360315093114412581199463546049690704500041916002391328654278471486395213143846348604538198188220105779720243150303033621666582455384528705722735482376382010964008136101914243024137051180609870718174421800702273153402092483691302403031542633760946947893070008774485592500618001718316496064344884188029918028960313523003793471200483595739211554855826596508958394771866718081039081053845318110373967944950807400334701034998702140199031537599383076526360837700336441729802965363734414400448608739601773150639974079372594285388009656331965265137684805078261421161404612023292819395411070916519032379761597148294940753469925031574670241612475703142157494679538953315358985249390816169893587355207934434045791204864990518234642768955561808603025067984017089603429781252104689312485748061322914715654852278378185772597783390255657380867421263180558009446938102889782348469449684796563508738559155207026711967836691812701039814506212385634136191195152814619653321395757940965286092649660659839239209788139482090220065141612137847536608060604416506339794703232466955630999065327519711238218845874834690315229254248454922206986817593370819216400803963594845367240790763508771943785778674032819109397811362952929836919341084476417993655022446059793964530073076221680696388592407590825068513198428556294097840727550906695780459562490425210952374156234801528957917962576606379677077923274468192077015400983979179000285165957508479244833660120765252698999043887806277184125167888037049847247245025157912099290571152102544858375382964751055039450639416254795596025486571220201937900994101076090357578240507005777610569463098253043879162137056582795578066193816331329837632490786872216002288812343465685565562223314426887841200029974040012028138483869790101408823630882522745572051180554561554220020892366455729832921506084369509130741685441353402459545004070582105722429827594757864253078515972147713545974705496842885807871290504089742318038111145984001751685796804573183259650479611366652561986126628848606353666234160010796982)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [80757600544274061323891967377606375058472657889809,327668424518272,2684411477176920706,261151591571659518334741130,29856974738309073029393002677152440,538787542870748,6253294262484032396801240013282969148905599546781911067423,232516193536880036401457301504220524529160931365915848738131453165871693671205,220755175847961727740733964694410057280901916684175863458050400337936736168779,6253294259926002987369554423634936882757338328643582929791,3437784875346925586402724272406986907123162786376627774830937809726366,3763492480381300654490599140255,3437784875346925601369597164903430966717548237015903108372428999207862,36602664210315654474680,281711595204945775912856507,3343428354628024611539916685723675963668017595711370453584730889399258,464243218230361725312636267666285017795741183189831169120633611482062781168524277219760715332941430664503425416211455]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 246259403567714158004302061905324133980922052425400341065491094043916551492083945062498338095814877216320973275176667538899016261821776393158540834590559252716467523817878797973574323348615577848895302318109677779214435661896492880750426330839345398563705513767031213807023677673201150921168287889855839235809591393540716832825735779681382029525156705685697626884151033409679847748497652889877860503657103700161871102551626915702494303090401941426261609422295082552008956567925968411571689989179323801531616501259982075872280432250380804294963207104996806043491845406236796354828244975656481658647853483868123692658556431028656588651055260274874405978038472372758519545505996886009709483970368924644474487807222224189426749051018268251340632290579906598250297269162149328422062442331110305357699985664078432298512149946364502151430399753645233289309368813378873622503304590734245344898704662457554325198697942634482596351432225086957983497631247979424560082979453764805252077203347155269927216991187677607292166849348814265087424963180686187230495854925908102943044648678155793505708525463790632755810652793869722051122183028457594508476131364353823212861507519964728028410609938189921503317044885949749627956085738676417543076112452852752522671726901337611247396220798430939783760847912715474470409305208144140522804782683843143133194822772009258305722079650153533438430050671855984304073023070725868113193301907942777784017591446140834777425813728177084256446375945960124573323789820044646670287583962224243844889917281261469543138323822626694654254803646250012917122436738773649917335807045556792910186914829034700957356216723783582167767101917480583901472002521318924810414159015233196675262506159414002360169200982879231275574169496280598705750277115856251372148583884685239613986717109693278461402105662322482476220323909959440977147284385802862035663056432959169822368798810608996158142648215143753006057738582528865532652746525123107596939707072645946070007922211141599593780093654295329020376210242658277770164173835050852980965553607967146793085270252760785112315198249881691753859537877332885532308855553509030799019592860739295675630879003505180156356559084194353696062871121220288785093707028170187944512919496919975795574040506299792402351326488195028412335512504907982584441278260280258441734233445612766078294683696698785364215317217742628286761986666166892833063117186067577439575613020100220837257287880263127055026363749109199230062682419658351061749753258165595606423442788533675372573388847700154987750926549624118294683116218525003883581987460410742889481853637063523585704331442310266096973897569652533191933675807700487850007761921873016336035468921728999464563959597916291862950509280087610758698894427921924509588915037635436888411678430687743024848497574780756820079623156665984)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3050424501049752422387882273848,3763492480381300654490599140511,85080734133488141592878647091749596374,34831632655246777527576,25962752021863400093072132722437403,25962752079892577376412467714370844,332092512808230,433248119991591,9500928772817519109058698538210429056945401142,10385792154261403776670171677896053,19797969280835569518417393873235320,232516966694255242528996583676712170781333647404916005512742488790883948670463]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 93166755628361669410642149310245088124457721313204033599953009319058206079956188414437844957469933331659232525126170469961263272277898659726510837166287658873167429643259773384755021333566260221502156509448511851518794237635967086696319869693767797192773185897391673397404381992295352588478026139238078555128672195251728262299074444319660179009288994460728481894958695535824612527050805682451747557449169812221848675239639176424759758303785752964955374800309416256142920046668761302572519345743076225565648242901642169412233049660692033356938597427905023238757648937589438081777475990925219795774491581897379464905558553726340362162945251421748975700649654194455135337090503336065934338511772365096574778690918778173945694587236696487851684720576123462060401620359116407385337828541054372553545702270375373534270511954036793907719665466586770494261544202562136528132077645737555372291836896353576785165429382972864272015204539748969962477863160632763511481963560532227351934489906640292699369439500832064819700306182998204918243621310541643488423855807411510324569918265710917807411257838822518380690027793496573692896331598221941476966433000510445598102531658553048764161867580895115322889459211671213586532231297950230519422686528880175973020843369894655766737150322136641568317918137298883346023170278451467471208497369301006925338590673118256974764377138734138086418953060194426858189696488054870897212393532746608556713652610837790130891983525757977412717259908258276228866175395216105909331268359758838833375470991382420066830772566452199015468879555266299271465043935800972470978682148548383648892485370107554146455877697878263551605637515051864956552167584311816328721417628575314850282014365000330377329725177288410712380354802992800391436993175887946475530759553923818911849031087130034849577415291939327581190993793618483425160289925138513234050598203750646012353373660612551771381770279971353500217994735175819893474988498932044970560345761601380298572947570820695067553900042305142307222906576337939784157887151198051929656004390484666886418280835033754757752785999130145906497866091937328509511270605780444752980072349131881835517722309314096090193968416507353621687592332331274305891976177683964409870583385103465827070243774921943763832226570944208806145759367884551513500819850919719641997524359326304599550377317605264932570606573761704135334790192051350058377062626770718520125667826682063111250823880407398682439567796597403732302153323597679413783378765562513150641072317447095701048989196633744384125915063970914318301025386612282322803488990385961669698734651461722800743608301979385520114991767138939381969850213304467709846846353612906599815475670356124739139387260460393978173346556410451130555772984386150941551514048104456108501676321330602181111371852023591069891651805659961)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [93180765891327873409304993566325198518030598778374,3723878398533872701730648796684,4594096082678394395,2416724952245188607386301279783,35569466310229545758337,763336834181872291789457872436669938287006950414462713,6253255347079533757105432910334796812949005858684808310534,19797870205722820133627166364708616,3549128999011888906,3693384937729830667,3549129003306856205,30108635455094245338895,3549129003307249425,3693384928871460627,538792912629525,538787543920407,464029343166232,309521022117658833593446169,538793987551002,4197618765568028445,4197618765567110944,3332927621004275489,3333035391398326051,3909388381899206436,3909388378676408102,32469800785501563268903,295010370038993982719668008,295010370147111172987039529,261158675986180504375537450,2436561007091605847881825431339,309521317409705596817256236,538793986895662,3549056431244455729,4269685152475918132,538792913153846,4269863279803903800,4269929250501570362,4269685155698978621,2416724942208124122881864773441,4197601170159841092,4197618762345885511,253900693057180352771141448,26861179837989486636876,340889142701901,393665700835150,464034445012815,280499716879306876570185555,3188794843964256085,4629973125887438680,3404994014357368667,4629964329794416478,4629973128034922336,2900529283439538019,2900529283439996774,4630107279459364711,2900458905568554857,3332927624225501035,3332804475701964652,3188689285478362990,3333066162691518320,3333066177724297074,3333066162690600820,3332927624226418551,3441027209422122872,4629977526081433467,2900458905568817021,2900529274312994688,4017487970315480963,3441091004450418564,2720464454055374727,4629977527156748170,4629977527157010316,4629977526083006351,4629977526082482066,4629977527155175317,4629977527156223896,4629977523933949850,4629977523934998428,543192570933149,543220756852638,4630243639841206175,222465965343991384744144800,261155133346521670568652705,261155133526670053709983650,295005647204031185825705891,295005647204097173703241636,27747218096864454389669,295005056800169633320152998,130083280787847178787715108692435880935307416842153,37783111678449780797354,309521317409705588227321771,229723652944902799149248428,309517479982482315373719469,309521907705524752689803182,309521907705524744099868591,309517775202462693835419568,309517775202445088764473265,309517775130387494726545330,37783219778036588031923,309521317301597208548683700,309521907741557939702280117,20771663611648759644268030440976311,309521907741557948292214712,309513052187373504032681913,309513052259448690256654266,309513052259448694551621563,309513052259431098070609852,309512757039468324679856061,4269898481625083838,4630186451814723519,3404994011135881153,3405128185109557186,3405128180814589891,212794558642941571084332996,251482546378114711788466117,268409573888082164520529862,268409573888073368427507655,262354761052225871796809676,34831632582670418063309,19797929663126354065530604550762447,30108635455098540699601,267204780931648221076172756,30108635455098540306390,552017923551191,552013628583896,552013628649433,4522100060757831642,552017923616731,285334240503034159461445596,4269929250501963741,4269929247278510047,4269929250499735521,4269929247280345059,516831403192292,4305958048057798630,4269658764196851689,4269863279804297195,4269685155697143789,4269845698623713262,4269924872050847727,4269863276582678513,4269863279802068979,4269863276580843509,4269924866682531830,286549955228785302861950969,286549955228758911361658876,4269828109657059325,2540322671741644799]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 7896934777075444923744569646408257018727369341944476703959095148435320366168850090056401943546315966504034586091334402438931746003769010577966115336519929153015414146186508388544847179934328767486395469159550614411931030679274844867719935886275320236778311647999391149373596738878957558230592287718571765381912795899040687777376662343020081830812835016817831590744708306999915123240279818851503668479510477054395002929469883013820775227933692776111328851905470466058121911195258695726393025876134401601178192450465759483737153498685611564601553204712043492480968022627174814965381529421604333740612533943614372639470145753774283283855994947324986258865306972993185426241281885853265855042381354218250563969203518703362512683228392634037661658418904600867216260704646890510421521667408383964820338130470165622094089943676892468512997920370429655205127995402290010442549845863288952565509294782165486131806126966005695391304825667437297728755059520899006929429571947644598636524148589551184832943212666135795435052147312028565649376691773478060563897184213842765763826403611778410261228583945597192203243808367672387627852050914989128979481910603971161785327258224732226041239089646611979115459777601989425074679384336700502202986252800716622072294248656575269358428871701844696012903218123903485289770707314209275398210932581498554836848929505123434193588085898446169247594688661578312804685674252299938462996265584752225500995881734128238822072408336301041691060300798856578867320601469620350827719240235794174342193167961388586112266851693873719407094784301323434175352176847378629180178362446722659626304699094245800153020001258172991040596703321246441543413724355717497944642669116688879567827863125534761535062953648018425371570026183926553050668018620223169813570618202810139595918714517155551692510371051058809734361716959652898285721947260150256584050367549686356989711828052764639715273030122172580645331226467191160269321115099501325944169779689007016450297757744042980197858602151237419344113360825167770548808373039201838465574349694149138017511388992480396836651335289890188630694540342063043722787431296167098269189103468563865463575477727274371720420877482793914789146907890589874528852356004299633319854908989461908323070394656749806140863708487153833777450456669240377187791221806602735523263722545265895389769983544381569964244864846034087130853408548006670873168886472094603530796799000129042791744040369776737823819863760762625474695302872304077958253550335537178106733088544546096018525573166900205198185391275623892401619073800362623125158661144893679125524598677071540633097323905158696432280905837375957377145964570635154778375666475899053698869242003634321832963778879253160688655243181175594625228667716961343612381716422005342433705499315071383298306434931704325711490181789582609946837014382747211781764992987126957368033441200537462680321058689086026431029910702751967321458159335958545911302405622124141789681893401348423827967278621322528848808756547302945343038671923841837362869289879327863063078589355147222768020642760997872341137119783224780479738392830705461626720595572843131624400799321537463808538494428824000037686582667182308829872334952218777253551316317389468969489172775457420951363050599960421508884950943039919222080367705802322630387229341584227586759592244748754849695774562765595719250565534733550042663355890881904671981932)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [3188794843963338753,2468265085219909635,3765255598414245894,3765220414042157064,1584734938414475596268090961931,2900529274312732686,3765255604856696849,24794892297952102756371,24794892297939217592341,24794892297952102494231,24795396701117885362201,24795396701117885100059,24795396701105000198173,223678138114639618760290336,223678138114762767283826723,281713661005989281802792998,280502669871779273676959783,309520136601859309996355624,251482546378114710714724393,280502669871783671723470890,3693261792426209323,30107626648762680127533,30107626648766975488047,223678138114762764062601266,280502669871783687829598259,280501489100014571170836532,481642737184821,3981663682461052983,3981663689977638969,3981663689977245755,3945494157615640637,481642735611966,4017692487531311168,4017692479478247490,2535564777426914143719394914371,268409573888082166668013636,268409573779986977370615877,285334240503047360043429958,285332469507516692287598663,227304030166014491901702216,281713661005971689616748619,281713661005989285024018510,4143749286165000272,4215875087505731665,4143764709393018962,288967807336567047101919316,214005550966207418919858263,33945342142012089970777,3134881389465743451,288967807336567059718844508,4215751927169658973,3711403721937432671,309520136673969689182351456,309520136673916904034283617,302267762383909433500446818,3711348761386594403,2900659047018475620,3152834207538491494,3729294959841914983,4017542958513336424,2416686261009979831313793167466,267204780931709796948553837,228505427822304281140047986,228496573277049315358847095,194651372802356177241944188,228505427714204695943622785,32173914188804359368837,19797870205722967851824703669186695,30506893262559937046592414670401673,262354761052225875018035342,262351219097215336421568659,538793986371732,4629973128036495511,3981454775251775642,538793985323163,262354761052225875019608224,32174922995128408387747,262354761052221473750298792,262354760872077488655478957,180149575989614603318112434,538792911581364,538783247904949,4630239227298984118,4414040056906133687,327677015371961,327677014454459,340888605831356,3981632903651668158,267204779508510738827096258,3981659301863239875,4630186459329999044,3981632903652061382,4017696910007611591,4017696894975226056,3981632896135475402,3981659311526523083,3909584125302157516,3981659315284619469,3909309213839208656,249912469606891006056734628255709311186,3909584115639267539,3909335605341073622,3909388385120825561,3909388385120432348,3909388381897634015,3981659314748141792,4629946733313405155,4629973121592471781,4629977519638982888,4629964329795465451,4629964325499449582,4629973125888487665,4629973128035971314,3909335605339500788,3909335602118275318,3909388385118859513,4630177648204591354,3765255604858532093,3765464512067809535,3765460114021298433,3765460118317052163,3765460114019463429,26861684241140236857608,4197726519855427850,4197862859297272076,4269924863460913421,4197862857149395215,4197862859296878865,4197726517707550995,4197726519855034645,4197854075283452182,4197832090420261143,4197832094176784664,4197862857148477722,4197862859295961372,4197726519854117150,4630212839019917599,4269924875272466720,4305962474826903841,4197788097068675362,4197788104585785635,4197814501453869348,4305953663701496101,4450068862515032358,4450068853925097767,543207871754536,543207871951145,4450033669553008938,543220756656427,310712679785004512639496496,310712679712929322119508277,310712679784986916157436218,4630177654647828795,3909531339078775100,30506576349909879917184437866737982,3441165780369027391,3333035391397409089,3333066177723904323,3333035376365023557,3333035391398719815,3333035376365941065,3405128181887938890,3909531336394420555,4630107283754332492,285334240503047353600979277,2900529283439800654,2900529272702120273,2900384137167253844,2900458903957942615,4017564951967117656,4017564950893375833,3909478559836287322,3296966987800654172,2468265085220172125,2468130931916419424,3333066177722986850,3909456565845635427,3693384937729438052,393660597940581,402469310050662,3333057393710477671,402469307429224,309520136673969680592417129,287759176700890805498818922,309519841453954130643530091,4089701713528893804,508035310170477,3765460118316265839,3765460118314430833,302267467199971058545209714,37783183744840985620851,2972668238117613940,3044796200899719541,2972668251002777975,3044796222643253624,3044796222644826489,3044796213784883579,2972595670350180733,4215745300034662783,288967807336567059718386048,3333066159469375874,3333035373143798147,252695900208876776013214086,252695900208841591641125257,3044734633616617867,3188920201175380365,3044734620731453839,3188920201173807505,3188920188288905619,3188920188289823125,3765464516362776983,3765442532841107864,3765464516363563418,3765464512065974684,3765398552374161821,4305900887143362974,3765464516360941984,4305953672291430817,4017688111767105954,4305962468384453027,3765398553447903652,4017666091199181222,4017666099254407592,4017666099252244906,4017630919443558827,4017630924275397036,4522139652303303085,3188933395314913711,3441156982128521648,3188933382428438962,3188933382429356468,3441165778221543861,3441152570391802295,3441152570390688185,3441152553747689915,35274102256442300445116,3441134978205757886,3441134978204643776,3441134961561645506,4305949251964776900,4305958076243521989,4305958061211136454,4305826106662465991,4305896488559981000,4305896475406643658,4305949273708048843,1584734937823747352389596230095,2436561007091750084027724607955,33945288105411482235349,297427630913880183925649879,288960574339203587943444955,2139411874859382312565744087517,2535586537648440792181857595872,227302258882196275537261027,261155132968157723046752740,34388009956585591943654,19797097653767791632988659221410280,20284826289905448847676945359843818,227299897410698060177748462,227304324917506126621848049,261153657138559822728278517,309521022027578026697699831,297429992673582371053253114,170155463524823686767427400600671007230,305885389230775277746926079]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 865980059411412839666760096083480072003046597800580660786068974036261137576160992356770984678901440031393900496359238447240352724326683940160903381685817690945011285691445597573212979902695538092445543581584499661642186084222936553222131404324788572357447495473083218026309073775161207672948492055881948584631265615664992696120177809162432272264271595616370508594932096554851626880000045557362188426517678663251587572924052056946893084716075547275235648336238176269198458574711769106900306438184375066475110293599907916681824732290992854879319052625641397842767755095120215571597997273665211151055473471043450629655709247244145669657740081209255818650301197191645232543532881886310583995513088983049236073398497705993092014049783962473003139041395558267724243216384769232794609824209413260653940533198437928269743500622048976414523761892718603912690340180747664579693481074058976942360731875658655807487486601569594812149717293105766166053175894715680592863836465269750867749817743164820340351392375154204947408674490142311368762225052989419132834660373491721790188767857045283869755616782286301536282679013137113963250187467973914516518993751457315706102039260449524536180092980777708488335979839593892241444033947891193461475524333305214747470833954290572089292095280819025428576135993581024327484190436260439751031084331375056994115186446533049510586575294287471697835958587716413970150122883640122823301561849377752604117049570713631873943782444005999370934542009583648662546431381035396991813963378444603550225113813032496266020688259720496464074380397713563192628324710824410085172770605719456228356425307856184816410445975073456643071563228429663781885768251491378650729637507879969728706951128777681798951283927550951224560026982844908402526603072112134247823720108276289875594319804625190933745598874715989900263808219326798791777470571338315409198942673683564099235625349175848025725650835959389478077761738621998602619619712462024512027339514683260561108864515736700812527684050966352699866786080354463040181829191260878972187582093045766141659996865098639756759549383311201141412976966115889764610869086558664412222606279089597817025298862169443807147743395150261175183353607216214434421033411040658321358421929779344661052332827718430652603744191655181910798886554927779220657184147037540387705743572268673757577426297242685548794434101964114533964747917045173425530854919895479797694485793764737269932509779855402245508245437845984426414329625139473182431863150473748780315632479964906896407323659876146059074840396727903969143191713768804355230851693187583384073059845109799346562049956302521532197526797523177773156127846386504901148138601002575561682584636012429236000770882729148985437073926724279402739303740080705214971307864171594892928826525411858968914560204879244920059160479514750838323345902724662805968841550428865960538799917408034447771836169160759390893260230187111369233569316867021308789758153173754373456988652501870836442415483331900822171833484593797680279646162118641098185668711214962129319328426299026301517230192612834676551961082720752978125690163064282227099748256659212090308901900343880188894488186230987814018769665383947537146331322332004472815330436129060001400586011764071983524146295465600727648929099643650912962994137045586006712010825279463720425410749335990401107154299400923242092224553920201450895317199549486889697281176793255014133068988455785587436647985622687253688283711933421629140826732359732220312576837811051349789924655255907492798233977396184910608185028266403177258840326469575751069464956764282835631856673629125950172192732121383072888813493569624658250726107539316027544606584530556693611539366943057689949236685560579449950169802701477981999786848592990074056423176768948648461972263725876057600284173448147919728540340849647937148252520417859070)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [222468621639056406016045569,2139341748600753815682359767557,261155132806010540784628233,2139339328978659500904604512781,27303343091059478245903,280502668286327467560153619,166828499292906827820227497280958902804,24352170440183073255958,17526062023222714032383129681834520,1733309505859761724858858746395,16949764288381195541269676174256161663643824672,2416724939404651450613618487842,261149820359863701973774886,261156904197888751336829481,14929438187508089520926071361909292,2535596211121753634608466637359,1393962747637560196879402538445858148463154,10927887883476370813238584864613917918199919157,1333970688900924171537174997434880075084343,295009779653006064391696953,78926708878842813842017948195136649822350808560188,19960307770096206695849335431410238,709458572217683518955533755951785269992916400313512512,11017771450274985278380590287806336818268254787,80425758533430589018134332803845337672,261146278386880552751477323,4017487970315481677,8519570758177059402889998526485767942967243342,32470161141624292913744,295010370038774063212278355,19797810808792143845019493331153494,261158969818808070590870103,170159033932141251440337205470414123610,162183503628755323419111549355014140512,287757109908769475543446115,20771623968550035493797628031808101,2535603468218824695829374120550,20771663611648611601989458031817320,3114405127674107891738775794462490356199019506434728276589,193440528647535644902175346,295010368723722972020093557,32468071220708540953209,288967954964510066754925178,124239058494181967479366782519505194269547197772413,170161143768267149908631502665356948097,2367204931050850553443844567682,35273904049691459269251,2416681420877915379708755620484,2900529283439997574,3441027209422123656,210371393944979154694845069,295010370146974803480031887,20771544684763355480449786313716375,30506893262559936956520422124040857,3723985993964926170235758457498,269604626044585372315234971,2139382852079269301783479726751,309517774391616823043764898,2079954477524385385892320916133,421299389471635987807390016593236944832669721491979608939431768743,20771663609228546569633141534503593,2535603468218752640433017270954,34536322565486465266348,34536232504485276037806,11419342826653051267887532238575831983011672759,297429992673586770173768378,5811872652083314830362024350791573508345744706206689800904,34977260795473318556362,1290433157317732867077861960576318361449164,34977260769088261108430,261147459050506075830661840,4522067079435596499,34684058707055683252951,3441134961561645784,309520136169463166354862809,4017487970315481819,2900529283439997661,2900529274312995551,4449939106989617888,265990098719082874792456933,37928235323162301870826,20771623995146403237001125813039853,20771663582629964478425108410544879,309521021757291681923478256,2535603467923100116571523134195,2535603467923172352289665987317,2198842661361722366229431202553,20771604179638571621174652308566780,146231956085829648354565614148709724926,309517479477901026290971395,309521907543375366842168068,309517479982480116350464773,35273453658931121894151,309516888839801699788665610,766326697141670824162838968592812541220442494435439373,646588792738165876218186992039690897713823861894296336,24351954225629182440209,19797969277208054009418049148826388,78926708726394983665455017657949411072933343638295,3441027209422123801,2416724952243531265129094722330,33945288105411483808540,3441027209422123806,78926708726394983665504552184482300888737754493755,332092513104700,65351926054865729802534791546925488655850714026359231160222266528767370213943865970679458794631214079]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 12245092356576862397772218168228062715755801264350000095780997928099671493323753954763581087246356742916868833969364354564294633319786164637203147395165018782821416214879969512217731438631882177556498455247717525134097337183627857592796189850522414299370430529834140193481728940907578645059485552277746465299122842064285529257981738964902667458314981596932878166270611149717023689949369563084490647435913698467817836823892369859062361614124051433177639994357469010623901246478774818980763439052602848510137773780089653061501327512768056177593582230230304749315101660101228275014269501205659506884788381240112390459852607283239347072911231305491875217718974739538712565449867379248877530603986648390198790965276991458374978126515545540180783076258613009714163173688483407190371128188453787261373988533959025281195192743621960927916132667093003089951987820662564801189387777345246340232217285280473632990505201885074079272051621724507361544728802636889018733144207813458529797414223520940780747741279768734527888855087320208572618697323446779410033359429873729653138588685286933854970456448124562885310729790833581568190415620388819601133851125149582167098613793911361022664312383123492938843230984386599271824590839115808341081030573166594086485747641583008348376037851231111817619645902308756826848448212106630892799789094431639932296113806119111507273179222761839052504814528744535486387476556863607445974751320167986067458647520831319892105419302545747674933600957293023685027000285898502508405427998240559788416541088423781336711420701368019109241252096100626547394051140444208146911139880865280483794446557301089249402065463116087516136402683489012221103119090787183134892987652813281297436157503968488647848898922848011567494121070040201660841347955113024692513161549583098920486667268398884677897520334560172666147797128671668296527904129312604804033640201466432306044296523415685789347395401271157128326912194857628592551961357064169113726883677938773887622316103070562078294594529122011396033212020585591891524989824812554329166998069987266098877489144956101962615298541327292414206290702374808177454169485223985831045593885667061094663520526059805269875683604577698279461442540308555104311098551130704540957011405855426256797608845570648515650142631943472041818785132660496950813820683836967795025640185539915956341284180891346511587728560078575347410137395567370170218161525040166486542342680997617260079180566780389223024639466367572548964380706278248212242764505412415782840676317414167519897078625526729016609671194334187110479031339753805282816398541161288613360106863901714767100293867504409214579830323084822580891175469376117432298508365987093411279308140058346960494344401467027609118796822701686886184387789238939126842206037618438867792884367422744939244275746678081542161539043156913896627019939514077328204887182164676805514822878747115208500212592711969190714802303449197603605039716530867948197655326288884364933796697665305652079053271235042792130861444187360425578886985997779994173868084959699680847484943554569233883786303304816924018687573777677028588937365122811391465854907208340881152295121399757702943875491038049049698246653)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [83085188219319142924822189584050435087,287123064924724094276169424281807762450,233958488471912458624851263858265601081,29856974723800044570442618959868986,281706577618392367849550915,10385831768338971542009828029903942,500954137036009880975372774069854810977355,285332469507463889959433458,170160332115287353573304142090535875828,2416744296533735573023362299126,3723878399419406515654096598329,2297877871589615669211180840314,27747554584446157073186385884919174,28558900509164714133691718383449479,2979411472317977743094458796932781762371783979187254008150821178193352,3367337155829680722555200910794,2069153403604909313644324564816467725268427,93546721076488264604156801840809511795058824623579,2535530923371389792445954536924,36454964027177931060703,696981374021505145368362236227499430131169,9143828267593920961909680117174668654507996644,3783433712218764044866278077925,413474916154993170077890024,1143478891396376797341141047287441841197302122817795561,1916587937562055419905010845448511697204715,227302996751809671010334189,4215789310565004782,3723878398829110705291095979503,309521022117588448206271986,295012730825764712262678003,20771663611646397596335467165922804,253228318989209752806616308317693294074,37766673372696604484732199249781692801906929021097248909047295]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 21778429021874401267685252708651230097850665390140824154223244805854393378040454809593298074665695154265869778522157503600535477977874466854242120524074258885087475603919803585039558625925086471337153503471274982012753278790351283432939957230907650643964426518071614099849330488233172824030292539942305015191579663144461641491606411662981879869194595704401751928947586107432708008833494944699347593608633533517367256562984173558516882201492211336450156792850987733423481448385906502542669702297195550349345158648601345060374117100895874078026639541734017133492997833239617694157451994054407074239419453326473468088892672582421380331480179072161847394863687872601547787514023038287594313507732018152477729263154220394272291285475613019279298899287464201964727174686650132830357914571456140800128682671322638938562685967297375653497849554447968374699089857365294494826828202276796471872482017818157708078618624212711295437828542494446093882572652885647328807188882191759839472513338327801188661602428749991464969871406647837528863336409856668892257276914395571392267388533059691067100778443038136276754429217468641370885700573209628769688155338977184825067034367599505166601787190978225647502030943357472508525840448407173333086556545356472160215721706619457089155354488282973727389052708479326074874693990259505884012854861223122910093617185825784072376054526479140941903997943189448276925101372232922086447216161216354016719290000976714672407684554971277870903568971822448696365385195109235146655957000904182422297783862667016625554977577141429220908099964118691559970317048623761236158147063072478390359436142838136837387965234719088705448587074267577127346696452018413116012594446356091410962688046377492664651452759041878866429465773099337725714856579102434194408027015354385952563609272711840631560398679190779037131456040514023549738380435534479725391432302479240525038250927073670266650195973464657636107140068847082171015843911635828958423818038091644045610412639926798488123546673131354531390794055901169812710061837074087212918100061969003253285017940497261355800168919712934051686998479025470551037366398491020375966912980449559268966889187376741276217718457161873537282780411517579452566205703554122848249046237939244946502622138632282936625727647023559261986018924272146257958438853541862552930265255463095245177075676968611260355199722975201652005065253537855595357756362715005507298105696847775509145490286159449434608476174655931053901499527651773701755954951732063408498493188630245843588156969770280577348808354562999718859976216292365140774136880243278567599072579138402581560802547807824986208508779643037322537427449187556831756360234650737251573109060759524416304609765362892808499359638449096762723711501455695495633776943506723045029037067613256695398860536175479818135497590357990098305008240837372202278237614866083107536239720564985475132943485187283504324220722808745242411422925979528512604)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [68697178672112576322855961288889438056367640950274,2535528504486444589916928030211,1465880603761299216141966259717,85080734153315734698410127704976274957,122302606976210525231227183333777126928,3763492480381300654491941320210,227304324917462142935250452,4305947072536491541,628626131362811776605655748893088159220278416704288944276003206678,20771663611646398244932978344474135,2535586537500866839592181184024,2416686253778423729694073828890,15254204377536866687000707178313247,4209121874843481996410426242592,696982703330590957036026642619962600994338,113022580262,85080409446566175342656931329540634151,2476175091301586310109243389480,166173459780890634394043350048433976875,3733781915305984538622388876845,278081128271184132114953775,1290435816017202520108163290028941621212723,2535528505667036210634339333684,99064264246,128988983101170572015581946255177935021575626864191,250273620558495683493508673,20771524928510009045533165497103938,309521906696472113339315779,6277850114117960733676976444306396600495555366996237366855,26122913731888301880905,302263924560206647998690891,1624356273226471383263620118093,2297853678904484611162687845968,377181423841339683949727010760407214901958980758419025,295009779274655323624322642,261155132914114527249053268,297427630913871382464181846,2069039090078490595482028491952406785701466,386162717848583184637288115772371430215620952505202270,27155877354625513436770,33913100087572523981766689873868388,85080733846266708632088552369308710509,3486233806575802344279947097710,282921554708838226303333999,9679176833416923408444497949905246373416679029,80427056746302973590760540080161863292,27747218061667197400701,2367161405736433252528250467967,30506011840789780536712614140753537,309521317247553995839911555,658863765047480833564429114803056401856133,4197832094177277575,309521907597321788165469835,24989077562165677968304131447338637,204716121522546432317279392719275898512,225986365603534355321372511958849992339,8251945478917522665645625362517447894324885143,29075095441968912053912,170160007675944926353579140730567702176,154870071730134526129472186684343236266,309521317193286483294435005,696982703574088814630376479980386853074622,1007320886820101421965167302425823148816077,46605715324571296369258422532349051757723563554734150817461969,51428148128849754674727583584852405831180964785329792944486098,34643504541972847946087474830390995,1393960087964307098277453822588628918384344,620406644737736504136027858384835154280189443741317650007160567526,34536322565486463104744,170161468227340440968850270882579363562,3773395996563116707419159279340,170159196122080137613480484889288029935,30830530401702795198805484865238769,1862147413749195516107245573085619169277683,74901993205,11151712076953426178616785884384918095436232441,3050424500902124420003460167418,11419310161540560920952526444180803385414956796,696978715322273232442685178436080498783998,309512756895317926462076671,680631866995914133150873128832839021377292,691536856232048346562072438830242864871183,30830520495764186554722439661008657,268409573888082134455531282,36454765969963087640340,162184964378315543928678748691175356182,170160332115212391907878313500628924192,28964152526570973050110250131797793,10304662541237633958188501883729703,2179035620733156281831045216041,4060590835221856577763650647850,3050430553942991833956418369324,30507051718885703751330304679917360,4129915477421837873158001604402,866419994670899,82956433205,298631539093010370434971446,34388009956583444461368,3644784425604849852068130207546,10142403245063541571758180453594940,261155132914114519732598590,2139382847946568092348486039361,2416724948111604731999782221635,2535523668783436422144662124356,170160088815503791401106830765908244297,2535586541190810320817108825930,309519841021538180491884363,1257898213499503969488221255501,2535569614457565370476894107470,2179025949326851566374631716688,455783925712684010339972945,20771524916418241695876078283929428,1393934830117289168279579051821067371820888,285335421148453955318232922,1938453072505124126963317885601132298516315,1938453072505124126963317885601134714435420,83968790560857883665128205353010952274606923972343530946836326,253902587453694885521001182204386031464,277816521605200270749173371189756311401,3367337155829680722554127005546,9342829212264654658836209840592815138541645832548680087423,2535523668635592042461983684485,139219004098505126590474146291579996385255122319251,10223522983585053952924259036182426,114739297513915163111393139788377184343267873044382,2307751163739633055309863335839,2535598623364970281461831841696,295012731672595384574818209,30830520495764186554687263879346082,16770879150734375209708127220447683603405223850,1393918878164177233952524055261262671427499,680645826161727565198400144518654738708398,386162717893146562079539433428611731823671681873360843,170159196122078928687156436324649285587,231608143710687061038005487262410166448499609734163208451504210827235874846719]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1148860232898180456130434444658313209334523796240328872535548403614228791436194716297717928596395792263450552123063028673057401143977230953596306293247683680627970884902551961256876591579837678016960588550225044055529216282250610954425286654926773388870694243170860700727503883506916506683591837017844055701616296572164536949112156297794736211445978836005660702609820069575836364743183009123641699250146460974488082596875114225819779204136287015402742405986168550623488053761130497903647134913874269173826595760649472430483328741503583858042539227170475388094782431556934704447049052267326796319200336271810227028463569742222887078156884413514557030848410080916663359864770663110358725476051995937600049435818851187422409661422397716375041247832665645232985524704814426964169486368051063572870143802969358789512356440989726959537036424107805828725864009712344808645974601087933386097815054514585700931040498697602796934935641517401337199632352393749971912426146196031462742165298101160198923466822792527465787258166853049813508409990537607118449189633396255182678278837415425548349925567762515593109460440422610735015115696487568518918056591161992956087505580985933849778801263443699423008345616639486525938145504641772502608183087642675996102326833661589093459883147454504718834539464714440438839507646210403412774523462731043571995679319956199819595134656697391654751845922392969063078174870820447395283331354143918007307856917506817923620135964185273825511735598488241001453739453262849418766430307534908260760737032982130734419048951499328820454320360702787453011157027731464898650824694339974730658329302228567985781661501934196272330421552803858940236856767481515375284115685382419314040378890250959484487843087437117305822195540103275219262547010558854758274589107477586357416290333390300391204153411914540644960611641153577084744371363472107039319623447745376666350158043018365115647897532444369738444451746217813601005850499038260858165579653376936264805940206917824455291433244360911936728679667117754133282426490283540654944475148431721077001474226469822688804906133285600496629441874350025991149490298387271372310658093420064935538099079873951405137591643373941043509380400499959045650808385351759079172548824608944222027093441487767713088622761240459538809550988954813290996702885824470371249608538960322067407232926437698341042174721530039668876050497099722616205853932947000689838778825195454897831858551366959072080828320287706309986301681120968391566163121806554723631572745741304464616442938508754653042318118484328580782262686311602191101545342927570792188049374672899773475247902955621981815307313523662625348174279483786138923523873513936722911279260253090228355053926416888468423250300236286838960628822697667856952244913723856711877912820621991631911253857106684208180137191105331731835608010330220759790965561844711707369217428558772087132128841731328834559286032726648238105758737171047279727504883700974483252032945002874485635223196006171297325001307413973776850619350869645447737638661241435801991252547641545232662968297254373520138488551437514592358517958170382511404552237298452718061904249975706627087409631373177936589469424218709841583482056164645570315269196150735951833227125742004260695348770500762536675383979460167244621880133180484150100276)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [170159196300359219305725800727160961070,766327065371738895783216684536228307538451617077016626,2416681425307079708164027463748,37782931523471180511302,386162717893184675034349352151923142971846418194348203,3065353287878690682884339890435900035964554635073628715188,1645345900436419469358906988351422049773229242434670676338215070094097825387034809,23041728506159402168703226862942394,253228318989209752806562236530835994961,170159196122080137612975870623984695669,3065353287878690682884339890435900035964554635073628551550,9679220397535906300379796911529086679696292301,696981374021416008849682349984063517505999,579254567675654238159655939073820487131720250781577240831975143890,23041778062447780691442246074546643,3763488853013203654100894267862,138848365217851761075002170113687793757492396079584,5321198706520140370449942507056189717760550541882493975019,1267796893830737765706001857004,5709671415983845652111005345344592256787331577,2535530924109403565029295929850,5983521164648646317660744350193576228769187102203598780927]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1600010300900210535336733342312902247065928237604317495932281708702889265546893483760089063135959121851389731261826153006965336316947123974269900097774631107197282736908217653779646212770973804525812231802989043799953011747220408407487858238145026871110344396878568963944117676539845547330141758562435692016658944054389602172317106113638372512923240840029265755232488729885847114523256396111863438959365659937289491574587393208811811166537098072936934406179221679152111071657423451058528745571122841017332102441727965703180489377591330621813106209704718908665629331203000473635822470975356782560417299740450663878660886265647003107612565142325390624691894243104445762463841323127365506638067622040889369711846778544969248109362177170494448791947288133489699965313870416865779019987575895899207511311571224544119492571949429197910799915586484915625480609307881057964422455961106831037142113905637334481215859329585524593741271157332241980852108088585062448917810441598775374124844687945373835522369754910991067737770004734234835326544721169204900780665554278646157658630182840275108094411989677483215360215023904569836456618281683108822400360154348411310106901696714187960287175081936710556261404634806354243728382205484516190788600503130874763470151469412751832142561965254374634001762745214917889568920537036934599757543574767791574057838661088469072236407018507284311949542747622810008754854448716223087834322097022071741073297241485964442381178632702190810580038095587332242918996745835638816564380216190814135377841971043847289027282138749070987579201191725520913774284051819348446458555273162543862963158359885865205707668404487388807816360955413941755306400978087097893984249980246608026196136923519102380837798326303025848801262201954801232895538171703873397001409181326308987559590426465994719086577476578967280230282383641701366032260892072650470478834834388432852829976392774168558111788549023068756108247831249015237329735533477559696278880688485268973490884822324397756214950517157594284317168001863008023178236956677248142948189824398403004463436398955155350542404300022196372299016380955020228090707582678619916725507281944807064996959690614264310675588854759709827115457138550783840203585920555500840709835207188369915020215338547593581260814973692468845303220850611652150968141045791796771449435363058059694068441898855318191158348670839853733538034963419773941507612515439015403397160976943289070707750233730583005569671723670358204017304244327139030891838920125465165539087814333061222654259579435909042269005214782745324847829222705552287250509092747856036517338794411374525660549361218443869304489185565722643567430054660536488522027166056088213239348961647385385471203009089762964207052384067188169879338005666315231196364204494657017925377124507116757378385714278815786925674430062070181663321793199317847296243517840681944895020187948747562208219651370863447177667234241964)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1328605927468720335677978780196831289588229,18824235340775347997534425465764364,265995558306801545015474711,19797771170528532677318195191364200,19797771156016109621097509833816682,137396409470041825716845828321281601306563267213966,696981374021534855929305049270319038741137,18824215495042599661584784279747253,1039986664816525633057812422813783778245322,2297877869816926798284115688139,85080734133473633892297085828121541385,2139382852374705366970240088904,261155132445660990427249536,2139382853850444910459190262668,261158970233154638063090574,374188633774254229761628790316232236288309661027220433,188996976257272986736156001410093320062217624812449934847466847862185376612620527529835510,25559964471444388337513638501320905267795292156155871573151584732044095585274449837055]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 132023849570552605813208099696878289309962162987423681239923297850126526968360182881445250117271995505703282926919499590672397799776081994672594413471884242421178957156885441548408549813930610544109301445631236688368719952772142077841122052633328080950738547875904192900313449160698142696752928413439497814624179702335718352596850540925992823094289391793416828113074837671384071271732451872215633840718739700129638039551657966399536205465776345069963289683229223539014556345021475011133287687590405840998927092250139049538228200209180036222447540415210572156210665781014090815111776493914393230752450939190003792663479779989494358391829002110723709148856539868841009706312503339989040223719091622799982439753438159918067630437730413255791197689799371485779630192731069139584698539979883163489058325704639995552136178458554000638297732154303820553761544025498700619821259342089941542417700072172784053940085501589897441803609360517623860121624992154536401239526374901138148884958103333800822387326881973398181780024695638249131867735339306174408719041733562777976527578523217212695507741913099582189036159602853130675097037973559493050494837743499356946839361758544100418673117521611018723593811169596179297204410498371711118930347318956498613639122765709466216247941488927050245470211252577828543634758389695052860869224347524304391251582124431311744468600210816646498781513012378807801961503610554332561805934567244504155272133579268116364072754201893399046212832794130126129660089624307471267156336180860988306162149273271140993941660208221112941407834064084978963472937247973446795162872719594045690062738817247502548163021639447351502241751721272688735162775739020716908648544047261723301994589750961115593013181987082316456113076637512656568717376123111651193073949715751672429847216005893661527571816207449190223748157755943152118326010608223473166845198587550119520324204410124824698632169109686721468292412005853305899928785302939830270640183834035988841704394068932528600210052258130936996693263849635599494776216859632685852064726468112813573911771051505144975223763385634131603214556371680296289675588817316548845499295989509897763569557786199990239384601944155139810644457914441694751695339219758486806662868371265452236657282503008849239679624094837947099448741242016642766367167753083359633509218250286251767017367138492435061804038408983509214870608013947227238566136156453890994060168307642209978760511642202955476885414516946746462046599994324708217985050648255790552145175134357223319109414364639216668270120016942193347583685186834078078189262528852700444314819366975625032074076972700058807536942650954344596548208738900562622347970676670703422781110953579251980837395106109085040431846157900407960869343756546418497358739421958234343021098691878377438595309016147696639487273884188180723494367551704533)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [2535567196014909728527961308201,374178768593600755769869669160539964832630260470594703,1328617233046934563349871148308126406163605,42388365009856058952984241292279078079973869370582,5174360963117194696409209141979780315047673048,20771326816993160454655685795003662,1951196625802976387225718537571,20771009826961372596789650607881584,277818063226809448945831058095985016178,680641837828663489052670360903226650934650,4512041051808565819918592037947796264333087412519973633430,83086648552810605845092713786143030707,3065278458994859335210409991037449546859954532419136601597,13984793891278642374828328757152456883446480025115804869493880893064640555303112655232872623848959]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 99329067194209332908320289983466093888384390366404272729581671167664881559901162760442407316372932070011690009576725750689277632683187617014560738009475393051537504655736619963237775318240404450277970448237377149420439383328715894997859633827660483999715344890223470657401231311657540109367682589050874224902439140684669054316042428385492869443745650646160699714684946309547609205425317444027775089330574330799301994013299650099248712351614554580833101052322707441949286747331225776766332425389515809925568078212280013271508214947781200027293210098549181279696789058253127902293826482324891857168854146342172797144046009463897794110193389970517669845555908975002333401613921131597751495294222403410236632178406368802492208534314334751899712370956604253707482518189162123464803778356241178434390775054016753333347261184833808416242074432818906963325938983098450706459616436871063780239840526078221353106207978751101452932825669312899329497565621156972165514978391375248643167027788087075673748398063259509696119597674802591411036701187822681983868688484105665123709512707901390984154755927924087385711805293136521672625052419603626568535361729934124229701139829078051994106105356228952464598936502738598908216481857022262216968694288039604169324580689783146954411064668660906134490457169232179239673108323129611414117827566052791947903789414353073895306753522918802107810843990355268136169524111788538527808984307523615471488992404122788517015643659604057228418605709237787084075335131683409140597070662777605531176915679872620218798925091803108205150475548297492694789958577236410188517862688172130955062314373476039467925309090213169013975149605038414719214229078978982227392936011720744862105193542144784688918367576640447402946780563418563966674626846118019029326805563552592782200101014326833443509313783855911387215461927810207043068688309316121103670001226253044956746037647108855773185380800726566817284121887771048168721500913913199402686738306361081887728799638476339317973552095617747701346729941142373076650492605173341519521573191666896321520021265268108600822376158983918180209045894705220380740335849568441532221095864930697744205498599453464379334325881691880985172270428725743738207717456195228555723048298633772236576632777509059102436301377612492756393618035510427851936051723157395828436804392588891468490180606391403158962467753511144037026951374010267792640296125103414739721080888188978842209795580850436651238686214980948646737389397987429643768466723839095375235062263043846413025368010987905209565171106550239064694259107886196244379193079924791484401434075207826810670523565139304795963070117720489859922113768185500120407100990844455920075035954854383885457858797054050151633936959992091134008553822259132149934059689027391650994921110996748463627523091611517)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [374179499389020911618390017286027759519436811448827407,83085918346450797260202215567088696858,22286134879614078041730,2139382853850444818098602655364,295012141034357510748782293,2139382852079053137811956055807,261145687928841642823139072,374178768325975479833889986415865103579693197524680497,302797949259180181404137367547580549313969114795874291352236146515,309521316328595364503633761,3763491271455481050865130684258,252563461552855428174528744739916136292,3763488851832612105955277455248,649560387775230964900812475442136134002821502977130464,23854134056859591511610813835181724885217981115648574527115318110666047487]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1071371546170780928933628951340005071223629352851071522529372205281274430511499189005852877593482798304137617887794175212101490769636275186219103043151828033507925666195791604829122020527253536213394705196520846698516060839055447925973941998479639721946861035937717509537635520729034925188636164546197720590906351755090454211279699678880975898956421585766260211262158407976799224400280392671655241211966875690468761614527390700020879411686178367842972579163472179524853559535790043629838729339821836739820655535704181099504608686961042443134909157649761104815233137666346722463982734055130644856374808771239902812602274288289685676018532003580368050380001270409778007497815586946243072111125791342651863601214421742083581660782752207219377050814045437386362356667151832623721445160503280065271200845321993521470584042909247460479742159747548578116984455357676197629886508758360923300874826607633138794824784370857566912358210110625115392175224366636671653970532480008976273991212414349746094903228435802510402647601709918854999977749045235550471669527146382725974530304423472974366508601099943029495971525541494870542885727705805579961159717153410012955607538259586897978514638232198203639941651897429024043700363811347741709332291856372516488192828866693282774699734601302533240754815605060188236528998097667754053627419196718808336005135822963347588073071669244564689526039710116503845001669088219203471622919429630974785319224586979383836939426788606845550045110172128769915771247768302825008629465186659255372158348529850434192935036898330454208580263177303915283890472976636544891242641911658613445841446993978249412148520811530399220844660429662112798032399760390174587812880455437045229094403859480523045352060453907933792244055185087858161270905071955912351737174933396142939773385590285018305365380079984022526609787262706761415161274366522525448602828495981525517510897936170068773564430308385575865215120374655030981540652627116358704135124488642363614321539089139480389550303792043859358669219799668556999096947759777012042695703191916726842415097259204479116046414738545224742047251718716610630855105511631827679487640650053038757286851847169941885733205820235063523538591777180425793147761743707865242578015709565838596052756427090269468606609659964496135222895489245264212607407333507590721140337415165063117056445487350390023666589371534843069130484082421494516918860014798664203831545986865595552072751175379921186210956917212252697878072593718748676818288940923076664732003179445204870829151342007316613066285249227549647932678739427762503654922888356483428249956826787207501116991794906688858367713799524432883133985102462457341593737987356614407193314179496211960391572456553280764055877531382023807371330873010924538002027921017688722907701786707785310506092830774357821739672780218930629447636130781585)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [128621779008934883503606801112842560816592601235546,45676119180413604403676825696499539410585957908606,34977260815278487683200,9813013979027140080838837617218980195957784719,2535567191292615268062612570260,649561119864279467172018040828397332505784355327361193,3549230175824265386,2178996933336257329013024506047,151275232597508201802004494266165632487639888117965,166465043830513566886455257824405634407216296158735124216246535355850390192372,1393918876865766283916965900167154133549389,109422283290140237248194430976336391304780883386757849724872174230929448560353909167047008,170161468227340441263691931287270998370,2535528505667036179848013300120,357111451480912423434940021613343397070137150472639362192334340520,1822400080781674364909269041587,153189035717589311155247393536438252696047501746972647310079219337720569105353481484976594,23965343838508700058191301759453276640488420254224203488102454585134105087]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 8051765610214919450235271468506693281658085453232463509424116330304537082877459727706307899525384948301676124215031082834425004481631661668685684422707291489949973830553668502096589154345750179595547073568086857902001617622274710992810833324404158325215803689089116119854605878433986265701221045321172949560207401507331359005040154140200378969134438145095541331716601758308094029717433167066844903416609144737082475146914365050547030260678119981323349111976054673173936238982324307108541211601461062262617576023236812100290195975235424406483565780754102767041550354539189911961579414335749502903573009222619415495150602978440416755835529289376694360425562854124555599304367997327486875462322343925052971125185945149755439143999559204742067623153242249709690557217635370693493572599417642633812123936326291430398646264977331892073181775900074494169148930980868939805149628022252046590317005620708248848829598517297029998994823615176078775122698763634408455471782368159652015988037045988207064750346219941813981796933298802563214045995521613572229770712918794128655989348192940886991195561491489426496097921649239733858012088036543415980556426503155008469586145376765644739792826980922410229062896584036952745440503962616482986679683098722095588208797243540964195405433447660875404275201941044890812843234733321577846828308056855855889862826399843330556779908417977138759041846288120793102954068952367041341659857401306018731446417905786607888111980949861987742135299074786521132075813733214394543902634845471852127670087468018018548548776620365803791346304020868888989749736771228656790274152958970424065355908169039363143872285086051262479247585935829103087489666177090214472362896222667858486143792608112085126784530998863527561093107951837705873090138142203211982926470978999000196810045010648683725941581533218753488122445423263124684441179874401557246951970734677928446424449742279194380124063998821932765202068553813627804094751479885529805716346591612268315557377840193690762108292851185517394061156990338142060324317177698804223923336338961070682040495248149379798825286188449570468326969371704337927143105052831634856235671235659350121977188521160162034934387995884191726253275579852144878007331050517107490003491861734726629633443862528005161502806182804866877173330934023294179674089812357887938196533034949334423996760374934800206407405157023771255478571345099836123460605115758395025421067703653001765897004662771088701656601559662009755027863511080472315434834819791537899591465258492068502020443066382334762866206483470627833942680093652240019985553097129040805822563976078906250286392098215334809064594422803563698318083168352374654028822576177616010973433560471807414278464722205477840275136355410364512283942518782366904605547011903644789723011288972677285028749445779163575024513417704653352)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [26173956684822514923323897148674034724838012963299029587496123869574939144,652577296544666476773467933829741529648101934502560316,5174322840856977451371709639765039052998984255,288967807336604443114193472,213515961158966533052964328095634975678153772606630375080469869173652624720482,1248234944433847843519226348236185547711002528199623273,117381641005026243121337531541088056562671769543653875578655776933020979495263717825135223,1897337535313986347420743493771106961926976974870818147043664957203936246831202954,573439184836688045692966235877683977326174748003355777340077529670884159083976440254033690323410808685223,696962762476675873783705716455694924300971,85080409585220295445897991634620662447,84415795537805400529972387965500179127,1897351102822829369303867863920083766092770559221540860460577196657863307274666699,43592706479603567313808225279329703938079954176990040017027851,36962664810355556582817661084167962359365658194755509736129300,1897304055328955822323972844157820007269350845776233450794744245095584506069861228,166465154258481444211019285597200820418320417365369592486197103045710673560447,43592706479603567313835451856367366369904642857005762314978199,357111451603592885187573722348408978487271423655744320316058846132,6277850114117916709369285306512331933640334888129493648311,357111451603592884456510649684065509095420599649667654869198521292,183033650817413672619801860647332722930927987146346907867133748383765555423409284934222825,17242594616777269717297345838254777342953531821360732325425541957513853298023051248622,188763438184444053616819042146467857392,254551503240227181008751180341510966095416598114850183718574073957053193836223186860245297606121861618574354620664156149168686079]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1055437193562526268464803387598265272380626632112884609336109288214662828916620055604637032234214136131782021286635679628742152346200643437220306499181935487602530053946940080132615913338734383444325469776957969863131934797878273084526885110704766098880318423234919836921564014100524734727648383658737266682281349133704518120354302566992438550167842943941776908456372757671750834338439356411915329811933404922345548291606277149535266933986155186460570693206072876203596510808534615862855839333530907675521598227121313352661438251281784717303232262640256835257921653023206497974426155898167246124015082849732118175482101321445798290265096926794230447804653294422821149193473815659491765929296351620274875953235068832281697533766196418765162226683923132087625756071636230371148452577584727257416920520620443607520706912308484155966430373779875854061201600387051265579806490248839988231469887847742201548486854655888588843424452968865037086348582510520805317884178264416154140027553095767735696817866159283725912675179602892458169136983145471429914894872741175864225993428976399953084253801851513033684157845031973457182144406090326322427031475186959748294612284029549248157966998280735798119595295101023444985087854347087939781142177451415039085524127448438849936670512882944058280525050437836681308850034217190486340587001441741961571232809643868668368731939584921644052211461707678322100549412263856498268034612543452511320020705478556935317659295940435135455102523018145142205883012102789695994311613796446132021169430278268655406400657545014243908599908074514570816405379245414111470447148736969211354586093461721421807901972193647055969344486489024677971598911627988592144927094004210725723642078875976373021345061260401763035295293341129195931330289807254657932037120752010396920838962228629761125050215606045717088254731636657131812394735271387386091281474320714130095602784188142766791105457468918331281252774795733098397261588171515053181516191938393095433107755054680992521606685545430265976427450378494804880371473611302381438915637858256475844021472045820852664427964155208374115726799483475225369448557811529235518975834659753270929873051064384540993796290977705918617358588255956302641974767724460330417137672202987403015646662330695187952638843397367913156899379203344217787214186338438605592515433269244508857663928668019436248809471351141838857237042029232779978260938042973865415931478443951609447652419172243145858672905450099496300922508337964864773427362835689674056374355493001755561314316259940666633257785297060567343726021402484850989252562419488886995401524202102188211165588005000202518065597667063750159761687344209558829465638133433895435817865466024191548463000815851180429896030857146054395068508188203656632663929516306267464188872404077484363661992055236879036783520250921464)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [362047964932202672545185110730055797865264476425364447343917089829,13418165327559220615773912286718568263762298340744679441612423599717825733283690267696,1363682543685479989331165405765146286961925468005733937693178853727479717108859992,24795396738501280449681,5321375302685982338111354894701896491670381607523526853853,1862084285050087471287615636702,29075095441981796959455,162183422479377574523268365508885366006,34536232504480978453752,10571228424747354662625285058721382733783385341,500954136062493837708127184733071045346559,11419272047920569433566986417855326960575530243,2535567194687464722361937249541,44194719785882891064160212552198814538656659487072060424799509,138256263751080854946814046342690129179,30108635527666307745099,20771366446794585816978292242793810,85080409535697858171204295729114793300,16876708012936655694028344369104215,32468539656637070853469,20771663601974991489778396503754086,309520136421534974927127914,5665048131564322107624997624929823946171008377,5321186724033279049710749874305159077487207982186663200189,85080409535697858466352200908467619263,15254035992299359008612283017774528,9679198616804344637321052174959916000106956229,79291995068855209499455173328566406189546640033222,1125519956778724709700121685324315469268432918396290504,2347417236038132338854605047241,5321186732071984118950635523893969341684756307608687527382,121360044800737760647102907319012347443398782247030837842185334603904075738236262417909227,1897363773435863823693318611715283228402978087294135910319337902631813985436911103]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 30047737689770712689067507940312182143071054376617585522931486322673381782991651869787348758709606402120081959373883816855599044036555961007407000962872613504904757211935912328496228739006199291684519276683813854132535372666076672093440607933521968545241255225090685843721355111884848521960430989785562424416585250249735672426105219576515020898781877405269382148321777302631766687789713709771901626019745038500939631641822926674500571762962824823249955055712292206617728216054338354461657505724586546652413122693125809010079175118556783117726931576851089873637322170559004088474890590215571364841735496753514451690454803661495110801236529139199142219284677628745723525981068940278200563151191723164870193589929769630286425813392416056878431222417610171091065211753986904320130309954902080235128321287485669421898006681870862828123234722949895411379614552099479639223790238013171998709295552052697257548734224937051977916871470729452877986550784114237302766872113708557516330869444684034187140530315626544339166171435777994403296135223968202161236755332439556490126900280177186645786230741401036448814013968312825647818508060331323946840386980393614098747100759898988360074355546432391978045213333913969381608295922515311005516955684546469160515111253857050735264298262398487687649167885007781089242104043988460281794186430668039729152104786461783986581236470306313635100788098238351776732573061049085718361680732289051721290973777638263409484134497720421953813174599972177564197808811902708935123342681444129493618178740581317796006869864950472968750941380282564373940682709830115887113008342596065712894641062467227012233408271687015771793590252420690754265701266704492044432230674686557524682345195163902743030466705596765988785668934953251838563450289274690810123336115498838583335907874175507614195899250080352932370562128362004507900798096501032786717656792755653325179409941030730895890252974866976229685284168050120154992424658734906048064705133848212036390984888667661567302464219964334315675796219588375725235935658238118523232294205847464713895242495244778127319276495031164249683914059628108928855088560910284927451622241337150099460452397770246152573921509242396910546312215194719044492659752485565586173738985307814723985183680062209961715012861019440300069282737111545919816139411319001096451175365499142033437089046224087012415476053260887736039144973935115809035599487081739105637532657459576884782915035054748520665821037999746014460573329660361958291413588767339589216774680255790259392838653786147415886875794706581523154333799449558639006203515159008469801753911683462209379709980622667439440245133578328952358387791595449591401083807858229738015536829515695716646888733560041292330149054608025465356690112382583243398933048927513137791954079258417423053035200676980067230604712440294339664773158148951319743731142565)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [37045277922313553987221,20771604178434959040322799882225305,84415795379338193840325076679113230026,649558926273593633997894271757303417719801847044589355,170160332214349146885807890975955633965,1198462580962195445604309550895,261155132878006552507336503,36454045292853947483960,2416720112407803767952223389600,207357881465525105384985757042702143014691652024960858894469908467,51428148107909728694395819923802594133252596966839707910293503]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 15752592170165934653154133125603166485791408140692168953479505411444133597174025536528464254718909015231377306745970192867192654715452636922504285571696938086223909174723383975462271054278908937904354917558995686834209863009374923449149887404482014446159035664235903272137622858358106374258768960018274815695928127669386979536609158571110040336255368789261159051603452210355261083674818578801904582627633374003026599998928138967612712346986577457638723685334717172005539445394683397080240724148220636405449002870129616800969164858849736622655091286654075538210370183454309596375972865559180733471060796568182301658237739903389804769204156230971809597673561251329036287815594211864062533356485613190673581661431023120604604671603494410284452255061723672773230707949521367373131019582155770823058596472593470658413574472048759249138868183495363378182491821799219057825720641811621025959495565380765515282565471931212368593486033846422041345769566329600657640175862964935650506315868858754414033098052995536073305742341913343315832507723379544311391997688062308244854075577627209119396556569155221007410699923338159641570876273609582106000670727416844310394428546112106687044957235066938667615588951336262175219487985075004923657689207659823905725457396413810786361677128550249645326042716125987885546589857087272827790422582113555683753630750117064937894483929254296519829682992114503232425473647987373719541635989582475989588698131967094687312205384182968380049595613935504487401270323462296340508699504561800793317265470093190657269444154464949147500301619857403498231845715696479926303138850489703325360850714514445158377803810176274526980524588118746657859371321656410357964955425437446815682357636373665005082853606825167806757100251697929017849172407582459598636099434543446550276409938979356079937819730538183993662136737483870921462204142149319187354029422070929451217770339579229793957102117887858224588362793602438567801141579173867842828837431936703236635188828795430082296662207613504307843383910627010764783760335371863045174266068293063667869459327042465581939421929099290043615026648721605273713354914897811146653849765989531884969356621282418946334263919508315983999688762478974545163047021825105820578041912051075950813017578562740260920576023555237903173172032270541812340816922419620397608326179660720769357454640308711084816452614412774797747930230466906887223640452340884293057259125632485881664110046483863962704525379440988285330808574972561268756239750894090253263141171280906917226952628851982689716685217667614314761869785667184339149000015150696182666177107926333556899552249297099555561614170455823926672984473373167795521439087966163647384941176787333783873561507748919140495045303818684052083196284008332698818136924277247574824)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [2535528505666423584736447842314,4129908222390964493297386670180,766339124098781596247067486010572951063016194295220340,19797969265108021131307258585827448,2535528505666423584736448104570,43391839304896254496895422452864889275929018712271799578282261,377181789127507918938109936853635183912565010875238782,102314928117172765154336683786472114406683960822144,4634628721725360841166210406072491083699421604253826238871,309521021829408666232441262,170158709324407545182366215014141839793,2967192755510974243864292558981147140773247370305252837872,162183666145598634204650145122215741946,387226181061716117719905554012093425781377575838954637731920791106070650702335]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 82901635666883745155435646757081818042444125413211659499350541302650341741681181806589419685397989707591582162505288141681488521558412897208374015525019323173678098444719468988855239374656458557619444302666196695954706485855067153479582580866721907636187425610206748682212392689658229325907919758568516802871635630669000018229752303364043827652922335012704132010729782349131623207678628867356060437118874637840289793436160894352260221721624344432452364607699616675214240964901019838322744090007666206394147361059037790274503930381244104706196214506017330282869870936733661365043155896545081613439370243922132501625724149644650541846467342409948419128970281547517389350109899404577329440393401871731373125598203225536649506830426682020476149923949227047987974521298607627794203412326854684665870629760168025503728795063546758809411026174653113327753466517084760832295201286306900755388029276609134999370017122760971583976134274063546968396873547514200209615974449468616505911511230777645468886120619393566508812754191702404703329138902115951091428879400721258083278443101298104227649431572536801530517863815901023020009378887727696122268436799208275341676053651719768740243942255164256681216022168106141956159884282848240962785332914817719629141499428484672357668731867219848508241773520846417478240646060426229122149549134690655991782350812588786592443755986222849325320159511246472022247477940979130052279760310626371680667996664743852386975748525609359985673792058300964781768799583253879005563635392973796615621218904682301982116624422369819994209284784903971075645746140720196538826322699422718956716077700859864634804545402230248965837560819164829544693159625490821732089166452208821970175477160475099359695167355724391839916436248025998398137733553541709204127511199677233641881644082459005829517811309914341899911277377373840566077069736455318352349037022394232986233774437853627839749347956259540581484382704399620483318151185369307198087319556124812004929364728999000352545810930677303103856442730281687135754784945768649587964959193095465728084634557344451385620596594188481448361880533594337487617434060376112866649255994027121536622822910529449873192562534931638799688137568378462161646988710096212157984138088487403685536851445240278846093200575682858985012886095778315821798431912346720709461619568775437737700945236355710527857541210972921324371030828247894183307299270828471420377663465899286966917452580881038141055779000055874071185974010595238361100976198351447033152014175452097838202571511526595651058328717756535868108336409136345816897795659885437616498669597099180625835770938691078724499168642628821806820045017907843608116166246170175452551972443140726187419367638844137966468179213769158400975534505396274358613299081085042895656742413061741741875180421564657)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [362206146912933490568995969956112436354498770613258890,20771534851374907582130056791607949,251482546378110280455735950,1128483881385618805554069287883048730539691548084816541,696978715322243508581787191930305257687712,1239202857891776882236440837191648024096758029384567462,1495597204609294518602984868567,15254885853956009137859212679921256947897879263,362206146912960723127965400266253313082671798132624180,261151591103100416586173243,30108635492477640690516,199128550922680096129004469956608362399695755752134387161932909497,199125336997530765830001283136533003294850902785139562567514082274,309521022099644417903315940,148226772090841157209227410282023701480,199128751789935630695398262297810356960057454820358740273808231418,17525824338742845138919611322616828,11419179479152821975770417750343468787468028927]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 259998372307809580859531300545480444378828432474432584260971305490605840423993711175688988862494757425976638571366302665186637321474450614382894604414884414262511240622224135902373878483783661306542482465306003107932630544381625755956963091386085129697588989383842498760839725647258099923328588324288958048233679722304788405076859401093673251661655722665085774558081923754109602885027266817452989444612483205573457210452049767008446175759569366436581234312223099493792046625164822929157062116444413061332745824159328193116720505369307155099967719368607496531149717064414520099437297461766525883995948268094671963634342570819901454597630670558048214928790672579000788378278666198095940722705832923786833129061297912194874022406736761719355228185238022963845929227187247733894720759806781605928897863577536177929851314744919594668155619775152664984981938183867018346012064369563124194709133826556172125142286086263716240846275813452777972266424412723803035921407852684060111284243641436684822342271139554451821639699403531700573261728750567848843264189454066916535275602863157887960698033957030665694470972771450879884408611907618650233884580247619937591695426239703075750449211407254011657540850926708635387372725534282404170882929329460307482021387118140705979787718950894389349687378407973175418624142572976381207247218102788102021518539466967771524004724281539469962188526972872843181331232190717587312106104772353549302388153864258987813836781148203484326109719046844463431555478434721074345200959186572970315110500863518764901634349308899069650089912829437839288713271502231279060985651072082663078316335220882695726656880758057014269189263378102462841878021295552465426366431553677238321549564920695072336192559453026395049276206553178715445810501266300494006210153723645111109341325743155144333307121051635353331032678318667634670064507472744854757508442155744934837949027445174965779959679618433970845077651948822076899069687411092377853904831373229487431273443482174040962884304638934749399573487117780621609435164156216257926681650367704441009174491953391322065176268291889399998404900182191932451126893847006478359710306795841299308048137498185956823758189722007368516339474327710873076237266782421288701761913614366185844939360654941104412299123683890580653126363939788195258443269976006628039214608453306048530986110993824133313041137793596923467254844989799308192529242732377747035425023903157575235836741407921231862301859511492431434941079823726337047920203784162057353674705563581008071711529743945847002823533466813665407616319330666320337174214581901486413723374049298224856669236469852832286444605388570309062983137375945179506975428450812454941144761354359931568593407432271080647245787602381412088787976002820642450394006934291349086475734784594308934928352644802950647515836)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [2060145019929677868381021686860,2967192755510751154741214985880473078616053913470497868928,309521022099644417903709315,170160981271278016495393566037111688329,2965949584870438572083505386114458930760458942142450297395577178180750,303476393019532904718552207,3060328028448395935784543341712,19285561664836556394667653104607424244332558101954010319834387,154694905899335174065133257449419112206086393993882048160937954609,766339125258518418349693129643087976816876020432391497,146230008974524626888741065815195405655,896358498204373274554833287121335790682814350599840423239240377966261478248295040339719376299,262354613243984933541957036,1197937504737516796547455899387478736391602,15178731174458429274127933155990404096875939659914718695584536425778573870773114654167,27720594786734227396495791196027693367875573267606205671432016473176034786,1749122745862997167005313376939171735194842555087755355893200650081822300333821423,27719085029720866960667289843182820268557849587518543399373074671002078704,14814480845828478972191082673247425383959838319547872982370365456994822647819822190079]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 223017846287696283894949624107886147206667299912215483482282596198686971898302328736176800858385544839074310435585268210960503306442304175719087527166388213271600167927259080086243929107267367464504975475993176035216381793306052483805438484857127880330310286482634649210102888315561426606005263165187272136300968332714599864258953618518685332481328730487683938483255338662168047990177454322130603694057571967646482777095538626946611722159662953593185463781398523288701747441827249855287793136843523221782138591272500380216740743013830829584875205467931696510500228067866231369513925804212465418866952067590535385974074484494771981718579891522604054686014278310884661830393100818233329912963810567249625632903702440643414628724347637937810541415216513421705548449919819390704611834660725223069115900615784776666312053558227423854492942828878407406753570373535890933818002458498333722380164044607012464613500788662469875545178793603739852645107937878325960827081345744575779056594231232719258402938522782130285862988181115852248269585450892621257282994237015696968599646603575037610904202253365770125463285388083755465623298198013173882704715806352755752362840007867753673372706827415606400250204353710182554905650364293872682240340043513247178841981843033568759382832000062507067722914370206901141302192679546636038755986615663251915878800784721875360120123708836602063119391572087220664497380097183579998143808884072853264567104991663810027955128356360305523861436319097192679142594956082234059772138492386029988163560844231097182047593952085615633623784283261907186696115403508444493864139029424484505783942611103095257387109075422194090527316070008729713527412392091537064229795040085550336622961305861232327721321719977259107384479093069213061873888446642508106104190949455690727712617556659465625780935581152708938957791773216454559878278301900899668186913383679186499438764690251684605089116048598180730440437032855218780562673456725715060398556157080045961611864235480935552069158536346328770857053943939824145775226958512415054519622082395022649413852253321960884780936485990767514772166447850973765984388038351293855601841595256139308186837612556558240771406998855345407304790667277716113184662050947139894756508583289985281817298618937443421027421595033308519514307845044840308912588983292408976001602670238755574837553574154312473251664278704098225603581852978128602761614301829227522836921939529553820628174668128365477072239529997870057794147156505644733643957189240784274769475773200789372268106548073860377268788876209776090646573968547094418141121059476833211515624914837190046971996752930592375373028747581281113496952640549410184034094200272863679922253200108269454299359102625442231051688300843461876391881075847364861060869331051312807690302439037810838183970878308021)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [357100002022884023081284540733254229681858102554791262069954596376,3451274720099974765563664097388725221947512111600036538825186543685171,15543159560587322847206877798621150184212114896608331139874651426961034830319955627643,362029886266170619212333592870055482027431563309897265183493082931,289632105068888488423798227789245454705489059590900557096950452047,20771663611645807696890254180503460,184315394075480366659596921153861627489296089821470639941843308504,19148753894433774976580748304207846,17525953113521151155734453689274347,113022128108,19796859954766497149765733522886645,184557668242263541492529126402343522034123278515100716148445811562860662771708,20771465473534658226856232986628095]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 22625940145387911287616925448748135728093835624107798036371240610711362339126278734808012764506197010895840804732810508953052321429129291184012835421194172559821602371259544959146858972972089713943669372274145274941525492671242319781657775104144993122349948070200972288519063707751514383622926467850730552850635626366618348355345443273899506052851119527387738233195834664481430025452942222054327622263667852849716430370479080931472830471420346734984556625870363070134179807005886665826466098746850713685118704759754280150769642449890995718343410892585194221038547488438921344968880892804552130201139240903601738063375454587159998888635282359907221931001352022384999283270301775327160693734082202571235331093842223644853147997870143198205515507178734242966994625421881729208951759398253046688895943773420846807066976125531048318026103659039447182328868617757711663480658544614098361621903994237648374099976185820618225773870201893237580639849289050674178578117523153119184096309702792431649268762180890766229180685377736661311016643598569201300392351286082305194046948494536664413016684372638997778113007000645258706967588536084802451695986613988078718594897806495559724119970661008197995993590004619763380353922647691514763034438415693836075199242487209499539248193998388938170522039351836443822798039517690517347341312704257279952002018032233288312941493086205963156457028954520242422684620882013554654725930140222796722118985789928736967048162334277308124377688300889431476011138056613367576134076640465573082790130672024215691353953246972699801327817657179495574989793358365194788046521217977791708852469072518024505332199949903632137818851540019577385065110522706902375209768045203230063078675600763063911613807330965938622771149225189276240362511807506569232796159593626539375504032925760988021015553616539815566066619306483417715040514763448769949728338895263968182291503817255889724171756300417591117078488940828036233073008515460128189525565259880351411413595267245013582269699981591875430548206010371504342924812730512490473567872345742934911025630952034894229219484991901649318562776734624809701747552703789111017464905786611783322760519882811101759017776642047808731388623837701629893013580567663548656414930725452683354958502976819020633512019469214530821715099289527502608304623151177937187636215120192002738004521071307535881893092798163734534393401365303644498096709537573359967249622392851283618636276458469564176073747426807730502744866735878869785226316626139461781722895291865555363985693721542898799069749951103660633134417555986046100414475327979521165597916206708820822473656445561133864930396309861946772818949987531634523759708291500499180279605626120192582383301658955962468465055937674027858390364058308385277185902651513793949045283774339738349745971099829173314962126935840)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [2305133728673088164107996513473014066122176560496296218799,362033502195559208917763305964720272130606394201458097453195743428,22499437753352709399655325810449027532185235417254264786014615,1328619892881912108783016750123855933526427,44193101350849078119471818709677335407031635840442631733793190,91514336290083544455287630340647532592072474330129271282136710571028545578326682048287180,357093372594192029828248231322004680139454953208131409161360658919,1393962747394171297345124245850389884719595,34536322565478410047980,20771623931068611458121400266478062,8544950486745195498109434791772102766693661794434588481000419226355669006795341601730426179179007]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 19602384471966164189167362691326073892088401757844476367593240000751900011397620319097813181321801000562026121747637319644277361311877771861787524829729604772566560543031440126744738552020830267421915889977160776458152266865279008979064751288460156259027961373617774813158326031532833538107480305379246278453424807969234001464331918015581163499947756718582420863534741348456037989522420864430815003374386119777008873178929099374804966742584858567094243097525448148564377264571690533922261728640143602238977077465380073871547968245650819890846404426864914941399739459808603048149309053852085178015566347594618167191543675509050239939378372381487129343942776673201992385184421314590434768414997784238716235772010030554639460337156697556060198028934822519144872070294945690509416253521293966669319940010223408877323645449936438416303862969594097218312659945460049295643771865971593214660475266003678422630241600875497935642314664280180492546354476208607324313017830699680003633732164726652394744297177938817630844825224426953092252607006006815597422889693843744023895133966663839568404478486226032210305118445920528423974230041611065779677772426493290252260478019867606454576786419548709201304924642407454464676256283932621589583361129191301265509786089278755676641690981535274087716996727991640170196881983130503156530572755024705070359115454741962930231890288695105054016597459740005066776132688984377665022906367380658862702862717302861677655314779623331543551650588217826582613365567321631022255355200935671097665288378123839923562170213561607392189032694490768883612098016756761639161697359848600222959228688420057521068150112996337208584132806832060360176519867916395248860387801644182248990235074645753899923518900770570509653420645371846201694018026674159106996181552542317268734794323696221879723509495463113310324847336364031738960399579577636786960521340862805242049760214329799604865659833836165651273122048437829284871430288236822455928052787497637507104577574543977339224456391080128000240456852974532571280639352402090163088403818242837829870023063585875839151267898326612313276298980603328669288583195252290683918749187392380127579475112201082750205022333634963181400249289473396217615612716089580631815734988909122782500209527457755456920560432998237735201736632411576490579301962166179596019983947564031857321094446310933257197939895758824689118158764056850426342757994107450139413700259361485898531976734826444752542737779797525480820922950773639297791605233746315821087915122505063250889917162789262541034465580599284057493963617420813607972193458407037950208918396170168347852697161453047407020864528296323203346946943125185066417417554245526256567317975201971622498551960531714330945456421383118279561369935360895038149469136494109344326917743523742228108688230936)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [43389632328719582981700837663506754105770534343551235316142864,93547256490385645141558626007173070038988283761426,2305133726845542067856517672751096874393504295165091795865,170161143213603510025399855116448650138,28883300220580402643788181124830107,43590499584251956766143582925049399431085809717774084420555700,28558890605644399886687116330554293,28558890605644399886687116330324918,77654643549778965184301357055166454581888991444822869082494003934157269166409770865168368785732817919]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 19574167728200115892681411717659466182318410824934615103438017229103751943220778168398535315901736548664880307127107752404890657977731384707644087819389975965707987502591691964104305206000358763149351202929113745494850948785057807280827202237479248541592729535476694173949202615975454723149429510001429510631519305268348036036319704906468762811106033983174869878709921921120594601922769431455712847037483193443571694847331985678908573475746330089039702650040564975140939158442687040972777902880643512436366572272061197916094543109816467609597177775544504370593476900896506630392659099365593154030911526013122048581629415596069152320622520395601257160027653943269190412143961045517730150913206437100605347260166411241339294251198707016872036594282395525016914802977342321689451101151205352509652759230080869512422647529852704534963347873195710263753568040171747478931199514634414556891758701614291105353207085063163825282495166625591324771804959903436380314773348125589366536279072334547234993409200378379316789678158151178518729252782574542681989958353249939595759604545375803138643705301602659675813091321815014343203873320523883774609642675257762311008042633463012963484920791745778797221838223969991825164474041646406949981845343478818264311620976908447324399131341342344828994882069209332333732560945423453754236444858862332033366612298502620749907472305690123275856212453798061287696444380989813001595023959078623288343606067911124701521315623763460308423272707011103040064770527777528719163991617685031310596089129200747321322712956683528176897381446451597193961019543718962038077565676083882910774261041498457123215853643522472270691512700752965019201332025003478807838684947174060155036812231479634401353939368072975947782592772385391068174816337249292869036232153476499647315112676604192406462674867231225096544109674333106870413146643561243912681406504581149555198479621229757245654831060250739899707068416373487652239772383043315511136067156103329407739589188730592084855524451128319381938361587280878679777059131721863466492743201278986197544060693423431020415699928818240391726611407863939086534954617407109301830506195886517558460376914911506139537838196284026068185403682080389511036469186922477022443634835045356040870078380786627354444004261516052108125595531353133158992543533988605619686002625849640553128510319167188135439170012151922008346140238057950192475953218949423661836930687975126123277615333291934258854954323241169188471706291682833027835872333581629250902872890525290363960971121123998033712543889109052858765022812782604715566909590277667917919855512072573726035825312424522308994762748485755876709062569514135097634854673664033754213781813390954410211551928276871837369644812891593530973202339130483197389)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [281388394390324959455141317474499130174972923044058294,1238086332150018887148714644664,3828773203368001313029646342892361545147334965964725186659186515662017,5709649618637826517262840260381927740719912202,2416721324433108794108999128337,454574999820965605759800595,23964494578791500622642167200375662303633460747336085895045596774957995293,23964494557399941377466488652361041152316421222690608136264549914328061291,14442541524448822082642351305315694,213351479155282400882130539420792575350,3733781915305984538622387311992,14136084230335337219413991392906805975295730665285192517927324900506359175,696982701302320283691474797996245011944841,280501931785632422989288894,93547256446837478030520227552928802510721870943688,23965020310916349987709941039547361849865088332945561957229999961466361319,3783299521305050712449117705704,107928917250582980223067147394872925911284950051155766403137458566810044635366239213082111]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 753219819933967362704378169205329722238974882538453217967587823250097568901401301863278009562895779759754348244391484713263303878939314573135295550155361514368554807881960238653465600047037687390003010770764451596776198942554472784529116928905011803091002311643744819586257399266240601020352494633464327620695479238512389698406227097398667205517504211320205938587900002736542520990716459750112220853450405247990390263620693200275043562131808611096941478268461751195012473767596873651180099678195636722924847265932222526962152038072772524272664413736210750201303785500902745881852352132509632439123547125553005009236123293920633502951222538491707078448177755456425052054721014579804484602012119405327760872101717013382394633231805633444773085240167047565476434645331741724998644451471384204819403683914089205220718595426520044066156038637514300443732012825656812844594214691735877158663364419090159538842348084059414197934739085272953969793949133718510257828008425486606272217347936995896702322393720837668581603109149485739132410598823172411805011406327592186038338483268708018223127871831602106893585157909473247496855401407192664674421298552072005110826748464123326696793882642095431923888318912552890126161096537813963322510786009055180656957225954715757077411515284912467481021455567375180529436578895467797618728271685429289766565157055994153039472017087318366870864773936313855041484245339565632104910892097093020820272632208675510582551145972878906661768570523368874668908294358651690605243985759799823417259855146160297805422422471973351979616964272764294177462417634732576282331875446472538388297806813402607311488524553480000519035534192022338987953847698023627223869413359314841122541324960456601596282538190189494359025038787211272910446890833015369656869159461862380146983192998981688697938429205455169599014054587640291615281948713380790151415277650758855375435419117625117000446239527402973255176048523198407987696016617666539529438229414248001594956210212666084232607731219072599177619202166075300988591306796789081471171993130000799484139479388583072513262655529377302775390211703639138459395239288707126226984101065047705204988158840418238886146622848663828305341073544010335080327392979036975733701214467711160501313944422230543706291183456264073443403118006387245941861117466624046201917808090951624554342325035735949778308912955410160556067570923006470449708484493846328991832395218489166448730248313651413739965107235378135023584472616029450283329294712812275876469355135360453912473924195513278141664197824312404992792276296408748232626026781378071235731542034835945815642346493294357373388651818541804118106084222306403007409104913729350408407432343501112966612982731897722320366898441194932438080078113575896540577248937968265687952087488789499578894136559230938987206795171784524)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [3065353294455849480625847827983400325740205493711706838582,3451261556664646668007031395062269638932223237204806204831428367242808,613532320290394,696978713618273499355357021874203723978331,357098796328895382155358355892507830150520944797786323588980299387,14136461669588878391822003507617336153434598734262112561490398902837466764,85080896432359708217188662077546976912,3169357431523880574146397099724,13805016085262928426186368321155790953604929464202698273416995052948969246,170161143540459576129487290346199013157,2925318783127138203160315259385723678505454247307964219358782588868453,421298585855539199796122311390145696216631839225586895236496906091,85080896363042316620249683705732290443,37783219778019406108556,1181543462569740870747004216986484062443410,23964548510206781642094990156756909118979185374280193719940169267188750238,14813784162815633208593314434760047764058846753167490423671554976363936095455840196531,28640030164499559346984915500554167,1608232722167172359501389068256487918277253302380177032489820840758390356065802177,28559781922472685360485037524309955,28640030164499559346984915500554183,23964373237639537293427867860184950869790994084443238744768391515765626869,8544469687563838476993237623275316938798403374513840923409353158362576038395852061590788270872575]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 1517276081901471818804825050537457237156265320244981360819373198169892148327495034395285681066852486174336813982692669772365898013051000274284484696493177936098772395719777962643889943587662667415088911466288514346826285446751153792301898165479135301378719281497282608181859971752990113129827661383742006548330423198352470022049813754409909806572109730852263688630889613641970110780122350691293640758888488085263642045359094636442895068322253944053853879809406771700472275675219898215475592422282334927603678335733040712349893081753370216097381862019837114121756878566923687559901602147715555018338829851947909443909648542983118986782198187377251090707468464371128720498631374857459903310144712682666586109225735437568815032389161146660508131268783024811761867160688509086218655446463274355392664774070327964827141537655433995979455204401558269254815743032942852081364574315594869975125187096003449608030967842128987962700534841683117888865987585658554515707248293591860384769609422280748008393920300654016480554516237525855653836901448779962052060867073560771064798285199002055524764679675406778122167310038715651464587325954616150776137099255678368133401142184478283646052392915388961956386657972448236266107362744843656879570515265917487841644022817104125727802885452203283715440496942198075823351118330520783125272150328598570431672640751200679743536569636377490891250747006400398889202761337739318185478944527129759960906532542225505862511076680213981909927974163327043785373515093459493931072933978007366287357529925043708000836523903982098647312678590490868043748259776958266451674371201757895694815175927609559214441288760848726189809765348965446833644169037283943992576372641873401532607281043345512411149403169628666595229468639094802973928334324733385819130540184012729748284993048466643171464759499985664847952174856898526714500524799902391448929575888216578006394736452478015114890780886469440035367890006801497951496366821278182062933358190823328280621961925476045604628074580175245368253857764455460526944078502251148637946207592590660211885699946857636383101337465780232794529603970127786031596184941972931247544311803141620062506637450278463533385224401412738462094951053943729072981908487490056280432722230280596159739631693294282005510696795876170022507678819504353444976146125147129670457542775686714272587614690599980860957298962393159033452189536134713223740591126869810385137741186667434067689366865197735882737010849741118005327226038731529422778490282670884094045424390136837734290889305483335635280451063228462301754112022001382992447226815805738758954117221005425897383965917845261390700921760913726948608873834995268552838840677936030027865903519063921343474649438266070221807157084705184203210903786492138858741620652825840394015708285717909894289696897061738827022076743967326216960448726259613)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [205707556094071122371781121847463591828986589642312597381987850383,43590646724778891036546822670864520497528391224886756355758320,31878207810898504997119,16771488995222497312867021495400051543255079172,1725642293650961605897051707319687107859541390498194262583806345238856,265995560090341356329392548,2535562346734827658153605880240,170158708690548393374468855187337173463,20089079747776542839858692136165279815853420841509591388936688,205712377055344426277101191097231583692109245159496976160908270069,1344879000557802729724467343815715375077884,2297877862733449157974850951678,1328619226888314135410025012717486547917311]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 14962810122211432278118027691763376446475873478727878056981656625379330122479531480183106687469535968441370630564637495084799880341781398415627261542390191651863382204382647605777816516068919299821058038272411783206047212318771711456454735859261680197536147703216771345047832669624480962809904202650358405093485601735923508290620500013606113890998570105800328703082491737492001770965851042984943218728915055800012611835820048918576401179765686992781344943611816119328062846823481475578999860344398548713063075299397932026404144928496553696136335488137661566983152772888422275555566391580646203700982388974175444661401410749084500414159377461148035929468564172830770375951372451222188238276503491852180624233447725939451291791118168963204854397475083218379163400668142544062878666436233757019415304765975536184677886762234957358908141062916821893177535928317874546404160019649236103853329037754724665144961467651571619826296945549854196598357120393156624856753281671025805827321243289873028467480172848493521014151083026165300844279717931033910024927698731201457892469483269081601847720052886804531004474019217540338235173463454141350725286687719451742765063211050196933876759600941238252462817021319491506276186388956508546935282957736063109464509671846493474184517862683194573581441443928799784043358380685255469431934623304839707767356563590589171369035167761609053295262133052838684349777168277751611826606842967985591437782203895059533951093016802153343012168684015318392682052407942490481288390437603551181097785172665195261431974295793267558187145363915713794768994728275709363717566279074233558788415472086562220128011178407652048036494537828415939029795026999655088021263771531291307098325806085393593072650130905150080030807401589150869926144872781927634058756664824637507631826320279424354691625078428727667351557095351334297998666738796080729551082532011300021382725733437995706710775921396693105313640678775850208057275969304194363435533759709084162840994831912479732414312356216818284694011433219446707534000498606041333214523481302084216583263432790302004446547649812511216955461588191512540833854971506526671269991206014209005529663839426182035873980474213096661448817911888476488788451771553171244818721895433006125841535875311609470543637270821131307053378724658951022838439490839194050388231749802931597748933418317308753988183332518413562079064142623117704687400494336755584090250526903936541584668632506977291788265475429070879782998692477126357957713245364313934081647280499953357826039123761261372343653512029826952081197085688321308380797967637532894292442176350062917118721443230428562204853883617826284135407896460096960512945868690489802900027399992808026897805248290224139566295706270879029807040781461469435810175403853092614021186003246765859394733918344752496186588239544924)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [2139339323665582940298316536400,261146278368855160199469718,17525230079161642781551471453067963,70712140173985519512209261477692653002303788746071354915838662,2452274253779812471100916110484904113635018528500698209019,838177044918550883725201525376507799056201604366228341,1633462372837117075668693190170557824293784,1631261089158595347488804394838972094376931107856404343224169480215533,205712376981784640315538525896030926388894404345797498296095366133,80427705743798627776626941007800327158,85080409565402373894641550811883789304,730408833883995470349500402354559564512207361446796282,1393962746258296927542840134198545238088703]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 281527571204615620580086533595980137633972590054011934871342791627870496861450080080772928379380238770691819475176228825451804739075594889424185388388755185614942947050384035848138550755648258588321965397200368026047983924890991980445310739189114410793193266874469002469031039337852949168742532040425849463314961071509512605628481414300833786259157279699222186854995730362033936765692566926840720483651640727529146749032708467763565450572273510938296411941609432606486633531496519716462933029754607477272342783445342142279238455470659730842836221848500396399191879597888607733001852935414411016198110951838256984064161022266416008103635748831488248915326354110699105488851529806917484373277076101119585012291692658980772931151780800038549355720669629195265014299606936297042405937624574867771052111457859076222598561392391205401622851788696920449231569927522237270188885929047796034045267233169654347294536880401573794715407606836092671254802459360621096110112852948558946303072665252514261257233555655563217627404115172769933015407870349520746361705968752620467482492703635187401791312224558837441975968540159787127973815522788239787411134781185603016663360720708081936773160527155861567080584958010170847186565447073822102630100324784668545104888230884119989018161570540661655482792603521623728960972969407247292532846587709608532369796729803934666837346693345384007914264844552835748293697630285782305083209806405220539823076636773858893075375008530590411129997873736455399401001152933400187042202171148989263382720139869447541284410425712680874340236386269309830062159448936079321273244398873830561838722180185849262834824002874532290507497383530935790524242091612644948338332402228753239968253364984841977661460648564343744198924097924188966004420844554321644160563688697376058227385303262336458791672262247093335108275273609778479417452741414578431282587970740144993487821315834550382960779646231104583231093361355437610319986330604557186357531984624076508702934671584281518118027701180216077637481294710537902217065860333748645347715544670105186479705215505092267717615410840882313565531560539998329077243589460091475659192605288372215031035083298034111012659403055401033589333325253669527286715796232212482683056828045580876899625545470138654586458679571443243035618881282699673002618940968088893027507963897666440107746109885994992558334646086864675057744765775757836651247781881710964313907764565364151219670955402800939555220203074861962994967221659033659095375079756556992999483019713609062881801412103680968715051413771310156472370798750011488020157922486911973203304252861726269964530228022549723995346068502399266289639175515506082879118494182033601936697036227020774410788475017871921897563988613610014552364018917154723152749492489340783245810967780669287632813616494267725255237)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [2967192755510751127509320711607407999330914873554388540593,19428793812594734626689225359265516419826451599219442002435365699019745809526074006723,170160981231625243708859417549986225454,225986365603516221433988216122044472737,27747594198527414205355182656904663,2354194539164395584165981900747284325883419224680947670506,236630168396481928782963299904695983599,170161468306616960515737064056525118960,3065272470126168014444254921345027787082514177374139080188,11419321055228600831844480209259438942748368383]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 9141407465827475110560495694192505853307493174937260920547870120963941701569234791069592334320129597730017800855847747481170568267322808769880922161283052747062958343484162646275513279057460894499160171695159392344033881294501069853890192045828963061499792119455555734062132453342532805936147627407695659458499690233902050124376565091109517156254462406473795821472660428099615024380057938908103400280837236576357211756782961396562741010604730113827325811026108714865447681683071053044846745805754860439129841858855298828176236402756293752539626909335626634404648081862653416642763149801844501002367078124714756070871131736349721556467562475645381112561587924229511249762036616192092425629238002994505447520574861360927062675426850119416455093566052037752763015187637764545521621030342251012503413935685580607669389302135321888361046075375759706619462675495081379882821193884058056178939801310874056429885116569169706666831542345532918316036193720603204637813317394060397211498888374957571582004856488063684640550596645807033984183611096165997414095018432229141685774882312460194302877923696990899996567360983033087528105681818330420319743929674037947723014866293638023027822229963989438931106197059746310548789848183651986743642987007926853472852141683094935565742184788670176426876136473640453058655229620899771164607294216471738812430594630426345265920832731469320558557431637859375290155876827595180423581028664863842465504740002684621248017776111322419099797920934029361785800250095256081666583858607045785007838543601558499433991546576926104933319851169750898403990246472717964379692900665574483641858617049500249948169274049905316527204489874057150183404959627198793720178102251501612308833418944200411728011580462649015683751675786753723098572754050616769952226250368828374971779005907706799884911525307223728103811090596822308089268642382133290575993669503209494560369434324124683514950713884580820621715314573105356583059481207846184913282519997186183938155849551358963080854887151709308728442996410885046533272021943477963078435125019896491915014791923732506683997079017572921403482881586016864705681939151894417252883361882316110669368400213450160603780180074020075168286220324933271668437885942945427314671869358036066028825434339729247061359972008429548623665138877465900089908444285015747684088796604954128817722915967254200893228780777788834856293703359643397136401905054829625426621027845256359801054297030356853189587252480653254796664196768008733879680396478186387575783535085433133816513672434953387379634902156452264175622126840957746298043487228249236117585942506855470137731870732938387149847450696814919110658338476566663243199850301048705551022640140774341438506619801579489498060517874886933999388504788492540235277116632588131549756804349900122282602757945917152756576602433)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [11419342834629717435670828586998769538481217028,281388394390308625901529112428252888193816198169910956,2305133726845319005959353659169527363070714519478528532143,2771033326279917353642111072751231846678367675988138155696,281388394390297730219647663472842695687343080185421489,4340533249336066357441878871853799682341830018688727801522,4340551208268185879576937758733024100027575550787815890611,4634547903972838232635097119327478372640013948929293049527,4340362639480930897158819446501167714327247463747390955192,4634637701191420602233739849472475912953536439404818751164,4340308760126587571830293597579656516033474265806702534333,47139003502063759444647547581085696184093103644350,2972677039846907583,21990050276291109510852,80391956888919239728395990836695467233345857674949,401550519748562110497545601434243633617526212068757483289449750214,32469494366986883980999,31879504871771583700680,31878297830102413663947,34241048387993196060364,4634547903972838205408519513757577645704562062683959090893,80388700980120254257417326621827660572565984534222,4634640694346773855919592124814613221725357436057893887695,37783165730425295494864,182568018140783022290427601,17710892081741086613202,5122600516452842411091112658592575978822303370866387326814682748182227,454573966370951908428537556,454574557099107831360839381,454574852319145377717313238,411052636684676875802009303,178940503388830470720085720,2561484574323200956466932223768480971976790839177222340019187162963677,411052636774753270959333086,3451235228192005741592443975248849569874188966716562079212942326390498,413470488450011326329347811,295005646213127108222672612,302267466641313578116734693,297431761831604795537120998,411049685295701477432811239,261149819783396355015106280,222464193916022786269404905,309517478252862543549980394,3723985993964926137250409635563,30506893262559936794384235247722220,4313802114027818071146174141814629829497288658324637116166455177666285,30506893262559937262784988800769774,27747505070472248560534815502556911,2139411868069124898237791002352,2535603467923406563660082732785,1257898213499540007081870253810,3763488853161210035821708500723,2535598628087192530390775521012,3723878398533908750318340202229,3644646609242095470455102660342,1267801729533547841065360973559,27586226269962689858565980462702329,2139310312397661472357356461818,28558890605644399886687116061892347,3724005336777985952314422910716,27586226269960476249266131072343805,28884102429907475285752259675840255,30506893262560675132528142214422272,28559781940609966855596449542987521,30911660032861337989466492813598467,318447792873869867814945444756024309532920693245317897309307218908280120303364,35049202246809978369700637818117893,113090691810923703699798468628769567582021231456682131134140863712268273213190,10385831803402543199727897004531463,2139398573427604529220867088136,80425758533430589018134332803845349130,85080734133484514815455886989712056075,9946829340583293572717979804469909083506302732,236627572248052661368698637317915696909,249922448552422044208484159472370605838,696978715322154381731119643679941677178639,30505942510102213245252578808979216,15879306736797751089067906475286580788673011473,8385886066379031834405316965822379625117540114,401540878193847363051395253796025414503406168758073401877846974260,3763488851832684163550657044278,855424878403384,9817686591979443722350208165142331,59621786596798494793532,4090301396164705704361229639485,114094038846,873017064447807,3891376191272148800,33950195415800334385965501222176576853829724364746275495763778,32468593693245193641796,32765308862096431931206,285339111073832814094212936,261155133040171328833478474,222464193483615634893594444,1267729189557044255246621925198,1743171918268436964593495236432,44396690611808064108091896699405991775734624341490958284382034,1267796893830773849479407361876,1198462580962231474401328521046,22798696191397717548096695399407448,9817716302540534145429395420536665,30830500677841897014081954002165595,9817855000187427831535869195476829,10385792160306032874743317551570783,2069039090078490595482028491952398464212832,696981374102783336584288512222968354365281,800449013035324220905290040298154955592049496532099760315431723519789074206580579,1203382021391119100291639982768276772773737,2047366044968989874670030739734571218853739,3089792398780022236177988473779432734020414003329076715432,3065272470126168014444254921345027787082514177374139080624,2305133726845319044070978754314635270968796654825157844919,84413848238310518483601975983714885562,27666464563740470516304002161762235,1053679842546887887496870159783888872688395067130306497,948671028890403899635479543669606306513998258433495150822116238103221755313283013,1043084776213894505985882955466285478434700070960885978584797287970116237647895112493283041279]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 10348379130236381186563772204883359017498691747047384655070745575724941213327810698067219139236843962208081043426249050250510853704346826465821246662877132323977265049601388272503862698440934365337175214815675140214468098976974646427031401488062461543788483162431603919545866908306845594137021151871844218072303273531481270587197226817694337355259889934379086229053970456525557790261535266539360898743865159972805767578940073682632797154958775884154217448123328844318457763041423182764931491373875524783029518248391649082130164824602957663186332733146946370713844765215759350473665906021097190606110550375771467950951041465461515542514169366136013469355288281725847207890441317361440529224217913968586403639030196181632194875543025811316668157321041047247983613431465478749010611929620453300041041386583706813748850237499090449050505281327987582384828211599413670449889270156340067614185837286833029927444452567330898114279780581339737531996376065677613790089148509147174326014851563966119309555161841558128556797026645732834662874420924652848146940095661072862070267685514955979539590844657338680319211176995555056033464280013456554223579459247136219549471289365742959508379875866510311379923258142479308212036411156682474671155529843881585819080328070701891079387466772091522610274961075941425115049373798159815591123986572650594688044144434161954171461835385680987954933382591470500845611754676621902197246507169835438704667265257746923355505191426030070312958920392986379272078132671833586224048732697805495499038243162174479988553796952560037484062519557738687237107470574178160086715076558554376311218011956047095181842636401651138647522737068118722444555734903204775263451125841276917312144514052926220542577149578159604724595557517536611068620238960087278168889334674777006157475781102292322228590503418614298930273916764553535825629486930971290311767624115121549147463989752195073640245988916909710081561638490060799733441013579388309948654457346732570978166223172106998211998243962355946540904615716019125813682110818677902188184994319546099393396811306852123398203055696320668549165515139299048829489475681802670841159278778587353524481753984161074834071270583863161059378611432346222012957755973020029537292716333891405346469249800292616452740108878925862565624317047107138854103846800470591333201144105823332808068508458801855908298137916207849456975666387029668888798668944009230269692901538403656027371144538594059671368889650919602067070475079412616620665353546018731334200563263668290826359334674800208891206542112888604062150563597610394768175419157227728664568687694883603276205183662025311198543961691684054317241110145216980693002227833259722476029583637331313462877047038456009879428495563932693850738768987152826134094519156798340109122011281184564546454643828280760226154328851772242332691383809696918553275435799821505831645917318025319314028567250189445541417721193995073442179039844585618680673052307679723701085699652441600065951690398975118183793177647127804572966173463734887692861824020479996720873478040096225496365536153445410003861803154099909568737545496144081656828036646000018284738779213660350483479337222263356318775322314001267676776413365617948260934621188196172926991857374515625583463112377911400822917982)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [281388394390297727560867044409419845035933006934728789,28558900509164714133658722028544086,295010369642650810051092570,3289320851876886726322662700792947212568220973504734351174798376329324,265991426019929860462764187,295005647204031172940554408,79292173474836072524073521332666227811653010645221,2535528504485832034396907987232,184315795981639913277751216099527539354817158404219102752674046354,2547923963431758306907460111051068095864909945684725057988277160796602,121359984092354780689744857577536813009084245647869581557144269772018264645951962950558145,28271184297543307868680250644050649813181385091740342813667989489337917944,28272842538330813296605170934645842244736771807490317349549743434426540543]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 642485587691630352739390706584973593694515999532511249458158269172154579001794977121193703260768147009117182518409179564826453736735843001398048841203711685760845754191878543037249748361359330085335206383315876412608648512689561445640809886137172522317368690253668555171277914918974827150791242765930636558061242088176492085040745835569142106005536044618638311100256437974958632240251025552527058242275413104813416387438863537911775566557111362826560877972469424930145215407947620431058442144812856627438055020266150695921751664414523923565965643723288686708401301568026989027005189932028855082858255447668501875722086670932917608278021115789672894620327954356230884777351238520627554490392357836228065439073577275205094790169942627500016415423440818604826006148833888537832890474716287852661332038455799657603112726041393753145444421353277408128552329462617348345360433431589051646209418142538617110658446547603041966778975642477086601225657331692467600154346875339489684241710481431156395292008369949559439931487380643860817776887445178520005724088553630642038175357454810899397585057426609157320555508063397777078625155639853228665021247965971012761083767041589049556006820661914515636836989983516073457349757934879822447912666175370801923743342041088095809768863592226882531822141362428089071450672102669055826930686103556837584539703337261896474682449806094081023821892187233870389596265318682460254990786094488056893043855263278522428877908054630842296658795275847071466848584035228138939037711362816135525978837100184149122729532382800393911544154639898002573458646483257252311978613333949013944553673564377166342887295651156519615483998400695408408469876755517992568565269948703293855201313209561926389728159503030686218629053195639247260181972017805389147750127356951689172854622085969696845608372624974894472293353596465080497409105305423624754297866015747148197931272318766150831571362633471253906332752493141396571773906579012357602269155697506789683830701032642789502414031968406273543294071189429019422599281481028268187779128722652388179360926729110615901334457805569182658659198701490974920747724024282239761961480724933876383173503303265998514289794919377937684838550570714138542209867012455450147977614007954528091008572704695363261477682251967839528175976888943422952136837394461570413437474257073992088341284866527000981186491417992313660017684066336233701121760836741830938801791845504653013972599537965619141475591832387877609731595933590028891724161257909538830175320252801824236479242452745441404090546853587714994533923329753401171708457145806952625369249722341143806832460836350722763313224899722439406463509993383055020378834713033636896691942204054723251254758031343675675285190924903064329979737855951833758483562631675110194468332657559472660569325248840488)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [649561485373493284381941593867173664736529044355211803,948683696300758350914351680446018712796392201245189573539299205516595987596075554,22499486814165028476287986921993925937713298259694983491773044,3289357052173237391055314451252705985390142301547555348976348331926137,691536854203589478524336651729201468990088,151133585647605209122005702,84416120086069619899548297712387515106,33832327020620519832999479015531237,84416119897899106117207531372709471010,25111153454944349341591415058887265645962884521807300851295043,2416744296533159259623604249485,33945450215193973842834,51424763929685315103591044320973803262263958545000533529355251,2534478547100766789471301739941202686287938054403817329373377796695039]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 150999952902230981159656709348353585819010878554591182884041862379146019795324925975925870083975134421810748915850630827929395942319431141051946384010567075638641507827858794987867240948497874335710886484889853371141054399075044677568696586573474252500768776526260269623378334941241275513742955867024215896335309711626344061697920500216720263072162187641756126683524203761515016361225640443844413590949469716464726284759641121850589245650495689848799989970195851768669977163896076126112269933099921025711942940748940672261440848971860208308624813815562706152402375192134752118649712316717042149554365316746551274506628713955028293698899572118678948518711251051479728924420387268520382253365752662789313081102331634368047818755260459617973845235483744370849509397965527538827673954853124100771333104041549468350450441816955439494505687148441411776428704898079569238867989516753745323921959909742569939199574217818163617501514182048501209452135650740621019581835627135392709394396521267808978921296038157883594438374906666006371583894347937758270875273737009792068503335398214921247359455566684749603542468616228015457005740173781125369982547058454563258772761025238120009083966411116712224302216514799733229338937550274033059652652993840991634994314522754422728278113768604765249625512223016710748399100245012598145044283209357628597780575150265906638366420380045481600362086071113994374902758706914739944972741037947550182874910269425163053785032982905438857117089589883118302951418511181394928884177098088794665621754939860459966934244386993881916122053026441443503719880524011367112990789361112671617981438247053601850485266372093991940558109089725877272506799389080803432604144788799389511484916438120791302548913077180769145201247483228799124918067462185797450517639524449267966710738250581376189181842147612738668942212811811559923892283013483459929372213557460940402109096082848345735208960058502812388651988313142210181970048611449015615178159056324830760866079327579401573571954888865938824308008608005461871093586478506703242255401275781240613221716095494958934394174746427044692860308346656243581202621423631380393438464495930756027400351461996378716588757349077864595363724594129186305305750792803809296701652713144370108748226633599481721602900283856261306023057828780562987255246573156267096527281789474961582308307114924312722391799257746759810026138271662528612840119626422843913817236371208967984869046233890041827358227880491563907272758950133292562349945849301384126133025218115268072169644003252577523619178079331437220196721042346273299845250845813153656929455460502803423574608253467093119661944921154188721678774402554347239207800692053185197488118103520970430615936903088194081442430026468020944550663863454937585202465849100301120607404705162807110313577842469858626086119608108762144281150491524526804877236)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [3138931043735151666216069000973023416269466552092941280258,2746513397626286248257366056599981553462743951162799711261,3451182553563637611259245447198590321061524649878423785789291296351264,309512755958428471849018440,11419005193429330775487575570591472216567637087,250569619281835963202543885219523257515,295010370146974807775405228,49618552503081048514284751832329068819810925674550274965005489,691536855745082326217099636845479807739066,5321204692466318951268263443398947808360822992396922545405,121359983647692350964753783357481463525095331849814454407249687565937655624854754035918170,197479430534050014996836674618972973012260358799864703723298252135,273241439523078646429672810,295009041476857592047625603,2416744296533159288207684822404,227296355059295987581740427,152879232176882277075528826136543389069,2305133728673088164107996188845520475017332764543606220220,26612472519234178670709973795005886,2416681425306701372797094356415,261155132445660985058289092,205707355226815591825765788245531444259268442032323721723767842301,30911590702175246653731523834701311]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 10740050957776181945987510527054501856843592296262579902038037362698124592042949179698177751149173032467914437659299646312060461528498127065620336648215433691289673814033083144764856688637558530221904250513230746200114976575474843935784379265477265418772754075310026503740126935380303251466793559611084334546932222348132385734883317114338428808876610952659485417388010096743274606279873696001340979746895736657027478574693876231472918754200228331461130450426697479731354154800263909973166773356978172145269341339247120263998057435566051418419690649853698434624753526270513717011772956395625665604891493172560081349377421151292732434483442589143131009257688284708227122863571022063401358653380295222992876075935173064364124711690093424486742900510829677180614628158138813509444912347933895376282267858619945488160493919163383741226221268893224228451996154493883415355814143756702166140460205087235030143478692329455881326379926047298020603660700230823859811150018669891724431516250958601378534962466094459599046211737085457477767219705939899453862901059351773098757331144127454394750703623043454262070787295328858239728139462489549205879967301828633166224235522100067733095747740406670894240952933827528598096304264818818746855525674500367464339386866975059314523100806120270315321330292589217250921112541012232436885586489476418853684106429613864988090460417504912576932965040953387447623676419505835304119403092336757584625877671227451731108021488307102487902382771516996520414784948880462733694415685290710391491438450659704143202173785134467106022340867073183527151724183893413686696575789498379119062817402538888159830765696284659328325097050123429839894856046180777198325816047600757365114390637473859143240730904588974593651336544564104003998643731257496794961401873454489588619230948559987573681172749983832468460897932601828987006605081005406830227180942006227489359827710124310397742623041704161432072364048754415392926611382833903166090873308509346448244873728449225305672569794826755667705373837880082193495566203280145503924337063214408288050118276206574745388967060678052616199512072881105151495713574459876634992614363504136302445445949320304057093132568618950098377194514310297327349132854336304301580641408568265038730102359738785169076930438866341317838380460671529921666301156901624622730599390346561051767818999350069513989372099872385290149035311215521496554637776352920190796314274084233190067491681484298723831182538187866031079183628433491412792568928415963109761468132009603815299889031148603475384379452465055479379493381465533711322907996832950173621827421023623893078124309963372923819732961546440594812445226698666791880359985357857700857278498221963771287145195630160231249473823391884910794554732703703015417674187593714125044229437071363579543662703352184987440250767043156742015410975283879904599354286409161130596)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [2069039089997242080972546746790511998068289,2305133728673088136880754537185196192392200845291168098099,730410298418681158212733080619571239235108521703532360,696982702843496172789981111226475985135467,2354194539164618700517629217649502402456346735883797555110,5321105906280979530299389062212500981942225676431251367927,13363048188055658846222622076411180312833072701588157552696763565067102207]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 184543281105506791190833847456622823923986308193352246897581821375251971879013790563477152612510938444475464252597122740742747588667345434457554991550187952125441726691141263214069904445113127585082567587548820408984057456663926445996685050472279996902375941980806892363364791402170900006151620987575991774242052167418009067742319016552658151576755269952291691486977346975686559214917086964217991679149540840890598324112887844476482180799972206250347500694969815242113209531328892413747793558091306632293832072256863801119751509281854141679238759934539043561743322271900110569807178890800141885407735004316464471820503398911604906841779846516304123200596070877496763342146974922477046592450099042764746353785719364151120537981093757779832220161746263034692616940610632461469259956466872297748791376911592031690032165546910584447576280341099187605543191370264831670091275875064893814152553409872498716080351298367289935999537649958064566215165413492617621380609387600167273940606174200122359208731206393238929413942716739000756888566806942209730854812336565875306114836291732137211027749705503587326058219047874542675540361826999773207933215191182669491182903197412113823186442248907187472774329961759996404263966540243886421963180420505606651523987098935478028065754579889187064754175770374337426861982364339886599194653127073850504895662660685599703738212379016961163624369392793134677258067477194499881198294020979309950480137262597554731526278584957501295571568183954126723728336513602198324951654215760713118755224489336279390393875161723322069303680788334889377855212507619157811679084854028571358453528220143256182727966196974756606077828429842978750490711691567092291992092536537450709422138119746225867867444279834729762904687857842516345052622664956434082784662562187962922255467716415659256986812711970532769193854652109673978438534302444321087505915246102398439263376158109997426000650086999016615770244977191541718893934835415418625304808056315803078221056881036917496136520585744553119102366454601515523412642728523057385079087933533754785986045554995513403930595292064589671072512434477905705008712054383829143385925701719012151786254932316084648930735335004095649028986474796942945539638416245179984333752411602387994395067555355456670055132918008389335661268819529576178398435768896737471025703379300886850971601043819283304562166100477030002476091837271471126217275541738822853894543199090783629996918847212339878279964116465734319186931800840789675025655014481173628327136126933322928887452822892117963683861134798081157120622004528155229361088988482467203431168776294461240095420219722387606572419928234626031368608028903782938695711841718343769633569065830487893411086539658287776970222724800588471426976535482976763093619849331693311493456453008749)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [281388394613414079208183946627496417963444209784612972,2372738611544852553321460651467765937221232803062531987992266101909617,10304702164987346168193954175969394,288967807390610255246846112,24295818854875980311647169777595398122890037868351784948450610847223539964,2060145016977928413664420325641,212782898895321977332230413,3763491271455138766296455211291,1043070350440101225145924068229696731771834501317907064789077356114044837502506197268190882088,69998298404667303629524639687855688134597544011935672272325745561822618075597390919006376578548656440,25842888444302404301767296809096688108839857556519147032486394453114906987,112186839095868037329127127094839187185844881201728731254652019596367832967571,210643466992604692076455995857124266121300328377881001667481201073,210649694049189646964210442600664747603337076746836058182812592568,295010369642523277441132986,14136070750363209068348557669381517211836356935021520488372198511625791958,115806004452183461133730880121795912062922081044443150792300816782800489441791]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 2033165705515372560567738206578947027500898443642211354736455670626781263484992334274550160626235440002859217994954943657720256828449239222221371018098708898140991317412692123118271216479264452352757316893645869665299366414815418636369970815323904742125713207806682670548034853679794252985023797854302994452791729105659413806896638127887228868709970007167306837891529201931671461247517571766009310840853615350835923481285217689527342692994064810579838132440049437234928696148012249076944221376672631438978896023206018370930981967727253511989405835182781920244685502404995047131682025105033388712514920340952136507970909249997303387061996319796209097956623063243599802096102719352061327945866466549469353666546372709878409102191177294278382290042525485043314622025975511647151901870405691215566273160737750405998184883300345306194103497327024950548611669856783802203049650045482756742927196544212873937729103805750372808008395767225260328350513318460603176126798720984699349847216818347458933719609219225506484304423330255813171575918560443711341028836418371295806119375817268077064491985363496290709747863984648527512527794005013540419970456168236438347641221661886778527546258005684240484176770800469235316423504930226812892553535473367966170499851731059821649118981442188941323344190106237817534927672584282053170849380618606885931072350888639589939089785989889169228211292279468634192395832996396181495936346251985833920789568501042256388197358595623789334094632740021073096983198109026088432472136093052162517450357452945848537999132150306778355544685067252841197890969420200888001565067271508766084108217831806059082469806658865711724101785330942015499301213624654804799873824126469810545570871379899862193666008339590157224701803180249536879528008778721359947087899914067293008541144103249715900808249081624190024210717273813652279892079947280334951530520777107131759610495498157213406971090684564399821948608720092416479189236174368755115960241686194921629276442684635594644745563689381663035850297304737919575714094631915334581556531488571768483806001480823321416951508535391144010064348499161000675353808256116898733263294939372876167261538536795652569646365997103515281876700948159619972829538007223251391616545655282231744579957041823105432326479981069165248138533672534911980486663340835119915541273786793236935507585038855313238177714010869603966101546226806380052110611564085194235320444714527274244400602302043102011382659261040097106788418586048905624340572167595056720612186425978746566323552512414535547645013954279249477159165488606292085217365011154120759508377438910052070576280718018537659870576724290264697889877589552149756160314545653374014830535097559216880989476283923481893156701664236783091814071508607002044458460364355573492707676279278952664040544538262644106390092307606009828258172753759381713721120)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [309521022099574049157311004,309513936550057976763148873,3138832256087730679652766332625059665197184594070493883145,2535569610030743232707168856842,3451080531075929224102707985996344214249549166944723345521056659172110,205707355226815589998264320719002395048269232771143407152245402445,26946156858497264666875477182186204077915348050506776136900788312424475472,231598094066981694020384570846710330901127634200402805741261866312926308232034,212289574323355946540624038701437822475672588326699038611171601275,2305133726845319044075631052299882476523959979536139054027,68498799409009586662990585751717377777333286095107750285700051,68297172029702632691166716397086972823857040577769598418578390,3065272470126168014451565675321844824383485116205680978912,207352859784136796040374688411162684306968897200231690292582050810,20771524877722284030362638076636157,8337542076685278292446327631624097330601440803714375511039]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 25802146194541152983047660955011726880985939257243415835743021898956146853818810720335548206085539755795292475722731957320099303392521506238935073218806928993957035686276599879142154130108763077868309758325464313435225445400304249420964991642592511906371413856428181118580598101117648101207761534511173369931081209460851357154919162200297232090172680955264260054663802876226673450415411483043246738029625217040638678771789904581628783329167737297845733547477043201295979570648495065216759887226934521571057558875964756949945016677463567887845622277005940896512589920395545593128697935131278460735909081607958584852368792142131544145341919225820367005449684808251395035359751184338170076279893207821221346964509563113096553914642787886939017502069695467930440207272054084347031033083732293049511574307484793081133471868047501083792415885456524986484298937782367770477714289004435725403072736794237431635526128298615946551119274183123162451221421521498700536057968248671893364813163424870644832111399706764542566498422276680034218617032668539845801111563082272458963039431967711541191286724676363797258839288075436438636583559798111026604324519573572143411256468737828339245530257843817469897145461165939833076318393052779464427370801412402787671931462842890569475264938341466180651347144077814968361306632342340819626480327328797514068461194346064798798021722533487349952035686073262700202694843353449545660106298915842314459260499742062778383393241441970275388514726580222775231590329190360771613416018839302267982990632058829620467947742783108806384975993971379168671215342926841709666244347568342762615549933235426972180582595083749457373024292280819658981506099112182374337331321127269439753677701246430113138724715641554298142425151726750255213267724386596077773850767792511374653250557556438444624622605714291697019162940231784511948005457700650110987656224298510898563466787753801292363623223033566202294621471658496028687367287364082462482185925904494917156424403291836170439673085572268860677839919022060530917064002521063313774955970132178772987580148001288995872313305194673107182763533140635294268057561978093412971706309888551234790277279968466760772011039391574264956833618850803810359977070767573401930743335076482169105759228974543308943084583330189377138316084168430384760671933163493954830586233080767460073557798551727988634958764531634062122883680007463344443194330203320959130402743834296589665869259315930134684784244042930800543645048433343121948358196334813758487014183095803434308567022770452560533442273563531490547920726173571959528091006244947240848827103515784747890951178648534306173445941072698592119003331684638286444736622167716195197085105308743752766979452319971454774134121455381815606915303088666529654571827551415638482571355145471015978214763937602971808049867773943997576976377688)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [281388394390297734871621021226457146006871838476627163,20771465466279922465205423906450685,85080733895791564791943529023392476486,2305133726845542067864493040725806369630927137526773870079]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 324816613362360718061918835569587222328841329915084147680892199465936067694438882533416849221089796181447747260995543453241107741138959224468587124837330701203061084816270744883092810718480497461500710208000167451602285065851406852740388834460993115155157401727797218761963459602603351976925689954444102468135437427115423919125464847665070350342003931500735069411583835959284727825489147569438628391939244946732248495847836243780751433043561061607838182998002542101873136216887573994770868303805595641170128583229153668386460345699992506051147806481122727340665982733798388133928051270303286735999145245130571517862249463091343057402685723455722959107052598765097724898845428180369210241921015830453687366385953703978355953081063267778109968498523158719056286555342841570672713769081092732374922758586087159121817743448591581678737023411921501636281284574981272776927340376565865039454070227458198329719236519145868677829556021724464778350912551178238680290222988571594673695138100812139420122909329544446437253014079241625920496449847053958659265817824314362245285525691737258644698498453431198528446948608957415011487617880268041277033857324331806625278984984478718994089162409601630936817675974587872982881633769189563739508226602950768173630826657979081191721591490638338420591428445045112536337305841735278149416453130028884600779341377953969290368568891766108599311889465177512232863385342316726002291608908942213002706986475671111603198638385919795175535367479122145821051775326252430316278861562905967765921463448656399052147720185137555599549449564814101500904767031537542941756414157247902548914613790563265465015991860632380364596167070615224936933532537070450418919808069467995217506203925359499651443227893377299717156250489856570572168225835086906644290629348519764242741159390249676971337174723491190225471422384847275560921310263778221900077939451764691377037273707892143804622695065676697096525773748050292385967402732020036885908966828217583596268160733209852547156325710764664749048285838946516904463833865817469176392104566711805669098379895591200307977039397870623226474596039656474644018500045329844504819402004718032636128622692923520525729529922755557738202683725739805851892365816499347983539137352563322059199529521219316317688827116074875224808548568981688989065389205516616746793736500039524278713521834011486576008571482124225809592235701142955284736912382005651643537216209383820387722843644485959867594719485523779378461329485948646470128275456707259205666831369619719604116776052464525496767933486346981998633496649066299043027609148668606228951778533612505036850030429743278579362497779357284017282960916391155599640895675318131280945139941047036168888936309339755759423529134655806916216736782789458381607977626902707324066958197188950834932663757)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [34349169237096890246767409290904414615890989051394,46041583830844067885639416242322041384117535010377,274495480114227357156723864676680789715,227305209928726561501769445,766316466541006527048289099743186014116927480460504873,287377263081591261156967266893659156990184125861359481,28271238192753672026590825462932888136507718182975513040209916324640616326,51425082769575567507992994217967434227810580875861609995726795,51425082688757815208473586181685882420259431889792597181493206,421281308524999115751140836674231079779132484475543760467545714669,573424966104672946290041822593345388862239876956682335740989515807645111429991360434397851519318971543551]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 1839370165858372610705322467597089794732903781195942397330955640399554756333599491186520658750175827684611066200638426983445380333716548210510393686262268857449870667851919326058192342848890264631024367408043872789744021157674004509111898910542521087746128535472732825176467102432441607212936946365439441677188749119718540776496717725604012574280865795141778726546333443572600122167069498354412998175731764821771560081813084916819143340226514184682136993003380102328622576469826973171088870308767384866091243665270215122317725560927225044359051623647938946232979949610485483789228069210539798049715005889935159103508663830152340447990867070123704373058958282713923880852719811593927596108364326959605667165583382940202602708786356547503094316095000848717634935153240889807890571215397329695285786848082772786550102115871254111486050859470312563250088581596347430367414875208085730791947331276549747033988605155831847185780244427541378315208537883830522321598377974100862168126019017869191433512767168678227103590074962773006927940124250905153549550973770951236861600764159093746639202517268893892117329575666071694933328402554602241772767493253031900080217687236948759801497881340792554221971350680244570735167127324798598316014681725317787971184276860764511999264807092352380556567959304325172361886003663527743737632201442356922857592618913556162472545423074936733007097935785697548844285749240996308554070129213609511638415370009945333377946951386188520081744254333223974299739461144235466820994301614996932534429919466421890296564184639226700812227479806766667247833993351196944421756955454021802578058122368653398900275179295057328654391047124556515168411221974121601280043669810903911947651677799877710107178330646051433509564426588949968388678207871769453293088486490876647204411598167610376732263867312801834383153960941107748698488828068358669879078770429699656402918155553439757769755358361686410554170500934772339192321710959639761075310094633966749599220279269988998159898797132715463307136565431293843577215495958611144863556384282608697588071341482662410661221590887264566165872498576674050750847341107129579920359674795037723769119990740493952150223063783776533205314074636503338476743114066342738254685241882041471419160390519856832148200265869302266992284999402286041351227719596189853079202682579129551564927319309915836970492465817244171016549251269113850536079894646346234475421178776129691313331169113515709290434025667427309325879463699370466982486702671013837577114430223157729621136765470690039986751485954809154207886720233587383547431114146153427789404891849713878520865808872198987759087529565083265150294795573556486726261126145002870794602633880085364156485568310181951833523587708998241471241864916037142702397562798024048175411749942432847911841223602241770438775007392121335814944065304827540763472671597)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [227305210361142496621654140,24106375797611699675197292555088175381912993556347370093047997,374178768325948247274920516478344638093589271453790410,4512044044232856000943425049593525984159285820329826611428,3089873216532544871940996602665352047022974638194203717894,36012007784290412425503,51426529364548392384466753383381853483625258552877252733989221,36962542210712287311708992416405681377771853346443641913242032,421273473917284886944380417829756145693305306097926016283174924762,199124935238502768507425402328718623662447504864388891850355929585,3229604445473019825845718815109235786250621488981060280679574379103218126338482951061343961319064506934129151]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 21225823197853657231679329083194272989942788207938827743030939489076335778862787246824514724466076747219504266913009035225087201577401189303325604742984089698759084923763583690421651540062463253974528345420398793447190353071732727958333860707199955776469768640920154802216662170200820137245477746153682535166626264997528919216893792863084477734918611347269902187231616987300141873577274673744353110499726254560357860064822693682371625328577722807094957790572296154727770868626765006224085844431796308953031023854782932974730588015818009174413630331098241285093845318503435847336485453194323514659338440756975536241555754191028777488398261643297574612944531521637755339226426031348418180179101720366541493022391121682780216506035591608548363751924849647352078093584592141548877601046029642673793627600558919735253013872593645309385492497496480029854775698854065304682954324743116695396045372156889208053136436149123455309403846036602470494607038459343260602871967266970975403449071010207095640207587294319707703014322782291595708129708081696291883855896475838355093275487734784258116018114273953067458069098472709124398934797277803354955252533474558831393988895931379239400232273035143434778184131596276330092450017388999774950877516727586753874440073770720644408976455269826417576459103096826629490099415712092716905510584431901155252525786398493381832830315551527234613267572886640333504370794612500680161991163130294349164889237290051934997369290668752422389518955622480048753007702450198351822941415622463074503703379706143825825238992308892433757962804660765905088286571152240606575939011430224940411697760425171612542226667201238966242165087505337082675044337409551793769967911745200779514683107363387112121347172406653837864050679182877419551406794852608278660528023700612870938900955376941994402460868530368835066908808528867794217094858277539339784182173751278104851458852649517066478255660307450428675200211042209128341224914400943540834352990753157861907683062821851305996250624880623719528497382979145970467448029401499629381806158425177699084105820726517352802605879439165614571928028954488818259047600329549255641512507295095714241889228054651847181861970457195111124718863886870561083906628819302769489165555381377908042884507584591155991812006141373656095835926661463519720668913231467870128543113556015002623905996644757566414338690085271827802617402076012226640978531025392765240100662844461005441920748933710696824181449855121273340602556666349400519330407723995057681925551890673055179928935444983747587696875982495389634134433847297820373831273605760278601110587341189142658113678443747112356812456634597966454466968780887224557567014637342000714661117932709087847689226885765803938058667893008689556783707538338185057188026379723388103431299530364855343468080906165)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [34349169237100214777199302976185061670540451934829,355465947585635279915317216410909752972772848495080300728805388920,36962542216701155779913403599222213214195428473276402086605464,25111374143284257851017886462566874801273689921543776483046077,2297877871588480788506247721679,302797949921236214356053157649013359457241938488299782977475474177,2436534405707068896059181265721,40639208112453248412610448733558097663532171930668764508654278106396390202,295012731402225464567690067,196324097183377422281102579785668394709324635820019908457342489851695531717517,2582557741736778833602875773276256090250779533389763432471314227097461803822008291643406782427886108182183223374731441054,222464193988045187344397215,3138841237381069036926397021041640885202775345668884165539,19797771156017879625717491373470631,121359984062693912999387272560033034650509266963436895464583964072408194043077536539374542,13175087137802610996201752356573073703605048191451828152601385946946675329344079033343]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 85821432211839055034289531044207575994450018966039146013251727201058016220530581061932845162189232631976616531874785983503362566440603883845759648297800185595444016770051041130676232089698379334192537960586809357809470612923418233694887952915704287657230257875553834122998468653388469587779145646251664684823948263112770743716442300639256736541674307802225588818096106495208837320428493930780160266583209013950981551539371163526223973349076502514189266531664800869273587774793892472739761938683852158096492780503979630882354333434099475984672099330865260211799563456534223828854826227960779867280249223637720956923103028725398671371349502496441380771995114656203789665855223740554539327315037946067573066354898734575465206393968463535876626887807049788225620780119531131730525074179754391886406450966604759089584555325328390952911445429209095808360788503510816440181965825206294006064206323952943110776867639065493826819574032310603478728668191554457606278111289365692911263207366578829070195121017659581856437734014851361638849383633958309050553933081227548513902184603579899402415652438177249086819744538295771730183974656923356108889214229848402076938866832023621065634794726229562507391961818916271932951749824251455452942748343877026258585779145887800116788129804997891552897688963786930397201579115465180224945795504990300535157499576161371886432696094879119979800982892154901494943271080231351883746705438229580849819253235362605193128880062825010080296866402317544193584644184995679056342633931068019788406128683863119069775401119839241386571329185527077608308286094264637762550127893400275858682659174705791798153667586518753535436213362307074084526747670021762127271607297876755468053839265827064591295144009928290890080814340821656450456812241369928206673825855809545620904070875474507423077216140669593937485588766670358122925954497889199546432540936901430149664885833599648387761496195169059505460527333671344610414979911707095247136829230637301866195940645912098823079020371623394418137249483424915772011859502560286521416033122816403171055894303385536451971302872998366165470453351015886124165160689330413425017808729381630989258287272385781750239227780307462036906230299282341526262522663293981130842397681307766906929125246465924669640890328824100349884582595821781219461418807093556407535870004288400795523650533916947322195005105099385477708031912409337511565028698247499522146271876591970580749949715908308576235124102065365387165865187965827707574504352782970260564275545370582763536204588535027044104018838760682234454004542506329537793713699163239409770950425337180255726082224792701020382728134682889941089102150083667703293318234487514828844300455004825345095738750503717543556909973365203180411795919323134870506095689975817245603809617988125268962940364098052939128671122647697693450704601666556758908045403108792190276413417161324249700)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [2270526135761755632660531070170253995209840,4512029078456089759730101207504302915537911691074146038960,13357456870393220039560491081149316112316149182989307109539408297594382616950613374221,27156273680172707116366,30587131543038648064714394906719577,1267796895159029499184875369821,13174664695693995692018589818760882216329720862389664561807814710865859811518691046781,23964561991822204957814298284669425647691455357967578642823361474259482027,357111451480918412303452843842494955245797195949486560196620875256,302797949921242202859056738847671372507173311136499276608956429822,180783526761824916176476759699547780607]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 1128082889855997608543983100490744379768489635299761050802676540820642722406791075744520360146905171248180783824210469929748023495294574033833319759512258064617493935437623148684040726768212075734500191875097269619631173341940386140389024708579054220476200432364587386788018318530194983675829179659744023567307891665274542494993243455671852754279933550922016113153029438326079236961235738601266091028503593731292386973028609239882479067088868058498715812629364270082935081682040792059170810462763479431518329501692553621411597235478576612738905826879426026034930918750603081795262190583323298074667095983073379847067827092910001216012670528990883638776237289749943036556299360098848463541452825623549401172757949728600350719119723598012533647159253666740046968458017991455629663615602872820127971768462616768816065485974819037374439194182602994284030030872865560560270467571172949419381726811902224948533410634895630070357164876210551636351271133254681261079243386332402514234744942777719539403183470075553522539940351376998256857263625372164670350521047123717080224351308890466238963782331749033353288452182977345117207646252623443719090954582118559511644278289290317594725172714786438586288262873621799084993056704140059005792382049327430363767152487131649434282923521672116816868574936017886909411764470124076444361337795440854379134940695997788564648345581750805678101695186193186150387492583671427292143435873834422177321801349572590853559391606449113637155591926103192057005783867525230717424951353246939255463470832314752352408700428747766714629354183966057009590095580254987640065670088202893268812779747275388850071876266629548136578040990580745096777894043969624431573047733166163386621127317683663602649999336381971812800890546318045051702249533231228245069651025235321812680259337478924916734557729752278972600087404288148736096482826675825576749335851604101454271210828040721652987770212301091121444060489296688404788408766608015790216803957974115078636622473059324064993293522236171023124006273400308693768704404126506150521046110663911175383866692983073960193590554621651633054350580839589569977320235295463774070358000127406188117653141101180192647710623599147440036456285564120621981901236809553431868562638420362238397685184293159169210099464472798565654833990341466055217812238436825265709911794469661410708633415808364585723315145084114860641214302840291033307024509792437728520375099587873806164548722466809331885925807366218826541311391152622365849321177775598472288490082794910278000931166902138641325804175605265863028646474313722689444187515785292095710473894934019864478724255029417995011990591463877846023968733192474273673256375959259424219848297933156662197391726391118319757577015801417312301165455152547314069465263192035478123914240387016807867755927267561102)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [4511948260703567107632875744950407391708533662429730731635,19797771156013747356886596829607546,550784799616221891173610609549431797380418869548709547,210648890580167517469697114267902107930270176319727187728435148749,18823541949264540235793133170358231,1725642299074598211570350649878872483845972204819880472497778193496050,148226447592084869775325148184008685555,294996200885657632695416820,215361726159003896793334017647423347779570399338349807907288036388770570347166642601752575]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 285158011421124244888551735943643831596132823209927228120312209565206680124090100936801142477865742765550482290353184667845316651733976523600442496218838475975074079905907365480648220128640346292702308396459920010222639345962672207924847901948388225976237979778606681643513311020085916341273210111282362403027723649040697519650895814485150855630806185901629063645350243926271220956686363571424146177781211955583165471884990181537225828995305616465324714663171921469913214152127565418690420310455517703905358587849817730885068036711767876822053431805181376757413116563833942463402758324959247539852199688312058704050829439932416625920997576711544141979446270131802139299962053211006495075436689772397993045600589138614304301761181948516150705703802237841929485338033547785641963847260754772368919242945332583893024977386732993191267467645474911118478711449012215249678518606836825629051753626193800982601837149095260273815550570110036326739660400525753942089591533317098794903408072589375827545043771362155689496421912650694500073205034298711973043002319558907998365549808110634728087340230078052827533912037992887137965381304624649054640181823051917855542720604064985133417883917459733684975610523935223230437544831036937425904906729171622029743282649064651278917165553772701743904717828541257184446243495643520128084523432737778006870766336316567498534339513960635691684105755940445672179910585169470211425071695745463628576803750119245359595650355653110025793727186286473070504502100118251561718203561537673906499613980259454847404336333940032584795809071774445313822616790598024496625787630337863369334591035782029274047145091805932051759166466564182220070226243481355987432766176923640594482505963869721569420705795860742341184337399725049974452174626635722472878443242232954485535319477713386345950043027820085090505332367583780939283824975022009722391862208044964697898072783312181193092098128513500079830385708304710563943503684140395699229495023588975802882050329002497180291029922693357423881666753459224353833136799479056415733040398259623578613779663375724942108599869395218271120696868850344237411528134680470098656055980241551684190477794393870061406293764035969514939549391865904292810192034430878526428431085782473596174728750246022981294929737154434790566261363633283174992330481248234590668537785851603676530478042950469217773461441324210125007672178597869147213726913659975251239967220670168163389189988021781329837155838145797801954397105463778798919455055734309054286391413703994407292513694082069885690821435617879234009826385641283711131270258532034436271541344333033055698342646530283175319052561948788228169103989136264967660779075392627818552701311055009059950616893732353324225835982649049827251634104862649424708387899964745522854824179849682115493783948928843353583164494318157)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [49013989064369214263212571366179002694088741879639563730843712,2198842661361938574202359806201,44214617543082701079646667289434517434497513978134,43391250664965748728524453070677376649599314383398882085337370,1214271058674002740981753396306890189207846,390031788524813641021492343632970884037540625499287544173244348791,3040758530341005113476676032776571025573315750031687580039,3040758530341005086240793831236175887527537214364391209365,2354194539164395660398537904061510704568000388450736044519,76332622458583072132179772902170979583669205644616650641799658,994180989441759002961330462527267776192014620490722482481163510175260847545661058047023413759]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 22546136370296053473370033401477843415200839816278028043291543652083166088712007805206944601332124014434138659925429898944138522473553386339011221104303199628946110667420062122400702571853729777478618722929485809088279722531145390233583273874596490436199337666357085969523207051033614134263003552053805938169926101815399874940874128135555252963071362172932403621694728203548372490252035606791852885809642403819709349412305934797475971181385656833038479621145239883339752569926310079735346925005581928910178620045441181405055465026605100726133762367035490915438297314725630704571194618070296563320802407205459814634484534718546674192516784450704586174231122313309574832755507385038246725924758990629509998559053812215635384760855610373945341893410311613743098462424703842202835414385758946034240168778381859097318550501798165114314661464550607201250195507337732683934321454900579497503906486135650817767908713346323909395679844199636945177925060509766667586464207034244677658641297528334534438823549710090470915105326935931615885598312425580116373104115353691550313122327796589046588866053895772795588210727944865663010443070797681398197744689415310628872189247395115573500583923108764150526892593053376809722161520345247802293544667394855230869827176388932426142335852904153520707471835697238937001832111873001722565940195769821680269358173889426841051310404667993883480432554248829282205417183068546076796067264159659821487231740623920861443376421905528513996848411830191573335376626208608399756861470919159409087890852010365819248397578018093708763445021100546416299946629310800627626727692913987015341229763152765897260800963737107415871948824043710561447752059744964308435874211566579509901550385218827312370804086081390381589378949582988896273067464946776895387964334068509830558547650573024962401869304412240244826445631136691021049615833258392936924273908520099901219459667014846171294893685818413153430443385238744027185726394940581698657369801520883798163023898755195837779558137648735231222587067615385882328499603608347980428196451714992168832007816687457567609226800134303087626586176644222261552897015067975597863673672649357086250507149672628091562987207052757165683455066723134462935515094248602930115193102054637962562995322834306386083039598234173321980894619833744370104271908867890357492162246873447805222766481871674182463394672203326663077468468989903560185173843330305871941917945819271265318789822502866847601233273338719275639576619778503081737799839756600292833412327328490779979604859969374672170409443157418710773391631598202235453103085945025863670183906236077099898736047944446571778709740889658186541953529592470345268651322321439154110181368744851962164591523794551320506133859096018337691726959737015466136723701930070058075855615367029171011276351248620602484)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [35080232309764557840873637084957748561647935585177,383169562317026986359463140326488190730895146863328173,421298180663293113813549062839166961231790464896467568458180230143]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 512 s53 31232 (Replay.Compact.unpack 512 31232 13934716313527958295400786539748222764207564196735894282991717355416849704653959832518336510704805715142552504754053644263401282160101073492162442427269174693514420593071814570596323174575975111072196539969095237719744009649024936779152785188730110306395409372501117479102972964437897505424586686868139073476573673925543138843064413421102761927087900140521061952126780152940417710335273543695761274608712092226009708705434214616784080039929367417824500334936958115708074924543671771770222106276737150224602247032559635713596936019667476683712704427207658680881342462303226434038804974706830574356293660516407392201833960483115247198272812973828873788590345654585328117393977275451137837448436947962568473381922897478189094108369341492909579368146130792855691006432596215160338514213848361716227766587349464094196504235117391443482674977644359838363579199086419560181852108040252143887594854542078307235225802289463688736496881139936716994646501758734383305694044155061180466666825225205061313055438627023089081804875374112837044816537426270441805984396012906375054540510026910482083248797801316996500439417371205894779823571970198332106961272305107785476810308216272741581340087443966595959833225641378851939578958488545934150767883299886960723587859342702286429963112689940513800147490439563383535140471204354730464975392436845589030280434974397389063933575875623365455741227173849221747306569089422125146048108986305001231176635426692187841992646860188284968700057776850175321664906510542662438322683687057142654736457913409360802787163401524664150200320195878829858537913571895188961535428186363463640517370328952699723700111152989335413580006442835629963255875726896721362647383787647103833517230848116845570326044664904176867742632678272819129078037049245291371653240447076814388608626810424935697082786403782513308217844949347578156659159733094946508425692393241085808819275622544782380279102880395402589544588620691228315252749799605522094366677637458302661105576594821954655627331242752608175051445414011082255656058753397535698500698597376651216230208887269627877379875493898479069490765421580480860334849235532242092289133012713691454750784286180434317661671195258643179921666445260471636154263311600251148608988633295420445118833627339085597628619115377497899931139091498539529506301294948682219779951355671799186799734450236948250606679644012999653156851867959422702363210358555782854769508873198725772311069263458792848046815003541464185568573591132771973636987707223405798948599258538040665490441829585851989556454654178584172773100242627619135066158698556000446358290836752290245454801388177039136407948786968544693864099438324397829324632683863082206873991581101345877948292807074086713397429991644926491578990138249077633026713305561615322133606590337)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
def a54 : List Nat := [4193013822887803985201099766956089905554554323]
def s55 := carry s54 a54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok54 : fits (run 468 s54 31744 (Replay.Compact.unpack 468 31744 27565420598400032986131392585237156837392022220706776105284088618061168896204368969859730122330556242256214962786101845320893178676245347873980455427671010184217396817625713639472466231212689359066235779916932281424839839731911451407926543387185564036112181047046676387083951560181737625894884641344274563851080948774984655975741610959922661971795886907317058176505142599250438680012842383716049965468804814855457328699798427321750631185811293683930335297369308720131028967506530618787773753913120899119959256628865317192289661573874482006318307956138452759757284553563618364232336908618101252993213973306646540157688595679382478089687739352980991054511852273471781318324349077462505209583770973168328672898169037127739628652384675453158969491207386604106283455589112709547379011353363055767007532732757870674121956755336885736417233805611832987468727297990646077947887184218450293988412070875804352525959287419328688363866505888734650327322232298266308312253444225501848906043911352126302259568797353005077961379449999984955764076410889804026800099269945851002249228608229113787838288605652590100235799715841406413312891389694004685677654251536984637407074102056084545269562709517753346353918225386481669239022812818208368493305705327311943245491017950765026896463692315048925260766183238193984018386878943546922149271485693075636956386859429903664067195750057877926680877304779782469448669061010888843508971945529300620293303047464397289526415570997395339233212968363974327244305347069428025196897435147272024328663329984020167626906890761469307438150625170835312979651362539588233436172542754143895195658928446339023109773759265291485196779670262830050952077982890519372215576004945711360110251928809768147790928799126752836219097575521127282702462259779509900887962843715106949014215111012759697514057351232164089598352736261070654431791422501112395774747663299957613182920240984529325081681258014450485445659714820329962778785364280802563766802171653821146739590959397921907028972796801876537158316828472376464666064594972313507728743946215918653896795880518473473408449058039743045059557504491711858917778171410519724235415036471263390359258167097252930271542007723231621157616416006949373087078430120807179586133172100256269559056543067615663519263710801565549848662752226557266704075758184855745921042320610829918060749654535675391230067660749150416035954882786172294328887056336068897692775386556626548063869912844432078400953583842368084493669252563404820318361135810604493737217987851796659772032765958498230463379852402260569701)) a54 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step54 {f : Nat → Bool} (h : Good f s54) : Good f s55 := splice h ok54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 19962387596963027200407519248 := by
  have h := step54 (step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))))))) 32211
  rw [show get s55 32211 = 19962387596963027200407519248 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012456.last (assign z) (Cert012456.linkRoots (h.model cut))
  have bit0 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h0.mpr trivial)
  have bit1 : assign z 23 = false := by
    have eq : assign z 23 = true ↔ Seen z 22 0 := cell (x:=22) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 9 = false := by
    have eq : assign z 9 = true ↔ Seen z 8 0 := cell (x:=8) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 2 = false := by
    have eq : assign z 2 = true ↔ Seen z 1 0 := cell (x:=1) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 39 = true := by
    have eq : assign z 39 = true ↔ Seen z 38 0 := cell (x:=38) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 7 = false := by
    have eq : assign z 7 = true ↔ Seen z 6 0 := cell (x:=6) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 47 = false := by
    have eq : assign z 47 = true ↔ Seen z 46 0 := cell (x:=46) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 13 = true := by
    have eq : assign z 13 = true ↔ Seen z 12 0 := cell (x:=12) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 15 = false := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 43 = true := by
    have eq : assign z 43 = true ↔ Seen z 42 0 := cell (x:=42) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (19962387596963027200407519248 : Nat).testBit i → i=4 ∨ i=14 ∨ i=18 ∨ i=27 ∨ i=29 ∨ i=30 ∨ i=41 ∨ i=59 ∨ i=79 ∨ i=87 ∨ i=94 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (19962387596963027200407519248 : Nat) < 2^k := lt_of_lt_of_le (show (19962387596963027200407519248 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (19962387596963027200407519248 : Nat).testBit i.val → i.val=4 ∨ i.val=14 ∨ i.val=18 ∨ i.val=27 ∨ i.val=29 ∨ i.val=30 ∨ i.val=41 ∨ i.val=59 ∨ i.val=79 ∨ i.val=87 ∨ i.val=94 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
